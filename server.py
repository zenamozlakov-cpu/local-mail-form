#!/usr/bin/env python3
"""Локальная форма отправки письма с вложением через SMTP-сокет."""

from __future__ import annotations

import argparse
import base64
import hmac
import logging
import os
import re
import secrets
import socket
import ssl
import sys
from dataclasses import dataclass, field
from email import policy
from email.message import EmailMessage
from email.parser import HeaderParser
from email.utils import formatdate, make_msgid
from html import escape
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path


LOG = logging.getLogger("mail-web")
LOOPBACK = "127.0.0.1"
MAX_ATTACHMENT = 10 * 1024 * 1024
MAX_REQUEST = 15 * 1024 * 1024
ATOM = r"[A-Za-z0-9!#$%&'*+/=?^_`{|}~-]+"
LABEL = r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?"
MAILBOX = re.compile(rf"{ATOM}(?:\.{ATOM})*@{LABEL}(?:\.{LABEL})*")


def valid_mailbox(value: str) -> bool:
    # Один обычный ASCII-адрес. В частности, без скобок, пробелов и CRLF.
    return len(value) <= 254 and len(value.partition("@")[0]) <= 64 and bool(MAILBOX.fullmatch(value))


@dataclass(frozen=True)
class SMTPConfig:
    host: str
    port: int
    security: str
    sender: str
    user: str
    password: str = field(repr=False)

    @classmethod
    def from_env(cls) -> SMTPConfig:
        host = os.getenv("SMTP_HOST", "").strip()
        port = int(os.getenv("SMTP_PORT", "587"))
        security = os.getenv("SMTP_SECURITY", "ssl" if port == 465 else "starttls").lower()
        user = os.getenv("SMTP_USER", "")
        password = os.getenv("SMTP_PASSWORD", "")
        sender = os.getenv("SMTP_FROM", user).strip()
        if not 1 <= port <= 65535:
            raise ValueError("SMTP_PORT должен быть от 1 до 65535")
        if security not in {"ssl", "starttls", "none"}:
            raise ValueError("SMTP_SECURITY: допустимы ssl, starttls и none")
        if sender and not valid_mailbox(sender):
            raise ValueError("SMTP_FROM должен содержать один ASCII-адрес")
        if bool(user) != bool(password):
            raise ValueError("Для входа задайте и SMTP_USER, и SMTP_PASSWORD")
        if user and security == "none":
            raise ValueError("SMTP-аутентификация разрешена только с TLS")
        return cls(host, port, security, sender, user, password)


class SMTPError(RuntimeError):
    pass


class RawSMTP:
    """Обмен SMTP-командами напрямую через socket, без smtplib."""

    def __init__(self, config: SMTPConfig):
        self.config = config
        self.sock: socket.socket
        self.buffer = b""

    def _read_line(self) -> bytes:
        while b"\n" not in self.buffer:
            chunk = self.sock.recv(4096)
            if not chunk:
                raise SMTPError("SMTP-сервер закрыл соединение")
            self.buffer += chunk
            if len(self.buffer) > 4096 and b"\n" not in self.buffer:
                raise SMTPError("Слишком длинная строка ответа SMTP")
        line, self.buffer = self.buffer.split(b"\n", 1)
        if not line.endswith(b"\r") or len(line) > 4096:
            raise SMTPError("Некорректная строка ответа SMTP")
        return line[:-1]

    def _reply(self) -> tuple[int, list[bytes]]:
        # TCP может разбить одну строку на несколько пакетов или склеить строки.
        lines = []
        status = None
        for _ in range(100):
            line = self._read_line()
            code, separator = line[:3], line[3:4]
            if len(line) < 4 or len(code) != 3 or not code.isdigit() or separator not in {b"-", b" "}:
                raise SMTPError("Некорректный ответ SMTP")
            if status is not None and code != status:
                raise SMTPError("Разные коды в многострочном ответе SMTP")
            status = code
            lines.append(line[4:])
            if separator != b"-":
                return int(code), lines
        raise SMTPError("Слишком много строк в ответе SMTP")

    def _command(self, command: bytes) -> tuple[int, list[bytes]]:
        self.sock.sendall(command + b"\r\n")
        return self._reply()

    @staticmethod
    def _expect(reply: tuple[int, list[bytes]], phase: str, *allowed: int) -> None:
        # Не журналируем серверный текст: он может содержать адреса или данные AUTH.
        if reply[0] not in allowed:
            raise SMTPError(f"{phase}: код SMTP {reply[0]}")

    def _ehlo(self) -> dict[bytes, list[bytes]]:
        reply = self._command(b"EHLO localhost")
        if reply[0] in {500, 502, 504}:
            self._expect(self._command(b"HELO localhost"), "HELO", 250)
            return {}
        self._expect(reply, "EHLO", 250)
        extensions: dict[bytes, list[bytes]] = {}
        for line in reply[1][1:]:  # Первая строка содержит приветствие, не расширение.
            parts = line.upper().replace(b"=", b" ", 1).split()
            if parts:
                extensions.setdefault(parts[0], []).extend(parts[1:])
        return extensions

    def _wrap_tls(self) -> None:
        self.sock = ssl.create_default_context().wrap_socket(self.sock, server_hostname=self.config.host)

    def _authenticate(self, mechanisms: list[bytes]) -> None:
        user = self.config.user.encode("utf-8")
        password = self.config.password.encode("utf-8")
        if b"PLAIN" in mechanisms:
            self._expect(self._command(b"AUTH PLAIN"), "AUTH PLAIN", 334)
            token = base64.b64encode(b"\0" + user + b"\0" + password)
            self._expect(self._command(token), "AUTH PLAIN", 235)
        elif b"LOGIN" in mechanisms:
            self._expect(self._command(b"AUTH LOGIN"), "AUTH LOGIN", 334)
            self._expect(self._command(base64.b64encode(user)), "AUTH LOGIN", 334)
            self._expect(self._command(base64.b64encode(password)), "AUTH LOGIN", 235)
        else:
            raise SMTPError("Сервер не предлагает AUTH PLAIN или AUTH LOGIN")

    def send(self, recipient: str, message: EmailMessage) -> None:
        config = self.config
        payload = message.as_bytes()
        # В DATA точка в начале строки удваивается; отдельная точка завершает блок.
        payload = payload.replace(b"\r\n.", b"\r\n..")
        if not payload.endswith(b"\r\n"):
            payload += b"\r\n"

        self.sock = socket.create_connection((config.host, config.port), timeout=15)
        try:
            if config.security == "ssl":
                self._wrap_tls()
            self._expect(self._reply(), "Приветствие SMTP", 220)
            extensions = self._ehlo()
            if config.security == "starttls":
                if b"STARTTLS" not in extensions:
                    raise SMTPError("Сервер не предлагает STARTTLS")
                self._expect(self._command(b"STARTTLS"), "STARTTLS", 220)
                if self.buffer:
                    raise SMTPError("Лишние данные перед переходом на TLS")
                self._wrap_tls()
                extensions = self._ehlo()
            if config.user:
                self._authenticate(extensions.get(b"AUTH", []))
            self._expect(self._command(f"MAIL FROM:<{config.sender}>".encode("ascii")), "MAIL FROM", 250)
            self._expect(self._command(f"RCPT TO:<{recipient}>".encode("ascii")), "RCPT TO", 250, 251, 252)
            self._expect(self._command(b"DATA"), "DATA", 354)
            self.sock.sendall(payload + b".\r\n")
            self._expect(self._reply(), "Приём письма", 250)
            try:
                self.sock.settimeout(2)
                self._command(b"QUIT")
            except (OSError, SMTPError):
                pass  # Письмо уже принято; ошибка QUIT не означает ошибку отправки.
        finally:
            self.sock.close()


def parse_form(content_type: str, data: bytes) -> tuple[dict[str, str], str, bytes]:
    if "\r" in content_type or "\n" in content_type:
        raise ValueError("Некорректный Content-Type")
    parse_headers = HeaderParser(policy=policy.default).parsestr
    headers = parse_headers(f"Content-Type: {content_type}\r\n\r\n")
    boundary = headers.get_boundary()
    if headers.get_content_type() != "multipart/form-data" or not boundary:
        raise ValueError("Ожидалась форма multipart/form-data с границей частей")
    if not re.fullmatch(r"[A-Za-z0-9'()+_,./:=? -]{1,70}", boundary) or boundary.endswith(" "):
        raise ValueError("Некорректная граница частей формы")
    marker = b"--" + boundary.encode("ascii")
    if not data.startswith(marker + b"\r\n"):
        raise ValueError("Некорректное начало формы")
    delimiter = re.compile(rb"\r\n" + re.escape(marker) + rb"(--)?[ \t]*(?:\r\n|\Z)")

    fields: dict[str, str] = {}
    filename = ""
    attachment = b""
    start = len(marker) + 2
    for match in delimiter.finditer(data, start):
        separator = data.find(b"\r\n\r\n", start, min(start + 16384, match.start()))
        if separator == -1:
            raise ValueError("Некорректные заголовки части формы")
        try:
            part = parse_headers(data[start:separator].decode("utf-8") + "\r\n\r\n")
        except UnicodeDecodeError as exc:
            raise ValueError("Заголовки формы должны быть в UTF-8") from exc
        name = part.get_param("name", header="Content-Disposition")
        if part.defects or part.get_content_disposition() != "form-data":
            raise ValueError("Некорректная часть формы")
        part_start = separator + 4
        if name == "attachment" and not filename:
            # Не разбираем содержимое как MIME: даже файл .eml передаётся байт в байт.
            filename = (part.get_filename() or "").replace("\\", "/").rsplit("/", 1)[-1]
            if not filename or any(ord(char) < 32 or ord(char) == 127 for char in filename):
                raise ValueError("Выберите файл с допустимым именем")
            if match.start() - part_start > MAX_ATTACHMENT:
                raise ValueError("Размер файла превышает 10 МиБ")
            attachment = data[part_start:match.start()]
        elif name in {"to", "subject", "body", "csrf"} and name not in fields:
            fields[name] = data[part_start:match.start()].decode("utf-8")
        else:
            raise ValueError("Неожиданное или повторяющееся поле формы")
        if match[1]:
            return fields, filename, attachment
        start = match.end()
    raise ValueError("Форма оборвалась до закрывающей границы")


def make_message(sender: str, recipient: str, subject: str, text: str, filename: str, data: bytes) -> EmailMessage:
    message = EmailMessage(policy=policy.SMTP)
    message["From"] = sender
    message["To"] = recipient
    message["Subject"] = subject
    message["Date"] = formatdate(localtime=True)
    message["Message-ID"] = make_msgid(domain=sender.rsplit("@", 1)[1])
    message.set_content(text, cte="quoted-printable")
    message.add_attachment(data, maintype="application", subtype="octet-stream", filename=filename)
    return message


class MailServer(ThreadingHTTPServer):
    def __init__(self, port: int, config: SMTPConfig):
        self.smtp = config
        self.token = secrets.token_urlsafe(32)
        template = Path(__file__).with_name("index.html").read_text(encoding="utf-8")
        self.page = template.replace("{{TOKEN}}", self.token)
        super().__init__((LOOPBACK, port), MailHandler)


class MailHandler(BaseHTTPRequestHandler):
    server: MailServer
    timeout = 20

    def _html(self, status: HTTPStatus, text: str) -> None:
        data = text.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Security-Policy", "default-src 'none'; style-src 'unsafe-inline'; form-action 'self'; frame-ancestors 'none'; base-uri 'none'")
        self.end_headers()
        self.wfile.write(data)

    def _result(self, status: HTTPStatus, title: str, detail: str) -> None:
        self._html(status, f'''<!doctype html><html lang="ru"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1"><title>{escape(title)}</title>
<style>body{{font:1rem system-ui;max-width:42rem;margin:3rem auto;padding:0 1rem}}</style>
</head><body><main><h1>{escape(title)}</h1><p>{escape(detail)}</p>
<p><a href="/">Вернуться к форме</a></p></main></body></html>''')

    def _local_host(self) -> bool:
        # Сторонний домен не должен получать форму с токеном через DNS rebinding.
        port = self.server.server_port
        hosts = self.headers.get_all("Host", [])
        if port == 80 and hosts in ([LOOPBACK], ["localhost"]):
            return True
        if len(hosts) == 1 and hosts[0].lower() in {f"{LOOPBACK}:{port}", f"localhost:{port}"}:
            return True
        self._result(HTTPStatus.FORBIDDEN, "Доступ запрещён", f"Откройте http://{LOOPBACK}:{port}/.")
        return False

    def do_GET(self) -> None:
        if not self._local_host():
            return
        if self.path in {"/", "/index.html"}:
            self._html(HTTPStatus.OK, self.server.page)
        else:
            self._result(HTTPStatus.NOT_FOUND, "Не найдено", "Такой страницы нет.")

    def do_POST(self) -> None:
        if not self._local_host():
            return
        if self.path != "/send":
            self._result(HTTPStatus.NOT_FOUND, "Не найдено", "Такой страницы нет.")
            return
        sizes = self.headers.get_all("Content-Length", [])
        if self.headers.get("Transfer-Encoding") is not None or len(sizes) != 1 or not re.fullmatch(r"[0-9]{1,20}", sizes[0]):
            self._result(HTTPStatus.BAD_REQUEST, "Неверный запрос", "Укажите корректный Content-Length.")
            return
        size = int(sizes[0])
        if size > MAX_REQUEST:
            self._result(HTTPStatus.REQUEST_ENTITY_TOO_LARGE, "Запрос слишком большой", "Ограничение запроса — 15 МиБ.")
            return

        try:
            data = self.rfile.read(size)
            if len(data) != size:
                raise ValueError("Запрос оборвался")
            fields, filename, attachment = parse_form(self.headers.get("Content-Type", ""), data)
            if not hmac.compare_digest(fields.get("csrf", "").encode("utf-8"), self.server.token.encode("ascii")):
                self._result(HTTPStatus.FORBIDDEN, "Доступ запрещён", "Откройте форму заново и повторите отправку.")
                return
            recipient = fields.get("to", "").strip()
            subject = fields.get("subject", "").strip(" \t")
            text = fields.get("body", "")
            if not valid_mailbox(recipient):
                raise ValueError("Укажите один корректный ASCII-адрес получателя")
            if not subject or len(subject) > 998 or any(ord(char) < 32 for char in subject):
                raise ValueError("Укажите тему без управляющих символов (до 998 знаков)")
            if not text.strip():
                raise ValueError("Введите текст письма")
            if not filename:
                raise ValueError("Прикрепите файл")
        except UnicodeError:
            self._result(HTTPStatus.BAD_REQUEST, "Проверьте форму", "Текст формы должен быть в UTF-8.")
            return
        except ValueError as exc:
            self._result(HTTPStatus.BAD_REQUEST, "Проверьте форму", str(exc))
            return
        except TimeoutError:
            self._result(HTTPStatus.REQUEST_TIMEOUT, "Время истекло", "Не удалось вовремя получить форму.")
            return

        config = self.server.smtp
        if not config.host or not config.sender:
            self._result(HTTPStatus.SERVICE_UNAVAILABLE, "SMTP не настроен", "Задайте SMTP_HOST и SMTP_FROM (или SMTP_USER) перед запуском.")
            return
        message = make_message(config.sender, recipient, subject, text, filename, attachment)
        try:
            RawSMTP(config).send(recipient, message)
        except (OSError, SMTPError) as exc:
            LOG.warning("Ошибка SMTP: %s", exc)
            self._result(HTTPStatus.BAD_GATEWAY, "Не удалось подтвердить отправку", "SMTP-сервер отклонил письмо или соединение прервалось. Подробности в консоли.")
            return
        self._result(HTTPStatus.OK, "Письмо принято", f"SMTP-сервер принял письмо для {recipient}.")

    def log_message(self, format: str, *args: object) -> None:
        LOG.info("%s - %s", self.client_address[0], format % args)


def main() -> None:
    # Русский интерфейс не должен ломать запуск из стандартной Windows-консоли.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="backslashreplace")
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    parser = argparse.ArgumentParser(description="Local mail form with attachment")
    parser.add_argument("--port", type=int, default=os.getenv("HTTP_PORT", "8000"), help="HTTP port (default: 8000)")
    args = parser.parse_args()
    if not 0 <= args.port <= 65535:
        parser.error("HTTP-порт должен быть от 0 до 65535")
    try:
        config = SMTPConfig.from_env()
        server = MailServer(args.port, config)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    with server:
        LOG.info("Откройте http://%s:%s/", LOOPBACK, server.server_port)
        if not config.host or not config.sender:
            LOG.warning("Для отправки задайте SMTP_HOST и SMTP_FROM (или SMTP_USER)")
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            LOG.info("Сервер остановлен")


if __name__ == "__main__":
    main()

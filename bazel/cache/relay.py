"""Runs a Bazel command with Feijoa's shared cache in S3.

    FEIJOA_CACHE=read python3 bazel/cache/relay.py bazel test //...

scripts/bazel.sh does this by itself when FEIJOA_CACHE is set.

Bazel ignores HTTPS_PROXY for its cache (bazelbuild/bazel#27715) and cannot sign S3 requests. So this
listens on localhost for as long as the command runs, and passes Bazel's cache requests to S3.

FEIJOA_CACHE says what this machine may do. AWS enforces the same limits:

    worker     reads what CI on main and other workers built, and writes for other workers
    ci-main    reads and writes main's area; only for workflows that run on main
    read       reads main's area
    (unset)    no cache: the command runs unchanged

FEIJOA_CACHE_URL names another S3-style server, for tests. A request is signed when AWS credentials are
in the environment. A cloud session has only placeholders there, and the network proxy signs again.

The cache can make a build slower, never fail it: every problem here is a miss, or an upload dropped.
"""

import base64
import collections
import datetime
import hashlib
import hmac
import http.client
import os
import re
import subprocess
import sys
import tempfile
import threading
import urllib.parse
import urllib.request
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# `v1` is the format below: each file is compressed with zlib, under Bazel's own key.
URL = "https://s3.us-west-2.amazonaws.com/danblick-feijoa-bazel-cache/v1"
REGION = "us-west-2"

MAIN, WORKERS = "main", "workers"
# FEIJOA_CACHE -> the areas to read, in order, and the area to write.
ACCESS = {
    "ci-main": ([MAIN], MAIN),
    "read": ([MAIN], None),
    "worker": ([MAIN, WORKERS], WORKERS),
}

EMPTY = hashlib.sha256().hexdigest()
TIMEOUT = 30  # seconds without progress on one request
MAX_FAILURES = 5  # in a row; after that the network is not tried again
CHUNK = 1 << 18
MIN_JOBS = 16  # steps that Bazel handles at once, most of them downloads

# Bazel's commands. The first of these words on a command line is the command.
BUILDS = {"build", "coverage", "run", "test"}
OTHERS = set(
    "analyze-profile aquery canonicalize-flags clean config cquery dump fetch help info license"
    " mobile-install mod print_action query shutdown sync vendor version".split()
)


def sign(method, host, path, headers, env, now=None):
    """Adds an AWS Signature Version 4 to `headers`, if `env` holds credentials."""
    key, secret = env.get("AWS_ACCESS_KEY_ID"), env.get("AWS_SECRET_ACCESS_KEY")
    if not key or not secret:
        return
    now = now or datetime.datetime.now(datetime.timezone.utc)
    headers["x-amz-date"] = now.strftime("%Y%m%dT%H%M%SZ")
    if env.get("AWS_SESSION_TOKEN"):
        headers["x-amz-security-token"] = env["AWS_SESSION_TOKEN"]
    signed = {k.lower(): v for k, v in headers.items() if k.lower().startswith("x-amz-")}
    signed["host"] = host
    names = ";".join(sorted(signed))
    request = "\n".join(
        [method, urllib.parse.quote(path), ""]
        + [f"{k}:{signed[k]}" for k in sorted(signed)]
        + ["", names, headers["x-amz-content-sha256"]]
    )
    scope = f"{now:%Y%m%d}/{REGION}/s3/aws4_request"
    text = "\n".join(
        [
            "AWS4-HMAC-SHA256",
            headers["x-amz-date"],
            scope,
            hashlib.sha256(request.encode()).hexdigest(),
        ]
    )
    mac = ("AWS4" + secret).encode()
    for part in [*scope.split("/"), text]:
        mac = hmac.digest(mac, part.encode(), "sha256")
    headers["Authorization"] = (
        f"AWS4-HMAC-SHA256 Credential={key}/{scope}, SignedHeaders={names}, Signature={mac.hex()}"
    )


class Store:
    """An S3-style server. Each thread keeps one connection to it."""

    def __init__(self, url, env):
        self.url = urllib.parse.urlsplit(url)
        self.env = env
        self.local = threading.local()
        self.lock = threading.Lock()
        self.count = collections.Counter()
        self.failures = 0
        self.warned = False

    def add(self, **counts):
        with self.lock:
            self.count.update(counts)

    def warn(self, text):
        """Reports the first problem only, since the same one tends to repeat for every file."""
        with self.lock:
            first, self.warned = not self.warned, True
        if first:
            print(f"cache: {text}", file=sys.stderr)

    def connect(self):
        host = self.url.netloc
        if self.url.scheme == "http":
            return http.client.HTTPConnection(host, timeout=TIMEOUT)
        proxy = urllib.request.getproxies().get("https")
        if not proxy or urllib.request.proxy_bypass(self.url.hostname):
            return http.client.HTTPSConnection(host, timeout=TIMEOUT)
        proxy = urllib.parse.urlsplit(proxy)
        headers = {}
        if proxy.username is not None:
            login = urllib.parse.unquote(f"{proxy.username}:{proxy.password or ''}")
            headers["Proxy-Authorization"] = "Basic " + base64.b64encode(login.encode()).decode()
        connection = http.client.HTTPSConnection(proxy.hostname, proxy.port or 80, timeout=TIMEOUT)
        connection.set_tunnel(self.url.hostname, self.url.port or 443, headers)
        return connection

    def drop(self):
        connection = self.local.__dict__.pop("connection", None)
        if connection:
            connection.close()

    def request(self, method, key, body=None, digest=EMPTY, size=0):
        """The response, or None if the server cannot be reached."""
        path = f"{self.url.path.rstrip('/')}/{key}"
        for _ in range(2):
            if self.failures >= MAX_FAILURES:
                return None
            headers = {"x-amz-content-sha256": digest}
            sign(method, self.url.netloc, path, headers, self.env)
            if body:
                body.seek(0)
                headers["Content-Length"] = str(size)
            reused = "connection" in self.local.__dict__
            try:
                if not reused:
                    self.local.connection = self.connect()
                self.local.connection.request(method, path, body, headers)
                response = self.local.connection.getresponse()
            except (OSError, http.client.HTTPException) as error:
                self.drop()
                if reused:  # the server closes idle connections, so this says nothing about it
                    continue
                with self.lock:
                    self.failures += 1
                    if self.failures == MAX_FAILURES:
                        print(f"cache: giving up on it: {error}", file=sys.stderr)
                continue
            with self.lock:
                if self.failures < MAX_FAILURES:  # once given up, stay so
                    self.failures = 0
            return response
        return None


def handler(store, read, write):
    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def finish(self):
            try:
                super().finish()
            finally:
                store.drop()  # this thread ends with Bazel's connection

        def reply(self, code):
            self.send_response(code)
            self.send_header("Content-Length", "0")
            self.end_headers()

        def key(self):
            """Bazel asks for /ac/<hash>, the result of a step, or /cas/<hash>, an output."""
            kind, _, digest = self.path.strip("/").partition("/")
            if kind not in ("ac", "cas") or not digest.isalnum():
                return None
            return f"{kind}/{digest}"

        def do_GET(self):
            key = self.key()
            for area in read if key else []:
                response = store.request("GET", f"{area}/{key}")
                if response is None:
                    break
                if response.status == 200:
                    if self.send_file(response):
                        return
                    continue
                code = self.error_code(response)
                # S3 answers 403 AccessDenied for a missing file, because nobody here may list the bucket.
                missing = code == "AccessDenied" if response.status == 403 else response.status == 404
                if not missing or code == "NoSuchBucket":
                    store.add(errors=1)
                    store.warn(f"reading failed: {response.status} {code}")
            store.add(misses=1)
            self.reply(404)

        def error_code(self, response):
            """Reads the whole response, so that the connection can be used again. S3's name for the error."""
            try:
                found = re.search(rb"<Code>(\w+)</Code>", response.read())
            except (OSError, http.client.HTTPException):
                store.drop()
                found = None
            return found[1].decode() if found else response.reason

        def send_file(self, response):
            """Sends the unpacked file. False if nothing was sent, so that the caller can go on."""
            unpack = zlib.decompressobj()
            started = False
            try:
                while packed := response.read(CHUNK):
                    store.add(downloaded=len(packed))
                    data = unpack.decompress(packed)
                    if data and not started:
                        started = True
                        self.send_response(200)
                        self.send_header("Transfer-Encoding", "chunked")
                        self.end_headers()
                    if data:
                        self.wfile.write(b"%x\r\n%b\r\n" % (len(data), data))
                if not unpack.eof:
                    raise zlib.error("the file ends early")
            except (OSError, http.client.HTTPException, zlib.error):
                store.drop()
                store.add(errors=1)
                self.close_connection = True  # Bazel sees a broken download, not a short file
                return started
            store.add(hits=1)
            if started:
                self.wfile.write(b"0\r\n\r\n")
            else:
                self.reply(200)  # an empty file
            return True

        def do_PUT(self):
            left = int(self.headers["Content-Length"])
            pack = zlib.compressobj(1)
            digest, size = hashlib.sha256(), 0
            key = self.key()
            active = write and key and store.failures < MAX_FAILURES
            with tempfile.SpooledTemporaryFile(max_size=1 << 20) as packed:
                while left:
                    data = self.rfile.read(min(left, CHUNK))
                    if not data:
                        self.close_connection = True
                        return
                    left -= len(data)
                    if active:
                        data = pack.compress(data)
                        digest.update(data)
                        size += packed.write(data)
                if active:
                    data = pack.flush()
                    digest.update(data)
                    size += packed.write(data)
                    response = store.request("PUT", f"{write}/{key}", packed, digest.hexdigest(), size)
                    code = response and self.error_code(response)
                    if response and response.status == 200:
                        store.add(uploads=1, uploaded=size)
                    else:
                        store.add(refused=1)
                        if response:
                            store.warn(f"writing failed: {response.status} {code}")
                elif write and key:
                    store.add(refused=1)
            self.reply(200)

    return Handler


class Server(ThreadingHTTPServer):
    daemon_threads = True
    request_queue_size = 256

    def handle_error(self, request, client_address):
        pass  # Bazel closed the connection


def bazel_flags(port, write):
    # A download takes one of Bazel's jobs, of which there are otherwise as many as cores: two on GitHub.
    # What runs here is still limited by the machine's cores and memory.
    jobs = max(MIN_JOBS, os.cpu_count() or 1)
    flags = [f"--remote_cache=http://127.0.0.1:{port}", f"--jobs={jobs}"]
    if not write:
        flags.append("--remote_upload_local_results=false")
    return flags


def with_flags(command, flags):
    """Puts `flags` after Bazel's command word, if it is one that builds."""
    for i, word in enumerate(command[1:], 1):
        if word in BUILDS:
            return command[: i + 1] + flags + command[i + 1 :]
        if word in OTHERS:
            break
    return command


def summary(count):
    text = "cache: {hits} files read ({downloaded:.1f} MB), {misses} not found, {uploads} written ({uploaded:.1f} MB)"
    text = text.format(
        hits=count["hits"],
        downloaded=count["downloaded"] / 1e6,
        misses=count["misses"],
        uploads=count["uploads"],
        uploaded=count["uploaded"] / 1e6,
    )
    for name, what in [("refused", "uploads failed"), ("errors", "errors")]:
        if count[name]:
            text += f", {count[name]} {what}"
    return text


def main(command, env=os.environ):
    if not command:
        print(__doc__, file=sys.stderr)
        return 2
    mode = env.get("FEIJOA_CACHE")
    if not mode:
        return subprocess.call(command)
    if mode not in ACCESS:
        print(f"FEIJOA_CACHE is {mode!r}, not one of {', '.join(ACCESS)}", file=sys.stderr)
        return 2
    read, write = ACCESS[mode]
    # The command must not start a second relay.
    child = {name: value for name, value in env.items() if name != "FEIJOA_CACHE"}
    if with_flags(command, ["x"]) == command:  # such as `bazel info`, which uses no cache
        return subprocess.call(command, env=child)
    store = Store(env.get("FEIJOA_CACHE_URL", URL), env)
    with Server(("127.0.0.1", 0), handler(store, read, write)) as server:
        threading.Thread(target=server.serve_forever, args=(0.05,), daemon=True).start()
        try:
            return subprocess.call(with_flags(command, bazel_flags(server.server_port, write)), env=child)
        finally:
            server.shutdown()
            print(summary(store.count), file=sys.stderr)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

"""Runs a Bazel command with Feijoa's shared cache in S3.

    FEIJOA_CACHE=worker python3 bazel/cache/relay.py bazel test //...

Bazel ignores HTTPS_PROXY for its cache (bazelbuild/bazel#27715) and cannot sign S3 requests. So this
listens on localhost for as long as the command runs, and passes Bazel's cache requests to S3.

FEIJOA_CACHE says what this machine may do. AWS enforces the same limits:

    worker     reads what CI on main and other workers built, and writes for other workers
    ci-main    reads and writes main's area; only for workflows that run on main
    read       reads main's area
    (unset)    no cache: the command runs unchanged

FEIJOA_CACHE_URL names another S3-style server, for tests. A request is signed when AWS credentials are
in the environment. In a cloud session there are none, and the network proxy signs instead.

The cache can make a build slower, never fail it: every problem here is a miss, or an upload dropped.
"""

import collections
import datetime
import hashlib
import hmac
import http.client
import os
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

    def add(self, **counts):
        with self.lock:
            self.count.update(counts)

    def connect(self):
        host = self.url.netloc
        if self.url.scheme == "http":
            return http.client.HTTPConnection(host, timeout=TIMEOUT)
        proxy = urllib.request.getproxies().get("https")
        if not proxy or urllib.request.proxy_bypass(self.url.hostname):
            return http.client.HTTPSConnection(host, timeout=TIMEOUT)
        proxy = urllib.parse.urlsplit(proxy)
        connection = http.client.HTTPSConnection(proxy.hostname, proxy.port, timeout=TIMEOUT)
        connection.set_tunnel(self.url.hostname, self.url.port or 443)
        return connection

    def drop(self):
        connection = self.local.__dict__.pop("connection", None)
        if connection:
            connection.close()

    def request(self, method, key, body=None, digest=EMPTY, size=0):
        """The response, or None if the server cannot be reached."""
        path = f"{self.url.path}/{key}"
        for _ in range(2):  # the server may have closed an idle connection
            if self.failures >= MAX_FAILURES:
                return None
            headers = {"x-amz-content-sha256": digest}
            sign(method, self.url.netloc, path, headers, self.env)
            if body:
                body.seek(0)
                headers["Content-Length"] = str(size)
            try:
                if "connection" not in self.local.__dict__:
                    self.local.connection = self.connect()
                self.local.connection.request(method, path, body, headers)
                response = self.local.connection.getresponse()
            except (OSError, http.client.HTTPException) as error:
                self.drop()
                with self.lock:
                    self.failures += 1
                    if self.failures == MAX_FAILURES:
                        print(f"cache: giving up on it: {error}", file=sys.stderr)
                continue
            self.failures = 0
            return response
        return None


def handler(store, read, write):
    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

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
                self.discard(response)
                # S3 answers 403 for a missing file, because nobody here may list the bucket.
                if response.status not in (403, 404):
                    store.add(errors=1)
            store.add(misses=1)
            self.reply(404)

        def discard(self, response):
            try:
                response.read()
            except (OSError, http.client.HTTPException):
                store.drop()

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
            with tempfile.SpooledTemporaryFile(max_size=1 << 20) as packed:
                while left:
                    data = self.rfile.read(min(left, CHUNK))
                    if not data:
                        self.close_connection = True
                        return
                    left -= len(data)
                    if write:
                        data = pack.compress(data)
                        digest.update(data)
                        size += packed.write(data)
                if write and key:
                    data = pack.flush()
                    digest.update(data)
                    size += packed.write(data)
                    response = store.request("PUT", f"{write}/{key}", packed, digest.hexdigest(), size)
                    if response is not None:
                        self.discard(response)
                    if response is not None and response.status == 200:
                        store.add(uploads=1, uploaded=size)
                    else:
                        store.add(refused=1)
            self.reply(200)

    return Handler


class Server(ThreadingHTTPServer):
    daemon_threads = True
    request_queue_size = 256

    def handle_error(self, request, client_address):
        pass  # Bazel closed the connection


def bazel_flags(port, write):
    flags = [f"--remote_cache=http://127.0.0.1:{port}"]
    if not write:
        flags.append("--remote_upload_local_results=false")
    return flags


def with_flags(command, flags):
    """Puts `flags` after Bazel's command word, if it is one that builds."""
    for i, word in enumerate(command[1:], 1):
        if word in ("build", "coverage", "run", "test"):
            return command[: i + 1] + flags + command[i + 1 :]
        # Before it come only startup options, and the launcher's path after `bash`.
        if not word.startswith("-") and "/" not in word:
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
    store = Store(env.get("FEIJOA_CACHE_URL", URL), env)
    with Server(("127.0.0.1", 0), handler(store, read, write)) as server:
        threading.Thread(target=server.serve_forever, args=(0.05,), daemon=True).start()
        try:
            return subprocess.call(with_flags(command, bazel_flags(server.server_port, write)))
        finally:
            server.shutdown()
            print(summary(store.count), file=sys.stderr)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

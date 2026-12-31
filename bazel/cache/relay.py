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

A request is signed when AWS credentials are in the environment. A Claude session has only placeholders
there, and the network proxy signs again.

A variable whose name ends in STORAGE_API_URL is for a worker whose proxy cannot sign, such as an Antigravity
session. This then asks that API, which the sponsor runs, for a link to each file. The links can add files to the
workers' area but not replace them. The variable with the same name but TOKEN for URL is sent to the API as the
token. In a session it holds only a placeholder, which the proxy replaces with the real token. How the two names
begin is up to the environment, because other tools of its owner read them too. If two variables hold an
address, the command stops.

FEIJOA_CACHE_URL names another S3-style server, for tests.

The cache can make a build slower, never fail it: every problem here is a miss, or an upload dropped.
"""

import base64
import collections
import datetime
import hashlib
import hmac
import http.client
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import urllib.request
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# `v1` is the format below: each file is compressed with zlib, under Bazel's own key.
URL = "https://s3.us-west-2.amazonaws.com/danblick-feijoa-bazel-cache/v1"
# The same place by the address that the storage API's links use.
LINKED_URL = URL.replace("//s3.", "//s3.dualstack.")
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
MIN_JOBS_LINKED = 64  # the same with the storage API: the more steps, the more files share a request
BATCH = 100  # files in one request to the storage API, each in up to two areas
LARGEST = 500_000_000  # bytes in one upload that the storage API accepts
WAITS = [0.5, 1, 2]  # seconds before asking the storage API again

# Bazel's commands. The first of these words on a command line is the command.
BUILDS = {"build", "coverage", "run", "test"}
OTHERS = set(
    "analyze-profile aquery canonicalize-flags clean config cquery dump fetch help info license"
    " mobile-install mod print_action query shutdown sync vendor version".split()
)


def storage_api(env):
    """The address of the storage API and its token, both "" if no variable holds an address.

    The two variables have the same name up to URL and TOKEN, so that a token goes only to the address that
    it was set for.
    """
    names = [name for name in sorted(env) if name.endswith("STORAGE_API_URL") and env[name].strip()]
    if not names:
        return "", ""
    if len(names) > 1:
        raise ValueError(f"{', '.join(names)} are all set, so it is not clear which storage API to use")
    api = env[names[0]].strip().rstrip("/")
    # Requests to it carry the token, so never send them in the clear.
    parts = urllib.parse.urlsplit(api)
    local = (parts.scheme, parts.hostname) == ("http", "127.0.0.1")
    if not (local or parts.scheme == "https" and parts.hostname):
        raise ValueError(f"{names[0]} must start with https://")
    return api, env.get(names[0].removesuffix("URL") + "TOKEN", "").strip()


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


def connect(url):
    """A connection to the server of `url`, through the network proxy if there is one."""
    if url.scheme == "http":
        return http.client.HTTPConnection(url.netloc, timeout=TIMEOUT)
    proxy = urllib.request.getproxies().get("https")
    if not proxy or urllib.request.proxy_bypass(url.hostname):
        return http.client.HTTPSConnection(url.netloc, timeout=TIMEOUT)
    proxy = urllib.parse.urlsplit(proxy)
    headers = {}
    if proxy.username is not None:
        login = urllib.parse.unquote(f"{proxy.username}:{proxy.password or ''}")
        headers["Proxy-Authorization"] = "Basic " + base64.b64encode(login.encode()).decode()
    connection = http.client.HTTPSConnection(proxy.hostname, proxy.port or 80, timeout=TIMEOUT)
    connection.set_tunnel(url.hostname, url.port or 443, headers)
    return connection


class Links:
    """One route of the storage API, which gives out S3 links.

    Bazel asks for hundreds of files, many at once. While one request to the API is on its way, the
    files wanted next wait and then go together.
    """

    def __init__(self, url, token, purpose, find):
        self.url = urllib.parse.urlsplit(url)
        self.headers = {"Content-Type": "application/json"}
        if token:
            self.headers["Authorization"] = f"Bearer {token}"
        self.purpose = purpose
        self.find = find  # takes the API's answer and one of the files, and returns that file's link
        self.closed = False  # after a failure; the other route may still work
        self.connection = None
        self.waiting = []
        self.turn = threading.Lock()

    def ask(self, *files):
        """A link for each of `files`. None if this route has failed."""
        wish = {"files": files}
        self.waiting.append(wish)
        with self.turn:
            while "links" not in wish:
                batch = self.waiting[:BATCH]
                del self.waiting[: len(batch)]
                links = None
                try:
                    links = self.post([file for other in batch for file in other["files"]])
                finally:
                    left = iter(links or [])
                    for other in batch:
                        other["links"] = links and [next(left) for _ in other["files"]]
        return wish["links"]

    def post(self, files):
        body = json.dumps({"files": files})
        for wait in [] if self.closed else [*WAITS, None]:
            reused = self.connection is not None
            try:
                self.connection = self.connection or connect(self.url)
                self.connection.request("POST", self.url.path, body, self.headers)
                response = self.connection.getresponse()
                answer = response.read()
                if response.status == 200:
                    answer = json.loads(answer)
                    return [self.find(answer, file) for file in files]
                problem = f"the storage API answered {response.status} {response.reason}"
                if response.status != 429 and response.status < 500:
                    break  # such as a wrong token, or a caller that may only read
            except (AttributeError, KeyError, TypeError):
                problem = "the storage API sent an unexpected answer"
                break
            except (OSError, http.client.HTTPException, ValueError) as error:
                problem = f"the storage API: {error}"
                self.connection, broken = None, self.connection
                if broken:
                    broken.close()
                if reused:  # an idle connection was closed, which says nothing about the server
                    continue
            if wait:
                time.sleep(wait)
        if not self.closed:
            self.closed = True
            print(f"cache: giving up on {self.purpose}: {problem}", file=sys.stderr)
        return None


def download_link(answer, name):
    return urllib.parse.urlsplit(answer["urls"][name]).query, {}


def upload_link(answer, file):
    """None for a file that is stored already, and may not be replaced."""
    if file["file"] in answer["already_stored"]:
        return None
    upload = answer["uploads"][file["file"]]
    return urllib.parse.urlsplit(upload["url"]).query, dict(upload["headers"])


class Store:
    """An S3-style server. Each thread keeps one connection to it.

    A `link` is the query and headers for one request, from the storage API at `api`. Without that API
    there are no links, and requests are signed here or by the proxy. That API gets `token`.
    """

    def __init__(self, url, env, api=None, token=""):
        self.url = urllib.parse.urlsplit(url)
        self.downloads = Links(f"{api}/cache/download-urls", token, "reading", download_link) if api else None
        self.uploads = Links(f"{api}/cache/upload-urls", token, "writing", upload_link) if api else None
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

    def find(self, names):
        """Each file's name with the link to read it. Nothing if the storage API gives none."""
        if not self.downloads:
            return [(name, None) for name in names]
        links = self.downloads.ask(*names) if names else None
        return list(zip(names, links)) if links else []

    def add_file(self, name, body, digest, size):
        """The response to storing a file, or None. True if it was stored already, and may not be replaced."""
        if not self.uploads:
            return self.request("PUT", name, body, digest, size)
        if size > LARGEST:
            return None
        links = self.uploads.ask({"file": name, "size": size, "sha256": digest})
        if not links:
            return None
        return self.request("PUT", name, body, size=size, link=links[0]) if links[0] else True

    def drop(self):
        connection = self.local.__dict__.pop("connection", None)
        if connection:
            connection.close()

    def request(self, method, key, body=None, digest=EMPTY, size=0, link=None):
        """The response, or None if the server cannot be reached."""
        path = f"{self.url.path.rstrip('/')}/{key}"
        if link:
            path = f"{path}?{link[0]}"
        for _ in range(2):
            if self.failures >= MAX_FAILURES:
                return None
            if link:
                headers = dict(link[1])
            else:
                headers = {"x-amz-content-sha256": digest}
                sign(method, self.url.netloc, path, headers, self.env)
            if body:
                body.seek(0)
                headers["Content-Length"] = str(size)
            reused = "connection" in self.local.__dict__
            try:
                if not reused:
                    self.local.connection = connect(self.url)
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
            if kind not in ("ac", "cas") or not re.fullmatch("[0-9a-f]{64}", digest):
                return None
            return f"{kind}/{digest}"

        def do_GET(self):
            key = self.key()
            for name, link in store.find([f"{area}/{key}" for area in read] if key else []):
                response = store.request("GET", name, link=link)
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
                    response = store.add_file(f"{write}/{key}", packed, digest.hexdigest(), size)
                    if response is True:
                        store.add(already=1)
                    elif response is None:
                        store.add(refused=1)
                    else:
                        code = self.error_code(response)
                        if response.status == 200:
                            store.add(uploads=1, uploaded=size)
                        elif response.status in (409, 412):  # another worker has just stored it
                            store.add(already=1)
                        else:
                            store.add(refused=1)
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


def bazel_flags(port, write, linked=False):
    # A download takes one of Bazel's jobs, of which there are otherwise as many as cores: two on GitHub.
    # What runs here is still limited by the machine's cores and memory.
    jobs = max(MIN_JOBS_LINKED if linked else MIN_JOBS, os.cpu_count() or 1)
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
    for name, what in [("already", "were there already"), ("refused", "uploads failed"), ("errors", "errors")]:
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
    try:
        api, token = storage_api(env)
    except ValueError as error:
        print(error, file=sys.stderr)
        return 2
    store = Store(env.get("FEIJOA_CACHE_URL", LINKED_URL if api else URL), env, api, token)
    with Server(("127.0.0.1", 0), handler(store, read, write)) as server:
        threading.Thread(target=server.serve_forever, args=(0.05,), daemon=True).start()
        try:
            return subprocess.call(with_flags(command, bazel_flags(server.server_port, write, bool(api))), env=child)
        finally:
            server.shutdown()
            print(summary(store.count), file=sys.stderr)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

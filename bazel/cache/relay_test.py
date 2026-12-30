"""Tests of relay.py against a small S3 stand-in. Run: python3 bazel/cache/relay_test.py"""

import base64
import contextlib
import datetime
import http.client
import io
import json
import os
import socket
import sys
import threading
import time
import unittest
import unittest.mock
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import relay

KEY = "cas/" + "ab" * 32


class StandIn(ThreadingHTTPServer):
    daemon_threads = True
    request_queue_size = 256


class S3(BaseHTTPRequestHandler):
    """Keeps files in memory. Says 403 for a missing one, as S3 does to a caller that may not list."""

    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass

    def answer(self, code, body=b""):
        self.server.log.append((self.command, self.path, code))
        self.send_response(code)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        self.server.tokens.append(self.headers["Authorization"])
        body = self.server.files.get(self.path)
        self.answer(403, self.server.refusal) if body is None else self.answer(200, body)

    def do_PUT(self):
        body = self.rfile.read(int(self.headers["Content-Length"]))
        self.server.digests.append(self.headers["x-amz-content-sha256"])
        self.server.tokens.append(self.headers["Authorization"])
        if self.headers["If-None-Match"] == "*" and self.path in self.server.files:
            return self.answer(412, b"<Error><Code>PreconditionFailed</Code></Error>")
        if self.server.read_only:
            return self.answer(403, b"<Error><Code>AccessDenied</Code></Error>")
        self.server.files[self.path] = body
        self.answer(200)


class Api(BaseHTTPRequestHandler):
    """The storage API. Its links are the S3 stand-in's own addresses with `?signed`."""

    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass

    def do_POST(self):
        server = self.server
        files = json.loads(self.rfile.read(int(self.headers["Content-Length"])))["files"]
        with server.lock:
            server.log.append((self.path, files))
            server.tokens.append(self.headers["Authorization"])
            status = server.failures.pop(0) if server.failures else server.status.get(self.path, 200)
        server.gate.wait(10)
        if self.path == "/cache/download-urls":
            answer = {"urls": {file: f"https://s3.example/v1/{file}?signed" for file in files}}
        else:
            stored = [f["file"] for f in files if f"/bucket/v1/{f['file']}?signed" in server.stored]
            headers = {"If-None-Match": "*"}
            answer = {
                "already_stored": stored,
                "uploads": {
                    f["file"]: {
                        "url": f"https://s3.example/v1/{f['file']}?signed",
                        "headers": headers | {"Content-Length": str(f["size"]), "x-sha256": f["sha256"]},
                    }
                    for f in files
                    if f["file"] not in stored
                },
            }
        body = json.dumps(answer if server.answer is None else server.answer).encode()
        self.send_response(status)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class ServerTest(unittest.TestCase):
    def serve(self, server):
        threading.Thread(target=server.serve_forever, args=(0.05,), daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        return server

    def setUp(self):
        self.s3 = self.serve(StandIn(("127.0.0.1", 0), S3))
        self.s3.files, self.s3.log, self.s3.digests, self.s3.read_only = {}, [], [], False
        self.s3.tokens = []
        self.s3.refusal = b"<Error><Code>AccessDenied</Code></Error>"
        self.url = f"http://127.0.0.1:{self.s3.server_port}/bucket/v1"

    def relay(self, mode, url=None, api=None, env=None, token=""):
        store = relay.Store(url or self.url, env or {}, api, token)
        server = self.serve(relay.Server(("127.0.0.1", 0), relay.handler(store, *relay.ACCESS[mode])))
        server.store = store
        return server

    def call(self, server, method, key=KEY, body=None):
        connection = http.client.HTTPConnection("127.0.0.1", server.server_port, timeout=10)
        self.addCleanup(connection.close)
        connection.request(method, "/" + key, body)
        with connection.getresponse() as response:
            return response.status, response.read()


class RelayTest(ServerTest):
    def test_a_file_comes_back_as_it_was(self):
        ci = self.relay("ci-main")
        for body in [b"", b"x", os.urandom(3 << 20)]:
            with self.subTest(size=len(body)):
                self.assertEqual(self.call(ci, "PUT", body=body)[0], 200)
                self.assertEqual(self.call(ci, "GET"), (200, body))

    def test_files_are_stored_compressed_with_their_digest(self):
        body = b"feijoa" * 100_000
        self.call(self.relay("ci-main"), "PUT", body=body)
        stored = self.s3.files[f"/bucket/v1/main/{KEY}"]
        self.assertLess(len(stored), len(body) / 10)
        self.assertEqual(zlib.decompress(stored), body)
        self.assertEqual(self.s3.digests, [relay.hashlib.sha256(stored).hexdigest()])

    def test_workers_share_with_each_other_and_not_with_ci(self):
        self.call(self.relay("worker"), "PUT", body=b"built by a worker")
        self.assertEqual(list(self.s3.files), [f"/bucket/v1/workers/{KEY}"])
        self.assertEqual(self.call(self.relay("worker"), "GET"), (200, b"built by a worker"))
        self.s3.log.clear()
        for mode in ("ci-main", "read"):
            self.assertEqual(self.call(self.relay(mode), "GET"), (404, b""))
        self.assertFalse([path for _, path, _ in self.s3.log if "workers" in path])

    def test_main_comes_first(self):
        self.call(self.relay("worker"), "PUT", body=b"built by a worker")
        self.call(self.relay("ci-main"), "PUT", body=b"built on main")
        self.assertEqual(self.call(self.relay("worker"), "GET"), (200, b"built on main"))

    def test_a_reader_uploads_nothing(self):
        self.assertEqual(self.call(self.relay("read"), "PUT", body=b"x")[0], 200)
        self.assertEqual(self.s3.log, [])

    def test_a_refused_upload_does_not_fail_the_build(self):
        self.s3.read_only = True
        server = self.relay("worker")
        with contextlib.redirect_stderr(io.StringIO()) as err:
            for _ in range(2):
                self.assertEqual(self.call(server, "PUT", body=b"x")[0], 200)
        self.assertEqual(server.store.count["refused"], 2)
        self.assertEqual(err.getvalue(), "cache: writing failed: 403 AccessDenied\n")

    def test_a_missing_file_is_no_error_but_a_rejected_key_is(self):
        server = self.relay("worker")
        with contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(self.call(server, "GET")[0], 404)
            self.assertEqual((server.store.count["errors"], err.getvalue()), (0, ""))
            self.s3.refusal = b"<Error><Code>ExpiredToken</Code></Error>"
            self.assertEqual(self.call(server, "GET")[0], 404)
        self.assertEqual(server.store.count["errors"], 2)  # one for each area
        self.assertEqual(err.getvalue(), "cache: reading failed: 403 ExpiredToken\n")

    def test_a_damaged_file_is_not_returned(self):
        whole = zlib.compress(os.urandom(1 << 20))
        path = f"/bucket/v1/main/{KEY}"
        with self.subTest("not compressed"):
            self.s3.files[path] = b"junk"
            self.assertEqual(self.call(self.relay("read"), "GET")[0], 404)
        with self.subTest("cut short"):
            self.s3.files[path] = whole[: len(whole) // 2]
            with self.assertRaises(http.client.HTTPException):
                self.call(self.relay("read"), "GET")

    def test_an_unreachable_server_is_a_miss_and_soon_left_alone(self):
        server = self.relay("worker", "http://127.0.0.1:1/bucket")
        with contextlib.redirect_stderr(io.StringIO()) as err:
            for _ in range(relay.MAX_FAILURES + 2):
                self.assertEqual(self.call(server, "GET")[0], 404)
                self.assertEqual(self.call(server, "PUT", body=b"x")[0], 200)
        self.assertEqual(err.getvalue().count("giving up"), 1)
        self.assertEqual(server.store.failures, relay.MAX_FAILURES)

    def test_idle_connections_closed_together_do_not_end_the_cache(self):
        threads = relay.MAX_FAILURES + 3
        store = relay.Store(self.url, {})
        self.s3.files[f"/bucket/v1/{KEY}"] = b"x"
        idle = threading.Barrier(threads)
        answers = []

        def work():
            store.request("GET", KEY).read()
            # As if S3 had closed it: the next request on this connection fails.
            store.local.connection.sock.shutdown(socket.SHUT_RDWR)
            idle.wait(10)
            response = store.request("GET", KEY)
            answers.append(response and response.read())
            store.drop()

        workers = [threading.Thread(target=work) for _ in range(threads)]
        for worker in workers:
            worker.start()
        for worker in workers:
            worker.join(20)
        self.assertEqual(answers, [b"x"] * threads)
        self.assertEqual(store.failures, 0)

    def test_the_connection_to_s3_closes_with_bazels(self):
        server = self.relay("read")
        dropped = threading.Event()
        drop = server.store.drop
        server.store.drop = lambda: (drop(), dropped.set())
        connection = http.client.HTTPConnection("127.0.0.1", server.server_port, timeout=10)
        connection.request("GET", "/" + KEY)
        connection.getresponse().read()
        self.assertFalse(dropped.is_set())
        connection.close()
        self.assertTrue(dropped.wait(10))

    def test_a_proxy_gets_its_login_from_the_url(self):
        lines = []

        class Proxy(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_CONNECT(self):
                lines.append((self.path, self.headers["Proxy-Authorization"]))
                self.send_error(502)

        port = self.serve(ThreadingHTTPServer(("127.0.0.1", 0), Proxy)).server_port
        for login, sent in [("", None), ("me:p%40ss@", "Basic " + base64.b64encode(b"me:p@ss").decode())]:
            env = {"https_proxy": f"http://{login}127.0.0.1:{port}"}
            with self.subTest(login), unittest.mock.patch.dict(os.environ, env, clear=True):
                self.assertIsNone(relay.Store("https://s3.example/bucket", {}).request("GET", KEY))
                self.assertEqual(lines[-1], ("s3.example:443", sent))

    def test_a_slash_after_the_url_changes_nothing(self):
        self.call(self.relay("ci-main", self.url + "/"), "PUT", body=b"x")
        self.assertEqual(list(self.s3.files), [f"/bucket/v1/main/{KEY}"])

    def test_other_paths_are_not_passed_on(self):
        for path in ("cas/../../secret", "other/" + "ab" * 32, "cas/", "cas/ab", "cas/" + "AB" * 32):
            self.assertEqual(self.call(self.relay("read"), "GET", path)[0], 404)
        self.assertEqual(self.s3.log, [])


class LinkTest(ServerTest):
    """With the storage API, as in an Antigravity session."""

    def setUp(self):
        super().setUp()
        self.api = self.serve(StandIn(("127.0.0.1", 0), Api))
        self.api.log, self.api.failures, self.api.lock = [], [], threading.Lock()
        self.api.tokens = []
        self.api.status = {}  # what a route answers from now on
        self.api.answer = None  # the body, if not the usual one
        self.api.stored = self.s3.files
        self.api.gate = threading.Event()
        self.api.gate.set()
        pause = unittest.mock.patch.object(relay, "WAITS", [0, 0, 0])
        pause.start()
        self.addCleanup(pause.stop)

    def linked(self, mode="worker", token=""):
        server = self.relay(mode, api=f"http://127.0.0.1:{self.api.server_port}", token=token)
        for links in (server.store.downloads, server.store.uploads):
            self.addCleanup(lambda links=links: links.connection and links.connection.close())
        return server

    def test_a_file_goes_to_the_workers_area_and_comes_back(self):
        server = self.linked()
        for body in (b"", os.urandom(3 << 20)):
            self.s3.files.clear()
            self.assertEqual(self.call(server, "PUT", body=body)[0], 200)
            self.assertEqual(list(self.s3.files), [f"/bucket/v1/workers/{KEY}?signed"])
            self.assertEqual(self.call(server, "GET"), (200, body))
        # S3 refuses a signed header that is missing, and an extra x-amz- header that is not signed.
        self.assertEqual(self.s3.digests, [None, None])
        self.assertEqual(server.store.count["uploads"], 2)

    def test_the_token_goes_to_the_api_and_not_to_s3(self):
        for token, sent in ("placeholder", "Bearer placeholder"), ("", None):
            with self.subTest(token):
                self.api.tokens.clear()
                self.s3.tokens.clear()
                self.s3.files.clear()
                server = self.linked(token=token)
                self.assertEqual(self.call(server, "PUT", body=b"x")[0], 200)
                self.assertEqual(self.call(server, "GET"), (200, b"x"))
                self.assertEqual(self.api.tokens, [sent, sent])
                self.assertEqual(set(self.s3.tokens), {None})

    def test_the_api_learns_the_size_and_digest_of_the_stored_file(self):
        self.call(self.linked(), "PUT", body=b"feijoa" * 1000)
        ((route, (asked,)),) = self.api.log
        (stored,) = self.s3.files.values()
        self.assertEqual(route, "/cache/upload-urls")
        sha256 = relay.hashlib.sha256(stored).hexdigest()
        self.assertEqual(asked, {"file": f"workers/{KEY}", "size": len(stored), "sha256": sha256})

    def test_links_for_both_areas_come_together_and_main_is_read_first(self):
        self.assertEqual(self.call(self.linked(), "GET"), (404, b""))
        self.assertEqual(self.api.log, [("/cache/download-urls", [f"main/{KEY}", f"workers/{KEY}"])])
        self.assertEqual(
            [path for _, path, _ in self.s3.log],
            [f"/bucket/v1/{area}/{KEY}?signed" for area in ("main", "workers")],
        )

    def test_a_reader_asks_only_for_mains_area(self):
        server = self.linked("read")
        self.call(server, "GET")
        self.call(server, "PUT", body=b"x")
        self.assertEqual(self.api.log, [("/cache/download-urls", [f"main/{KEY}"])])

    def test_a_stored_file_is_not_replaced(self):
        server = self.linked()
        self.call(server, "PUT", body=b"first")
        self.call(server, "PUT", body=b"second")
        self.api.stored = {}  # as if another worker stored it just after the API looked
        self.call(server, "PUT", body=b"third")
        self.assertEqual(self.call(server, "GET"), (200, b"first"))
        self.assertEqual([code for method, _, code in self.s3.log if method == "PUT"], [200, 412])
        self.assertEqual((server.store.count["already"], server.store.count["refused"]), (2, 0))

    def test_a_file_that_is_too_large_is_left_out(self):
        server = self.linked()
        with unittest.mock.patch.object(relay, "LARGEST", 10):
            self.assertEqual(self.call(server, "PUT", body=b"more than ten bytes")[0], 200)
        self.assertEqual((self.api.log, server.store.count["refused"]), ([], 1))

    def test_files_wanted_together_share_requests(self):
        server = self.linked()
        keys = [f"cas/{n:064x}" for n in range(relay.BATCH + 50)]
        self.api.gate.clear()
        answers = []
        workers = [threading.Thread(target=lambda k=k: answers.append(self.call(server, "GET", k))) for k in keys]
        workers[0].start()
        while not self.api.log:
            time.sleep(0.01)
        for worker in workers[1:]:
            worker.start()
        while len(server.store.downloads.waiting) < len(keys) - 1:
            time.sleep(0.01)
        self.api.gate.set()
        for worker in workers:
            worker.join(20)
        self.assertEqual(answers, [(404, b"")] * len(keys))
        self.assertEqual([len(files) for _, files in self.api.log], [2, 2 * relay.BATCH, 2 * 49])

    def test_a_busy_api_is_asked_again(self):
        self.api.failures = [429, 503]
        server = self.linked()
        self.call(server, "PUT", body=b"x")
        self.assertEqual(self.call(server, "GET"), (200, b"x"))
        self.assertEqual(server.store.failures, 0)

    def test_a_refusing_api_ends_the_cache_and_not_the_build(self):
        for status, requests in (403, 1), (500, len(relay.WAITS) + 1):
            with self.subTest(status), contextlib.redirect_stderr(io.StringIO()) as err:
                self.api.log.clear()
                self.api.status = {"/cache/download-urls": status, "/cache/upload-urls": status}
                server = self.linked()
                for _ in range(2):
                    self.assertEqual(self.call(server, "GET")[0], 404)
                    self.assertEqual(self.call(server, "PUT", body=b"x")[0], 200)
                self.assertEqual(len(self.api.log), 2 * requests)
                lines = err.getvalue().splitlines()
                self.assertEqual(len(lines), 2)
                for line, purpose in zip(lines, ("reading", "writing")):
                    self.assertIn(f"giving up on {purpose}: the storage API answered {status}", line)

    def test_a_caller_that_may_only_read_still_reads(self):
        self.s3.files[f"/bucket/v1/main/{KEY}?signed"] = zlib.compress(b"built on main")
        self.api.status = {"/cache/upload-urls": 403}
        server = self.linked()
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.call(server, "PUT", body=b"x")[0], 200)
        self.assertEqual(self.call(server, "GET"), (200, b"built on main"))

    def test_an_unexpected_answer_ends_the_cache_and_not_the_build(self):
        for answer in ({}, [], {"urls": {}}, {"urls": {f"main/{KEY}": 7}}, {"already_stored": [], "uploads": {}}):
            with self.subTest(answer), contextlib.redirect_stderr(io.StringIO()) as err:
                self.api.answer = answer
                server = self.linked()
                self.assertEqual(self.call(server, "GET")[0], 404)
                self.assertEqual(self.call(server, "PUT", body=b"x")[0], 200)
                self.assertEqual(err.getvalue().count("sent an unexpected answer"), 2)

    def test_an_unreachable_api_ends_the_cache_and_not_the_build(self):
        server = self.relay("worker", api="http://127.0.0.1:1")
        with contextlib.redirect_stderr(io.StringIO()) as err:
            for _ in range(2):
                self.assertEqual(self.call(server, "GET")[0], 404)
        self.assertEqual(err.getvalue().count("giving up"), 1)

    def test_an_idle_connection_that_the_api_closed_is_replaced(self):
        server = self.linked()
        self.call(server, "GET")
        server.store.downloads.connection.sock.shutdown(socket.SHUT_RDWR)
        self.call(server, "GET")
        self.assertEqual((len(self.api.log), server.store.failures), (2, 0))


class SignTest(unittest.TestCase):
    def test_signature_is_the_one_curl_makes(self):
        # curl --aws-sigv4 aws:amz:us-west-2:s3 -u AKIDEXAMPLE:SECRET, at this time.
        headers = {"x-amz-content-sha256": relay.hashlib.sha256().hexdigest()}
        env = {"AWS_ACCESS_KEY_ID": "AKIDEXAMPLE", "AWS_SECRET_ACCESS_KEY": "SECRET"}
        now = datetime.datetime(2026, 12, 27, 1, 19, 4, tzinfo=datetime.timezone.utc)
        relay.sign("GET", "127.0.0.1:9300", "/bucket/v1/main/ac/00", headers, env, now)
        self.assertEqual(
            headers["Authorization"].rpartition("=")[2],
            "740d684b8c5d931b5a0fa9456525c7775ae5c7ebec564561ecb128fc494703bd",
        )

    def test_a_session_token_is_signed_too(self):
        # As GitHub's roles give one. The same request from curl, with -H "x-amz-security-token: TOKEN".
        headers = {"x-amz-content-sha256": relay.EMPTY}
        env = {
            "AWS_ACCESS_KEY_ID": "AKIDEXAMPLE",
            "AWS_SECRET_ACCESS_KEY": "SECRET",
            "AWS_SESSION_TOKEN": "TOKEN",
        }
        now = datetime.datetime(2026, 12, 27, 1, 42, 49, tzinfo=datetime.timezone.utc)
        relay.sign("GET", "127.0.0.1:9300", "/bucket/v1/main/ac/00", headers, env, now)
        self.assertEqual(headers["x-amz-security-token"], "TOKEN")
        self.assertEqual(
            headers["Authorization"].rpartition("=")[2],
            "8f963c63ced87a1c8e0e8388fb41935ef76f4d82013b055077290ac98c4f89a0",
        )

    def test_nothing_is_signed_without_credentials(self):
        headers = {}
        relay.sign("GET", "host", "/key", headers, {})
        self.assertEqual(headers, {})


class CommandTest(unittest.TestCase):
    def test_flags_follow_the_command_word(self):
        self.assertEqual(
            relay.with_flags(["bazel", "--batch", "run", "//:x", "--", "test"], ["-f"]),
            ["bazel", "--batch", "run", "-f", "//:x", "--", "test"],
        )
        self.assertEqual(
            relay.with_flags(["bash", "scripts/bazel.sh", "test", "//..."], ["-f"]),
            ["bash", "scripts/bazel.sh", "test", "-f", "//..."],
        )
        self.assertEqual(
            relay.with_flags(["bazel", "--bazelrc", "my.bazelrc", "test", "//..."], ["-f"]),
            ["bazel", "--bazelrc", "my.bazelrc", "test", "-f", "//..."],
        )
        for command in (["bazel", "shutdown"], ["bazel", "query", "test"]):
            self.assertEqual(relay.with_flags(command, ["-f"]), command)

    def test_exit_code_is_the_commands(self):
        command = [sys.executable, "-c", "raise SystemExit(3)"]
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(relay.main(command, {}), 3)
            self.assertEqual(relay.main(command, {"FEIJOA_CACHE": "read"}), 3)
            self.assertEqual(relay.main([*command, "test"], {"FEIJOA_CACHE": "read"}), 3)
            self.assertEqual(relay.main(command, {"FEIJOA_CACHE": "typo"}), 2)

    def test_the_storage_api_must_use_https(self):
        for url in ("http://api.example", "api.example", "https://", "http://127.0.0.1:80@api.example"):
            env = {"FEIJOA_CACHE": "worker", "OWNER_STORAGE_API_URL": url}
            with self.subTest(url), contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(relay.main([sys.executable, "-c", "", "test"], env), 2)

    def test_a_token_goes_only_to_the_address_with_the_same_prefix(self):
        owner = {"OWNER_STORAGE_API_URL": " https://owner.example/ ", "OWNER_STORAGE_API_TOKEN": "placeholder\n"}
        self.assertEqual(relay.storage_api(owner), ("https://owner.example", "placeholder"))
        other = {**owner, "ACME_STORAGE_API_TOKEN": "acme", "ACME_STORAGE_API_URL": " "}
        self.assertEqual(relay.storage_api(other), ("https://owner.example", "placeholder"))
        del other["OWNER_STORAGE_API_TOKEN"]
        self.assertEqual(relay.storage_api(other), ("https://owner.example", ""))
        self.assertEqual(relay.storage_api({"OWNER_STORAGE_API_TOKEN": "placeholder"}), ("", ""))
        plain = {"STORAGE_API_URL": "https://a.example", "STORAGE_API_TOKEN": "placeholder"}
        self.assertEqual(relay.storage_api(plain), ("https://a.example", "placeholder"))

    def test_two_storage_apis_stop_the_command(self):
        for second in "ACME_STORAGE_API_URL", "OWNER_BLOB_STORAGE_API_URL":
            env = {"FEIJOA_CACHE": "worker", "OWNER_STORAGE_API_URL": "https://a.example", second: "https://b.example"}
            with self.subTest(second), contextlib.redirect_stderr(io.StringIO()) as printed:
                self.assertEqual(relay.main([sys.executable, "-c", "", "test"], env), 2)
                self.assertIn(second, printed.getvalue())
                self.assertIn("OWNER_STORAGE_API_URL", printed.getvalue())

    def test_bazel_gets_more_jobs_than_a_small_machine_has_cores(self):
        for cores, linked, jobs in (
            (2, False, 16), (None, False, 16), (96, False, 96),
            (2, True, 64), (None, True, 64), (96, True, 96),
        ):
            with self.subTest(cores=cores, linked=linked), unittest.mock.patch("os.cpu_count", return_value=cores):
                flags = relay.bazel_flags(1, write=False, linked=linked)
                self.assertEqual([flag for flag in flags if flag.startswith("--jobs=")], [f"--jobs={jobs}"])
        # Bazel takes the last `--jobs`, so the user's must come after the relay's.
        command = relay.with_flags(["bazel", "build", "--jobs=2", "//:x"], relay.bazel_flags(1, write=False))
        self.assertEqual([word for word in command if word.startswith("--jobs=")][-1], "--jobs=2")
        # The address of the storage API is what asks for the larger number.
        check = "import sys; sys.exit('--jobs=64' not in sys.argv)"
        env = {"FEIJOA_CACHE": "worker"}
        with contextlib.redirect_stderr(io.StringIO()), unittest.mock.patch("os.cpu_count", return_value=2):
            self.assertEqual(relay.main([sys.executable, "-c", check, "test"], env), 1)
            env["OWNER_STORAGE_API_URL"] = "https://api.example/"
            self.assertEqual(relay.main([sys.executable, "-c", check, "test"], env), 0)

    def test_the_command_gets_the_cache_and_not_the_mode(self):
        check = "import os, sys; sys.exit('FEIJOA_CACHE' in os.environ or not sys.argv[2].startswith('--remote_cache='))"
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(relay.main([sys.executable, "-c", check, "test"], {"FEIJOA_CACHE": "read"}), 0)


if __name__ == "__main__":
    unittest.main()

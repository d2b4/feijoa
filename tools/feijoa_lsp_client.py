#!/usr/bin/env python3
"""Shared zero-dependency Python 3 stdlib client over `feijoa lsp`.

Manages a persistent `.lake/build/bin/feijoa lsp` subprocess with:
- Exact UTF-8 `Content-Length` JSON-RPC 2.0 framing
- Thread-safe request/response correlation and `publishDiagnostics` collection
- Automatic workspace `.fj` mtime sync (propagating edits to imported modules)
- 1-based line/column conversion at the agent boundary (converting to/from LSP 0-based)
- Speculative in-memory `try_edit` testing without modifying files on disk

Trust boundary: sits 100% outside Feijoa's soundness TCB.
"""

from __future__ import annotations

import json
import os
import select
import shutil
import subprocess
import threading
import time
import urllib.parse
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


SEVERITY_NAMES = {
    1: "error",
    2: "warning",
    3: "info",
    4: "hint",
}

SKIP_DIRS = {".git", ".lake", "build", "__pycache__", "node_modules"}


def repo_root_from_tools() -> Path:
    return Path(__file__).resolve().parent.parent


def default_roots_and_fallback(
    explicit_roots: Optional[Sequence[str | Path]],
    file_arg: Optional[str | Path] = None,
    feijoa_bin: Optional[str] = None,
) -> Tuple[List[Path], Optional[Path]]:
    """The import roots and the fallback directory of `feijoa-lsp-ctl.py` and `feijoa-mcp.py`,
    queried directly from `feijoa resolve --defaults --json` (Issue #30) so root-derivation
    logic lives in one place in Lean rather than being duplicated in Python."""
    bin_path = find_feijoa_binary(feijoa_bin)
    cmd: List[str] = [
        bin_path,
        "resolve",
        "--defaults",
        "--json",
        "--repo-root",
        str(repo_root_from_tools()),
    ]
    if explicit_roots:
        for r in explicit_roots:
            cmd += ["--root", str(r)]
    if file_arg:
        cmd += ["--file", str(file_arg)]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise FeijoaLspError(
            f"feijoa resolve --defaults failed (rc={proc.returncode}): {detail}"
        )
    data = json.loads(proc.stdout)
    roots = [Path(p) for p in data["roots"]]
    fb_raw = data.get("fallbackDir")
    fallback = Path(fb_raw) if fb_raw is not None else None
    return roots, fallback


def find_feijoa_binary(explicit: Optional[str] = None) -> str:
    if explicit is not None:
        if explicit and os.path.isfile(explicit) and os.access(explicit, os.X_OK):
            return os.path.abspath(explicit)
        raise FileNotFoundError(
            f"explicit --bin is not an executable file: {explicit}"
        )
    env_bin = os.environ.get("FEIJOA_BIN")
    if env_bin:
        if os.path.isfile(env_bin) and os.access(env_bin, os.X_OK):
            return os.path.abspath(env_bin)
        raise FileNotFoundError(
            f"FEIJOA_BIN is not an executable file: {env_bin}"
        )
    candidates: List[Optional[str]] = [
        str(repo_root_from_tools() / ".lake" / "build" / "bin" / "feijoa"),
        shutil.which("feijoa"),
    ]
    for c in candidates:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return os.path.abspath(c)
    raise FileNotFoundError(
        "feijoa binary not found; build it with `lake build feijoa:exe` or set FEIJOA_BIN"
    )


def path_to_uri(path: str | Path) -> str:
    return Path(path).resolve().as_uri()


def uri_to_path(uri: str) -> str:
    if uri.startswith("file://"):
        parsed = urllib.parse.urlparse(uri)
        return urllib.parse.unquote(parsed.path)
    return uri


OPEN_GOAL_SOURCE = "feijoa/goals"
OPEN_GOAL_CODE = "UNSOLVED_HOLE"


def diags_accepted(diags: List[Dict[str, Any]]) -> bool:
    """True only if batch `feijoa check` would accept the document.

    The server publishes an open goal (`?h` or an unfinished `by { ... }`) as an
    *information* diagnostic so editors can show it without an error squiggle, but batch
    `feijoa check` rejects the same file with `UNSOLVED_HOLE` (exit 1). `ok` therefore has to
    count open goals as well as errors; otherwise the agent tools report a file as accepted
    that the batch command rejects (2026-11-26 review, defect D7).
    """
    for d in diags:
        if d.get("severity") == "error":
            return False
        if d.get("source") == OPEN_GOAL_SOURCE or d.get("code") == OPEN_GOAL_CODE:
            return False
    return True


def _format_diag(d: Dict[str, Any]) -> Dict[str, Any]:
    rng = d.get("range", {})
    st = rng.get("start", {})
    en = rng.get("end", {})
    sev_num = d.get("severity", 1)
    return {
        "line": int(st.get("line", 0)) + 1,
        "column": int(st.get("character", 0)) + 1,
        "endLine": int(en.get("line", 0)) + 1,
        "endColumn": int(en.get("character", 0)) + 1,
        "severity": SEVERITY_NAMES.get(sev_num, str(sev_num)),
        "code": d.get("code", ""),
        "source": d.get("source", "feijoa"),
        "message": d.get("message", ""),
    }


def _format_location(loc: Optional[Dict[str, Any]]) -> Optional[Dict[str, Any]]:
    if not isinstance(loc, dict) or "uri" not in loc:
        return None
    rng = loc.get("range", {})
    st = rng.get("start", {})
    en = rng.get("end", {})
    uri = loc["uri"]
    return {
        "file": uri_to_path(uri),
        "uri": uri,
        "line": int(st.get("line", 0)) + 1,
        "column": int(st.get("character", 0)) + 1,
        "endLine": int(en.get("line", 0)) + 1,
        "endColumn": int(en.get("character", 0)) + 1,
    }


def _format_symbol(sym: Dict[str, Any]) -> Dict[str, Any]:
    sel = sym.get("selectionRange", sym.get("range", {}))
    rng = sym.get("range", sel)
    st = sel.get("start", {})
    en = rng.get("end", st)
    kind_num = sym.get("kind", 0)
    return {
        "name": sym.get("name", ""),
        "detail": sym.get("detail", ""),
        "kind": "def" if kind_num == 12 else "constant",
        "line": int(st.get("line", 0)) + 1,
        "column": int(st.get("character", 0)) + 1,
        "endLine": int(en.get("line", 0)) + 1,
    }


def _pos_to_lsp(line: int, column: int) -> Dict[str, int]:
    if line < 1 or column < 1:
        raise ValueError(f"line and column must be 1-based (>= 1), got line={line}, column={column}")
    return {"line": line - 1, "character": column - 1}


def _scan_fj_mtimes(dirs: List[Path], max_files: int = 4096) -> Dict[str, Tuple[int, int, int]]:
    result: Dict[str, Tuple[int, int, int]] = {}
    stack: List[Path] = []
    seen_dirs: set[str] = set()
    for d in dirs:
        if d.is_dir():
            r = str(d.resolve())
            if r not in seen_dirs:
                seen_dirs.add(r)
                stack.append(d.resolve())
    count = 0
    while stack and count < max_files:
        cur = stack.pop()
        try:
            with os.scandir(cur) as it:
                for ent in it:
                    name = ent.name
                    if name in SKIP_DIRS or name.startswith("."):
                        continue
                    try:
                        if ent.is_dir(follow_symlinks=False):
                            p = Path(ent.path).resolve()
                            ps = str(p)
                            if ps not in seen_dirs:
                                seen_dirs.add(ps)
                                stack.append(p)
                        elif name.endswith(".fj") and ent.is_file():
                            st = ent.stat()
                            result[str(Path(ent.path).resolve())] = (st.st_mtime_ns, st.st_size, st.st_ino)
                            count += 1
                            if count >= max_files:
                                break
                    except OSError:
                        continue
        except OSError:
            continue
    return result


class FeijoaLspError(RuntimeError):
    """Error raised when communicating with or running `feijoa lsp`."""


class FeijoaLspSession:
    """Persistent thread-safe wrapper around one `feijoa lsp` subprocess."""

    def __init__(
        self,
        root_dir: str | Path,
        feijoa_bin: Optional[str] = None,
        fuel: int = 1024,
        max_imports: int = 4096,
        extra_roots: Sequence[str | Path] = (),
        fallback_dir: Optional[str | Path] = None,
    ) -> None:
        self.root_dir = Path(root_dir).resolve()
        # A directory searched only for modules no root offers, as batch `feijoa check` searches
        # the checked file's directory (PR #1 self-review). It is sent as the LSP `rootUri`, which
        # `feijoa lsp` uses as a non-root fallback without letting it replace or conflict with a
        # `--root`'s module.
        self.fallback_dir: Optional[Path] = Path(fallback_dir).resolve() if fallback_dir else None
        # Further import roots, passed to `feijoa lsp` as repeated `--root` flags after the
        # workspace root (M12.1); two roots offering one module report `AMBIGUOUS_MODULE` on any
        # document whose imports reach it (#221).
        self.extra_roots: List[Path] = [Path(r).resolve() for r in extra_roots
                                        if Path(r).resolve() != self.root_dir]
        self.feijoa_bin = find_feijoa_binary(feijoa_bin)
        self.fuel = int(fuel)
        self.max_imports = int(max_imports)
        self._lock = threading.RLock()
        self._proc: Optional[subprocess.Popen[bytes]] = None
        self._next_id = 1
        self._open_docs: Dict[str, Dict[str, Any]] = {}
        self._latest_diags: Dict[str, List[Dict[str, Any]]] = {}
        self._latest_stats: Dict[str, Dict[str, Any]] = {}
        self._disk_mtimes: Dict[str, Tuple[int, int, int]] = {}
        self._watched_dirs: List[Path] = [self.root_dir] + self.extra_roots + (
            [self.fallback_dir] if self.fallback_dir else [])
        self._started_at: float = 0.0
        self._server_info: Dict[str, Any] = {}

    def is_running(self) -> bool:
        return self._proc is not None and self._proc.poll() is None

    def ensure_started(self) -> None:
        with self._lock:
            if self.is_running():
                return
            self._reset_state()
            cmd = [self.feijoa_bin, "lsp", "--root", str(self.root_dir)]
            for extra in self.extra_roots:
                cmd += ["--root", str(extra)]
            cmd += [
                "--fuel",
                str(self.fuel),
                "--max-imports",
                str(self.max_imports),
            ]
            self._proc = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            self._started_at = time.time()
            self._disk_mtimes = _scan_fj_mtimes(self._watched_dirs)
            init_resp = self._request(
                "initialize",
                {
                    "processId": os.getpid(),
                    "rootUri": path_to_uri(self.fallback_dir or self.root_dir),
                    "capabilities": {},
                },
            )
            self._server_info = init_resp.get("serverInfo", {})
            self._notify("initialized", {})

    def _reset_state(self) -> None:
        self._proc = None
        self._next_id = 1
        self._open_docs.clear()
        self._latest_diags.clear()
        self._latest_stats.clear()
        self._disk_mtimes.clear()

    def close(self) -> None:
        with self._lock:
            proc = self._proc
            if proc is None:
                return
            try:
                if proc.poll() is None:
                    try:
                        req_id = self._next_id
                        self._next_id += 1
                        self._send_raw({"jsonrpc": "2.0", "id": req_id, "method": "shutdown", "params": None})
                        deadline = time.monotonic() + 2.0
                        while proc.stdout is not None and time.monotonic() < deadline:
                            rem = max(0.05, deadline - time.monotonic())
                            ready, _, _ = select.select([proc.stdout], [], [], rem)
                            if not ready:
                                break
                            msg = self._read_message()
                            if msg.get("id") == req_id:
                                break
                        self._notify("exit", None)
                    except Exception:
                        pass
                    try:
                        proc.wait(timeout=3.0)
                    except subprocess.TimeoutExpired:
                        proc.terminate()
                        try:
                            proc.wait(timeout=2.0)
                        except subprocess.TimeoutExpired:
                            proc.kill()
            finally:
                for stream in (proc.stdin, proc.stdout, proc.stderr):
                    if stream is not None:
                        try:
                            stream.close()
                        except OSError:
                            pass
                self._reset_state()

    @staticmethod
    def _exited_error(proc: "subprocess.Popen[bytes]") -> FeijoaLspError:
        """The error for a server that has exited: its exit code and its stderr, which holds its
        reason for refusing to start (such as invalid CLI flags). Used whether the exit is noticed
        on a read or on a write, so the reason does not depend on scheduling (issue #211)."""
        if proc.poll() is None:
            try:
                proc.wait(timeout=1.0)
            except subprocess.TimeoutExpired:
                pass
        err_txt = ""
        if proc.stderr is not None and proc.poll() is not None:
            try:
                err_txt = proc.stderr.read().decode("utf-8", errors="replace").strip()
            except OSError:
                pass
        return FeijoaLspError(
            f"feijoa lsp exited unexpectedly (rc={proc.poll()}){': ' + err_txt if err_txt else ''}"
        )

    def _send_raw(self, payload: Dict[str, Any]) -> None:
        proc = self._proc
        if proc is None or proc.stdin is None:
            raise FeijoaLspError("feijoa lsp process is not running")
        if proc.poll() is not None:
            raise self._exited_error(proc)
        body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
        frame = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body
        try:
            proc.stdin.write(frame)
            proc.stdin.flush()
        except OSError as exc:
            # The server may exit between the check above and this write (a broken pipe).
            exited = self._exited_error(proc)
            if proc.poll() is not None:
                raise exited from exc
            raise FeijoaLspError(f"failed writing to feijoa lsp: {exc}") from exc

    def _read_message(self) -> Dict[str, Any]:
        proc = self._proc
        if proc is None or proc.stdout is None:
            raise FeijoaLspError("feijoa lsp stdout unavailable")
        headers: Dict[str, str] = {}
        while True:
            line = proc.stdout.readline()
            if not line:
                raise self._exited_error(proc)
            s = line.decode("utf-8", errors="replace").strip()
            if s == "":
                if headers:
                    break
                continue
            if ":" in s:
                k, v = s.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        if "content-length" not in headers:
            raise FeijoaLspError(f"missing Content-Length header from feijoa lsp: {headers}")
        length = int(headers["content-length"])
        buf = bytearray()
        while len(buf) < length:
            chunk = proc.stdout.read(length - len(buf))
            if not chunk:
                raise FeijoaLspError("unexpected EOF reading LSP message body")
            buf.extend(chunk)
        return json.loads(buf.decode("utf-8"))

    def _handle_notification(self, msg: Dict[str, Any]) -> Optional[Tuple[str, Optional[int], List[Dict[str, Any]]]]:
        if msg.get("method") == "textDocument/publishDiagnostics":
            params = msg.get("params", {})
            uri = params.get("uri", "")
            ver = params.get("version")
            raw_diags = params.get("diagnostics", [])
            fmt_diags = [_format_diag(d) for d in raw_diags]
            self._latest_diags[uri] = fmt_diags
            return (uri, ver, fmt_diags)
        return None

    def _request(self, method: str, params: Any) -> Any:
        req_id = self._next_id
        self._next_id += 1
        self._send_raw({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
        while True:
            msg = self._read_message()
            if "id" not in msg:
                self._handle_notification(msg)
                continue
            if msg.get("id") != req_id:
                continue
            if "error" in msg:
                err = msg["error"]
                raise FeijoaLspError(f"LSP error {err.get('code')}: {err.get('message')}")
            return msg.get("result")

    def _notify(self, method: str, params: Any) -> None:
        self._send_raw({"jsonrpc": "2.0", "method": method, "params": params})

    def _send_doc_and_wait_diags(
        self,
        uri: str,
        path: str,
        text: str,
        speculative: bool,
        *,
        managed_by_sync: bool = False,
        workspace_mtimes: Optional[Dict[str, Tuple[int, int, int]]] = None,
    ) -> Tuple[List[Dict[str, Any]], Dict[str, Any], float]:
        t0 = time.perf_counter()
        ws_snap = dict(workspace_mtimes) if workspace_mtimes is not None else None
        if uri not in self._open_docs:
            ver = 1
            self._notify(
                "textDocument/didOpen",
                {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "feijoa",
                        "version": ver,
                        "text": text,
                    }
                },
            )
            self._open_docs[uri] = {
                "version": ver,
                "text": text,
                "path": path,
                "speculative": speculative,
                "managed_by_sync": managed_by_sync,
                "workspace_mtimes": ws_snap,
            }
        else:
            ver = int(self._open_docs[uri]["version"]) + 1
            self._notify(
                "textDocument/didChange",
                {
                    "textDocument": {"uri": uri, "version": ver},
                    "contentChanges": [{"text": text}],
                },
            )
            self._open_docs[uri]["version"] = ver
            self._open_docs[uri]["text"] = text
            self._open_docs[uri]["speculative"] = speculative
            self._open_docs[uri]["managed_by_sync"] = managed_by_sync
            self._open_docs[uri]["workspace_mtimes"] = ws_snap

        # feijoa lsp synchronously publishes diagnostics for every didOpen / didChange
        diags: List[Dict[str, Any]] = []
        while True:
            msg = self._read_message()
            if "id" not in msg:
                got = self._handle_notification(msg)
                if got is not None and got[0] == uri:
                    diags = got[2]
                    break
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        stats = self._request("feijoa/stats", {})
        self._latest_stats[uri] = stats
        return diags, stats, round(elapsed_ms, 2)

    def _close_doc(self, uri: str) -> None:
        self._notify("textDocument/didClose", {"textDocument": {"uri": uri}})
        self._open_docs.pop(uri, None)
        self._latest_diags.pop(uri, None)
        self._latest_stats.pop(uri, None)
        # feijoa lsp synchronously publishes empty diagnostics for every didClose
        while True:
            msg = self._read_message()
            if "id" not in msg:
                got = self._handle_notification(msg)
                if got is not None and got[0] == uri:
                    self._latest_diags.pop(uri, None)
                    break

    def _ensure_watched_dir(self, file_path: Path) -> None:
        parent = file_path.parent.resolve()
        if all(parent != d and d not in parent.parents for d in self._watched_dirs):
            self._watched_dirs.append(parent)
            # Record existing files in newly added directory
            for p, mt in _scan_fj_mtimes([parent]).items():
                self._disk_mtimes.setdefault(p, mt)

    def _sync_other_workspace_files(self, exclude_abs: str) -> Dict[str, Tuple[int, int, int]]:
        """Close other disk-managed open docs so `feijoa lsp` loads current disk imports
        (never masked by stale `goodByReal` or speculative buffers while retaining
        `modPrefixCache`/`declPrefixCache`), reconcile any other open buffers, and
        return the current workspace `.fj` mtime snapshot."""
        # 1. Close other sync-managed buffers; reconcile any raw speculative buffers back to disk
        for uri, info in list(self._open_docs.items()):
            p = info["path"]
            if p == exclude_abs:
                continue
            if info.get("managed_by_sync", False):
                self._close_doc(uri)
            elif info.get("speculative"):
                if os.path.isfile(p):
                    disk_txt = Path(p).read_text(encoding="utf-8")
                    if disk_txt != info["text"]:
                        self._send_doc_and_wait_diags(uri, p, disk_txt, speculative=False)
                    else:
                        info["speculative"] = False

        # 2. Scan current workspace `.fj` mtimes and close any deleted open docs
        cur_mtimes = _scan_fj_mtimes(self._watched_dirs)
        for p in list(self._disk_mtimes.keys()):
            if p not in cur_mtimes:
                if p == exclude_abs:
                    continue
                uri = path_to_uri(p)
                if uri in self._open_docs:
                    self._close_doc(uri)
        self._disk_mtimes = dict(cur_mtimes)
        return cur_mtimes

    def _resolve_existing_file(self, file_path: str | Path) -> Tuple[Path, str, str]:
        p = Path(file_path)
        if not p.is_absolute():
            p = (Path.cwd() / p)
        p = p.resolve()
        if not p.is_file():
            raise FileNotFoundError(f"Feijoa source file not found: {p}")
        return p, str(p), path_to_uri(p)

    def sync_file(self, file_path: str | Path, force: bool = False) -> Dict[str, Any]:
        """Ensure `file_path` and its workspace dependencies match disk and return diagnostics."""
        with self._lock:
            self.ensure_started()
            p, abs_p, uri = self._resolve_existing_file(file_path)
            self._ensure_watched_dir(p)
            cur_mtimes = self._sync_other_workspace_files(exclude_abs=abs_p)
            disk_txt = p.read_text(encoding="utf-8")
            st = p.stat()
            cur_mtimes[abs_p] = (st.st_mtime_ns, st.st_size, st.st_ino)
            self._disk_mtimes[abs_p] = cur_mtimes[abs_p]

            open_info = self._open_docs.get(uri)
            if (
                open_info is not None
                and open_info["text"] == disk_txt
                and not open_info.get("speculative", False)
                and open_info.get("workspace_mtimes") == cur_mtimes
                and not force
            ):
                diags = self._latest_diags.get(uri, [])
                stats = self._latest_stats.get(uri, {})
                return {
                    "file": abs_p,
                    "ok": diags_accepted(diags),
                    "cachedNoOp": True,
                    "elapsedMs": 0.0,
                    "diagnostics": diags,
                    "stats": stats,
                }

            diags, stats, elapsed_ms = self._send_doc_and_wait_diags(
                uri,
                abs_p,
                disk_txt,
                speculative=False,
                managed_by_sync=True,
                workspace_mtimes=cur_mtimes,
            )
            return {
                "file": abs_p,
                "ok": diags_accepted(diags),
                "cachedNoOp": False,
                "elapsedMs": elapsed_ms,
                "diagnostics": diags,
                "stats": stats,
            }

    def check(self, file_path: str | Path, force: bool = False) -> Dict[str, Any]:
        return self.sync_file(file_path, force=force)

    def goals(
        self,
        file_path: str | Path,
        line: Optional[int] = None,
        column: Optional[int] = None,
        sync: bool = True,
    ) -> Dict[str, Any]:
        with self._lock:
            self.ensure_started()
            p, abs_p, uri = self._resolve_existing_file(file_path)
            if sync:
                self.sync_file(p)
            params: Dict[str, Any] = {"textDocument": {"uri": uri}}
            if line is not None:
                params["position"] = _pos_to_lsp(line, column or 1)
            res = self._request("feijoa/goals", params)
            return {
                "file": abs_p,
                "status": res.get("status", "ok"),
                "goals": res.get("goals", []),
                "diagnostics": self._latest_diags.get(uri, []),
            }

    def hover(self, file_path: str | Path, line: int, column: int) -> Dict[str, Any]:
        with self._lock:
            self.ensure_started()
            p, abs_p, uri = self._resolve_existing_file(file_path)
            self.sync_file(p)
            res = self._request(
                "textDocument/hover",
                {"textDocument": {"uri": uri}, "position": _pos_to_lsp(line, column)},
            )
            markdown: Optional[str] = None
            if isinstance(res, dict):
                contents = res.get("contents")
                if isinstance(contents, dict):
                    markdown = contents.get("value")
                elif isinstance(contents, str):
                    markdown = contents
            return {
                "file": abs_p,
                "line": line,
                "column": column,
                "markdown": markdown,
            }

    def definition(self, file_path: str | Path, line: int, column: int) -> Dict[str, Any]:
        with self._lock:
            self.ensure_started()
            p, abs_p, uri = self._resolve_existing_file(file_path)
            self.sync_file(p)
            res = self._request(
                "textDocument/definition",
                {"textDocument": {"uri": uri}, "position": _pos_to_lsp(line, column)},
            )
            return {
                "file": abs_p,
                "line": line,
                "column": column,
                "location": _format_location(res),
            }

    def symbols(self, file_path: str | Path) -> Dict[str, Any]:
        with self._lock:
            self.ensure_started()
            p, abs_p, uri = self._resolve_existing_file(file_path)
            self.sync_file(p)
            res = self._request(
                "textDocument/documentSymbol",
                {"textDocument": {"uri": uri}},
            )
            syms = [_format_symbol(s) for s in (res or [])]
            return {"file": abs_p, "count": len(syms), "symbols": syms}

    def complete(self, file_path: str | Path, line: int, column: int) -> Dict[str, Any]:
        with self._lock:
            self.ensure_started()
            p, abs_p, uri = self._resolve_existing_file(file_path)
            self.sync_file(p)
            res = self._request(
                "textDocument/completion",
                {"textDocument": {"uri": uri}, "position": _pos_to_lsp(line, column)},
            )
            items = [
                {
                    "label": it.get("label", ""),
                    "detail": it.get("detail", ""),
                    "kind": it.get("kind", 0),
                }
                for it in (res or [])
            ]
            return {
                "file": abs_p,
                "line": line,
                "column": column,
                "count": len(items),
                "items": items,
            }

    def try_edit(
        self,
        file_path: str | Path,
        *,
        content: Optional[str] = None,
        append: Optional[str] = None,
        replace_old: Optional[str] = None,
        replace_new: Optional[str] = None,
    ) -> Dict[str, Any]:
        """Speculatively check an edited version of `file_path` in memory without modifying disk."""
        with self._lock:
            self.ensure_started()
            p, abs_p, uri = self._resolve_existing_file(file_path)
            self._ensure_watched_dir(p)
            cur_mtimes = self._sync_other_workspace_files(exclude_abs=abs_p)
            base_txt = p.read_text(encoding="utf-8")
            st = p.stat()
            cur_mtimes[abs_p] = (st.st_mtime_ns, st.st_size, st.st_ino)
            self._disk_mtimes[abs_p] = cur_mtimes[abs_p]

            modes_set = sum(
                1
                for x in (
                    content is not None,
                    append is not None,
                    replace_old is not None or replace_new is not None,
                )
                if x
            )
            if modes_set != 1:
                raise ValueError(
                    "provide exactly one of: content, append, or (replace_old + replace_new)"
                )

            if content is not None:
                candidate = content
            elif append is not None:
                sep = "\n" if (base_txt and not base_txt.endswith("\n")) else ""
                candidate = base_txt + sep + append + ("" if append.endswith("\n") else "\n")
            else:
                if replace_old is None or replace_new is None:
                    raise ValueError("replace_old and replace_new must both be provided")
                cnt = base_txt.count(replace_old)
                if cnt == 0:
                    raise ValueError("replace_old snippet was not found in file")
                if cnt > 1:
                    raise ValueError(
                        f"replace_old matched {cnt} occurrences in file; provide more surrounding context"
                    )
                candidate = base_txt.replace(replace_old, replace_new, 1)

            # Warm the real base buffer once if never opened so declPrefixCache is seeded
            if uri not in self._open_docs:
                self._send_doc_and_wait_diags(
                    uri,
                    abs_p,
                    base_txt,
                    speculative=False,
                    managed_by_sync=True,
                    workspace_mtimes=cur_mtimes,
                )

            diags, stats, elapsed_ms = self._send_doc_and_wait_diags(
                uri,
                abs_p,
                candidate,
                speculative=True,
                managed_by_sync=True,
                workspace_mtimes=None,
            )
            goals_res = self._request("feijoa/goals", {"textDocument": {"uri": uri}})
            return {
                "file": abs_p,
                "speculative": True,
                "ok": diags_accepted(diags) and goals_res.get("status", "ok") == "ok",
                "elapsedMs": elapsed_ms,
                "diagnostics": diags,
                "goalStatus": goals_res.get("status", "ok"),
                "goals": goals_res.get("goals", []),
                "stats": stats,
            }

    def status(self) -> Dict[str, Any]:
        with self._lock:
            return {
                "running": self.is_running(),
                "pid": self._proc.pid if self._proc is not None else None,
                "root": str(self.root_dir),
                "extraRoots": [str(r) for r in self.extra_roots],
                "fallbackDir": str(self.fallback_dir) if self.fallback_dir else None,
                "feijoaBin": self.feijoa_bin,
                "fuel": self.fuel,
                "serverInfo": self._server_info,
                "openFiles": [info["path"] for info in self._open_docs.values()],
                "uptimeSec": round(time.time() - self._started_at, 1) if self.is_running() else 0.0,
            }

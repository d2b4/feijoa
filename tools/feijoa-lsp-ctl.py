#!/usr/bin/env python3
"""Persistent Unix-socket CLI daemon over `feijoa lsp` for coding agents.

Keeps a warm `.lake/build/bin/feijoa lsp` worker alive across independent shell calls
so repeated checks and speculative proof probes reuse verified in-memory module and
declaration prefixes (~7-10 ms vs. ~320-1,200 ms cold).

All line and column coordinates are 1-based.
Zero external dependencies (Python 3 standard library only).
Trust boundary: sits 100% outside Feijoa's soundness TCB.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import signal
import socket
import stat
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from feijoa_lsp_client import FeijoaLspSession, default_roots_and_fallback, find_feijoa_binary  # noqa: E402


DEFAULT_IDLE_TIMEOUT = 1800  # 30 minutes


class UnsafeSocketDir(RuntimeError):
    """The default socket directory exists but is not a private directory we own."""


def _runtime_dir() -> Path:
    """Private per-user directory for daemon sockets.

    The socket name is predictable, so the directory must not be something another local user
    could have prepared (a pre-created world-writable directory or a symlink): a client would
    then talk to that user's fake daemon and receive fabricated verdicts. We therefore create
    the directory with mode 0700, never follow a symlink, and refuse a directory we do not own
    (2026-11-26 review, defect D9).
    """
    xdg = os.environ.get("XDG_RUNTIME_DIR")
    if xdg and os.path.isdir(xdg) and os.access(xdg, os.W_OK):
        d = Path(xdg) / "feijoa-lsp"
    else:
        d = Path(f"/tmp/feijoa-lsp-{os.getuid()}")
    try:
        os.mkdir(d, 0o700)
    except FileExistsError:
        pass
    st = os.lstat(d)
    if not stat.S_ISDIR(st.st_mode) or st.st_uid != os.getuid():
        raise UnsafeSocketDir(
            f"refusing to use socket directory '{d}': it must be a real directory owned by the "
            f"current user (pass --socket PATH to choose another location)")
    if st.st_mode & 0o077:
        os.chmod(d, 0o700)
    return d


def default_socket_path(roots: List[Path], fallback: Optional[Path], fuel: int, feijoa_bin: str) -> Path:
    """One daemon per configuration. The roots and the fallback are separate fields of the key:
    `--root lib --root W` (two roots, where two offers are refused) and the default for a file in
    `W` (root `lib`, fallback `W`) must not share a daemon (PR #1 re-review)."""
    key = (f"roots={'|'.join(str(r.resolve()) for r in roots)};"
           f"fallback={fallback.resolve() if fallback else ''};{fuel};{os.path.abspath(feijoa_bin)}")
    digest = hashlib.sha256(key.encode("utf-8")).hexdigest()[:12]
    return _runtime_dir() / f"feijoa-{digest}.sock"


def _send_socket_request(sock_path: Path, req: Dict[str, Any], timeout: float = 60.0) -> Dict[str, Any]:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as s:
        s.settimeout(timeout)
        s.connect(str(sock_path))
        s.sendall((json.dumps(req, separators=(",", ":")) + "\n").encode("utf-8"))
        chunks: List[bytes] = []
        while True:
            data = s.recv(65536)
            if not data:
                break
            chunks.append(data)
            if b"\n" in data:
                break
    raw = b"".join(chunks).decode("utf-8", errors="replace").strip()
    if not raw:
        raise RuntimeError("empty response from feijoa-lsp-ctl daemon")
    return json.loads(raw)


def _run_daemon(
    sock_path: Path,
    roots: List[Path],
    feijoa_bin: str,
    fuel: int,
    idle_timeout: int,
    fallback_dir: Optional[Path] = None,
) -> int:
    sock_path.parent.mkdir(parents=True, exist_ok=True)
    if sock_path.exists():
        try:
            sock_path.unlink()
        except OSError:
            pass

    session = FeijoaLspSession(root_dir=roots[0], feijoa_bin=feijoa_bin, fuel=fuel, extra_roots=roots[1:],
                               fallback_dir=fallback_dir)
    stop_flag = False

    def _handle_sig(_signum: int, _frame: Any) -> None:
        nonlocal stop_flag
        stop_flag = True

    signal.signal(signal.SIGTERM, _handle_sig)
    signal.signal(signal.SIGINT, _handle_sig)

    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        srv.bind(str(sock_path))
        try:
            os.chmod(sock_path, 0o600)
        except OSError:
            pass
        srv.listen(16)
        srv.settimeout(1.0)
        # If `feijoa lsp` refuses to start (for example on invalid CLI flags), answer the client's
        # first request with the reason and exit, instead of dying silently and leaving the client
        # to time out (PR #1 self-review).
        startup_error: Optional[str] = None
        try:
            session.ensure_started()
        except Exception as exc:  # noqa: BLE001 - reported to the client verbatim
            startup_error = f"feijoa lsp did not start: {exc}"
        last_activity = time.monotonic()

        while not stop_flag:
            if idle_timeout > 0 and (time.monotonic() - last_activity) > idle_timeout:
                break
            try:
                conn, _ = srv.accept()
            except socket.timeout:
                continue
            except OSError:
                break

            last_activity = time.monotonic()
            with conn:
                conn.settimeout(60.0)
                buf = bytearray()
                while True:
                    chunk = conn.recv(65536)
                    if not chunk:
                        break
                    buf.extend(chunk)
                    if b"\n" in chunk:
                        break
                raw = buf.decode("utf-8", errors="replace").strip()
                if not raw:
                    continue
                if startup_error is not None:
                    try:
                        conn.sendall((json.dumps({"ok": False, "error": startup_error, "startupError": True},
                                                 separators=(",", ":")) + "\n").encode("utf-8"))
                    except OSError:
                        pass
                    break
                try:
                    req = json.loads(raw)
                    op = req.get("op")
                    args = req.get("args", {})
                    if op == "check":
                        res = session.check(args["file"], force=bool(args.get("force", False)))
                    elif op == "goals":
                        res = session.goals(
                            args["file"],
                            line=args.get("line"),
                            column=args.get("column"),
                        )
                    elif op == "hover":
                        res = session.hover(args["file"], int(args["line"]), int(args["column"]))
                    elif op == "def":
                        res = session.definition(args["file"], int(args["line"]), int(args["column"]))
                    elif op == "symbols":
                        res = session.symbols(args["file"])
                    elif op == "complete":
                        res = session.complete(args["file"], int(args["line"]), int(args["column"]))
                    elif op == "try":
                        res = session.try_edit(
                            args["file"],
                            content=args.get("content"),
                            append=args.get("append"),
                            replace_old=args.get("replace_old"),
                            replace_new=args.get("replace_new"),
                        )
                    elif op == "status":
                        res = session.status()
                        res["daemonPid"] = os.getpid()
                        res["socket"] = str(sock_path)
                    elif op == "stop":
                        res = {"stopped": True, "daemonPid": os.getpid(), "socket": str(sock_path)}
                        stop_flag = True
                    else:
                        raise ValueError(f"unknown daemon op: {op!r}")
                    resp = {"ok": True, "result": res}
                except Exception as exc:
                    resp = {"ok": False, "error": str(exc)}
                try:
                    conn.sendall((json.dumps(resp, separators=(",", ":")) + "\n").encode("utf-8"))
                except OSError:
                    pass
    finally:
        session.close()
        try:
            srv.close()
        except OSError:
            pass
        try:
            if sock_path.exists():
                sock_path.unlink()
        except OSError:
            pass
    return 0


def _check_started(resp: Dict[str, Any]) -> None:
    """Raise with the server's own reason when the daemon reports that `feijoa lsp` did not start."""
    if isinstance(resp, dict) and resp.get("startupError"):
        raise RuntimeError(str(resp.get("error", "feijoa lsp did not start")))


def _ensure_daemon(
    sock_path: Path,
    roots: List[Path],
    feijoa_bin: str,
    fuel: int,
    idle_timeout: int,
    fallback_dir: Optional[Path] = None,
) -> None:
    if sock_path.exists():
        try:
            _check_started(_send_socket_request(sock_path, {"op": "status", "args": {}}, timeout=3.0))
            return
        except OSError:
            try:
                sock_path.unlink()
            except OSError:
                pass

    cmd = [
        sys.executable,
        str(Path(__file__).resolve()),
        "--_daemon",
        "--socket",
        str(sock_path),
    ]
    for r in roots:
        cmd += ["--root", str(r)]
    if fallback_dir is not None:
        cmd += ["--_fallback-dir", str(fallback_dir)]
    cmd += [
        "--bin",
        feijoa_bin,
        "--fuel",
        str(fuel),
        "--idle-timeout",
        str(idle_timeout),
    ]
    subprocess.Popen(
        cmd,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        start_new_session=True,
    )
    deadline = time.monotonic() + 10.0
    while time.monotonic() < deadline:
        if sock_path.exists():
            try:
                _check_started(_send_socket_request(sock_path, {"op": "status", "args": {}}, timeout=3.0))
                return
            except OSError:
                pass
        time.sleep(0.02)
    raise RuntimeError(f"timed out waiting for feijoa-lsp-ctl daemon on {sock_path}")


def _fmt_goals_human(goals: List[Dict[str, Any]]) -> str:
    if not goals:
        return "no open goals"
    blocks: List[str] = []
    for idx, g in enumerate(goals, 1):
        hole = f"?{g['hole']}" if g.get("hole") else "?_"
        sp = g.get("span", {})
        hdr = f"goal #{idx} {hole} [{g.get('declaration', '')} @ {sp.get('line', 0)}:{sp.get('col', 0)}]"
        lines = [hdr]
        if g.get("dims"):
            lines.append("  dims: " + ", ".join(g["dims"]))
        if g.get("faces"):
            lines.append("  faces: " + ", ".join(g["faces"]))
        for loc in g.get("locals", []):
            lines.append(f"  {loc['name']} : {loc['type']}")
        lines.append(f"  |- {g.get('target', '')}")
        blocks.append("\n".join(lines))
    return "\n\n".join(blocks)


def _fmt_diags_human(diags: List[Dict[str, Any]]) -> str:
    return "\n".join(
        f"  {d['line']}:{d['column']} {d['severity']}[{d['code']}]: {d['message']}"
        for d in diags
    )


def _fmt_stats_brief(stats: Dict[str, Any]) -> str:
    if not stats:
        return ""
    return (
        f"reused {stats.get('reusedDecls', 0)}/{stats.get('totalDecls', 0)} decls"
        f" + {stats.get('reusedDepMods', 0)} dep(s), checked {stats.get('checkedDecls', 0)}"
    )


def _common_parser(root_dest: str) -> argparse.ArgumentParser:
    """Options accepted both before and after the subcommand. `--root` is collected under a
    different name on each side (`root_dest`), so that roots given on both sides are all kept, in
    command-line order (PR #1 review: the subcommand's list replaced the top-level one)."""
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--root", dest=root_dest, action="append", default=argparse.SUPPRESS,
                        help="Import root; repeatable (default: the repository's lib/, with the file's "
                             "directory searched for modules lib/ does not offer)")
    common.add_argument("--fuel", type=int, default=argparse.SUPPRESS, help="Kernel checking fuel (default: 1024)")
    common.add_argument("--bin", dest="feijoa_bin", default=argparse.SUPPRESS, help="Path to compiled feijoa executable")
    common.add_argument("--socket", default=argparse.SUPPRESS, help="Explicit Unix socket path for the daemon")
    common.add_argument("--idle-timeout", type=int, default=argparse.SUPPRESS, help=f"Daemon idle exit seconds (default: {DEFAULT_IDLE_TIMEOUT})")
    common.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    return common


def _build_parser() -> argparse.ArgumentParser:
    common = _common_parser("root")

    p = argparse.ArgumentParser(
        prog="feijoa-lsp-ctl",
        description=(
            "Persistent warm CLI wrapper over `feijoa lsp` for coding agents "
            "(all line/column coordinates are 1-based)."
        ),
        parents=[_common_parser("top_root")],
    )
    p.add_argument("--_daemon", action="store_true", help=argparse.SUPPRESS)
    p.add_argument("--_fallback-dir", dest="_fallback_dir", default=None, help=argparse.SUPPRESS)
    sub = p.add_subparsers(dest="cmd")

    p_chk = sub.add_parser("check", parents=[common], help="Sync file from disk and check incrementally (exit 1 on error)")
    p_chk.add_argument("file", help="Path to .fj file")
    p_chk.add_argument("--force", action="store_true", help="Force re-sending didChange even if unchanged")

    p_g = sub.add_parser("goals", parents=[common], help="Query live cubical goals in file (optional 1-based line/col)")
    p_g.add_argument("file", help="Path to .fj file")
    p_g.add_argument("--line", type=int, default=None, help="Optional 1-based line")
    p_g.add_argument("--col", type=int, default=None, help="Optional 1-based column")

    p_h = sub.add_parser("hover", parents=[common], help="Hover signature/assumptions/goal at 1-based <line> <col>")
    p_h.add_argument("file", help="Path to .fj file")
    p_h.add_argument("line", type=int, help="1-based line")
    p_h.add_argument("col", type=int, help="1-based column")

    p_d = sub.add_parser("def", parents=[common], help="Go-to-definition at 1-based <line> <col>")
    p_d.add_argument("file", help="Path to .fj file")
    p_d.add_argument("line", type=int, help="1-based line")
    p_d.add_argument("col", type=int, help="1-based column")

    p_s = sub.add_parser("symbols", parents=[common], help="List all declarations in file")
    p_s.add_argument("file", help="Path to .fj file")

    p_c = sub.add_parser("complete", parents=[common], help="Context-aware completions at 1-based <line> <col>")
    p_c.add_argument("file", help="Path to .fj file")
    p_c.add_argument("line", type=int, help="1-based line")
    p_c.add_argument("col", type=int, help="1-based column")

    p_t = sub.add_parser(
        "try",
        parents=[common],
        help="Speculatively check an edited version in memory without modifying disk (exits 0 with status/goals)",
    )
    p_t.add_argument("file", help="Base .fj file on disk")
    p_t.add_argument("--append", default=None, help="Snippet to append to end of file in memory")
    p_t.add_argument("--replace-old", default=None, help="Exact unique snippet to replace in memory")
    p_t.add_argument("--replace-new", default=None, help="Replacement text for --replace-old")
    p_t.add_argument("--stdin", action="store_true", help="Read complete candidate file content from stdin")

    sub.add_parser("status", parents=[common], help="Show warm daemon status")
    p_stop = sub.add_parser("stop", parents=[common], help="Cleanly shut down the warm daemon")
    p_stop.add_argument("--all", action="store_true", help="Stop all feijoa-lsp-ctl daemons for this user")
    return p


def main(argv: Optional[List[str]] = None) -> int:
    parser = _build_parser()
    ns = parser.parse_args(argv)

    explicit_roots = (getattr(ns, "top_root", None) or []) + (getattr(ns, "root", None) or []) or None
    fuel = getattr(ns, "fuel", 1024)
    feijoa_bin_arg = getattr(ns, "feijoa_bin", None)
    explicit_sock = getattr(ns, "socket", None)
    idle_timeout = getattr(ns, "idle_timeout", DEFAULT_IDLE_TIMEOUT)
    json_mode = bool(getattr(ns, "json", False))

    if ns._daemon:
        feijoa_bin = find_feijoa_binary(feijoa_bin_arg)
        roots = [Path(r).resolve() for r in explicit_roots] if explicit_roots else [Path.cwd().resolve()]
        fb_arg = getattr(ns, "_fallback_dir", None)
        fallback = Path(fb_arg).resolve() if fb_arg else None
        sock_path = Path(explicit_sock) if explicit_sock else default_socket_path(roots, fallback, fuel, feijoa_bin)
        return _run_daemon(sock_path, roots, feijoa_bin, fuel, idle_timeout, fallback)

    if not ns.cmd:
        parser.print_help()
        return 2

    try:
        feijoa_bin = find_feijoa_binary(feijoa_bin_arg)
    except FileNotFoundError as exc:
        if json_mode:
            print(json.dumps({"ok": False, "error": str(exc)}))
        else:
            print(f"error: {exc}", file=sys.stderr)
        return 2

    file_arg = getattr(ns, "file", None)
    roots, fallback = default_roots_and_fallback(explicit_roots, file_arg, feijoa_bin=feijoa_bin)
    root_dir = roots[0]
    # One daemon per configuration: the roots and the fallback directory are both in the key.
    sock_path = Path(explicit_sock) if explicit_sock else default_socket_path(roots, fallback, fuel, feijoa_bin)

    # `status` and `stop` should not auto-start a dead daemon
    if ns.cmd == "stop" and getattr(ns, "all", False):
        stopped_list: List[Dict[str, Any]] = []
        for sp in sorted(_runtime_dir().glob("feijoa-*.sock")):
            try:
                r = _send_socket_request(sp, {"op": "stop", "args": {}}, timeout=5.0)
                stopped_list.append(r.get("result", {"socket": str(sp), "stopped": True}))
            except OSError:
                try:
                    sp.unlink()
                except OSError:
                    pass
                stopped_list.append({"socket": str(sp), "staleSocketCleaned": True})
        if json_mode:
            print(json.dumps({"stopped": stopped_list}))
        else:
            print(f"stopped {len(stopped_list)} daemon(s)")
        return 0

    if ns.cmd in ("status", "stop"):
        if not sock_path.exists():
            out = {"running": False, "socket": str(sock_path), "root": str(root_dir)}
            if json_mode:
                print(json.dumps(out))
            else:
                print(f"daemon not running ({sock_path})")
            return 0
        try:
            resp = _send_socket_request(sock_path, {"op": ns.cmd, "args": {}}, timeout=5.0)
        except OSError:
            try:
                sock_path.unlink()
            except OSError:
                pass
            out = {"running": False, "socket": str(sock_path), "staleSocketCleaned": True}
            if json_mode:
                print(json.dumps(out))
            else:
                print(f"cleaned stale socket ({sock_path})")
            return 0
        if json_mode:
            print(json.dumps(resp.get("result", resp)))
        else:
            res = resp.get("result", {})
            if ns.cmd == "stop":
                print(f"stopped feijoa-lsp-ctl daemon (pid={res.get('daemonPid')})")
            else:
                print(
                    f"running pid={res.get('daemonPid')} lspPid={res.get('pid')} "
                    f"root={res.get('root')} open={len(res.get('openFiles', []))} "
                    f"uptime={res.get('uptimeSec')}s"
                )
        return 0

    abs_file = os.path.abspath(file_arg)
    req_args: Dict[str, Any] = {"file": abs_file}
    if ns.cmd == "check":
        req_args["force"] = ns.force
    elif ns.cmd == "goals":
        req_args["line"] = ns.line
        req_args["column"] = ns.col
    elif ns.cmd in ("hover", "def", "complete"):
        req_args["line"] = ns.line
        req_args["column"] = ns.col
    elif ns.cmd == "try":
        if ns.stdin:
            req_args["content"] = sys.stdin.read()
        elif ns.append is not None:
            req_args["append"] = ns.append
        elif ns.replace_old is not None or ns.replace_new is not None:
            req_args["replace_old"] = ns.replace_old
            req_args["replace_new"] = ns.replace_new
        else:
            msg = "'try' requires one of --append, --replace-old + --replace-new, or --stdin"
            if json_mode:
                print(json.dumps({"ok": False, "error": msg}))
            else:
                print(f"error: {msg}", file=sys.stderr)
            return 2

    try:
        _ensure_daemon(sock_path, roots, feijoa_bin, fuel, idle_timeout, fallback)
        resp = _send_socket_request(sock_path, {"op": ns.cmd, "args": req_args}, timeout=120.0)
    except Exception as exc:
        if json_mode:
            print(json.dumps({"ok": False, "error": str(exc)}))
        else:
            print(f"error: {exc}", file=sys.stderr)
        return 2

    if not resp.get("ok"):
        if json_mode:
            print(json.dumps(resp))
        else:
            print(f"error: {resp.get('error', 'unknown daemon error')}", file=sys.stderr)
        return 2

    res = resp["result"]
    if json_mode:
        print(json.dumps(res, indent=2))
        if ns.cmd == "check" and not res.get("ok", False):
            return 1
        return 0

    if ns.cmd == "check":
        diags = res.get("diagnostics", [])
        stats_s = _fmt_stats_brief(res.get("stats", {}))
        ms = res.get("elapsedMs", 0.0)
        has_error = any(d.get("severity") == "error" for d in diags)
        if res.get("ok"):
            tag = "ok (cached)" if res.get("cachedNoOp") else "ok"
        else:
            tag = "error" if has_error else "goals"
        print(f"{tag}: {res['file']} ({ms:.2f} ms; {stats_s})")
        if diags:
            print(_fmt_diags_human(diags))
        return 0 if res.get("ok") else 1

    if ns.cmd == "try":
        diags = res.get("diagnostics", [])
        goals = res.get("goals", [])
        stats_s = _fmt_stats_brief(res.get("stats", {}))
        ms = res.get("elapsedMs", 0.0)
        tag = "ok" if res.get("ok") else ("goals" if goals else "error")
        print(f"try[{tag}]: {res['file']} ({ms:.2f} ms; {stats_s})")
        if diags:
            print(_fmt_diags_human(diags))
        if goals:
            print(_fmt_goals_human(goals))
        return 0

    if ns.cmd == "goals":
        print(_fmt_goals_human(res.get("goals", [])))
        return 0

    if ns.cmd == "hover":
        md = res.get("markdown")
        print(md if md else "(no hover information at position)")
        return 0

    if ns.cmd == "def":
        loc = res.get("location")
        if loc:
            print(f"{loc['file']}:{loc['line']}:{loc['column']}")
        else:
            print("(no definition found at position)")
        return 0

    if ns.cmd == "symbols":
        for sym in res.get("symbols", []):
            print(f"  {sym['line']:>4}: {sym['name']}  ({sym['detail']})")
        return 0

    if ns.cmd == "complete":
        for it in res.get("items", []):
            det = f" — {it['detail']}" if it.get("detail") else ""
            print(f"  {it['label']}{det}")
        return 0

    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except UnsafeSocketDir as exc:
        if "--json" in sys.argv[1:]:
            print(json.dumps({"ok": False, "error": str(exc)}))
        else:
            print(f"error: {exc}", file=sys.stderr)
        sys.exit(2)

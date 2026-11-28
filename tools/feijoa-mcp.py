#!/usr/bin/env python3
"""Zero-dependency Model Context Protocol (MCP) stdio server over `feijoa lsp`.

Exposes 7 native tools backed by a persistent `.lake/build/bin/feijoa lsp` worker
so MCP-capable coding agents get sub-10 ms incremental proof checking, live cubical
goals, hover, cross-module definition, symbols, completions, and in-memory `try_edit`.

Supports both newline-delimited JSON-RPC (standard MCP stdio) and `Content-Length`
framed JSON-RPC (auto-detected from the first incoming request).
All line and column coordinates are 1-based.
Zero external dependencies (Python 3 standard library only).
Trust boundary: sits 100% outside Feijoa's soundness TCB.
"""

from __future__ import annotations

import argparse
import json
import os
import signal
import sys
from pathlib import Path
from typing import Any, BinaryIO, Dict, List, Optional, Tuple

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from feijoa_lsp_client import FeijoaLspSession, default_roots_and_fallback, find_feijoa_binary  # noqa: E402


SERVER_NAME = "feijoa-mcp"
SERVER_VERSION = "0.7-F5c"
DEFAULT_PROTOCOL_VERSION = "2025-06-18"
STRUCTURED_CONTENT_MIN_VERSION = "2025-06-18"


TOOL_SPECS: List[Dict[str, Any]] = [
    {
        "name": "feijoa_check",
        "description": (
            "Sync a .fj file (and any modified workspace imports) from disk into the warm "
            "feijoa lsp server and return diagnostics, elapsed milliseconds, and incremental "
            "cache reuse stats (reusedDepMods, reusedDecls, checkedDecls). Uses verified "
            "in-memory prefix reuse (~7-10 ms on tail edits)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "file": {"type": "string", "description": "Path to the .fj file (absolute or relative to workspace root)."},
                "force": {"type": "boolean", "description": "Force re-check even if unchanged on disk.", "default": False},
            },
            "required": ["file"],
        },
    },
    {
        "name": "feijoa_goals",
        "description": (
            "Inspect live cubical proof goals (?hole or unfinished `by { ... }` tactic blocks) "
            "for a .fj file, returning dims, faces, locals, and target types. Optional 1-based "
            "line and column filter/rank goals to the cursor."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "file": {"type": "string", "description": "Path to the .fj file."},
                "line": {"type": "integer", "minimum": 1, "description": "Optional 1-based line number."},
                "column": {"type": "integer", "minimum": 1, "description": "Optional 1-based column number."},
            },
            "required": ["file"],
        },
    },
    {
        "name": "feijoa_hover",
        "description": (
            "Get Markdown hover info at a 1-based (line, column) in a .fj file: shows declaration "
            "signature and transitive assumptions, or live cubical goal context on a ?hole."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "file": {"type": "string", "description": "Path to the .fj file."},
                "line": {"type": "integer", "minimum": 1, "description": "1-based line number."},
                "column": {"type": "integer", "minimum": 1, "description": "1-based column number."},
            },
            "required": ["file", "line", "column"],
        },
    },
    {
        "name": "feijoa_definition",
        "description": (
            "Resolve go-to-definition for an identifier or qualified Mod.name at 1-based "
            "(line, column) across open and disk workspace modules, returning 1-based file:line:column."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "file": {"type": "string", "description": "Path to the .fj file."},
                "line": {"type": "integer", "minimum": 1, "description": "1-based line number."},
                "column": {"type": "integer", "minimum": 1, "description": "1-based column number."},
            },
            "required": ["file", "line", "column"],
        },
    },
    {
        "name": "feijoa_symbols",
        "description": "List all declarations (def, theorem, opaque, axiom) with signatures and 1-based line ranges in a .fj file.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "file": {"type": "string", "description": "Path to the .fj file."},
            },
            "required": ["file"],
        },
    },
    {
        "name": "feijoa_complete",
        "description": (
            "Return context-aware completions (local/imported declarations, cubical keywords, "
            "and batch tactics inside `by { ... }`) at 1-based (line, column)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "file": {"type": "string", "description": "Path to the .fj file."},
                "line": {"type": "integer", "minimum": 1, "description": "1-based line number."},
                "column": {"type": "integer", "minimum": 1, "description": "1-based column number."},
            },
            "required": ["file", "line", "column"],
        },
    },
    {
        "name": "feijoa_try_edit",
        "description": (
            "Speculatively test a proof or definition edit IN MEMORY without writing to disk, "
            "returning diagnostics, live cubical goals, elapsed ms, and cache reuse stats (~7 ms). "
            "Provide exactly one of: `append`, (`replace_old` + `replace_new`), or full `content`."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "file": {"type": "string", "description": "Base .fj file on disk."},
                "append": {"type": "string", "description": "Snippet to append to end of file in memory."},
                "replace_old": {"type": "string", "description": "Exact unique snippet in file to replace in memory."},
                "replace_new": {"type": "string", "description": "Replacement text for `replace_old`."},
                "content": {"type": "string", "description": "Complete replacement file text to test in memory."},
            },
            "required": ["file"],
        },
    },
]


def _resolve_tool_file(roots: List[Path], raw_file: str) -> str:
    """An absolute path as given; a relative one against the working directory, then each root in
    order (every root, not only the first: PR #1 self-review)."""
    p = Path(raw_file)
    if p.is_absolute():
        return str(p.resolve())
    cand_cwd = (Path.cwd() / p).resolve()
    if cand_cwd.is_file():
        return str(cand_cwd)
    for root in roots:
        cand_root = (root / p).resolve()
        if cand_root.is_file():
            return str(cand_root)
    return str(cand_cwd)


def _read_mcp_message(stdin: BinaryIO) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    """Read one JSON-RPC message in either NDJSON or Content-Length format.

    Returns `(message_dict, framing_mode)` where `framing_mode` is `"ndjson"` or `"lsp"`,
    or `(None, None)` on clean EOF.
    """
    while True:
        first_line = stdin.readline()
        if not first_line:
            return None, None
        stripped = first_line.strip()
        if not stripped:
            continue
        if stripped.startswith(b"{") or stripped.startswith(b"["):
            return json.loads(stripped.decode("utf-8")), "ndjson"
        # Otherwise treat as Content-Length header framing
        headers: Dict[str, str] = {}
        line_str = first_line.decode("utf-8", errors="replace").strip()
        if ":" in line_str:
            k, v = line_str.split(":", 1)
            headers[k.strip().lower()] = v.strip()
        while True:
            hdr_line = stdin.readline()
            if not hdr_line:
                return None, None
            s = hdr_line.decode("utf-8", errors="replace").strip()
            if s == "":
                break
            if ":" in s:
                k, v = s.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        if "content-length" not in headers:
            raise ValueError(f"malformed framed MCP header: {headers}")
        length = int(headers["content-length"])
        buf = bytearray()
        while len(buf) < length:
            chunk = stdin.read(length - len(buf))
            if not chunk:
                return None, None
            buf.extend(chunk)
        return json.loads(buf.decode("utf-8")), "lsp"


def _write_mcp_message(stdout: BinaryIO, payload: Dict[str, Any], framing: str) -> None:
    body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    if framing == "lsp":
        frame = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body
        stdout.write(frame)
    else:
        stdout.write(body + b"\n")
    stdout.flush()


def _rpc_result(req_id: Any, result: Any) -> Dict[str, Any]:
    return {"jsonrpc": "2.0", "id": req_id, "result": result}


def _rpc_error(req_id: Any, code: int, message: str) -> Dict[str, Any]:
    return {"jsonrpc": "2.0", "id": req_id, "error": {"code": code, "message": message}}


def _tool_ok(data: Any, include_structured: bool = True) -> Dict[str, Any]:
    res: Dict[str, Any] = {
        "content": [{"type": "text", "text": json.dumps(data, indent=2)}],
        "isError": False,
    }
    if include_structured:
        res["structuredContent"] = data
    return res


def _tool_err(message: str) -> Dict[str, Any]:
    return {
        "content": [{"type": "text", "text": message}],
        "isError": True,
    }


def _dispatch_tool(
    session: FeijoaLspSession,
    root_dir: Path,
    name: str,
    args: Dict[str, Any],
    include_structured: bool = True,
) -> Dict[str, Any]:
    if not isinstance(args, dict):
        return _tool_err("tool arguments must be a JSON object")
    # A relative path is the workspace's first (the fallback directory, by default), then each root's.
    search_roots = ([session.fallback_dir] if session.fallback_dir else []) + [root_dir] + list(session.extra_roots)
    try:
        if name == "feijoa_check":
            f = _resolve_tool_file(search_roots, str(args["file"]))
            return _tool_ok(session.check(f, force=bool(args.get("force", False))), include_structured)
        if name == "feijoa_goals":
            f = _resolve_tool_file(search_roots, str(args["file"]))
            line = int(args["line"]) if args.get("line") is not None else None
            col = int(args["column"]) if args.get("column") is not None else None
            return _tool_ok(session.goals(f, line=line, column=col), include_structured)
        if name == "feijoa_hover":
            f = _resolve_tool_file(search_roots, str(args["file"]))
            return _tool_ok(session.hover(f, int(args["line"]), int(args["column"])), include_structured)
        if name == "feijoa_definition":
            f = _resolve_tool_file(search_roots, str(args["file"]))
            return _tool_ok(session.definition(f, int(args["line"]), int(args["column"])), include_structured)
        if name == "feijoa_symbols":
            f = _resolve_tool_file(search_roots, str(args["file"]))
            return _tool_ok(session.symbols(f), include_structured)
        if name == "feijoa_complete":
            f = _resolve_tool_file(search_roots, str(args["file"]))
            return _tool_ok(session.complete(f, int(args["line"]), int(args["column"])), include_structured)
        if name == "feijoa_try_edit":
            f = _resolve_tool_file(search_roots, str(args["file"]))
            return _tool_ok(
                session.try_edit(
                    f,
                    content=args.get("content"),
                    append=args.get("append"),
                    replace_old=args.get("replace_old"),
                    replace_new=args.get("replace_new"),
                ),
                include_structured,
            )
        return _tool_err(f"unknown tool: {name!r}")
    except KeyError as exc:
        return _tool_err(f"missing required argument {exc} for tool {name!r}")
    except Exception as exc:
        return _tool_err(str(exc))


def run_mcp_server(root_dir: Path, feijoa_bin: str, fuel: int, extra_roots: Optional[List[Path]] = None,
                   fallback_dir: Optional[Path] = None) -> int:
    session = FeijoaLspSession(root_dir=root_dir, feijoa_bin=feijoa_bin, fuel=fuel, extra_roots=extra_roots or [],
                               fallback_dir=fallback_dir)
    stop_flag = False

    def _handle_sig(_signum: int, _frame: Any) -> None:
        nonlocal stop_flag
        stop_flag = True

    signal.signal(signal.SIGTERM, _handle_sig)
    signal.signal(signal.SIGINT, _handle_sig)

    stdin = sys.stdin.buffer
    stdout = sys.stdout.buffer
    framing = "ndjson"
    negotiated_proto = DEFAULT_PROTOCOL_VERSION

    try:
        while not stop_flag:
            try:
                msg, detected = _read_mcp_message(stdin)
            except Exception as exc:
                _write_mcp_message(stdout, _rpc_error(None, -32700, f"Parse error: {exc}"), framing)
                continue
            if msg is None:
                break
            if detected is not None:
                framing = detected
            if not isinstance(msg, dict):
                _write_mcp_message(stdout, _rpc_error(None, -32600, "Invalid Request"), framing)
                continue

            req_id = msg.get("id")
            is_request = "id" in msg
            method = msg.get("method")
            params = msg.get("params") or {}

            if not isinstance(method, str):
                if is_request:
                    _write_mcp_message(stdout, _rpc_error(req_id, -32600, "Missing string 'method'"), framing)
                continue

            if method == "initialize":
                proto = params.get("protocolVersion") if isinstance(params, dict) else None
                if not isinstance(proto, str) or not proto:
                    proto = DEFAULT_PROTOCOL_VERSION
                negotiated_proto = proto
                if is_request:
                    _write_mcp_message(
                        stdout,
                        _rpc_result(
                            req_id,
                            {
                                "protocolVersion": proto,
                                "capabilities": {"tools": {}},
                                "serverInfo": {"name": SERVER_NAME, "version": SERVER_VERSION},
                            },
                        ),
                        framing,
                    )
            elif method in ("notifications/initialized", "initialized", "notifications/cancelled"):
                continue
            elif method == "ping":
                if is_request:
                    _write_mcp_message(stdout, _rpc_result(req_id, {}), framing)
            elif method == "tools/list":
                if is_request:
                    _write_mcp_message(stdout, _rpc_result(req_id, {"tools": TOOL_SPECS}), framing)
            elif method == "tools/call":
                if not is_request:
                    continue
                if not isinstance(params, dict) or not isinstance(params.get("name"), str):
                    _write_mcp_message(stdout, _rpc_error(req_id, -32602, "Missing tool 'name'"), framing)
                    continue
                include_structured = negotiated_proto >= STRUCTURED_CONTENT_MIN_VERSION
                tool_res = _dispatch_tool(
                    session,
                    root_dir,
                    params["name"],
                    params.get("arguments", {}),
                    include_structured=include_structured,
                )
                _write_mcp_message(stdout, _rpc_result(req_id, tool_res), framing)
            else:
                if is_request:
                    _write_mcp_message(
                        stdout,
                        _rpc_error(req_id, -32601, f"Method not found: '{method}'"),
                        framing,
                    )
    finally:
        session.close()
    return 0


def main(argv: Optional[List[str]] = None) -> int:
    p = argparse.ArgumentParser(
        prog="feijoa-mcp",
        description="Zero-dependency MCP stdio server backed by persistent `feijoa lsp`.",
    )
    p.add_argument(
        "--root",
        action="append",
        default=None,
        help="Import root; repeatable (default: the repo's lib/, with examples/v2 if present, else the "
             "working directory, searched for modules lib/ does not offer, as `feijoa check --root lib` does)",
    )
    p.add_argument("--fuel", type=int, default=1024, help="Kernel checking fuel (default: 1024)")
    p.add_argument("--bin", dest="feijoa_bin", default=None, help="Path to compiled feijoa executable")
    ns = p.parse_args(argv)

    try:
        feijoa_bin = find_feijoa_binary(ns.feijoa_bin)
    except FileNotFoundError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    # The same default as feijoa-lsp-ctl.py: lib/ is the only root and the workspace is the fallback,
    # so a copy of a lib/ module in the workspace does not stop the server (PR #1 re-review).
    roots, fallback = default_roots_and_fallback(ns.root, feijoa_bin=feijoa_bin)
    root_dir = roots[0]

    return run_mcp_server(root_dir, feijoa_bin, ns.fuel, roots[1:], fallback)


if __name__ == "__main__":
    sys.exit(main())

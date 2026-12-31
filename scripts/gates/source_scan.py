"""Scans the mainline Lean sources for escape hatches, and their imports for the layer DAG.

Run it from the repository root, with Lean on the PATH. As a Bazel test this is //:source_scan_test.
"""

import json, pathlib, re, subprocess, sys

root = pathlib.Path(".")
errors = []

CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")

# Lean 4.36 syntaxes whose interpolated-string argument (`interpolatedStr(term)`) directly follows
# the keyword. Inside such a string, `{...}` is code up to the matching `}`: string literals and
# comments there are lexed as code, so `s!"{"\""}"` and `s!"{"--"}"` cannot desynchronise the
# scan (Issue #36). Every other string literal is plain, where `{` is an ordinary character.
INTERP_PREFIXES = ("s!", "m!", "f!", "println!", "throwError", "dbg_trace",
                   "reportIssue!", "reportDbgIssue!", "reportEMatchIssue!")
# Lean 4.36 syntaxes that take an interpolated string after other arguments, and the parser alias
# that would define new ones. The scan cannot tell which string literal they apply to, so a
# mainline file may not use them (`throwError` / `m!` cover the same messages).
unclassifiable_interp_re = re.compile(
    r"(?<![A-Za-z0-9_'!?.])(throwErrorAt|throwNamedErrorAt|throwNamedError|logNamedErrorAt"
    r"|logNamedError|logNamedWarningAt|logNamedWarning|interpolatedStr)\b"
    r"|(?<![A-Za-z0-9_'!?])(Macro\.trace|trace_goal|trace)\[")

def _is_ident_char(c: str) -> bool:
    return c.isalnum() or c in "_'!?."

def _follows_interp_prefix(out) -> bool:
    # `out` holds the code emitted so far, with comments already removed, so the previous token
    # is found across whitespace and comments (`s! /- c -/ "{x}"` is interpolated too).
    tail = []
    seen = 0
    for chunk in reversed(out):
        tail.append(chunk)
        seen += len(chunk.strip())
        if seen > 24:
            break
    code = "".join(reversed(tail)).rstrip()
    for p in INTERP_PREFIXES:
        if code.endswith(p) and (len(code) == len(p) or not _is_ident_char(code[-len(p) - 1])):
            return True
    return False

def _skip_block_comment(src: str, i: int, out) -> int:
    # `src[i:i+2] == "/-"`; Lean block comments nest. A comment separates tokens, so it is replaced
    # by a space (`id/-c-/sorry` is `id sorry`, not `idsorry`); newlines are kept for line numbers.
    n = len(src)
    depth = 1
    i += 2
    out.append(" ")
    while i < n and depth > 0:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif src.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return i

def _lex_string(src: str, i: int, out, interp: bool) -> int:
    # `src[i] == '"'`. The content is dropped (newlines kept). In an interpolated string, each
    # `{...}` is lexed as code and emitted, so what it contains is scanned like any other code.
    n = len(src)
    out.append('"')
    i += 1
    while i < n:
        c = src[i]
        if c == "\\" and i + 1 < n:
            if src[i + 1] == "\n":
                out.append("\n")
            i += 2
        elif c == '"':
            out.append('"')
            return i + 1
        elif interp and c == "{":
            out.append("{")
            i = _lex_code(src, i + 1, out, in_interp=True)
        else:
            if c == "\n":
                out.append("\n")
            i += 1
    return i

def _lex_code(src: str, i: int, out, in_interp: bool = False) -> int:
    # Lex code from `i`, emitting it with comments and string contents removed. With `in_interp`,
    # stop after the `}` that closes the enclosing interpolation and return the index after it.
    n = len(src)
    depth = 0
    while i < n:
        c = src[i]
        if src.startswith("/-", i):
            i = _skip_block_comment(src, i, out)
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        elif c == "r" and not (i > 0 and _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                raw_end = '"' + ("#" * (j - (i + 1)))
                out.append('""')
                i = j + 1
                while i < n and not src.startswith(raw_end, i):
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
                if i < n:
                    i += len(raw_end)
            else:
                out.append(c)
                i += 1
        elif c == "«":
            # An escaped identifier `«...»` may contain any character but `»`, including quotes,
            # braces and comment markers, none of which is a delimiter there (`def «"» := 1` and
            # `s!"{let «}» := 1; ...}"` are valid Lean). Its word characters are kept, so the regexes
            # still see the words in it; everything else becomes a space. The identifier ends at
            # `»` (`«a»b` is two tokens). Without a closing `»`, `«` is an ordinary character.
            j = src.find("»", i + 1)
            if j < 0:
                out.append(c)
                i += 1
            else:
                body = src[i + 1:j]
                out.append("«" + "".join(ch if (ch.isalnum() or ch in "_.\n") else " " for ch in body) + "»")
                i = j + 1
        elif c == '"':
            i = _lex_string(src, i, out, _follows_interp_prefix(out))
        elif c == "'":
            prev = src[i - 1] if i > 0 else " "
            m = None if _is_ident_char(prev) and prev != "." else CHAR_LIT_RE.match(src, i)
            if m:
                out.append("' '")
                i = m.end()
            else:
                out.append(c)
                i += 1
        elif in_interp and c == "{":
            depth += 1
            out.append(c)
            i += 1
        elif in_interp and c == "}":
            out.append(c)
            i += 1
            if depth == 0:
                return i
            depth -= 1
        else:
            out.append(c)
            i += 1
    return i

def strip_comments_and_strings(src: str) -> str:
    # Remove nested block comments /- ... -/, line comments -- ..., the contents of string
    # literals "..." and raw strings r#"..."#, and character literals such as '"' (which must NOT
    # open a string: before the 2026-11-26 review a quote character literal hid everything up to
    # the next quote from this scan). The code inside an interpolated string's `{...}` is kept.
    out = []
    _lex_code(src, 0, out)
    return "".join(out)

mainline_files = []
for p in [pathlib.Path("Feijoa.lean"), pathlib.Path("Main.lean")]:
    if p.exists():
        mainline_files.append(p)
for p in sorted(pathlib.Path("Feijoa").rglob("*.lean")):
    if "Experiments" in p.parts or p == pathlib.Path("Feijoa/Experiments.lean"):
        continue
    mainline_files.append(p)

# Layer DAG contract (docs/organization.md): allowed imported layers per owning layer.
ALLOWED_LAYER_IMPORTS = {
    "Syntax":   {"Syntax"},
    "Rules":    {"Syntax", "Rules"},
    "Kernel":   {"Syntax", "Rules", "Kernel"},
    "Model":    {"Syntax", "Rules", "Model"},
    "Extract":  {"Syntax", "Rules", "Kernel", "Extract"},
    "Frontend": {"Syntax", "Rules", "Kernel", "Frontend"},
    "CLI":      {"Syntax", "Rules", "Kernel", "Frontend", "Extract", "CLI"},
    "LSP":      {"Syntax", "Rules", "Kernel", "Frontend", "Extract", "CLI", "LSP"},
    "Bridge":   {"Syntax", "Rules", "Kernel", "Model", "Frontend", "Extract", "CLI", "Bridge"},
    # Cost measures and proofs (issue #100): only Feijoa/Audit.lean imports them.
    "Cost":     {"Syntax", "Rules", "Kernel", "Frontend", "Extract", "Cost"},
}
# Single modules that a layer may import besides: the lexer reads numerals with the extracted
# programs' own functions (issue #629), which import nothing.
ALLOWED_MODULE_IMPORTS = {
    "Frontend": {"Feijoa.Extract.Runtime", "Feijoa.Extract.Codec"},
}
# One proof of the extractor needs a theorem of the model: `Empty` has no closed element (`Model.consistency`), so
# code that takes one never runs (ADR-35).
EXTRA_IMPORTS = {pathlib.Path("Feijoa/Extract/Residualize/Sound.lean"): {"Feijoa.Model.Soundness"}}
# Roots that build the `feijoa` binary must never pull in the cost proofs.
NO_COST_ROOTS = {pathlib.Path("Feijoa.lean"), pathlib.Path("Main.lean")}

def file_layer(p: pathlib.Path):
    parts = p.parts
    if len(parts) >= 2 and parts[0] == "Feijoa":
        stem = parts[1][:-5] if parts[1].endswith(".lean") else parts[1]
        if stem in ALLOWED_LAYER_IMPORTS:
            return stem
    return None

banned_re = re.compile(
    r'\b(sorry|admit|axiom|partial|unsafe|native_decide|implemented_by|extern|csimp|opaque'
    r'|ofReduceBool|trustCompiler|lcProof|unsafeCast|bv_decide)\b')
# Compiler-trusting or kernel-skipping forms that are not single keywords.
banned_form_res = [
    (re.compile(r'\+\s*native\b'), "'+native' (compiler-trusting decision procedure)"),
    (re.compile(r'\bskipKernelTC\b'), "'debug.skipKernelTC' (skips the kernel)"),
]
# Only resource options may be set in mainline files.
ALLOWED_OPTIONS = {"maxHeartbeats", "maxRecDepth"}
set_option_re = re.compile(r'\bset_option\s+([A-Za-z0-9_.]+)')
# Second net, independent of the stripper: attribute syntax for a runtime replacement is rejected
# even inside a comment or string, so a future stripper bug cannot hide one. Prose may still name
# the keywords; only the `@[...]` form is matched.
raw_escape_re = re.compile(r'@\[[^\]\n]*\b(implemented_by|extern|csimp)\b')

# Imports are read by Lean's own header parser (`lean --deps-json`, the one the build uses for the
# import graph), not by a regex: before issue #332 a line regex saw only the first of
# `import A import B` and none of a `module` file's `public import`, `meta import` or
# `import all`. All files go to one `lean` call; a file Lean cannot read fails the gate.
IMPORTS = {}
def load_imports(paths):
    todo = sorted({p for p in paths if p not in IMPORTS})
    for k in range(0, len(todo), 256):
        chunk = todo[k:k + 256]
        r = subprocess.run(["lean", "--deps-json", *map(str, chunk)], capture_output=True, text=True)
        try:
            results = json.loads(r.stdout)["imports"] if r.returncode == 0 else None
        except (ValueError, KeyError, TypeError):
            results = None
        if results is None or len(results) != len(chunk):
            print(f"HYGIENE / DAG SCAN FAILED: lean --deps-json did not report the imports of {len(chunk)} "
                  f"file(s) (exit {r.returncode}):\n{r.stdout}{r.stderr}", file=sys.stderr)
            sys.exit(1)
        for p, res in zip(chunk, results):
            header = res.get("result") or {}
            if res.get("errors") or "imports" not in header:
                errors.append(f"{p}: lean --deps-json could not read the import header: {res.get('errors')}")
            IMPORTS[p] = [i["module"] for i in header.get("imports", [])]
def imports_of(p: pathlib.Path):
    load_imports([p])
    return IMPORTS[p]
load_imports(mainline_files + [r for r in NO_COST_ROOTS if r.exists()])

# The binary's import graph (from Feijoa.lean and Main.lean, through any module) must not reach the
# cost proofs (issue #100), however indirectly.
def module_file(mod: str):
    p = pathlib.Path(*mod.split(".")).with_suffix(".lean")
    return p if p.exists() else None
for root in sorted(NO_COST_ROOTS):
    if not root.exists():
        continue
    seen, stack = set(), [(root, [str(root)])]
    while stack:
        f, path = stack.pop()
        if f in seen:
            continue
        seen.add(f)
        for imp in imports_of(f):
            # CountSteps makes the counts, and imports Lean's elaborator.
            if imp in ("Feijoa.Cost", "CountSteps") or imp.startswith("Feijoa.Cost."):
                errors.append(f"{root}: imports {imp} (via {' -> '.join(path)}); the cost proofs are for Feijoa/Audit.lean only")
            elif root.name == "Main.lean" and (imp == "Feijoa.Model" or imp.startswith("Feijoa.Model.")):
                errors.append(f"{root}: imports {imp} (via {' -> '.join(path)}); the program must not contain the model")
            elif imp.startswith("Feijoa") or imp == "Main":
                nf = module_file(imp)
                if nf is not None:
                    stack.append((nf, path + [imp]))

for lf in mainline_files:
    raw = lf.read_text()
    cleaned = strip_comments_and_strings(raw)
    owner_layer = file_layer(lf)
    for imp in imports_of(lf):
        if imp == "Feijoa.Experiments" or imp.startswith("Feijoa.Experiments."):
            errors.append(f"{lf}: mainline module imports {imp}")
        if owner_layer is not None and imp.startswith("Feijoa."):
            target_layer = imp.split(".")[1]
            if (target_layer not in ALLOWED_LAYER_IMPORTS[owner_layer]
                    and imp not in ALLOWED_MODULE_IMPORTS.get(owner_layer, ())
                    and imp not in EXTRA_IMPORTS.get(lf, ())):
                errors.append(
                    f"{lf}: layer DAG violation ({owner_layer} cannot import {imp}; allowed: {sorted(ALLOWED_LAYER_IMPORTS[owner_layer])})"
                )
        elif owner_layer is not None and imp == "Feijoa":
            errors.append(f"{lf}: layer DAG violation ({owner_layer} cannot import root Feijoa)")
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        for m in banned_re.finditer(line):
            errors.append(f"{lf}:{lineno}: forbidden keyword '{m.group(1)}'")
        for form_re, label in banned_form_res:
            if form_re.search(line):
                errors.append(f"{lf}:{lineno}: forbidden form {label}")
        for m in set_option_re.finditer(line):
            if m.group(1) not in ALLOWED_OPTIONS:
                errors.append(f"{lf}:{lineno}: option '{m.group(1)}' is not in the mainline allowlist")
        for m in unclassifiable_interp_re.finditer(line):
            errors.append(
                f"{lf}:{lineno}: forbidden form '{m.group(1) or m.group(2)}' (takes an interpolated "
                "string the hygiene scan cannot locate; use throwError or s!/m!)")
    for lineno, line in enumerate(raw.splitlines(), 1):
        m = raw_escape_re.search(line)
        if m:
            errors.append(f"{lf}:{lineno}: escape hatch in raw text '{m.group(0).strip()}'")

if errors:
    print("HYGIENE / DAG SCAN FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

print(f"    OK: Scanned {len(mainline_files)} mainline Lean files (0 hygiene/DAG violations)")

#!/usr/bin/env python3
"""Make small wrong edits to the library's definitions and see which ones no check notices.

    python3 weaken_definitions.py list LIB CORE [RESULTS]   # the possible edits, as JSON lines
    python3 weaken_definitions.py run LIB FEIJOA EDITS OUT CAP JOBS   # until CAP edits of each definition are valid
    python3 weaken_definitions.py unproved CORE     # definitions that no declaration establishes

With RESULTS, a file such as weaken_definitions_results.tsv, only the definitions in it are listed.
LIB is a copy of lib/, CORE what `feijoa check --emit-core-dir` printed for it. An edit changes one place in
the body of one definition that at least one theorem rests on. No proof is changed. Each edit gets one verdict:
  invalid   the edited definition itself is not accepted, so nobody could merge it
  noticed   a later declaration of the library is not accepted
  timeout   one of the checks takes over 150 s; the whole library takes about 45 s
  unnoticed the whole library is accepted
"""
import concurrent.futures
import json
import pathlib
import queue
import random
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from compare_core import Core

TOP = re.compile(r"^(\s*)(def|structure)\s+([A-Za-z0-9_]+)")
START = re.compile(r"^\s*(def|opaque|theorem|axiom|structure|section|end|variable|universe|include|import|instance)\b|^\s*--")
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
SWAPS = [("isProp", "isSet"), ("isSet", "isProp"), ("isContr", "isProp"), ("isProp", "isContr"),
         ("lt", "leq"), ("leq", "lt"), ("true", "false"), ("false", "true"), ("inl", "inr"), ("inr", "inl"),
         ("fst", "snd"), ("snd", "fst"), ("lower", "upper"), ("upper", "lower"), ("lt_Q", "le_Q"), ("le_Q", "lt_Q"),
         ("zero", "1"), ("Empty", "Unit"), ("Sum", "Prod"), ("orb", "andb"), ("andb", "orb")]


def blocks(lines):
    """(name, first line, line after the last) of each `def` and `structure`."""
    i = 0
    while i < len(lines):
        m = TOP.match(lines[i])
        if not m:
            i += 1
            continue
        j = i + 1
        if m[2] == "structure":
            while lines[j].strip() != "end":
                j += 1
            j += 1
        else:
            # A declaration or a comment that is not indented further than the `def` ends it.
            while j < len(lines) and lines[j].strip() and not (
                    START.match(lines[j]) and len(lines[j]) - len(lines[j].lstrip()) <= len(m[1])):
                j += 1
        yield m[2], m[3], i, j
        i = j


def body_start(kind, text):
    if kind == "structure":
        return re.search(r"\bwhere\b", text).end()
    depth = 0
    for k, c in enumerate(text):
        depth += (c in "([{") - (c in ")]}")
        if depth == 0 and text.startswith(":=", k):
            return k + 2
    return None


def segments(text, a, b):
    """The parts of text[a:b] between top-level arrows."""
    out, depth, s = [], 0, a
    for i in range(a, b):
        depth += (text[i] in "([{") - (text[i] in ")]}")
        if depth == 0 and text.startswith("->", i):
            out.append((s, i))
            s = i + 2
    return out + [(s, b)]


def edits(kind, text):
    """(operator, new text) for each edit of the block's body."""
    b = body_start(kind, text)
    if b is None:
        return
    # Another variable of the same declared type.
    groups = [g.split() for g in re.findall(r"[({]([A-Za-z_][A-Za-z0-9_ ]*?)\s*:[^=]", text)]
    typed = {}
    for m in re.finditer(r"[({]([A-Za-z_][A-Za-z0-9_ ]*?)\s*:\s*([^(){}]*?)[)}]", text):
        for v in m[1].split():
            typed.setdefault(m[2].strip(), []).append(v)
    peers = {}
    for g in groups + list(typed.values()):
        for v in g:
            peers.setdefault(v, set()).update(set(g) - {v})
    for m in WORD.finditer(text, b):
        if text[m.end():m.end() + 1] == ":" or re.match(r"[A-Za-z0-9_ ]*:[^=]", text[m.end():]) and re.search(r"[({][A-Za-z0-9_ ]*$", text[:m.start()]):
            continue
        if text[m.start() - 1] == ".":
            continue
        for w in sorted(peers.get(m[0], ())):
            yield "variable", text[:m.start()] + w + text[m.end():]
        for old, new in SWAPS:
            if m[0] == old:
                yield f"{old} to {new}", text[:m.start()] + new + text[m.end():]
        if m[0] in ("Trunc", "cTrunc"):
            yield "drop Trunc", text[:m.start()] + text[m.end():]
    # A hypothesis less, in a field or a body that is a chain of arrows.
    if kind == "structure":
        spans, k = [], b
        while True:
            m = re.compile(r"\s*(?:end\b|[A-Za-z0-9_]+\s*:)").match(text, k)
            if not m or m[0].strip() == "end":
                break
            depth, i = 0, m.end()
            while not (depth == 0 and (text[i] == ";" or re.match(r"\nend\b|\n\s*end\b", text[i:]))):
                depth += (text[i] in "([{") - (text[i] in ")]}")
                i += 1
            spans.append((m.end(), i))
            k = i + 1
    else:
        spans = [(b, len(text))]
    for s, e in spans:
        parts = segments(text, s, e)
        for x, y in parts[:-1]:
            if not re.match(r"\s*(c?Pi)\b", text[x:y]) and "=>" not in text[x:y] and "fun" not in text[x:y] and "match" not in text[x:y]:
                yield "drop hypothesis", text[:x] + " " + text[y + 2:].lstrip()
        if kind == "structure":
            yield "field says nothing", text[:s] + " Unit" + text[e:]
    # The bodies of two branches exchanged.
    arms = [m for m in re.finditer(r"^(\s*)\| [^\n]*? => ([^\n]*)$", text, re.M)]
    for p, q in zip(arms, arms[1:]):
        if p[1] == q[1] and p[2] != q[2]:
            yield "exchange branches", text[:p.start(2)] + q[2] + text[p.end(2):q.start(2)] + p[2] + text[q.end(2):]


def own(core, d):
    """The constructor and the projections of `d`, if it is a structure. The constructor's binders name the fields."""
    fields = re.findall(r"\(([A-Za-z_][A-Za-z0-9_]*) :", core.statement.get(f"{d}_mk", ""))
    return {f"{d}_{field}" for field in ["mk", *fields]} if fields else set()


def never_established(core_dir):
    """Definitions of a type under a theorem, for which no other declaration gives an element."""
    core = Core(core_dir)
    under, given = {}, {}
    for name in core.kind:
        if core.kind[name] == "theorem":
            for d in core.rests_on[name]:
                under.setdefault(d, set()).add(name)
        for d in core._names(name, result_type(core.statement[name])):
            # Any mention of the definition in a result type counts as establishing it, except in the
            # constructor and the projections that Feijoa makes for a structure.
            if name != d and name not in own(core, d):
                given.setdefault(d, set()).add(name)
    types = [d for d in under if re.match(r"\(?U\b", result_type(core.statement[d])) and core.kind[d] == "def"]
    found = sorted(d for d in types if d not in given)
    print(f"definitions of a type under a theorem: {len(types)}, never the result of another declaration: {len(found)}")
    for d in found:
        print(f"  {d}: {len(under[d])} theorems")


def result_type(statement):
    text = statement.split(" : ", 1)[1]
    start, end = segments(text, 0, len(text))[-1]
    return text[start:end].strip()


def listing(lib, core_dir, results=None):
    only = results and {line.split("\t")[1] for line in open(results, encoding="utf-8")}
    core = Core(core_dir)
    under = {}
    for t, k in core.kind.items():
        if k == "theorem":
            for d in core.rests_on[t]:
                under.setdefault(d, set()).add(t)
    n = 0
    for path in sorted(pathlib.Path(lib).rglob("*.fj")):
        rel = path.relative_to(lib)
        if rel.parts[0] == "statements" or rel.name == "Lib.fj":
            continue
        module = ".".join(rel.with_suffix("").parts)
        lines = path.read_text(encoding="utf-8").split("\n")
        for kind, name, i, j in blocks(lines):
            full = f"{module}.{name}"
            theorems = len(under.get(full, ()))
            if not theorems or full not in core.kind:
                continue
            result = result_type(core.statement[full])
            group = "type" if re.match(r"\(?U\b", result) else "value"
            text, seen = "\n".join(lines[i:j]), set()
            for op, new in edits(kind, text):
                if new not in seen and new != text:
                    seen.add(new)
                    if only and full not in only:
                        n += 1   # an edit keeps its number
                        continue
                    print(json.dumps(dict(id=n, file=str(rel), module=module, name=name, kind=kind, group=group,
                                          result=result[:80], theorems=theorems, op=op, first=i, last=j, new=new)))
                    n += 1


def check(feijoa, root, path):
    try:
        r = subprocess.run([feijoa, "check", "--root", str(root), str(path)], capture_output=True, text=True, timeout=150)
    except subprocess.TimeoutExpired:
        return False, "timeout"   # reported apart from the edits that the library rejects
    return r.returncode == 0, "" if r.returncode == 0 else ((r.stderr or r.stdout).strip().splitlines() or ["?"])[0][:300]


class Worker:
    """A private copy of the library, in which one file at a time is changed."""

    def __init__(self, lib, feijoa):
        self.lib, self.feijoa = pathlib.Path(lib).resolve(), feijoa
        self.root = pathlib.Path(tempfile.mkdtemp(prefix="mutate-")) / "lib"
        # Older versions of the library have generated files in lib/statements/.
        shutil.copytree(self.lib, self.root, ignore=shutil.ignore_patterns("statements"))
        self.tail = {}

    def dependents(self, module):
        imports = {}
        for f in self.root.rglob("*.fj"):
            m = ".".join(f.relative_to(self.root).with_suffix("").parts)
            imports[m] = re.findall(r"^import (?:qualified )?([A-Za-z0-9_.]+)", f.read_text(encoding="utf-8"), re.M)
        found, grew = {module}, True
        while grew:
            more = {m for m, i in imports.items() if m not in found and found & set(i)}
            found |= more
            grew = bool(more)
        return sorted(found - {module, "Lib"})

    def run(self, e):
        path = self.root / e["file"]
        lines = (self.lib / e["file"]).read_text(encoding="utf-8").split("\n")
        before, after, block = lines[:e["first"]], lines[e["last"]:], e["new"].split("\n")
        key = (e["file"], e["last"])
        try:
            if key not in self.tail:   # the `end`s that close the sections open at this point
                for k in range(4):
                    path.write_text("\n".join(lines[:e["last"]] + ["end"] * k) + "\n", encoding="utf-8")
                    if check(self.feijoa, self.root, path)[0]:
                        break
                else:
                    return "skipped", "the module does not check up to this definition"
                self.tail[key] = ["end"] * k
            path.write_text("\n".join(before + block + self.tail[key]) + "\n", encoding="utf-8")
            ok, why = check(self.feijoa, self.root, path)
            if not ok:
                return "timeout" if why == "timeout" else "invalid", why
            path.write_text("\n".join(before + block + after), encoding="utf-8")
            ok, why = check(self.feijoa, self.root, path)
            if not ok:
                return "timeout" if why == "timeout" else "noticed", why
            users = self.dependents(e["module"])
            if users:
                every = self.root.parent / "Every.fj"
                every.write_text("module Every\n" + "".join(f"import {m}\n" for m in users), encoding="utf-8")
                ok, why = check(self.feijoa, self.root, every)
                if not ok:
                    return "timeout" if why == "timeout" else "noticed", why
            return "unnoticed", ""
        finally:
            shutil.copyfile(self.lib / e["file"], path)


def order(edits, seed):
    """The edits of one definition in random order, a different operator each time while there is one."""
    rng, by_op = random.Random(seed), {}
    for e in edits:
        by_op.setdefault(e["op"], []).append(e)
    for es in by_op.values():
        rng.shuffle(es)
    ops = sorted(by_op)
    rng.shuffle(ops)
    while any(by_op.values()):
        for op in ops:
            if by_op[op]:
                yield by_op[op].pop()


def run(lib, feijoa, edits_file, out, cap, jobs):
    """Try the edits of each definition until CAP of them are valid, or 4 * CAP have been tried."""
    done, groups = set(), {}
    if pathlib.Path(out).exists():
        done = {(e["module"], e["name"]) for e in map(json.loads, open(out, encoding="utf-8"))}
    for e in map(json.loads, open(edits_file, encoding="utf-8")):
        if (e["module"], e["name"]) not in done:
            groups.setdefault((e["module"], e["name"]), []).append(e)
    ok, why = check(feijoa, lib, pathlib.Path(lib) / "Lib.fj")
    if not ok:
        sys.exit(f"the unedited library does not check: {why}")
    workers = queue.Queue()
    for _ in range(jobs):
        workers.put(Worker(lib, feijoa))

    def definition(key):
        w, results, valid = workers.get(), [], 0
        try:
            for e in order(groups[key], f"{key}"):
                if valid == cap or len(results) == 4 * cap:
                    break
                verdict, why = w.run(e)
                valid += verdict in ("noticed", "unnoticed")
                results.append(dict(e, verdict=verdict, why=why))
        finally:
            workers.put(w)
        return results

    try:
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool, open(out, "a", encoding="utf-8") as f:
            for future in concurrent.futures.as_completed([pool.submit(definition, k) for k in groups]):
                for result in future.result():
                    f.write(json.dumps(result) + "\n")
                f.flush()
    finally:
        while not workers.empty():
            shutil.rmtree(workers.get().root.parent)


if __name__ == "__main__":
    if len(sys.argv) in (4, 5) and sys.argv[1] == "list":
        listing(*sys.argv[2:])
    elif len(sys.argv) == 8 and sys.argv[1] == "run":
        run(*sys.argv[2:6], int(sys.argv[6]), int(sys.argv[7]))
    elif len(sys.argv) == 3 and sys.argv[1] == "unproved":
        never_established(sys.argv[2])
    else:
        sys.exit(__doc__)

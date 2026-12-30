"""Where does Feijoa say that a small mistake is?

Makes one mistake at a time in the declarations of some library files, checks each result with each
given program, and counts how often the error is on the line of the mistake.

    mistakes.py LIB PER_FILE PROGRAM...

LIB is the directory `lib/`. The mistakes are the same in each run, because the seed is fixed.
"""

import collections
import json
import os
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

SEED = 108
FILES = [
    "Foundations/Equiv",
    "Foundations/Integers",
    "Foundations/Logic",
    "Foundations/Naturals",
    "Foundations/Truncation",
    "Hierarchy/Group",
    "Hierarchy/Ring",
    "Numbers/NatArithmetic",
]
TOKEN = re.compile(r"[A-Za-z_][\w.]*|\d+|:=|=>|->|\S")
WORD = re.compile(r"[A-Za-z_][\w.]*$")
KEYWORDS = re.compile(
    r"(fun|let|in|match|with|end|return|by|def|theorem|opaque|include|variable|section"
    r"|universe|hcom|coe|com|split|fst|snd|succ|inl|inr|cons|U|El|Path|PathP|refl|i|j|k)$"
)


def body_tokens(lines):
    """(line, column, token, first line of the declaration) for each token of each body."""
    start, in_body = None, False
    for n, line in enumerate(lines):
        if re.match(r"\s*(def|theorem|opaque|instance def) ", line):
            start, in_body = n, False
        elif re.match(
            r"\s*(section|end|variable|include|universe|structure|/-|--)", line
        ):
            start = None
        if start is None:
            continue
        for m in TOKEN.finditer(line.split("--")[0]):
            if in_body:
                yield n, m.start(), m.group(), start
            in_body = in_body or m.group() == ":="


def mistakes(lib, path):
    """Copies of the file with one mistake each: (line of the mistake, of its declaration, text)."""
    with open(f"{lib}/{path}.fj") as f:
        lines = f.read().split("\n")
    lines[next(n for n, x in enumerate(lines) if x.startswith("module "))] = (
        "module Mut"
    )
    tokens = list(body_tokens(lines))
    while True:
        at = random.randrange(1, len(tokens) - 1)
        n, c, t, start = tokens[at]
        before = tokens[at - 1][2]
        n2, c2, t2, _ = tokens[at + 1]
        if not WORD.match(t) or KEYWORDS.match(t):
            continue
        head, tail = lines[n][:c], lines[n][c + len(t) :]
        kind = random.choice(["unknown name", "left out", "wrong argument", "swapped"])
        if kind == "unknown name":
            new = head + "zzz" + tail
        elif kind == "swapped":
            if n2 != n or not WORD.match(t2) or KEYWORDS.match(t2) or t == t2:
                continue
            new = head + t2 + lines[n][c + len(t) : c2] + t + lines[n][c2 + len(t2) :]
        elif not (WORD.match(before) or before == ")"):
            continue  # not an argument
        else:
            new = head + ("" if kind == "left out" else "tt") + tail
        yield n + 1, start + 1, "\n".join(lines[:n] + [new] + lines[n + 1 :])


def check(program, lib, text):
    with tempfile.TemporaryDirectory() as d:
        with open(f"{d}/Mut.fj", "w") as f:
            f.write(text)
        args = [program, "check", "--json", "--root", lib, "--root", d, f"{d}/Mut.fj"]
        r = subprocess.run(
            args, capture_output=True, text=True, timeout=60, check=False
        )
        return json.loads((r.stdout or r.stderr).strip().split("\n")[-1])


def place(result, line, start):
    if result["status"] == "ok":
        return "accepted"
    at = result.get("span", {}).get("line", 0)
    if at == line:
        return "line of the mistake" if line != start else "the declaration is one line"
    return "first line of the declaration" if at == start else "another line"


def main():
    lib, per_file, programs = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
    random.seed(SEED)
    cases = []
    for path in FILES:
        found = mistakes(lib, path)
        cases += [next(found) for _ in range(per_file)]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(
            pool.map(lambda c: [check(p, lib, c[2]) for p in programs], cases)
        )
    print(f"{len(cases)} mistakes")
    for i, program in enumerate(programs):
        rows = collections.defaultdict(collections.Counter)
        for (line, start, _), rs in zip(cases, results):
            stage = rs[i].get("stage", "") if rs[i]["status"] != "ok" else "none"
            rows[stage][place(rs[i], line, start)] += 1
        print(program)
        for stage, counts in sorted(rows.items()):
            print(
                f"  {stage}: "
                + ", ".join(f"{k} {v}" for k, v in sorted(counts.items()))
            )
    differ = sum(len({r.get("code") for r in rs}) > 1 for rs in results)
    print(f"mistakes for which the programs give different codes: {differ}")


if __name__ == "__main__":
    main()

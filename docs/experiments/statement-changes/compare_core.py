#!/usr/bin/env python3
"""Compare what the theorems of two versions say (docs/design/statement-changes.md).

    python3 compare_core.py BASE_CORE HEAD_CORE    # what changed between two versions
    python3 compare_core.py CORE                   # how many definitions the theorems rest on

Each argument is a directory that `feijoa check --emit-core-dir` wrote. This is a measurement script,
not a gate. It reads the printed core as text: a name stands for the declaration of its own module,
or else for every imported declaration of that name, so it can list a theorem too many. A name that
stands for another declaration than before counts as a change, although the printed text is the same.
"""
import collections
import pathlib
import re
import statistics
import sys

HEAD = re.compile(r"(def|opaque|theorem|axiom)\s+([A-Za-z0-9_]+)(\.\{[^}]*\})?\s*:\s*(.*)$")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")


class Core:
    def __init__(self, directory):
        self.kind, self.statement, self.body = {}, {}, {}
        imports = {}
        root = pathlib.Path(directory)
        for path in sorted(root.rglob("*.fj")):
            module = ".".join(path.relative_to(root).with_suffix("").parts)
            imports[module] = []
            name = None
            for line in path.read_text(encoding="utf-8").splitlines():
                head = HEAD.match(line)
                if line.startswith("import "):
                    imports[module].append(line.split()[1])
                elif head:
                    name = f"{module}.{head[2]}"
                    self.kind[name] = head[1]
                    self.statement[name] = (head[3] or "") + " : " + head[4].removesuffix(":=").rstrip()
                    self.body[name] = ""
                elif line and not line[0].isspace() and not line.startswith("module "):
                    # A declaration that is not understood must not be left out of the comparison unnoticed.
                    sys.exit(f"{path}: unrecognised line: {line[:80]}")
                elif name and line.strip():
                    self.body[name] += line + "\n"
        if not self.kind:
            sys.exit(f"{directory}: no declarations found")
        self._visible = {m: self._reach([m], lambda x: imports.get(x, [])) for m in imports}
        self._by_short = collections.defaultdict(list)
        for name in self.kind:
            self._by_short[name.rsplit(".", 1)[1]].append(name)
        self.in_statement = in_statement = {n: self._names(n, self.statement[n]) for n in self.kind}
        self.in_body = in_body = {n: set() if k == "theorem" else self._names(n, self.body[n]) for n, k in self.kind.items()}
        # What a statement rests on: the names in it, and the names in their statements and,
        # except for theorems, in their bodies.
        self.rests_on = {
            n: self._reach(in_statement[n], lambda x: in_statement[x] | in_body[x]) for n in self.kind}

    @staticmethod
    def _reach(start, following):
        seen, todo = set(), list(start)
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(following(x))
        return seen

    def _names(self, user, text):
        module, found = user.rsplit(".", 1)[0], set()
        for token in set(NAME.findall(text)):
            if token in self.kind:
                found.add(token)
            elif f"{module}.{token}" in self.kind:
                found.add(f"{module}.{token}")
            else:
                found.update(n for n in self._by_short.get(token, ()) if n.rsplit(".", 1)[0] in self._visible[module])
        return found


def show(title, names):
    print(f"{title}: {len(names)}")
    for name in sorted(names):
        print(f"  {name}")


def compare(base, head):
    both = base.kind.keys() & head.kind.keys()

    def differs(n, *parts):
        return any(getattr(base, part)[n] != getattr(head, part)[n] for part in parts)

    statement = {n for n in both if differs(n, "kind", "statement", "in_statement")}
    body = {n for n in both if head.kind[n] != "theorem" and differs(n, "body", "in_body")}
    print(f"declarations: {len(base.kind)} before, {len(head.kind)} after")
    show("removed", base.kind.keys() - head.kind.keys())
    show("added", head.kind.keys() - base.kind.keys())
    show("statement or kind changed", statement)
    show("definition body changed", body)
    indirect = {n: head.rests_on[n] & (statement | body) - {n} for n in both - statement}
    # Many proved results of the library are `def`s, so both kinds are listed.
    for title, theorems in (("theorem", True), ("definition", False)):
        rows = {n: why for n, why in indirect.items() if why and (head.kind[n] == "theorem") == theorems}
        print(f"{title} with the same statement, which rests on a changed declaration: {len(rows)}")
        for name, why in sorted(rows.items()):
            print(f"  {name} (through {', '.join(sorted(why))})")


def count(core):
    theorems = [n for n, k in core.kind.items() if k == "theorem"]
    under = collections.Counter(d for t in theorems for d in core.rests_on[t] if core.kind[d] != "theorem")
    per_theorem = [sum(core.kind[d] != "theorem" for d in core.rests_on[t]) for t in theorems]
    print(f"theorems: {len(theorems)}, definitions: {len(core.kind) - len(theorems)}")
    print(f"definitions under a theorem: median {statistics.median(per_theorem)}, most {max(per_theorem)}")
    print(f"definitions under at least one theorem: {len(under)}")
    for name, n in under.most_common(5):
        print(f"  {name}: {n} theorems")


if __name__ == "__main__":
    versions = [Core(d) for d in sys.argv[1:]]
    if len(versions) == 1:
        count(versions[0])
    elif len(versions) == 2:
        compare(*versions)
    else:
        sys.exit(__doc__)

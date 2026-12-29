#!/usr/bin/env python3
"""Sizes of the parts of Feijoa, and what each candidate for deletion would free.

Behind the numbers in docs/design/how-it-works.md. Usage, from the repository root, after
`Dump.lean` has written deps.tsv: python3 docs/experiments/design-review/measure.py deps.tsv
"""
import collections
import re
import sys

TSV = sys.argv[1]
CONST = {}  # name -> (module, kind, (first line, last line) or None, names it mentions)
for row in open(TSV, encoding="utf8"):
    p = row.rstrip("\n").split("\t")
    deps = p[5].split(" ") if len(p) > 5 and p[5] else []
    CONST[p[0]] = (p[1], p[2], (int(p[3]), int(p[4])) if p[3] else None, deps)


def source(module):
    return open(module.replace(".", "/") + ".lean", encoding="utf8").read()


# Lean compiles a `mutual` block as one, so reaching one member reaches all of them.
BLOCK, MEMBERS = {}, collections.defaultdict(list)
for module in {c[0] for c in CONST.values()}:
    start, blocks = None, []
    for i, line in enumerate(source(module).split("\n"), 1):
        if re.match(r"mutual\b", line):
            start = i
        elif start and re.match(r"end\s*(--.*)?$", line):
            blocks.append((start, i))
            start = None
    for name, (m, _, rng, _) in CONST.items():
        if blocks and m == module and rng:
            for a, b in blocks:
                if a <= rng[0] <= b:
                    BLOCK[name] = (m, a)
                    MEMBERS[m, a].append(name)


def reach(roots, skip=lambda n: False):
    seen, todo = set(), [r for r in roots if not skip(r)]
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo += [d for d in CONST[x][3] + MEMBERS.get(BLOCK.get(x), [])
                     if d in CONST and d not in seen and not skip(d)]
    return seen


def lines(names):
    """The source lines that the declarations cover, per module."""
    out = collections.defaultdict(set)
    for n in names:
        m, _, rng, _ = CONST[n]
        if rng:
            out[m].update(range(rng[0], rng[1] + 1))
    return out


def count(by_module):
    return sum(map(len, by_module.values()))


def lost(gone, live):
    keep = lines(live)
    return sum(len(s - keep.get(m, set())) for m, s in lines(gone).items())


def part(module):
    p = module.split(".")
    if p[:2] == ["Feijoa", "Frontend"]:
        if p[2:3] in (["Surface"], ["ObjectFile"]):
            return "Frontend/" + p[2]
        return "Frontend/Resolve/Link" if p[2:4] == ["Resolve", "Link"] else "Frontend (core)"
    return p[1] if len(p) > 1 else p[0]


# Names that Audit.lean mentions: a constant written there, in full or without `Feijoa.` and an
# opened namespace, is pinned.
audit = source("Feijoa.Audit")
words = set(re.findall(r"[^\s()\[\]{},:;`⟨⟩@]+", audit))
opened = ["", "Feijoa."] + ["Feijoa.%s." % x for x in (
    "Model", "Frontend", "Frontend.Surface", "Kernel", "Extract", "LSP", "CLI", "Rules")]
PINNED = [n for n in CONST if any(n.startswith(o) and n[len(o):] in words for o in opened)]
RUNS = reach([n for n in CONST if CONST[n][0] == "Main"], skip=lambda n: CONST[n][1] == "thm")
LIVE = RUNS | reach(PINNED)

print("Lines of declarations, and of those, lines that run")
every, runs = collections.Counter(), collections.Counter()
for m, s in lines(CONST).items():
    every[part(m)] += len(s)
for m, s in lines(RUNS).items():
    runs[part(m)] += len(s)
for k in sorted(every):
    print(f"  {k:24} {every[k]:7} {runs[k]:7}")
print(f"  {'total':24} {sum(every.values()):7} {sum(runs.values()):7}")
print("Reached by neither the binary nor a pinned theorem:", lost(set(CONST) - LIVE, LIVE))


print("Lines behind each guarantee")
for theorem in ("checkSig_sound", "checkSurfaceFiles_sound", "Model.consistency",
                "extractSurfaceFromFiles_semantic_adequacy", "handleRawMessage_checkedOk_sound",
                "joinFiles_sound"):
    print(f"  {theorem:42} {count(lines(reach([n for n in PINNED if n.endswith('.' + theorem)]))):7}")
print("Lines that run in the surface front end, per part")
surface = collections.Counter()
for m, s in lines(RUNS).items():
    if m.startswith("Feijoa.Frontend.Surface."):
        surface[m.split(".")[3]] += len(s)
for k, v in surface.most_common():
    print(f"  {k:24} {v:7}")


def within(*modules):
    pre = ["Feijoa." + m for m in modules]
    return lambda n: any(CONST[n][0] == p or CONST[n][0].startswith(p + ".") for p in pre)


def named(*parts):
    return lambda n: any(p in n.split(".")[-1] for p in parts)


ELAB = ["Frontend.Surface.ElabIR." + x for x in ("Sound", "HintSound", "EmitSound", "Mono")]
print("Freed when these theorems are no longer pinned")
for label, pred in {
    "ElabIR proofs": within(*ELAB),
    "Cost": within("Cost"),
    "Cubical": within("Cubical"),
    "Model/Presheaf": within("Model.Presheaf"),
    "those four": within("Cost", "Cubical", "Model.Presheaf", *ELAB),
    "kernel completeness": within("Kernel.Complete", "Kernel.Conv.CodeComplete", "Kernel.Eval.LitComplete"),
    "server completeness": named(
        "checkDeclsIncremental_complete", "checkSurfaceCharModules_coldPath",
        "analyzeDocument_checkedOk_complete_cold", "checkDeclsIncremental_warm_complete",
        "respan", "eraseSpans"),
    "Binding": within("Frontend.Surface.Binding"),
    "Binding, HintSound, EmitSound": within("Frontend.Surface.Binding", ELAB[1], ELAB[2]),
    "separate checks": within("Rules.Link", "Frontend.Resolve.Link", "CLI.Join", "CLI.CheckModule"),
    "Bridge": within("Bridge"),
    "Model and Bridge": within("Model", "Bridge"),
}.items():
    live = RUNS | reach([p for p in PINNED if not pred(p)])
    print(f"  {label:32} {lost(LIVE - live, live):7}")

print("Lines of declarations named after a type former, and of those, lines that run")
for label, pattern in {
    "Quot": r"[Qq]uot(?!e)",
    "Pushout": r"[Pp]ushout|glueP|inlP|inrP",
    "Glue": r"[Gg]lue(?!P)",
    "Trunc": r"[Tt]runc(?!ate)|squash",
    "Id": r"(?<![a-zA-Z])(id|Id)(Rec|In|Per|_inj|_)|coeId|cId|com_id|reflId|IdRel|IdExp|\bid\b",
    "Susp": r"[Ss]usp|merid",
    "Circle": r"[Ss]1(?![0-9])|[Cc]ircle|loopZero",
    "List": r"[Ll]istRec|cList|ListPer|com_list|\blist\b",
}.items():
    names = [n for n in CONST if n.startswith("Feijoa.") and re.search(pattern, n.split(".", 1)[1])]
    print(f"  {label:10} {count(lines(names)):6} {count(lines(set(names) & RUNS)):5}")

print("Freed with extraction, and every pinned theorem that uses it")
users = collections.defaultdict(list)
for n, c in CONST.items():
    for d in c[3]:
        users[d].append(n)
extraction = {n for n in CONST if within("Extract", "CLI.Extract", "Bridge")(n)}
using, todo = set(extraction), list(extraction)
while todo:
    for u in users[todo.pop()]:
        if u not in using:
            using.add(u)
            todo.append(u)
main = [n for n in CONST if CONST[n][0] == "Main"]
live = (reach(main, skip=lambda n: CONST[n][1] == "thm" or n in extraction)
        | reach([p for p in PINNED if p not in using]))
print(f"  {'all':10} {lost(LIVE - live, live):7}\n  {'runs':10} {lost(RUNS - live, live):7}")

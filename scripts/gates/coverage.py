"""Checks the map in docs/design/proof-coverage.md. //:proof_coverage_test runs it.

Every module that `feijoa` imports belongs to a part. Each part answers the three questions. The theorems
that it names are pinned, the tests that it names exist, and what is not fully proved links an issue or
gives a reason to accept it.
"""

import json, pathlib, re, subprocess, sys

DOC = pathlib.Path("docs/design/proof-coverage.md")
QUESTIONS = ["Right", "Accepts", "Fast"]
ISSUE = re.compile(r"\[#\d+\]\(https://github\.com/d2b4/feijoa/issues/\d+\)")
errors = []

text = DOC.read_text()
try:
    start = text.index("<!-- coverage map")
    text = text[start:text.index("<!-- end of the coverage map -->", start)]
except ValueError:
    sys.exit(f"PROOF COVERAGE FAILED: {DOC} has no coverage map")
pinned = set(re.findall(r"^#print axioms Feijoa\.(\S+)", pathlib.Path("Feijoa/Audit.lean").read_text(), re.M))
gaps = [l.split()[2].rstrip(":") for f in ("cost_gaps.txt", "cost_exceptions.txt")
        for l in pathlib.Path("scripts/gates", f).read_text().splitlines() if not l.startswith(("#", "by hand"))]

def names(cell):
    return re.findall(r"`([^`]+)`", cell)

def fits(module, prefix):
    return module == prefix or module.startswith(prefix + ".")

parts = {}
for section in re.split(r"^### ", text, flags=re.M)[1:]:
    title, body = section.split("\n", 1)
    listed = re.search(r"^Modules: (.+)$", body, re.M)
    parts[title] = names(listed[1]) if listed else []
    if not parts[title]:
        errors.append(f"{title}: names no modules")
    rows = {}
    for line in re.findall(r"^\| (?!Question|---)(.+) \|$", body, re.M):
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", line)]
        if len(cells) != 5 or not all(cells):
            errors.append(f"{title}: this row does not have five filled cells: {line}")
        elif cells[0] in rows:
            errors.append(f"{title}: answers {cells[0]} twice")
        else:
            rows[cells[0]] = cells[1:]
    if sorted(rows) != sorted(QUESTIONS):
        errors.append(f"{title}: must answer {', '.join(QUESTIONS)}, and has {', '.join(rows) or 'none'}")
    for question, (answer, theorems, tests, left) in rows.items():
        where = f"{title}, {question}"
        for t in names(theorems):
            if t not in pinned:
                errors.append(f"{where}: Feijoa/Audit.lean does not pin {t}")
        for t in names(tests):
            if not pathlib.Path(t).is_file():
                errors.append(f"{where}: no such test: {t}")
        if answer not in ("Proved", "Partly", "Tested", "Open", "Does not apply"):
            errors.append(f"{where}: unknown answer: {answer}")
        if answer in ("Proved", "Partly") and not names(theorems):
            errors.append(f"{where}: {answer}, but no theorem is named")
        if answer in ("Tested", "Open") and names(theorems):
            errors.append(f"{where}: {answer}, but a theorem is named")
        if answer == "Tested" and not names(tests):
            errors.append(f"{where}: Tested, but no test is named")
        if answer in ("Partly", "Tested", "Open") and not ISSUE.search(left) and not re.match(r"Accepted: \S", left):
            errors.append(f"{where}: {answer}, but what is left neither links an issue nor is accepted with a reason")
        if answer == "Does not apply" and left == "–":
            errors.append(f"{where}: does not apply, but no reason is given")

prefixes = {p: title for title, ps in parts.items() for p in ps}
if len(prefixes) != sum(map(len, parts.values())):
    errors.append("two parts name the same module")

def part_of(module):
    best = max((p for p in prefixes if fits(module, p)), key=len, default=None)
    return prefixes.get(best)

# The modules of the program: Main and what it imports, read by Lean.
def source(module):
    return pathlib.Path(*module.split(".")).with_suffix(".lean")

modules, todo = set(), ["Main"]
while todo:
    todo = [m for m in dict.fromkeys(todo) if m not in modules and source(m).is_file()]
    if not todo:
        break
    modules.update(todo)
    r = subprocess.run(["lean", "--deps-json", *(str(source(m)) for m in todo)], capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"PROOF COVERAGE FAILED: lean --deps-json (exit {r.returncode}):\n{r.stderr}")
    todo = [i["module"] for res in json.loads(r.stdout)["imports"] for i in res["result"]["imports"]]
# A module that only imports others, such as Feijoa.CLI, does nothing itself.
def only_imports(module):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", source(module).read_text(), flags=re.S)
    return not re.sub(r"^\s*(module|(public |meta )*import .*)$", "", code, flags=re.M).strip()

for m in sorted(modules):
    if part_of(m) is None and not only_imports(m):
        errors.append(f"{m} is part of `feijoa`, but no part of the map has it")
for p, title in prefixes.items():
    if not any(fits(m, p) for m in modules):
        errors.append(f"{title}: `feijoa` has no module {p}")

# A part whose functions are all bounded is Proved, and one with a gap is not.
for title in parts:
    row = re.search(rf"^### {re.escape(title)}\n.*?^\| Fast \| ([^|]+) \|", text, re.M | re.S)
    has_gap = any(part_of(g) == title for g in gaps)
    if row and row[1] == "Proved" and has_gap:
        errors.append(f"{title}: Fast is Proved, but cost_gaps.txt or cost_exceptions.txt has functions of this part")

if errors:
    print("PROOF COVERAGE FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)
print(f"    OK: {len(modules)} modules in {len(parts)} parts, each with an answer to {len(QUESTIONS)} questions")

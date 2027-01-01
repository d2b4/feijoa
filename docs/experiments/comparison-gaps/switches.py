#!/usr/bin/env python3
"""Give each rule of the comparison a switch that an environment variable turns off.

Usage: switches.py DIRECTORY [--in-definitions]

DIRECTORY is a copy of the repository at 1f5676e. The script edits `Feijoa/Kernel/Conv/Core.lean` and `Main.lean`
there, writes `Feijoa/Kernel/Gate.lean`, and prints the number of each switch with its rule. Then build
`//:feijoa-unproved` in the copy. With FEIJOA_GATE=<number> the program refuses whatever that rule would compare.
With FEIJOA_COUNTS=<file> it writes, for each number, whether the run reached the rule (0 or not).

The switches are only in what runs: each changed function is a second one that `implemented_by` puts in place of the
first, so the proofs still pass. With --in-definitions the switches of the rules, without those of the shortcuts and
controls, go into the definitions themselves. Then no proof about a rule can pass, which is how to see whether a
theorem in NeverApart.lean depends on its rule. NeverApart.lean follows the rules as #742 writes them, so for that the
copy is one of 0850bad or of a later commit with the same rules. We have not built the program from such a copy.
"""

import re
import sys

if len(sys.argv) not in (2, 3) or sys.argv[2:] not in ([], ["--in-definitions"]):
    sys.exit(__doc__)
root = sys.argv[1]
in_definitions = len(sys.argv) == 3
p = root + "/Feijoa/Kernel/Conv/Core.lean"
L = open(p).read().split("\n")
# Since #742 a rule answers with `done`. Before, it was `.ok`
OK = "done" if any(l.startswith("class Steps ") for l in L) else ".ok"


def span(name):
    i = next(k for k, l in enumerate(L) if l.startswith("def " + name + " ") or l == "def " + name)
    j = i + 1
    while not re.match(r"(def|abbrev|theorem|mutual|/--|/-!|end|private|instance)", L[j]):
        j += 1
    return i, j


gates = []


def add(fn, label, line):
    gates.append(dict(id=len(gates) + 1, function=fn, case=label, line=line + 1))
    return len(gates)


out = list(L)


def gate_line(i, pos, fn, label, refuse):
    """insert the gate after '=>' that ends at pos in line i"""
    k = add(fn, label, i)
    l = out[i]
    out[i] = l[:pos] + f" if Gate.off {k} d then {refuse} else" + l[pos:]


# 1. types
i, j = span("convTyDirectCore")
for n in range(i, j):
    m = re.match(r"        \| \.(\w+).*, \.(\w+).*? =>", L[n])
    if m and m.group(1) != "el":
        gate_line(n, m.end(), "types", m.group(1), OK + " false")
    m = re.match(r"\s+\| \.split .*=>", L[n])
    if m:
        gate_line(n, m.end(), "types", "split " + ("left" if "φ1" in L[n] else "right"), OK + " false")
    if re.match(r"\s+\| _ => convNeutBool cneut Φ Γ a1 a2", L[n]):
        gate_line(n, L[n].index("=>") + 2, "types", "el of a stuck code", OK + " false")
# 2. stuck terms
i, j = span("convNeutStep")
for n in range(i + 3, j):
    m = re.match(r"      \| \.(\w+) .*? =>", L[n])
    if m:
        gate_line(n, m.end(), "stuck terms", m.group(1), OK + " none")
i, j = span("convNeutCoeHitStep")
for n in range(i, j):
    m = re.match(r"    \| \.(\w+) .*?, \.\w+ .*? =>", L[n])
    if m:
        gate_line(n, m.end(), "stuck terms", "coeHit " + m.group(1), OK + " none")
# 3. values
i, j = span("convTmCanonCore")
ty = None
for n in range(i, j):
    m = re.match(r"  \| \.(\w+)", L[n])
    if m:
        ty = m.group(1)
    for m in re.finditer(r"match (?:u|natCanon u) with \| \.(\w+)[^|]*? =>", L[n]):
        pass
    ms = list(re.finditer(r"match (?:u|natCanon u) with \| \.(\w+)[^|]*?=>", L[n]))
    if ms:
        assert len(ms) == 1
        gate_line(n, ms[0].end(), "values", ty + ": " + ms[0].group(1), OK + " false")
        continue
    if L[n - 1].rstrip().endswith("match u with") or L[n - 1].rstrip().endswith("match natCanon u with"):
        m = re.match(r"\s+\| \.(\w+).*? =>", L[n])
        assert m, L[n]
        gate_line(n, m.end(), "values", ty + ": " + m.group(1), OK + " false")
i, j = span("convTmCanon")
for n in range(i, j):
    m = re.match(r"\s+\| \.split .*=>", L[n])
    if m:
        gate_line(n, m.end(), "values", "split " + ("left" if "φ1" in L[n] else "right"), OK + " false")
# 4. eta rules: fall back to comparing the two terms without the rule
i, j = span("convTmDirectCore")
for n in range(i, j):
    m = re.match(r"    \| \.(unit|pi|sigma|pathP|glue)\b.*? =>", L[n])
    if m:
        gate_line(n, m.end(), "eta", m.group(1), "convTmLazy fuel S ctm cneut Φ Γ t u A'")
    m = re.match(r"    \| \.nat =>", L[n])
    if m:
        gate_line(n, m.end(), "numbers", "literals compared by value", "convTmLazy fuel S ctm cneut Φ Γ t u .nat")
s = "\n".join(out)


def rep(a, b, fn, label):
    global s
    a, b = a.replace("OK ", OK + " "), b.replace("OK ", OK + " ")
    assert s.count(a) == 1, (s.count(a), a)
    k = add(fn, label, -1)
    if fn == "faces" or not in_definitions:
        s = s.replace(a, b.replace("GATE", f"Gate.off {k} d"))


def definitions(text):
    """the text cut before each line that starts a definition or something else at the margin"""
    return re.split(r"(?m)^(?=def |/-|mutual|end|private|abbrev|theorem|variable)", text)


def beside(old, new):
    """`old`, with a second definition from `new` that runs in its place, after each that differs"""
    parts = []
    for a, b in zip(definitions(old), definitions(new), strict=True):
        parts.append(a)
        if a != b and a.startswith("def "):
            name = re.match(r"def (\w+)", a)[1]
            parts.append(re.sub(r"^def \w+", f"def {name}Switched", b).rstrip())
            parts.append(f"\n\nattribute [implemented_by {name}Switched] {name}\n\n")
    return "".join(parts)


# 5. ways of finding a comparison
rep(
    "  let t0 := stripLazyHead Φ t\n  let u0 := stripLazyHead Φ u\n  if t0 = u0 then OK true",
    "  let t0 := stripLazyHead Φ t\n  let u0 := stripLazyHead Φ u\n  if t0 = u0 && !GATE then OK true",
    "shortcuts",
    "same after a first step (terms)",
)
rep(
    "  else if tryFast && sameFastHead t0 u0 then",
    "  else if tryFast && sameFastHead t0 u0 && !GATE then",
    "shortcuts",
    "same head first (terms)",
)
rep(
    "      else if tryFast && sameFastHead a1' a2' then",
    "      else if tryFast && sameFastHead a1' a2' && !GATE then",
    "shortcuts",
    "same head first (types)",
)
rep(
    "      if a1' = a2' then OK true",
    "      if a1' = a2' && !GATE then OK true",
    "shortcuts",
    "same after a first step (types)",
)
rep(
    "        if c1 > c2 then ctm Φ Γ t1 u0 A",
    "        if c1 > c2 && !GATE then ctm Φ Γ t1 u0 A",
    "shortcuts",
    "unfold the later definition first (left)",
)
rep(
    "        else if c2 > c1 then ctm Φ Γ t0 u1 A",
    "        else if c2 > c1 && !GATE then ctm Φ Γ t0 u1 A",
    "shortcuts",
    "unfold the later definition first (right)",
)
rep(
    "    convBranches (faceSubsts d Φ) fun θ =>\n      cty []",
    "    if GATE then OK false else convBranches (faceSubsts d Φ) fun θ =>\n      cty []",
    "faces",
    "types on a face",
)
rep(
    "    convBranches (faceSubsts d Φ) fun θ =>\n      ctm []",
    "    if GATE then OK false else convBranches (faceSubsts d Φ) fun θ =>\n      ctm []",
    "faces",
    "terms on a face",
)
# negative control: everything that is not the same text is refused
rep(
    "  if A = B then OK true\n",
    "  if A = B then OK true\n  else if GATE then OK false\n",
    "control",
    "refuse every two types that differ",
)
rep(
    "  if t = u then OK true\n  else if Φ.isEmpty",
    "  if t = u then OK true\n  else if GATE then OK false\n  else if Φ.isEmpty",
    "control",
    "refuse every two terms that differ",
)
if not in_definitions:
    s = beside("\n".join(L), s)
s = s.replace(
    "import Feijoa.Kernel.Eval.LitBase\n", "import Feijoa.Kernel.Eval.LitBase\nimport Feijoa.Kernel.Gate\n", 1
)
open(p, "w").write(s)
open(root + "/Feijoa/Kernel/Gate.lean", "w").write(
    f"""/-! EXPERIMENT: switches for the rules of the comparison, and a count of how often each is reached. -/
namespace Feijoa.Kernel.Gate

initialize state : Nat × IO.Ref (Array Nat) ← do
  let m := ((← IO.getEnv "FEIJOA_GATE").bind String.toNat?).getD 0
  return (m, ← IO.mkRef (Array.replicate {len(gates)+1} 0))

@[noinline] unsafe def offImpl (k _d : Nat) : Bool := unsafeBaseIO do
  state.2.modify fun a => a.modify k (· + 1)
  return k == state.1

/-- Whether rule `k` is switched off in this run. -/
@[implemented_by offImpl] opaque off (k d : Nat) : Bool

/-- Write the counts to the file that `FEIJOA_COUNTS` names. -/
def dump : IO Unit := do
  if let some f ← IO.getEnv "FEIJOA_COUNTS" then
    IO.FS.writeFile f (toString (← state.2.get).toList)

end Feijoa.Kernel.Gate
"""
)
q = root + "/Main.lean"
t = open(q).read()
t = t.replace(
    "def main (args : List String) : IO UInt32 := do\n", "def main' (args : List String) : IO UInt32 := do\n", 1
)
t += """
def main (args : List String) : IO UInt32 := do
  let r ← main' args
  Feijoa.Kernel.Gate.dump
  return r
"""
open(q, "w").write(t)
for g in gates:
    print(g["id"], g["function"], "|", g["case"])

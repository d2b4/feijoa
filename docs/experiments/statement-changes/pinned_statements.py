#!/usr/bin/env python3
"""List the statements of Feijoa/Audit.lean that mean something else in one build than in another.

A pinned statement's text can stay the same while a definition it rests on changes. This script
gives every constant under `Feijoa` a fingerprint of what it says: its type, and for a definition its
body, with each constant in them replaced by that constant's own fingerprint. A theorem counts by its
statement only. Two builds that give a pin the same fingerprint agree on what it says, as far as a
64-bit hash can tell.

Run from the repository root of each checkout, after `bash scripts/bazel.sh build //:FeijoaAudit`:

    python3 -I docs/experiments/statement-changes/pinned_statements.py print LEAN > OUT.txt

and then, with the two outputs:

    python3 -I docs/experiments/statement-changes/pinned_statements.py compare BASE.txt HEAD.txt

A control that needs no build, and takes a few seconds:

    python3 -I docs/experiments/statement-changes/pinned_statements.py selftest LEAN

`print` writes a copy of Feijoa/Audit.lean in which each `example` is a theorem `Pin.pN`, and has
LEAN (a `lean` of the repository's toolchain) check it against `.bazel/bin`. It takes about two
minutes. `compare` prints the pins that changed, went or came. It puts the changed pins in two groups:
those that reach a relation (a definition or inductive type whose result is a `Prop`) that means
something else, and those that reach only functions and types that changed. It exits with 1 if any
pin changed, went or came. docs/testing.md, section 7, says how to read the result.

This is an experiment, not a gate. It reads Lean only: section 7's other command covers `lib/`.
"""
import collections, os, re, subprocess, sys, tempfile

LEAN_CODE = r'''
open Lean Meta

namespace PinnedStatements

abbrev M := StateM (NameMap UInt64)

def pinPrefix : Name := `Feijoa.Audit.Pin

/-- A pin, or a helper that Lean made for one, such as `Pin.p7.match_1`. Its name holds the pin's
number, which moves when a pin is added, so it must not enter a fingerprint. -/
def isPin (n : Name) : Bool := pinPrefix.isPrefixOf n

/-- A name that Lean chose: a pin's, or a helper's such as `f.match_1`. Lean numbers helpers, and it
uses one matcher for several definitions, so the same source can get another helper's name in another
build. Such a constant counts by what it says and not by its name. -/
def nameless (n : Name) : Bool := isPin n || n.isInternalDetail

def nameHash (n : Name) : UInt64 := if nameless n then 7 else hash n

/-- The expression with each nameless constant replaced by its fingerprint. -/
def anonymize (fp : NameMap UInt64) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls =>
      if nameless n then some (.const (Name.mkNum `PinnedStatements.nameless (fp.find? n |>.getD 0).toNat) ls)
      else none
    | _ => none

/-- Names of an inductive block: its types, their constructors and recursors. Inside the block these
count by name, so that the result does not depend on which one is visited first. -/
def blockNames (env : Environment) (v : InductiveVal) : List Name :=
  v.all.flatMap fun t => match env.find? t with
    | some (.inductInfo w) => t :: (t ++ `rec) :: w.ctors
    | _ => [t]

/-- The expressions that say what a constant means. A theorem's proof is not among them. -/
def exprsOf (env : Environment) (ci : ConstantInfo) : List Expr :=
  match ci with
  | .thmInfo v => [v.type]
  | .defnInfo v => [v.type, v.value]
  | .opaqueInfo v => [v.type, v.value]
  | .inductInfo v =>
    v.all.flatMap fun t => match env.find? t with
      | some (.inductInfo w) => w.type :: w.ctors.filterMap fun c => (env.find? c).map (·.type)
      | _ => []
  | _ => [ci.type]

/-- The fingerprint of a constant's own text, with the constants in it taken by name. -/
def shallow (env : Environment) (fp : NameMap UInt64) (n : Name) (ci : ConstantInfo) : UInt64 :=
  (exprsOf env ci).foldl (fun h e => mixHash h (anonymize fp e).hash) (nameHash n)

partial def deep (env : Environment) (n : Name) : M UInt64 := do
  if let some h := (← get).find? n then return h
  let some ci := env.find? n | return hash n
  if ci.isUnsafe || ci.isPartial then return hash n
  match ci with
  | .ctorInfo v => let h := mixHash (hash n) (← deep env v.induct); modify (·.insert n h); return h
  | .recInfo v => let h := mixHash (hash n) (← deep env v.all.head!); modify (·.insert n h); return h
  | .inductInfo v =>
    let first := v.all.head!
    if first != n then
      let h := mixHash (hash n) (← deep env first); modify (·.insert n h); return h
    let block := blockNames env v
    let mut h : UInt64 := hash n
    for e in exprsOf env ci do
      h := mixHash h e.hash
      for c in e.getUsedConstants do
        if block.contains c then h := mixHash h (hash c) else h := mixHash h (← deep env c)
    modify (·.insert n h)
    return h
  | _ =>
    let mut h : UInt64 := nameHash n
    for e in exprsOf env ci do
      for c in e.getUsedConstants do
        h := mixHash h (← deep env c)
      h := mixHash h (anonymize (← get) e).hash
    modify (·.insert n h)
    return h

def kind : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

/-- The theorem that a pin's proof applies, looking under its `fun` binders. -/
partial def headConst : Expr → Option Name
  | .lam _ _ b _ => headConst b
  | .mdata _ e => headConst e
  | .letE _ _ _ b _ => headConst b
  | e => e.getAppFn.constName?

def usesOf (env : Environment) (ci : ConstantInfo) : List Name := Id.run do
  let mut used : NameSet := {}
  for e in exprsOf env ci do
    for c in e.getUsedConstants do
      if (`Feijoa).isPrefixOf c then used := used.insert c
  return used.toList

end PinnedStatements

open PinnedStatements in
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let mut st : NameMap UInt64 := {}
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    if !(`Feijoa).isPrefixOf n then continue
    let (h, st') := (deep env n).run st
    st := st'
    let uses := " ".intercalate ((usesOf env ci).map toString)
    if isPin n then
      let .thmInfo v := ci | continue
      if n.getPrefix != pinPrefix then continue
      let proved := (headConst v.value).getD `none
      out := out.push s!"PIN {n.getString!} {proved} {h} {(anonymize st v.type).hash} {uses}"
    else
      let isProp ← forallTelescopeReducing ci.type fun _ b => return b.isProp
      let owner : Name := match ci with
        | .ctorInfo v => v.induct
        | .recInfo v => v.all.head!
        | _ => n
      out := out.push s!"CONST {n} {kind ci} {if isProp then "prop" else "data"} {h} {shallow env st n ci} {owner} {uses}"
  for l in out.qsort (· < ·) do IO.println l
'''


def fingerprints(lean, src, lean_path):
    """The PIN and CONST lines for the text of an Audit.lean, each pin with its line number."""
    lines = {}

    def restate(m):
        n = len(lines) + 1
        lines[f"p{n}"] = src.count("\n", 0, m.start()) + 1
        return f"theorem Pin.p{n}"

    text = re.sub(r"^example\b", restate, src, flags=re.M)
    if not lines:
        sys.exit("the audit has no `example`")
    text = "import Lean\n" + text
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "PinnedStatements.lean")
        open(path, "w").write(text + "\n" + LEAN_CODE)
        env = dict(os.environ, LEAN_PATH=lean_path)
        run = subprocess.run([lean, path], capture_output=True, text=True, env=env)
    rows = [l for l in run.stdout.splitlines() if l.startswith(("PIN ", "CONST "))]
    pins = [l for l in rows if l.startswith("PIN ")]
    if run.returncode != 0 or len(pins) != len(lines):
        sys.stderr.write(run.stdout[-3000:] + run.stderr[-3000:])
        sys.exit(f"lean exited with {run.returncode}; {len(pins)} of {len(lines)} pins printed")
    out = []
    for l in rows:
        if l.startswith("PIN "):
            p = l.split(" ")
            l = " ".join(p[:2] + [str(lines[p[1]])] + p[2:])
        out.append(l)
    return "\n".join(out) + "\n"


CONTROL = """namespace Feijoa
inductive Even : Nat → Prop
  | zero : Even 0
  | step : Even n → Even (n+2)
def dbl : Nat → Nat
  | 0 => 0
  | n+1 => dbl n + 2
theorem dbl_even : ∀ n, Even (dbl n) := fun n => by
  induction n with | zero => exact .zero | succ k ih => exact .step ih
end Feijoa
namespace Feijoa.Audit
example : ∀ n : Nat, Feijoa.Even (Feijoa.dbl n) := @Feijoa.dbl_even
example : Feijoa.dbl 2 = 4 := rfl
example : ∀ n : Nat, (match n with | 0 => True | _ => Feijoa.Even 0) :=
  fun n => by cases n <;> first | trivial | exact Feijoa.Even.zero
end Feijoa.Audit
"""


def selftest(lean):
    """A relation gains a constructor: the two pins that reach it change, and the third does not.
    A pin is added before a pin with a `match` in its statement: no other pin changes.
    Two pins apply one theorem to one statement and one of them changes: one pin changes, not both."""
    weaker = CONTROL.replace("  | step : Even n → Even (n+2)\n", "  | step : Even n → Even (n+2)\n  | one : Even 1\n")
    longer = CONTROL.replace("example : ∀ n : Nat, (match", "example : Feijoa.dbl 1 = 2 := rfl\nexample : ∀ n : Nat, (match")
    assert weaker != CONTROL and longer != CONTROL
    with tempfile.TemporaryDirectory() as tmp:
        paths = {}
        for name, text in (("base", CONTROL), ("weaker", weaker), ("longer", longer)):
            paths[name] = os.path.join(tmp, name + ".txt")
            open(paths[name], "w").write(fingerprints(lean, text, ""))
        expect = {("base", "base"): (3, 0, 0, 0), ("base", "weaker"): (1, 2, 0, 0), ("base", "longer"): (3, 0, 0, 1)}
        for (a, b), want in expect.items():
            got = counts(paths[a], paths[b])
            print(f"{a} against {b}: same, changed, removed, added = {got}; expected {want}")
            if got != want:
                sys.exit("selftest FAILED")
    twins = [Pin("p1", "1", "Feijoa.t", "h1", "o1", []), Pin("p2", "2", "Feijoa.t", "h1", "o1", [])]
    same, changed, lost, came = match_pins(twins, [twins[0], twins[1]._replace(hash="h2")])
    got, want = (same, len(changed), len(lost), len(came)), (1, 1, 0, 0)
    print(f"twin pins, one changed: same, changed, removed, added = {got}; expected {want}")
    if got != want:
        sys.exit("selftest FAILED")
    print("selftest passed")


Pin = collections.namedtuple("Pin", "name line proved hash own uses")
# `proved` is the theorem that the pin's proof applies. A pin proved by `rfl`, `Iff.rfl` and the like
# names none, and is told apart by the constants that its statement mentions.
Const = collections.namedtuple("Const", "kind sort hash own owner uses")


def load(path):
    pins, consts = [], {}
    for l in open(path):
        p = l.split()
        if p[:1] == ["PIN"]:
            uses = [u for u in p[6:] if not u.startswith("Feijoa.Audit.Pin.")]
            proved = p[3] if p[3].startswith("Feijoa.") else f"{p[3]}, about " + ", ".join(
                u.removeprefix("Feijoa.") for u in sorted(uses))
            pins.append(Pin(p[1], int(p[2]), proved, p[4], p[5], p[6:]))
        elif p[:1] == ["CONST"]:
            consts[p[1]] = Const(p[2], p[3], p[4], p[5], p[6], p[7:])
    if not pins:
        sys.exit(f"{path} holds no pin; is it the output of `print`?")
    return sorted(pins, key=lambda x: x.line), consts


# Names that Lean makes for a definition. A change in one is reported under the definition.
HELPER = re.compile(r"\.(match_\d+(_\d+)*|_?proof_\d+|eq_\d+|eq_def|eq_unfold|_sunfold|_unsafe_rec|_sizeOf_\d+|"
                    r"_sizeOf_inst|sizeOf_spec|injEq|inj|noConfusion|noConfusionType|casesOn|recOn|brecOn|"
                    r"binductionOn|below|ibelow|ctorIdx|toCtorIdx|ctorElim|ctorElimType|elim|_[A-Za-z0-9_]+)"
                    r"(\.[A-Za-z0-9_]+)*$")


def match_pins(bpins, hpins):
    """Pins of the base that changed and that went, and pins of the head that came."""
    key = lambda p: (p.proved, p.hash)
    cb, ch = collections.Counter(map(key, bpins)), collections.Counter(map(key, hpins))
    gone, new = cb - ch, ch - cb
    gone_names, new_names = {k[0] for k in gone}, {k[0] for k in new}

    def take(pins, left):
        """As many pins per key as `left` counts, so that two pins with one key are not both taken for one."""
        left, out = collections.Counter(left), []
        for p in pins:
            if left[key(p)] > 0:
                left[key(p)] -= 1
                out.append(p)
        return out

    went, arrived = take(bpins, gone), take(hpins, new)
    changed = [p for p in went if p.proved in new_names]
    lost = [p for p in went if p.proved not in new_names]
    came = [p for p in arrived if p.proved not in gone_names]
    return sum((cb & ch).values()), changed, lost, came


def counts(base_path, head_path):
    same, changed, lost, came = match_pins(load(base_path)[0], load(head_path)[0])
    return same, len(changed), len(lost), len(came)


def compare(base_path, head_path):
    bpins, base = load(base_path)
    hpins, head = load(head_path)
    same, changed, lost, came = match_pins(bpins, hpins)

    removed = {n for n in base if n not in head}
    dirty = removed | {n for n in base if n in head and base[n].hash != head[n].hash}
    own = removed | {n for n in base if n in head and base[n].own != head[n].own}

    def display(n):
        n = base[n].owner if n in base else n
        short = HELPER.sub("", n)
        return short if short in base else n

    def relations(pin):
        """The relations that the pin reaches and that mean something else or went."""
        seen, todo, rels = set(), [u for u in pin.uses if u in dirty], set()
        while todo:
            n = todo.pop()
            if n in seen:
                continue
            seen.add(n)
            if base[n].sort == "prop" and base[n].kind in ("def", "ind"):
                rels.add(display(n))
            todo += [u for u in base[n].uses if u in dirty]
        return sorted(rels)

    def show(names, limit=None):
        names = [n.removeprefix("Feijoa.") for n in names]
        more = f" and {len(names) - limit} more" if limit and len(names) > limit else ""
        return ", ".join(names[:limit]) + more if names else "none"

    print(f"Pins: {len(bpins)} in the base, {len(hpins)} in the head, {same} with the same fingerprint in both.")
    head_text = collections.Counter((p.proved, p.own) for p in hpins)
    cut = lambda text: text if len(text) <= 150 else text[:150] + " ..."

    def explain(p, with_relations=True):
        text = "" if (p.proved, p.own) in head_text else ", and its own text changed or went"
        print(f"  {cut(p.proved)}  (base Audit.lean:{p.line}{text})")
        rel = relations(p)
        if with_relations and rel:
            print(f"      relations: {show(rel, 12)}")

    entries = [p for p in changed if relations(p)]
    programs = [p for p in changed if not relations(p)]
    print(f"\nCHANGED: {len(changed)} (the same pin, and its statement means something else)")
    print(f"\n{len(entries)} of them reach a relation that means something else:")
    for p in entries:
        explain(p)
    print(f"\n{len(programs)} reach only functions and types that changed:")
    for p in programs:
        explain(p, False)
    print(f"\nREMOVED: {len(lost)}")
    for p in lost:
        explain(p)
    print(f"\nADDED: {len(came)}")
    for p in came:
        print(f"  {cut(p.proved)}  (head Audit.lean:{p.line})")

    reached, todo = set(), [u for p in bpins for u in p.uses]
    while todo:
        n = todo.pop()
        if n in reached or n not in base:
            continue
        reached.add(n)
        todo += base[n].uses
    rels = sorted({display(n) for n in own if base[n].sort == "prop" and base[n].kind in ("def", "ind")})
    unpinned = [n for n in rels if n not in reached]
    print(f"\nRelations whose own text changed or went: {len(rels)}. No pin reaches {len(unpinned)} of them"
          + (":" if unpinned else "."))
    for n in unpinned:
        print(f"  {n}")
    text = {display(n) for n in own}
    rel_text = sorted(n for n in text if n in base and base[n].sort == "prop" and base[n].kind in ("def", "ind"))
    thm_text = sorted(n for n in text if n in base and base[n].kind == "thm")
    print(f"\nDefinitions whose own text changed or went: relations: {show(rel_text)}; "
          f"functions and types: {show(sorted(text - set(rel_text) - set(thm_text)))}.")
    count = collections.Counter(base[n].kind for n in dirty if n == display(n))
    print("\nConstants under Feijoa that mean something else or went, by kind: "
          + (", ".join(f"{k} {v}" for k, v in sorted(count.items())) or "none") + ".")
    return 1 if changed or lost or came else 0


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "print":
        sys.stdout.write(fingerprints(sys.argv[2], open("Feijoa/Audit.lean").read(), os.path.abspath(".bazel/bin")))
    elif len(sys.argv) == 3 and sys.argv[1] == "selftest":
        selftest(sys.argv[2])
    elif len(sys.argv) == 4 and sys.argv[1] == "compare":
        sys.exit(compare(sys.argv[2], sys.argv[3]))
    else:
        sys.exit(__doc__)

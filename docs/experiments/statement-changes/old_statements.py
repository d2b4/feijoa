#!/usr/bin/env python3
"""Prove that the statements of Feijoa/Audit.lean before #544 hold after it, with the definitions they
had before. Run from the repository root, after `bash scripts/bazel.sh build //:FeijoaAudit`:

    python3 -I docs/experiments/statement-changes/old_statements.py BASE_COMMIT OUTPUT_DIR LEAN

It writes Old.lean, whose namespace Feijoa.Old holds the text of BASE_COMMIT, and has LEAN check it.
A name that the text needs and that this script forgot to copy would refer to the new definition. For
the evaluator, conversion and the checker of one declaration, that is an error, because each now needs
an instance of GlueCmp. The definitions built on `checkDecl` do not need one, so part 2b lists them by
hand. This is a script for one change, not a gate: the constructors of #544 are written into it."""
import os, re, subprocess, sys

base, out, lean = sys.argv[1:]
show = lambda f: subprocess.run(["git", "show", f"{base}:Feijoa/{f}.lean"], capture_output=True,
                                text=True, check=True).stdout

def part(s, start, end):
    """From the comment above `start`, or from `start` itself, up to `end`."""
    i = s.index(start); c = s.rfind("\n\n", 0, i) + 2
    if s[c:].startswith("/--"): i = c
    return s[i:s.index(end, i)]

# 1. The definitions: evaluator, literals, conversion, checker.
evalu = show("Kernel/Eval/Base"); lit = show("Kernel/Eval/LitBase")
conv = show("Kernel/Conv/Core"); check = show("Kernel/Check/Defs")
defs = [part(evalu, "\nmutual\n", "\nend Feijoa.Kernel"), part(lit, "def litHead", "\nend Feijoa.Kernel"),
        part(conv, "def convTyDirectCore", "\nend Feijoa.Kernel")]
check = part(check, "def finish", "\nend Feijoa.Kernel")
i = check.index("\nmutual\n"); j = check.index("\nend\n", i) + 5
assert "def tyDepth" in check[i:j] and "def tmDepth" in check[i:j]      # unchanged: use the branch's
check = check[:i] + check[j:]
i = check.index("structure CheckPair"); check = check[:i] + check[check.index("def checkAll"):]
defs = [d.replace("Feijoa.Kernel.", "Feijoa.Old.") for d in defs + [check]]

# 2. The relations.
comp = show("Kernel/Complete")
m = [x.start() for x in re.finditer("\nmutual\n", comp) if x.start() < comp.index("inductive BidirDecl")][-1]
rels = [part(comp, "def WhnfTyOk", "theorem whnfTyOk_det"), comp[m:comp.index("/-! ## 4. Completeness")],
        part(show("Kernel/Eval/LitComplete"), "\nmutual\n", "\n/-! ## 2. Substitution"),
        part(show("Bridge/ExtractSim"), "inductive KernF2Norm", "\n/-- Any `F2`-skeleton")]
bidir = rels[1]

# 2b. What the front end builds from `checkDecl`: the check of one module, and the relations on it.
defs2 = show("Frontend/Resolve/Check/Defs")
front = [part(defs2, "def checkOneDecl", "\n/-- Check all declarations"),
         part(defs2, "def checkModDecls ", "\n/-- Check a topologically"),
         part(show("Frontend/Resolve/Link/Module"), "inductive Joins ", "\ntheorem"),
         part(show("Frontend/Resolve/Link/Separate"), "inductive SeparateChecks ", "\n/-- The library"),
         part(show("Frontend/ObjectFile/CheckModule"), "structure ModuleChecked ", "\ntheorem")]

# 3. Each derivation over the old relation gives one over the new, constructor by constructor.
fam = dict(BidirTyWf="tyWf", BidirSynth="synth", BidirCheck="check", WhnfTyOk="whnfOk",
           ConvTyOk="convTyOk", ConvTmOk="convTmOk")
def split_top(s, sep):
    parts, cur, depth = [], "", 0
    for ch in s:
        depth += (ch in "({[⟨") - (ch in ")}]⟩")
        if ch == sep and depth == 0: parts.append(cur); cur = ""
        else: cur += ch
    return parts + [cur]
def arms(name, n):
    i = bidir.index(f"inductive {name} "); i = bidir.index("where", i)
    j = min(x for x in (bidir.find("\n  inductive", i), bidir.find("\nend\n", i), bidir.find("\n\n  /--", i))
            if x > 0)
    res = []
    for c in re.split(r"\n    \| ", re.sub("--.*", "", bidir[i:j]))[1:]:
        ctor = re.match(r"[\w']+", c).group(0)
        binders, ty = split_top(c[len(ctor):], ":")[0], ":".join(split_top(c[len(ctor):], ":")[1:])
        lhs = [v for b in re.findall(r"\(([^()]*?) : ", re.sub(r"\{[^{}]*\}", "", binders)) for v in b.split()]
        rhs = list(lhs)
        for k, h in enumerate(split_top(ty, "→")[:-1]):
            f = fam.get(re.match(r"\w*", h.strip()).group(0))
            lhs.append(f"h{k}"); rhs.append(f"({f} h{k})" if f else f"h{k}")
        res.append(f"  | {'_, ' * n}.{ctor} {' '.join(lhs)} => .{ctor} {' '.join(rhs)}".replace(" =>", " =>"))
    return "\n".join(r.rstrip() for r in res)

eqs = ["whnfTy", "whnfTm", "convTy", "convTm", "evalNatLit", "checkTyWf", "inferType", "checkType",
       "WhnfTyOk", "ConvTyOk", "ConvTmOk"]
CTX = "{S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}"
IMP = "∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}"
proofs = '''
/-- Close `a = b` with `Eq.refl a`, and leave the comparison of the two to Lean's kernel. -/
elab "kernel_refl" : tactic => do
  let g ← Tactic.getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)

/-- Close the goal with `t`, and leave the comparison of the two types to Lean's kernel. -/
elab "kernel_exact " t:term : tactic => do
  let g ← Tactic.getMainGoal
  g.withContext do g.assign (← Term.elabTermAndSynthesize t none)

/-! The first way of comparing is the old program. -/
''' + "\n".join(f"theorem {e}_eq : @Old.{e} = @Kernel.{e} .asWritten := by kernel_refl" for e in eqs) + f'''
theorem checkDecl_eq : @Old.checkDecl = @Kernel.checkDeclWith .asWritten := by kernel_refl

section
local instance : GlueCmp := .asWritten

theorem whnfOk {CTX} {{A B : Ty d n}} (h : Old.WhnfTyOk S Φ Γ A B) : Kernel.WhnfTyOk S Φ Γ A B :=
  WhnfTyOk_eq ▸ h
theorem convTyOk {CTX} {{A B : Ty d n}} (h : Old.ConvTyOk S Φ Γ A B) : Kernel.ConvTyOk S Φ Γ A B :=
  ConvTyOk_eq ▸ h
theorem convTmOk {CTX} {{t u : Tm d n}} {{A : Ty d n}} (h : Old.ConvTmOk S Φ Γ t u A) :
    Kernel.ConvTmOk S Φ Γ t u A := ConvTmOk_eq ▸ h
theorem whnfTm_ok {CTX} {{f : Nat}} {{u : Bool}} {{t v : Tm d n}} (h : Old.whnfTm f u S Φ Γ t = .ok v) :
    Kernel.whnfTm f u S Φ Γ t = .ok v := whnfTm_eq ▸ h
theorem whnfTy_ok {CTX} {{f : Nat}} {{A B : Ty d n}} (h : Old.whnfTy f S Φ Γ A = .ok B) :
    Kernel.whnfTy f S Φ Γ A = .ok B := whnfTy_eq ▸ h

mutual
theorem tyWf {{S : Sig}} : {IMP} {{A : Ty d n}}, Old.BidirTyWf S Φ Γ A → Kernel.BidirTyWf S Φ Γ A
{arms("BidirTyWf", 5)}
theorem synth {{S : Sig}} : {IMP} {{t : Tm d n}} {{A : Ty d n}},
    Old.BidirSynth S Φ Γ t A → Kernel.BidirSynth S Φ Γ t A
{arms("BidirSynth", 6)}
theorem check {{S : Sig}} : {IMP} {{t : Tm d n}} {{A : Ty d n}},
    Old.BidirCheck S Φ Γ t A → Kernel.BidirCheck S Φ Γ t A
{arms("BidirCheck", 6)}
end

mutual
theorem litEval {{S : Sig}} : ∀ {{t : Tm 0 0}} {{v d i : Nat}}, Old.LitEval S t v d i → Kernel.LitEval S t v d i
  | _, _, _, _, .natLit k => .natLit k
  | _, _, _, _, .zero => .zero
  | _, _, _, _, .succ h => .succ (litEval h)
  | _, _, _, _, .const h1 h2 h3 => .const h1 h2 (litEval h3)
  | _, _, _, _, .ann h => .ann (litEval h)
  | _, _, _, _, .app h1 h2 => .app (whnfTm_ok h1) (litEval h2)
  | _, _, _, _, .natRec h1 h2 h3 => .natRec (litEval h1) (litEval h2) (litSteps h3)
theorem litSteps {{S : Sig}} : ∀ {{s : Tm 0 2}} {{k idx r v d i : Nat}},
    Old.LitSteps S s k idx r v d i → Kernel.LitSteps S s k idx r v d i
  | _, _, _, _, _, _, _, .zero s idx r => .zero s idx r
  | _, _, _, _, _, _, _, .succ h1 h2 => .succ (litEval h1) (litSteps h2)
end

theorem kernF2Norm {{S : Sig}} : ∀ {{n : Nat}} {{Γ : Ctx 0 n}} {{A B : Ty 0 n}} {{f : Nat}},
    Old.KernF2Norm S Γ A B f → Bridge.KernF2Norm S Γ A B f
  | _, _, _, _, _, .f2 h => .f2 h
  | _, _, _, _, _, .atom h1 h2 => .atom (whnfTy_ok h1) h2
  | _, _, _, _, _, .sum h1 h2 h3 => .sum (whnfTy_ok h1) (kernF2Norm h2) (kernF2Norm h3)
  | _, _, _, _, _, .pi h1 h2 h3 => .pi (whnfTy_ok h1) (kernF2Norm h2) (kernF2Norm h3)
  | _, _, _, _, _, .sigma h1 h2 h3 => .sigma (whnfTy_ok h1) (kernF2Norm h2) (kernF2Norm h3)
  | _, _, _, _, _, .list h1 h2 => .list (whnfTy_ok h1) (kernF2Norm h2)
end

theorem bidirDecl {{S : Sig}} {{d : Decl}} : Old.BidirDecl S d → Kernel.BidirDecl S d
  | .defDecl h1 h2 h3 h4 => @Kernel.BidirDecl.defDecl _ .asWritten _ _ _ h1 h2 (tyWf h3) (check h4)
  | .opaqueDecl h1 h2 h3 h4 => @Kernel.BidirDecl.opaqueDecl _ .asWritten _ _ _ h1 h2 (tyWf h3) (check h4)
  | .axiomDecl h1 h2 => @Kernel.BidirDecl.axiomDecl _ .asWritten _ _ h1 (tyWf h2)

theorem bidirSig {{S : Sig}} (h : Old.BidirSig S) : Kernel.BidirSig S := by
  induction h with
  | nil => exact .nil
  | snoc _ hd ih => exact .snoc ih (bidirDecl hd)

/-- The program accepts every declaration that the old one accepted, with the same fuel. -/
theorem checkDecl_accepts {{fuel : Nat}} {{S : Sig}} {{d : Decl}} (h : Old.checkDecl fuel S d = .ok ()) :
    Kernel.checkDecl fuel S d = .ok () :=
  Kernel.checkDecl_of_with (cmp := .asWritten) (checkDecl_eq ▸ h)
'''
fronts = '''
section
open Feijoa.Frontend Feijoa.Frontend.ObjectFile Feijoa.Frontend.Surface

theorem checkOneDecl_accepts {fuel : Nat} {c : ModName} {is : List ModName} {st st' : CheckState}
    {sd : CoreDecl} (h : Old.checkOneDecl fuel c is st sd = .ok st') :
    Frontend.checkOneDecl fuel c is st sd = .ok st' := by
  unfold Old.checkOneDecl at h
  unfold Frontend.checkOneDecl
  split at h
  · cases h
  rename_i hd
  rw [ite_eq_right hd]
  obtain ⟨d, hd, h⟩ := except_bind_ok h
  rw [hd]
  simp only [bind, Except.bind]
  split at h
  · cases h
  · cases h
  · rename_i hk
    rw [checkDecl_accepts hk]
    exact h

/-- A module that its check accepted is still accepted, with the same fuel and the same result. -/
theorem checkModDecls_accepts {fuel : Nat} {c : ModName} {is : List ModName} :
    ∀ {ds : List CoreDecl} {st st' : CheckState}, Old.checkModDecls fuel c is st ds = .ok st' →
      Frontend.checkModDecls fuel c is st ds = .ok st'
  | [], _, _, h => h
  | sd :: ds, st, st', h => by
      simp only [Old.checkModDecls] at h
      obtain ⟨st1, h1, h2⟩ := except_bind_ok h
      simp only [Frontend.checkModDecls, checkOneDecl_accepts h1, bind, Except.bind]
      exact checkModDecls_accepts h2

theorem joins {fuel : Nat} {mods ms : List CoreModule} {lib lib' : CheckState}
    (h : Old.Joins fuel mods lib ms lib') : Frontend.Joins fuel mods lib ms lib' := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 h4 h5 _ ih => exact .cons h1 h2 (checkModDecls_accepts h3) h4 h5 ih

theorem separateChecks {fuel : Nat} {mods ms : List CoreModule} {Fs Fs' : List CheckedInterface}
    (h : Old.SeparateChecks fuel mods Fs ms Fs') : Frontend.SeparateChecks fuel mods Fs ms Fs' := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 h4 h5 h6 _ ih => exact .cons h1 h2 h3 h4 h5 (checkModDecls_accepts h6) ih

theorem moduleChecked {fuel : Nat} {m : SurfaceModule} {c : CoreModule} {used : List CheckedFile}
    {f : CheckedFile} (h : Old.ModuleChecked fuel m c used f) :
    ObjectFile.ModuleChecked fuel m c used f :=
  ⟨h.name, h.imports, h.covers, h.matcher,
    let ⟨v, st, h1, h2, h3⟩ := h.kernel; ⟨v, st, h1, checkModDecls_accepts h2, h3⟩⟩
end
'''

# 4. The old statements.
def pins(s):
    res = {}
    for b in re.split(r"(?=^example\b)", s, flags=re.M)[1:]:
        st, _, pf = b.split("\n\n")[0].partition(":=\n")
        name = re.findall(r"Feijoa[\w.₀-₉]+", pf)
        res[name[0] if name else pf] = st[len("example :"):].strip()
    return res
old, new = pins(show("Audit")), pins(open("Feijoa/Audit.lean").read())
assert old.keys() == new.keys()
changed = [k for k in old if old[k] != new[k]]
special = {
    "kernF2Norm_extNormTy":
        "intro S n Γ A B f h1 h2 h\n  exact N (cmp := .asWritten) h1 h2 (kernF2Norm h)",
    "litAll_complete": "intro S t v d i h\n  kernel_exact @N .asWritten S t v d i (litEval h)",
    "evalNatLit_complete": "intro S t v d i h\n  kernel_exact @N .asWritten S t v d i (litEval h)",
    "convNatLit_complete":
        "intro S t u a b dt it du iu h1 h2\n"
        "  kernel_exact @N .asWritten S t u a b dt it du iu (litEval h1) (litEval h2)",
    "convTmDirectCore_nat_lit_complete":
        "intro S ctm cneut t u a b dt it du iu h1 h2\n"
        "  kernel_exact @N .asWritten S ctm cneut t u a b dt it du iu (litEval h1) (litEval h2)",
    "checkDecl_complete": "intro S d h\n  exact N (bidirDecl h)",
    "checkSig_complete": "intro S h\n  exact N (bidirSig h)",
    "BidirSig_sound": "intro S h\n  exact N (bidirSig h)",
    "report_sound": "intro fuel mods lib h\n  exact N (joins h)",
    "report_syms_sound": "intro fuel mods lib h\n  exact N (joins h)"}
names = [n for d in defs + rels for n in re.findall(r"^ *(?:def|abbrev|inductive) (\w+)", d, flags=re.M)]
names = [n for n in names if n not in ("checkDecl", "checkSig", "checkSigAux", "litBudget")]
stmts = []
targets = changed + ["Feijoa.Kernel." + n for n in ("checkDecl_complete", "checkSig_complete", "BidirSig_sound")]
targets += ["Feijoa.Frontend.Joins.report_sound", "Feijoa.Frontend.Joins.report_syms_sound"]
for k in targets:
    n = k.split(".")[-1]
    st = re.sub(r"Feijoa\.(?:Kernel|Bridge)\.(" + "|".join(names) + r")\b", r"Feijoa.Old.\1", old[k])
    st = st.replace("Feijoa.Frontend.Joins ", "Feijoa.Old.Joins ")
    pf = re.sub(r"\bN\b", k, special.get(n, "kernel_exact @N .asWritten"))
    stmts.append(f"theorem {n} :\n    {st} := by\n  {pf}")
maps = ["checkDecl_accepts", "checkModDecls_accepts", "joins", "separateChecks", "moduleChecked"]
report = "\n".join(f"#print axioms Old.{n}" for n in maps + [k.split(".")[-1] for k in targets])

os.makedirs(out, exist_ok=True)
path = os.path.join(out, "Old.lean")
with open(path, "w") as f:
    f.write("import Lean\nimport Feijoa.Kernel.Complete\nimport Feijoa.Kernel.Eval.LitComplete\n"
            "import Feijoa.Kernel.Conv.CodeComplete\nimport Feijoa.Bridge.ExtractSim\n"
            "import Feijoa.Frontend.ObjectFile.CheckModule\n"
            "import Feijoa.Frontend.Resolve.Link.Separate\n"
            "namespace Feijoa.Old\nopen Feijoa.Syntax Feijoa.Rules Feijoa.Kernel Feijoa.Bridge\n\n"
            + "\n\n".join(defs + rels)
            + "\n\nsection\nopen Feijoa.Frontend Feijoa.Frontend.ObjectFile Feijoa.Frontend.Surface\n\n"
            + "\n\n".join(front) + "\nend\n\nopen Lean Elab Meta\n" + proofs + fronts + "\n"
            + "\n\n".join(stmts) + "\n\n" + report + "\nend Feijoa.Old\n")
r = subprocess.run([lean, path], env=dict(os.environ, LEAN_PATH=os.path.abspath(".bazel/bin")),
                   capture_output=True, text=True)
print(re.sub(r",\s+", ", ", r.stdout + r.stderr), end="")
print(f"{len(changed)} statements changed, {len(targets)} proved; lean exited with {r.returncode}")

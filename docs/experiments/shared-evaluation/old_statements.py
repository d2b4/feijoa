#!/usr/bin/env python3
"""Prove that what the statements of Feijoa/Audit.lean said before the switch to the evaluator that
shares (ADR-36, #623) still holds. Run from the repository root, after
`bash scripts/bazel.sh build //:FeijoaAudit`:

    python3 -I docs/experiments/shared-evaluation/old_statements.py BASE_COMMIT OUTPUT_DIR LEAN

The statements read the same as before, but the functions and relations that they mention changed. This
writes Old.lean, whose namespace Feijoa.Old holds the text of BASE_COMMIT for those of the kernel, and for
what the front end builds from its check. LEAN then proves:

- `checkDecl_same` and `checkDecl_same'`: the old check of a declaration gives an answer if and only if the
  new one does, the same one, errors included, with enough fuel. `checkDecl_accepts`: what the old one
  accepts, the new one accepts with the same fuel.
- `bidirDecl` and `bidirSig`: the relations in the completeness theorems are the same relations. The parts
  they are made of are too: `whnfOk`, `convTyOk`, `convTmOk`, `tyWf`, `synth`, `check`.
- `litEval`, `joins`, `separateChecks`, `moduleChecked` and `checkpointsValid`: what these relations held of,
  they hold of, with the same fuel. They name an amount of fuel, so the converse needs more.

At its end Old.lean checks that no copy is built from the new evaluator, so a name that this script forgot
to copy is an error. This is a script for one change, not a gate.
"""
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
END = "\nend Feijoa.Kernel"
evalu, lit = show("Kernel/Eval/Base"), show("Kernel/Eval/LitBase")
conv, check = show("Kernel/Conv/Core"), show("Kernel/Check/Defs")
check = part(check, "def finish", END).replace("\nend Algorithms\n", "\nend\n")
i = check.index("\nmutual\n"); j = check.index("\nend\n", i) + 5
assert "def tyDepth" in check[i:j] and "def tmDepth" in check[i:j]      # unchanged: use the branch's
check = check[:i] + check[j:]
i = check.index("structure CheckPair"); i = check.rfind("\n\n", 0, i)      # unchanged too
check = check[:i] + check[check.index("\n\n", check.index("structure CheckPair")):]
i = check.index("def CheckOutcome.orElse")                              # unchanged too
check = check[:check.rindex("/--", 0, i)] + part(check, "def checkDecl ", "\n/-- Verify ").rstrip() + "\n"
defs = [part(evalu, "class GlueCmp where", "/-- `c₁` and `c₂` compare"),
        part(evalu, "def ifSameGlue", END),
        part(lit, "def litRec (S", "\n/-! ### Calls of"), part(lit, "def litCall?", END),
        part(conv, "def convTyDirectCore", END), check]
defs = [d.replace("Feijoa.Kernel.", "Feijoa.Old.") for d in defs]

# 2. The relations.
comp = show("Kernel/Complete")
m = [x.start() for x in re.finditer("\nmutual\n", comp) if x.start() < comp.index("inductive BidirDecl")][-1]
CMP = "section\nvariable [cmp : GlueCmp]\n\n"
rels = [CMP + part(comp, "def WhnfTyOk", "theorem convTyOk_refl"),
        comp[m:comp.index("/-! ## 4. Completeness")].replace("\nend Algorithms\n", "\nend\n"),
        CMP + part(show("Kernel/Eval/LitComplete"), "\nmutual\n", "\n/-! ## 2. Substitution") + "\nend\n"]
bidir = rels[1]
checks = show("Frontend/Resolve/Check/Defs")
front = [part(checks, "def checkOneDecl", "\n/-- Check all declarations"),
         part(checks, "def checkModDecls ", "\n/-- Check a topologically"),
         part(show("Frontend/Resolve/Link/Module"), "inductive Joins ", "\ntheorem"),
         part(show("Frontend/Resolve/Link/Separate"), "inductive SeparateChecks ", "\n/-- One more"),
         part(show("Frontend/ObjectFile/CheckModule"), "structure ModuleChecked ", "\ntheorem"),
         part(show("LSP/Sound"), "inductive CheckpointsValid ", "\ntheorem")]

# 3. Each derivation over one relation gives one over the other, constructor by constructor.
fam = dict(BidirTyWf="tyWf", BidirSynth="synth", BidirCheck="check", WhnfTyOk="whnfOk",
           ConvTyOk="convTyOk", ConvTmOk="convTmOk")
def split_top(s, sep):
    parts, cur, depth = [], "", 0
    for ch in s:
        depth += (ch in "({[⟨") - (ch in ")}]⟩")
        if ch == sep and depth == 0: parts.append(cur); cur = ""
        else: cur += ch
    return parts + [cur]
def arms(name, n, back):
    """The cases of `name`. `back` goes from the new relation to the old."""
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
            use = {None: f"h{k}", "whnfOk": f"({f}.{'mpr' if back else 'mp'} h{k})"}
            use["convTyOk"] = use["convTmOk"] = f"({f}.{'mpr' if back else 'mp'} h{k})"
            lhs.append(f"h{k}"); rhs.append(use.get(f, f"({f}{chr(39) if back else ''} h{k})"))
        res.append(f"  | {'_, ' * n}.{ctor} {' '.join(lhs)} => .{ctor} {' '.join(rhs)}")
    return "\n".join(re.sub(" +", " ", r).replace(" |", "  |", 1).rstrip() for r in res)

CTX = "{S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}"
IMP = "∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}"
OLD, NEW = "(cmp := down c)", "(cmp := c)"
def derivations(back):
    q = "'" if back else ""
    way = lambda r, args: (f"Kernel.{r} {NEW} {args} → Old.{r} {OLD} {args}" if back else
                           f"Old.{r} {OLD} {args} → Kernel.{r} {NEW} {args}")
    return f'''
mutual
theorem tyWf{q} {{S : Sig}} : {IMP} {{A : Ty d n}}, {way("BidirTyWf", "S Φ Γ A")}
{arms("BidirTyWf", 5, back)}
theorem synth{q} {{S : Sig}} : {IMP} {{t : Tm d n}} {{A : Ty d n}},
    {way("BidirSynth", "S Φ Γ t A")}
{arms("BidirSynth", 6, back)}
theorem check{q} {{S : Sig}} : {IMP} {{t : Tm d n}} {{A : Ty d n}},
    {way("BidirCheck", "S Φ Γ t A")}
{arms("BidirCheck", 6, back)}
end
'''
eqs = ["convTy", "convTm", "evalNatLit", "checkTyWf", "inferType", "checkType", "checkDeclWith"]
proofs = f'''
/-- Close `a = b` with `Eq.refl a`, and leave the comparison of the two to Lean's kernel. -/
elab "kernel_refl" : tactic => do
  let g ← Tactic.getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)

/-- The old choices as new ones: terms are evaluated by the evaluator that does not share. -/
@[reducible] def up (c : Old.GlueCmp) : Kernel.GlueCmp := ⟨c.glue, c.lit, .terms⟩
@[reducible] def down (c : Kernel.GlueCmp) : Old.GlueCmp := ⟨c.glue, c.lit⟩

/-! With that evaluator the new program is the old one. -/
theorem whnfTy_eq (c : Old.GlueCmp) : @Old.whnfTy c = @Kernel.headTy (up c) := by kernel_refl
theorem whnfTm_eq (c : Old.GlueCmp) : @Old.whnfTm c = @Kernel.headTm (up c) := by kernel_refl
''' + "\n".join(f"theorem {e}_eq (c : Old.GlueCmp) : @Old.{e} c = @Kernel.{e} (up c) := by kernel_refl"
                for e in eqs) + f'''
theorem checkDecl_eq : Old.checkDecl = Kernel.checkDeclHead .terms := by kernel_refl

/-- Every answer of the old check, an error too, is the answer of the new one with enough fuel. -/
theorem checkDecl_same (fuel : Nat) (S : Sig) (d : Decl) :
    OutcomeEv (Old.checkDecl fuel S d) fun F => Kernel.checkDecl F S d := by
  rw [checkDecl_eq]; exact checkDeclHead_ev .terms .shared fuel S d

/-- Every answer of the new check, an error too, is the answer of the old one with enough fuel. -/
theorem checkDecl_same' (fuel : Nat) (S : Sig) (d : Decl) :
    OutcomeEv (Kernel.checkDecl fuel S d) fun F => Old.checkDecl F S d := by
  rw [checkDecl_eq]; exact checkDeclHead_ev .shared .terms fuel S d

/-- The new check accepts every declaration that the old one accepted, with the same fuel. -/
theorem checkDecl_accepts {{fuel : Nat}} {{S : Sig}} {{d : Decl}} (h : Old.checkDecl fuel S d = .ok ()) :
    Kernel.checkDecl fuel S d = .ok () := by
  have h : checkDeclHead .terms fuel S d = .ok () := checkDecl_eq ▸ h
  unfold checkDeclHead at h
  cases h1 : Kernel.checkDeclWith (cmp := ⟨.asWritten, .closed, .terms⟩) fuel S d with
  | ok => exact checkDecl_of_with (cmp := ⟨.asWritten, .closed, .terms⟩) h1
  | error => rw [h1] at h; exact checkDecl_of_with (cmp := ⟨.evaluated, .closed, .terms⟩) h
  | outOfFuel =>
      rw [h1] at h
      cases h2 : Kernel.checkDeclWith (cmp := ⟨.evaluated, .closed, .terms⟩) fuel S d with
      | ok => exact checkDecl_of_with (cmp := ⟨.evaluated, .closed, .terms⟩) h2
      | error => simp only [CheckOutcome.orElse, h2] at h; cases h
      | outOfFuel => simp only [CheckOutcome.orElse, h2] at h; cases h

theorem ev_ok {{α : Type}} {{o : CheckOutcome α}} {{g : Nat → CheckOutcome α}} {{a : α}} (h : OutcomeEv o g)
    (e : o = .ok a) : ∃ F, g F = .ok a :=
  let ⟨F, h⟩ := h; ⟨F, (h F (Nat.le_refl F)).ok_eq e⟩

section
variable [c : Kernel.GlueCmp]
@[reducible] local instance : Old.GlueCmp := down c

theorem same : Kernel.GlueCmp.SameButHead (up (down c)) c := ⟨rfl, rfl⟩
theorem same' : Kernel.GlueCmp.SameButHead c (up (down c)) := ⟨rfl, rfl⟩
instance : Kernel.GlueCmp.SameGlue (up (down c)) c := ⟨rfl⟩
instance : Kernel.GlueCmp.SameGlue c (up (down c)) := ⟨rfl⟩

theorem whnfOk {CTX} {{A B : Ty d n}} :
    Old.WhnfTyOk {OLD} S Φ Γ A B ↔ Kernel.WhnfTyOk {NEW} S Φ Γ A B := by
  unfold Old.WhnfTyOk
  rw [whnfTy_eq]
  exact ⟨fun ⟨f, h⟩ => ev_ok (headTy_ev (c₂ := c) f S Φ Γ A) h,
    fun ⟨f, h⟩ => ev_ok (headTy_ev (c₁ := c) f S Φ Γ A) h⟩
theorem convTyOk {CTX} {{A B : Ty d n}} :
    Old.ConvTyOk {OLD} S Φ Γ A B ↔ Kernel.ConvTyOk {NEW} S Φ Γ A B := by
  unfold Old.ConvTyOk
  rw [convTy_eq]
  exact ⟨fun ⟨f, h⟩ => ev_ok (convTy_ev (.of_same same f) S Φ Γ A B) h,
    fun ⟨f, h⟩ => ev_ok (convTy_ev (.of_same same' f) S Φ Γ A B) h⟩
theorem convTmOk {CTX} {{t u : Tm d n}} {{A : Ty d n}} :
    Old.ConvTmOk {OLD} S Φ Γ t u A ↔ Kernel.ConvTmOk {NEW} S Φ Γ t u A := by
  unfold Old.ConvTmOk
  rw [convTm_eq]
  exact ⟨fun ⟨f, h⟩ => ev_ok (convTm_ev (.of_same same f) S Φ Γ t u A) h,
    fun ⟨f, h⟩ => ev_ok (convTm_ev (.of_same same' f) S Φ Γ t u A) h⟩
{derivations(False)}{derivations(True)}
theorem whnfTm_ok {CTX} {{f : Nat}} {{u : Bool}} {{t v : Tm d n}}
    (h : Old.whnfTm {OLD} f u S Φ Γ t = .ok v) : Kernel.headTm {NEW} f u S Φ Γ t = .ok v := by
  rw [whnfTm_eq] at h
  have : Kernel.GlueCmp.HeadLe (up (down c)) c := {{ glue := rfl, head := nofun }}
  exact (headTm_le (c₁ := up (down c)) (c₂ := c) (Nat.le_refl f) u S Φ Γ t).ok_eq h

mutual
theorem litEval {{S : Sig}} : ∀ {{t : Tm 0 0}} {{v d i : Nat}},
    Old.LitEval {OLD} S t v d i → Kernel.LitEval {NEW} S t v d i
  | _, _, _, _, .natLit k => .natLit k
  | _, _, _, _, .zero => .zero
  | _, _, _, _, .succ h => .succ (litEval h)
  | _, _, _, _, .const h1 h2 h3 => .const h1 h2 (litEval h3)
  | _, _, _, _, .ann h => .ann (litEval h)
  | _, _, _, _, .app h1 h2 => .app (whnfTm_ok h1) (litEval h2)
  | _, _, _, _, .natRec h1 h2 h3 => .natRec (litEval h1) (litEval h2) (litSteps h3)
theorem litSteps {{S : Sig}} : ∀ {{s : Tm 0 2}} {{k idx r v d i : Nat}},
    Old.LitSteps {OLD} S s k idx r v d i → Kernel.LitSteps {NEW} S s k idx r v d i
  | _, _, _, _, _, _, _, .zero s idx r => .zero s idx r
  | _, _, _, _, _, _, _, .succ h1 h2 => .succ (litEval h1) (litSteps h2)
end
end

theorem bidirDecl {{S : Sig}} {{d : Decl}} : Old.BidirDecl S d ↔ Kernel.BidirDecl S d where
  mp
    | @Old.BidirDecl.defDecl _ c _ _ _ h1 h2 h3 h4 =>
        @Kernel.BidirDecl.defDecl _ (up c) _ _ _ h1 h2 (tyWf (c := up c) h3) (check (c := up c) h4)
    | @Old.BidirDecl.opaqueDecl _ c _ _ _ h1 h2 h3 h4 =>
        @Kernel.BidirDecl.opaqueDecl _ (up c) _ _ _ h1 h2 (tyWf (c := up c) h3) (check (c := up c) h4)
    | @Old.BidirDecl.axiomDecl _ c _ _ h1 h2 => @Kernel.BidirDecl.axiomDecl _ (up c) _ _ h1 (tyWf (c := up c) h2)
  mpr
    | @Kernel.BidirDecl.defDecl _ c _ _ _ h1 h2 h3 h4 =>
        @Old.BidirDecl.defDecl _ (down c) _ _ _ h1 h2 (tyWf' h3) (check' h4)
    | @Kernel.BidirDecl.opaqueDecl _ c _ _ _ h1 h2 h3 h4 =>
        @Old.BidirDecl.opaqueDecl _ (down c) _ _ _ h1 h2 (tyWf' h3) (check' h4)
    | @Kernel.BidirDecl.axiomDecl _ c _ _ h1 h2 => @Old.BidirDecl.axiomDecl _ (down c) _ _ h1 (tyWf' h2)

theorem bidirSig {{S : Sig}} : Old.BidirSig S ↔ Kernel.BidirSig S := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | snoc _ hd ih => exact .snoc ih (bidirDecl.mp hd)
  · intro h
    induction h with
    | nil => exact .nil
    | snoc _ hd ih => exact .snoc ih (bidirDecl.mpr hd)
'''
fronts = '''
section
open Feijoa.Frontend Feijoa.Frontend.ObjectFile Feijoa.Frontend.Surface Feijoa.LSP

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

theorem checkpointsValid {fuel : Nat} {c : ModName} {is : List SurfaceImportSpec}
    {env env' : SurfaceMetaEnv} {st st' : CheckState} {cks : List DeclCheckpoint}
    (h : Old.CheckpointsValid fuel c is env st cks env' st') :
    LSP.CheckpointsValid fuel c is env st cks env' st' := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 _ ih => exact .cons h1 h2 (checkOneDecl_accepts h3) ih
end
'''
maps = ["checkDecl_same", "checkDecl_same'", "checkDecl_accepts", "bidirDecl", "bidirSig", "litEval", "joins",
        "separateChecks", "moduleChecked", "checkpointsValid"]
report = "\n".join(f"#print axioms Old.{n}" for n in maps)

# 4. The check of this script. It runs before any proof, which may mention both versions.
copies_ok = """
partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: todo =>
    if seen.contains n then closure env todo seen else
      match env.find? n with
      | none => closure env todo seen
      | some c =>
        let uses := c.type.getUsedConstants ++ (c.value?.map (·.getUsedConstants)).getD #[]
        let ctors := if let .inductInfo i := c then i.ctors else []
        closure env (uses.toList ++ ctors ++ todo) (seen.insert n)

run_meta do
  let env ← getEnv
  let mut copies : Nat := 0
  for (n, c) in env.constants.toList do
    if (`Feijoa.Old).isPrefixOf n && !(c matches .thmInfo _ | .ctorInfo _ | .recInfo _) then
      copies := copies + 1
      if (closure env [n] {}).contains ``Kernel.GlueCmp then
        logError m!"{n} is built from the new evaluator"
  logInfo m!"{copies} copies, none of them built from the new evaluator unless an error says so"
"""

os.makedirs(out, exist_ok=True)
path = os.path.join(out, "Old.lean")
with open(path, "w") as f:
    f.write("import Lean\nimport Feijoa.Audit\nnamespace Feijoa.Old\n"
            "open Feijoa.Syntax Feijoa.Rules Feijoa.Kernel Feijoa.Bridge\n\nsection\n" + defs[0]
            + "\nvariable [cmp : GlueCmp]\n\n" + "\n\n".join(defs[1:] + rels)
            + "\n\nsection\nopen Feijoa.Frontend Feijoa.Frontend.ObjectFile Feijoa.Frontend.Surface Feijoa.LSP\n\n"
            + "\n\n".join(front) + "\nend\n\nopen Lean Elab Meta\n" + copies_ok + proofs + fronts + "\n"
            + report + "\n\nend Feijoa.Old\n")
r = subprocess.run([lean, path], env=dict(os.environ, LEAN_PATH=os.path.abspath(".bazel/bin")),
                   capture_output=True, text=True)
print(re.sub(r",\s+", ", ", r.stdout + r.stderr), end="")
print(f"lean exited with {r.returncode}")
sys.exit(r.returncode)

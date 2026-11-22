/-!
# PoC 4 — Unbounded `Nat` Extraction, Proof Erasure, Self-Certifying Lean Emission, and Verified JSON Codec

Tests `Q5` / `ADR-11`: can Feijoa lower a verified recursive function over
**unbounded `Nat`** (including erasing a proof component from a certified pair)
through a typed `CoreIR`, prove `extract_sound` for all `m n : Nat` (zero
`sorry`), emit a **self-certifying Lean module** whose generated theorem is
checked by Lean's own kernel before native compilation (`lean -c` + `leanc`),
and verify a round-trip JSON boundary codec?

Key design choices tested:
1. Intrinsic well-typed source calculus (`SrcTy`, `WTm`) with `.prop` proof
   components and genuine proof-field erasure (`.prod A .prop ↦ eraseTy A`,
   not leaving dummy `Unit`s in extracted pairs).
2. Typed `CoreIR` (`IRTy`, `IRExpr`) with structural evaluator `IRExpr.eval`
   (no `termination_by`, no `partial`).
3. General soundness theorem `lower_sound` + unbounded `Nat` instantiation
   `certAdd_extract_sound : ∀ m n : Nat, (lower feijoaCertAdd).eval () m n = m + n`.
4. Untrusted pretty-printer `emitLeanModule` that emits a **self-certifying**
   Lean file whose generated theorem `exported_matches_ir` is checked by Lean's
   kernel (eliminating the pretty-printer from the TCB!).
5. Total `List Char`-based JSON codec for `Nat × Nat` with a proved unbounded
   round-trip theorem `decodePairJson_encodePairJson`.
-/

namespace Feijoa.Experiments.NatExtract

/-! ## 1. Source Calculus with Computationally Irrelevant `.prop` Components -/

inductive SrcTy where
  | bool
  | nat
  | prop
  | prod (A B : SrcTy)
  | arr (A B : SrcTy)
  deriving DecidableEq, Repr

@[reducible] def SrcTy.denote : SrcTy → Type
  | .bool => Bool
  | .nat => Nat
  | .prop => Unit
  | .prod A B => A.denote × B.denote
  | .arr A B => A.denote → B.denote

inductive Mem : List α → α → Type where
  | here : Mem (a :: xs) a
  | there : Mem xs a → Mem (b :: xs) a

@[reducible] def EnvSrc : List SrcTy → Type
  | [] => Unit
  | A :: Γ => A.denote × EnvSrc Γ

def EnvSrc.get {Γ : List SrcTy} {A : SrcTy} : Mem Γ A → EnvSrc Γ → A.denote
  | .here, (a, _) => a
  | .there m, (_, ρ) => EnvSrc.get m ρ

inductive WTm : List SrcTy → SrcTy → Type where
  | var : Mem Γ A → WTm Γ A
  | bLit : Bool → WTm Γ .bool
  | nLit : Nat → WTm Γ .nat
  | proof : WTm Γ .prop
  | succ : WTm Γ .nat → WTm Γ .nat
  | ite : WTm Γ .bool → WTm Γ A → WTm Γ A → WTm Γ A
  | natRec : WTm Γ A → WTm Γ (.arr .nat (.arr A A)) → WTm Γ .nat → WTm Γ A
  | pair : WTm Γ A → WTm Γ B → WTm Γ (.prod A B)
  | fst : WTm Γ (.prod A B) → WTm Γ A
  | snd : WTm Γ (.prod A B) → WTm Γ B
  | lam : WTm (A :: Γ) B → WTm Γ (.arr A B)
  | app : WTm Γ (.arr A B) → WTm Γ A → WTm Γ B
  | letIn : WTm Γ A → WTm (A :: Γ) B → WTm Γ B

def WTm.eval {Γ : List SrcTy} {A : SrcTy} : WTm Γ A → EnvSrc Γ → A.denote
  | .var m, ρ => EnvSrc.get m ρ
  | .bLit b, _ => b
  | .nLit n, _ => n
  | .proof, _ => ()
  | .succ n, ρ => Nat.succ (n.eval ρ)
  | .ite c t e, ρ => if c.eval ρ then t.eval ρ else e.eval ρ
  | .natRec z s n, ρ => Nat.rec (z.eval ρ) (fun k ih => s.eval ρ k ih) (n.eval ρ)
  | .pair a b, ρ => (a.eval ρ, b.eval ρ)
  | .fst p, ρ => (p.eval ρ).1
  | .snd p, ρ => (p.eval ρ).2
  | .lam body, ρ => fun x => body.eval (x, ρ)
  | .app f a, ρ => f.eval ρ (a.eval ρ)
  | .letIn e body, ρ => body.eval (e.eval ρ, ρ)

/-! ## 2. Typed `CoreIR` (No `.prop` — Pure Computational Targets Only) -/

inductive IRTy where
  | unit
  | bool
  | nat
  | prod (A B : IRTy)
  | arr (A B : IRTy)
  deriving DecidableEq, Repr

@[reducible] def IRTy.denote : IRTy → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => Nat
  | .prod A B => A.denote × B.denote
  | .arr A B => A.denote → B.denote

@[reducible] def EnvIR : List IRTy → Type
  | [] => Unit
  | A :: Γ => A.denote × EnvIR Γ

def EnvIR.get {Γ : List IRTy} {A : IRTy} : Mem Γ A → EnvIR Γ → A.denote
  | .here, (a, _) => a
  | .there m, (_, ρ) => EnvIR.get m ρ

inductive IRExpr : List IRTy → IRTy → Type where
  | var : Mem Γ A → IRExpr Γ A
  | unitLit : IRExpr Γ .unit
  | bLit : Bool → IRExpr Γ .bool
  | nLit : Nat → IRExpr Γ .nat
  | succ : IRExpr Γ .nat → IRExpr Γ .nat
  | ite : IRExpr Γ .bool → IRExpr Γ A → IRExpr Γ A → IRExpr Γ A
  | natRec : IRExpr Γ A → IRExpr Γ (.arr .nat (.arr A A)) → IRExpr Γ .nat → IRExpr Γ A
  | pair : IRExpr Γ A → IRExpr Γ B → IRExpr Γ (.prod A B)
  | fst : IRExpr Γ (.prod A B) → IRExpr Γ A
  | snd : IRExpr Γ (.prod A B) → IRExpr Γ B
  | lam : IRExpr (A :: Γ) B → IRExpr Γ (.arr A B)
  | app : IRExpr Γ (.arr A B) → IRExpr Γ A → IRExpr Γ B
  | letIn : IRExpr Γ A → IRExpr (A :: Γ) B → IRExpr Γ B

def IRExpr.eval {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → EnvIR Γ → A.denote
  | .var m, ρ => EnvIR.get m ρ
  | .unitLit, _ => ()
  | .bLit b, _ => b
  | .nLit n, _ => n
  | .succ n, ρ => Nat.succ (n.eval ρ)
  | .ite c t e, ρ => if c.eval ρ then t.eval ρ else e.eval ρ
  | .natRec z s n, ρ => Nat.rec (z.eval ρ) (fun k ih => s.eval ρ k ih) (n.eval ρ)
  | .pair a b, ρ => (a.eval ρ, b.eval ρ)
  | .fst p, ρ => (p.eval ρ).1
  | .snd p, ρ => (p.eval ρ).2
  | .lam body, ρ => fun x => body.eval (x, ρ)
  | .app f a, ρ => f.eval ρ (a.eval ρ)
  | .letIn e body, ρ => body.eval (e.eval ρ, ρ)

/-! ## 3. Verified Proof-Erasing Lowering (`SrcTy` → `IRTy`, `WTm` → `IRExpr`)

Key proof-erasure rule: a proof-carrying pair `.prod A .prop` erases directly
to `eraseTy A` (stripping the `.prop` component with zero runtime pair allocation),
while `.prod .prop B` erases directly to `eraseTy B`. -/

@[reducible] def eraseTy : SrcTy → IRTy
  | .bool => .bool
  | .nat => .nat
  | .prop => .unit
  | .prod A .prop => eraseTy A
  | .prod .prop B => eraseTy B
  | .prod A B => .prod (eraseTy A) (eraseTy B)
  | .arr A B => .arr (eraseTy A) (eraseTy B)

@[reducible] def eraseCtx (Γ : List SrcTy) : List IRTy := Γ.map eraseTy

def eraseMem {Γ : List SrcTy} {A : SrcTy} : Mem Γ A → Mem (eraseCtx Γ) (eraseTy A)
  | .here => .here
  | .there m => .there (eraseMem m)

/-- Value correspondence between source denotations and proof-erased IR denotations. -/
def ValRel : ∀ (A : SrcTy), A.denote → (eraseTy A).denote → Prop
  | .bool, v, w => v = w
  | .nat, v, w => v = w
  | .prop, _, _ => True
  | .prod A .prop, (va, _), w => ValRel A va w
  | .prod .prop .bool, (_, vb), w => ValRel .bool vb w
  | .prod .prop .nat, (_, vb), w => ValRel .nat vb w
  | .prod .prop (.prod B1 B2), (_, vb), w => ValRel (.prod B1 B2) vb w
  | .prod .prop (.arr B1 B2), (_, vb), w => ValRel (.arr B1 B2) vb w
  | .prod .bool .bool, (va, vb), (wa, wb) => ValRel .bool va wa ∧ ValRel .bool vb wb
  | .prod .bool .nat, (va, vb), (wa, wb) => ValRel .bool va wa ∧ ValRel .nat vb wb
  | .prod .bool (.prod B1 B2), (va, vb), (wa, wb) => ValRel .bool va wa ∧ ValRel (.prod B1 B2) vb wb
  | .prod .bool (.arr B1 B2), (va, vb), (wa, wb) => ValRel .bool va wa ∧ ValRel (.arr B1 B2) vb wb
  | .prod .nat .bool, (va, vb), (wa, wb) => ValRel .nat va wa ∧ ValRel .bool vb wb
  | .prod .nat .nat, (va, vb), (wa, wb) => ValRel .nat va wa ∧ ValRel .nat vb wb
  | .prod .nat (.prod B1 B2), (va, vb), (wa, wb) => ValRel .nat va wa ∧ ValRel (.prod B1 B2) vb wb
  | .prod .nat (.arr B1 B2), (va, vb), (wa, wb) => ValRel .nat va wa ∧ ValRel (.arr B1 B2) vb wb
  | .prod (.prod A1 A2) .bool, (va, vb), (wa, wb) => ValRel (.prod A1 A2) va wa ∧ ValRel .bool vb wb
  | .prod (.prod A1 A2) .nat, (va, vb), (wa, wb) => ValRel (.prod A1 A2) va wa ∧ ValRel .nat vb wb
  | .prod (.prod A1 A2) (.prod B1 B2), (va, vb), (wa, wb) =>
      ValRel (.prod A1 A2) va wa ∧ ValRel (.prod B1 B2) vb wb
  | .prod (.prod A1 A2) (.arr B1 B2), (va, vb), (wa, wb) =>
      ValRel (.prod A1 A2) va wa ∧ ValRel (.arr B1 B2) vb wb
  | .prod (.arr A1 A2) .bool, (va, vb), (wa, wb) => ValRel (.arr A1 A2) va wa ∧ ValRel .bool vb wb
  | .prod (.arr A1 A2) .nat, (va, vb), (wa, wb) => ValRel (.arr A1 A2) va wa ∧ ValRel .nat vb wb
  | .prod (.arr A1 A2) (.prod B1 B2), (va, vb), (wa, wb) =>
      ValRel (.arr A1 A2) va wa ∧ ValRel (.prod B1 B2) vb wb
  | .prod (.arr A1 A2) (.arr B1 B2), (va, vb), (wa, wb) =>
      ValRel (.arr A1 A2) va wa ∧ ValRel (.arr B1 B2) vb wb
  | .arr A B, f, g => ∀ x y, ValRel A x y → ValRel B (f x) (g y)

def EnvRel : ∀ {Γ : List SrcTy}, EnvSrc Γ → EnvIR (eraseCtx Γ) → Prop
  | [], _, _ => True
  | A :: _, (v, ρs), (w, ρi) => ValRel A v w ∧ EnvRel ρs ρi

theorem envRel_get {Γ : List SrcTy} {A : SrcTy} (m : Mem Γ A)
    {ρs : EnvSrc Γ} {ρi : EnvIR (eraseCtx Γ)} (h : EnvRel ρs ρi) :
    ValRel A (EnvSrc.get m ρs) (EnvIR.get (eraseMem m) ρi) := by
  induction m with
  | here => exact h.1
  | there m ih => exact ih h.2

/-- Lowering helpers for pair/fst/snd that eliminate `.prop` fields cleanly. -/
def lowerPair {Γ : List SrcTy} {A B : SrcTy}
    (ea : IRExpr (eraseCtx Γ) (eraseTy A)) (eb : IRExpr (eraseCtx Γ) (eraseTy B)) :
    IRExpr (eraseCtx Γ) (eraseTy (.prod A B)) :=
  match A, B, ea, eb with
  | _, .prop, ea, _ => ea
  | .prop, .bool, _, eb => eb
  | .prop, .nat, _, eb => eb
  | .prop, .prod _ _, _, eb => eb
  | .prop, .arr _ _, _, eb => eb
  | .bool, .bool, ea, eb => .pair ea eb
  | .bool, .nat, ea, eb => .pair ea eb
  | .bool, .prod _ _, ea, eb => .pair ea eb
  | .bool, .arr _ _, ea, eb => .pair ea eb
  | .nat, .bool, ea, eb => .pair ea eb
  | .nat, .nat, ea, eb => .pair ea eb
  | .nat, .prod _ _, ea, eb => .pair ea eb
  | .nat, .arr _ _, ea, eb => .pair ea eb
  | .prod _ _, .bool, ea, eb => .pair ea eb
  | .prod _ _, .nat, ea, eb => .pair ea eb
  | .prod _ _, .prod _ _, ea, eb => .pair ea eb
  | .prod _ _, .arr _ _, ea, eb => .pair ea eb
  | .arr _ _, .bool, ea, eb => .pair ea eb
  | .arr _ _, .nat, ea, eb => .pair ea eb
  | .arr _ _, .prod _ _, ea, eb => .pair ea eb
  | .arr _ _, .arr _ _, ea, eb => .pair ea eb

def lowerFst {Γ : List SrcTy} {A B : SrcTy}
    (ep : IRExpr (eraseCtx Γ) (eraseTy (.prod A B))) :
    IRExpr (eraseCtx Γ) (eraseTy A) :=
  match A, B, ep with
  | _, .prop, ep => ep
  | .prop, .bool, _ => .unitLit
  | .prop, .nat, _ => .unitLit
  | .prop, .prod _ _, _ => .unitLit
  | .prop, .arr _ _, _ => .unitLit
  | .bool, .bool, ep => .fst ep
  | .bool, .nat, ep => .fst ep
  | .bool, .prod _ _, ep => .fst ep
  | .bool, .arr _ _, ep => .fst ep
  | .nat, .bool, ep => .fst ep
  | .nat, .nat, ep => .fst ep
  | .nat, .prod _ _, ep => .fst ep
  | .nat, .arr _ _, ep => .fst ep
  | .prod _ _, .bool, ep => .fst ep
  | .prod _ _, .nat, ep => .fst ep
  | .prod _ _, .prod _ _, ep => .fst ep
  | .prod _ _, .arr _ _, ep => .fst ep
  | .arr _ _, .bool, ep => .fst ep
  | .arr _ _, .nat, ep => .fst ep
  | .arr _ _, .prod _ _, ep => .fst ep
  | .arr _ _, .arr _ _, ep => .fst ep

def lowerSnd {Γ : List SrcTy} {A B : SrcTy}
    (ep : IRExpr (eraseCtx Γ) (eraseTy (.prod A B))) :
    IRExpr (eraseCtx Γ) (eraseTy B) :=
  match A, B, ep with
  | _, .prop, _ => .unitLit
  | .prop, .bool, ep => ep
  | .prop, .nat, ep => ep
  | .prop, .prod _ _, ep => ep
  | .prop, .arr _ _, ep => ep
  | .bool, .bool, ep => .snd ep
  | .bool, .nat, ep => .snd ep
  | .bool, .prod _ _, ep => .snd ep
  | .bool, .arr _ _, ep => .snd ep
  | .nat, .bool, ep => .snd ep
  | .nat, .nat, ep => .snd ep
  | .nat, .prod _ _, ep => .snd ep
  | .nat, .arr _ _, ep => .snd ep
  | .prod _ _, .bool, ep => .snd ep
  | .prod _ _, .nat, ep => .snd ep
  | .prod _ _, .prod _ _, ep => .snd ep
  | .prod _ _, .arr _ _, ep => .snd ep
  | .arr _ _, .bool, ep => .snd ep
  | .arr _ _, .nat, ep => .snd ep
  | .arr _ _, .prod _ _, ep => .snd ep
  | .arr _ _, .arr _ _, ep => .snd ep

def lower {Γ : List SrcTy} {A : SrcTy} : WTm Γ A → IRExpr (eraseCtx Γ) (eraseTy A)
  | .var m => .var (eraseMem m)
  | .bLit b => .bLit b
  | .nLit n => .nLit n
  | .proof => .unitLit
  | .succ n => .succ (lower n)
  | .ite c t e => .ite (lower c) (lower t) (lower e)
  | .natRec z s n => .natRec (lower z) (lower s) (lower n)
  | .pair a b => lowerPair (lower a) (lower b)
  | .fst p => lowerFst (lower p)
  | .snd p => lowerSnd (lower p)
  | .lam body => .lam (lower body)
  | .app f a => .app (lower f) (lower a)
  | .letIn e body => .letIn (lower e) (lower body)

theorem lowerPair_sound {Γ : List SrcTy} {A B : SrcTy}
    {va : A.denote} {vb : B.denote}
    {ea : IRExpr (eraseCtx Γ) (eraseTy A)} {eb : IRExpr (eraseCtx Γ) (eraseTy B)}
    {ρi : EnvIR (eraseCtx Γ)}
    (ha : ValRel A va (ea.eval ρi)) (hb : ValRel B vb (eb.eval ρi)) :
    ValRel (.prod A B) (va, vb) ((lowerPair ea eb).eval ρi) := by
  cases A <;> cases B <;> simp only [lowerPair, ValRel, IRExpr.eval] at * <;>
    first | exact ha | exact hb | exact ⟨ha, hb⟩

theorem lowerFst_sound {Γ : List SrcTy} {A B : SrcTy}
    {vp : A.denote × B.denote}
    {ep : IRExpr (eraseCtx Γ) (eraseTy (.prod A B))}
    {ρi : EnvIR (eraseCtx Γ)}
    (hp : ValRel (.prod A B) vp (ep.eval ρi)) :
    ValRel A vp.1 ((lowerFst ep).eval ρi) := by
  cases A <;> cases B <;> simp only [lowerFst, ValRel, IRExpr.eval] at * <;>
    first | trivial | exact hp | exact hp.1

theorem lowerSnd_sound {Γ : List SrcTy} {A B : SrcTy}
    {vp : A.denote × B.denote}
    {ep : IRExpr (eraseCtx Γ) (eraseTy (.prod A B))}
    {ρi : EnvIR (eraseCtx Γ)}
    (hp : ValRel (.prod A B) vp (ep.eval ρi)) :
    ValRel B vp.2 ((lowerSnd ep).eval ρi) := by
  cases A <;> cases B <;> simp only [lowerSnd, ValRel, IRExpr.eval] at * <;>
    first | trivial | exact hp | exact hp.2

/-- **General Lowering Soundness (`lower_sound`):**
    For every well-typed source term `t` and related environments, `lower t`
    evaluates to a value logically related to `t.eval`, with all `.prop` fields
    erased. -/
theorem lower_sound {Γ : List SrcTy} {A : SrcTy} (t : WTm Γ A)
    {ρs : EnvSrc Γ} {ρi : EnvIR (eraseCtx Γ)} (hρ : EnvRel ρs ρi) :
    ValRel A (t.eval ρs) ((lower t).eval ρi) := by
  induction t with
  | var m => exact envRel_get m hρ
  | bLit _ => rfl
  | nLit _ => rfl
  | proof => trivial
  | succ n ihn =>
      have h := ihn hρ
      simp only [WTm.eval, lower, IRExpr.eval, ValRel] at h ⊢
      rw [h]
  | ite c t e ihc iht ihe =>
      have hc := ihc hρ
      simp only [ValRel] at hc
      simp only [WTm.eval, lower, IRExpr.eval, hc]
      split
      · exact iht hρ
      · exact ihe hρ
  | natRec z s n ihz ihs ihn =>
      have hn := ihn hρ
      simp only [ValRel] at hn
      simp only [WTm.eval, lower, IRExpr.eval, hn]
      induction ((lower n).eval ρi) with
      | zero => exact ihz hρ
      | succ k ihk => exact ihs hρ k k rfl _ _ ihk
  | pair a b iha ihb => exact lowerPair_sound (iha hρ) (ihb hρ)
  | fst p ihp => exact lowerFst_sound (ihp hρ)
  | snd p ihp => exact lowerSnd_sound (ihp hρ)
  | lam body ihb =>
      intro x y hxy
      exact ihb ⟨hxy, hρ⟩
  | app f a ihf iha =>
      exact ihf hρ _ _ (iha hρ)
  | letIn e body ihe ihb =>
      exact ihb ⟨ihe hρ, hρ⟩

/-! ## 4. Unbounded `Nat` Certified Programs & `extract_sound` -/

/-- Recursive `add : Nat → Nat → Nat` in source syntax: `fun m n => natRec n (fun _ ih => succ ih) m`. -/
def feijoaAdd {Γ : List SrcTy} : WTm Γ (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.natRec (.var .here) (.lam (.lam (.succ (.var .here)))) (.var (.there .here))))

/-- Proof-carrying certified addition: returns `(add m n, proof) : Nat × Prop`.
    Lowering erases `.prop` completely, producing an IR function of type `Nat → Nat → Nat`! -/
def feijoaCertAdd {Γ : List SrcTy} : WTm Γ (.arr .nat (.arr .nat (.prod .nat .prop))) :=
  .lam (.lam (.pair
    (.app (.app feijoaAdd (.var (.there .here))) (.var .here))
    .proof))

/-- Projecting the computational result out of a proof-carrying pair (`fst (certAdd m n)`). -/
def feijoaFstCertAdd : WTm [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.fst (.app (.app feijoaCertAdd (.var (.there .here))) (.var .here))))

theorem feijoaAdd_spec {Γ : List SrcTy} (ρ : EnvSrc Γ) (m n : Nat) :
    (feijoaAdd (Γ := Γ)).eval ρ m n = m + n := by
  induction m with
  | zero => exact (Nat.zero_add n).symm
  | succ k ih =>
      simp only [feijoaAdd, WTm.eval, EnvSrc.get] at ih ⊢
      rw [ih]
      exact (Nat.succ_add k n).symm

/-- Lowered `CoreIR` of `feijoaCertAdd` has type `Nat → Nat → Nat` (proof erased!). -/
def certAddIR : IRExpr [] (.arr .nat (.arr .nat .nat)) := lower (feijoaCertAdd (Γ := []))

/-- **Unbounded `extract_sound` for proof-erased certified `add`:**
    Holds for ALL `m n : Nat` (not just a finite domain!). -/
theorem certAdd_extract_sound : ∀ m n : Nat, certAddIR.eval () m n = m + n := by
  intro m n
  have h := lower_sound (feijoaCertAdd (Γ := [])) (ρs := ()) (ρi := ()) trivial m m rfl n n rfl
  simp only [ValRel, feijoaCertAdd, WTm.eval, EnvSrc.get] at h
  exact h.symm.trans (feijoaAdd_spec (Γ := [.nat, .nat]) (n, m, ()) m n)

/-- **Unbounded `extract_sound` for `fst (certAdd m n)`:** -/
theorem fstCertAdd_extract_sound :
    ∀ m n : Nat, (lower feijoaFstCertAdd).eval () m n = m + n := by
  intro m n
  have h := lower_sound feijoaFstCertAdd (ρs := ()) (ρi := ()) trivial m m rfl n n rfl
  simp only [ValRel, feijoaFstCertAdd, feijoaCertAdd, WTm.eval, EnvSrc.get] at h
  exact h.symm.trans (feijoaAdd_spec (Γ := [.nat, .nat, .nat, .nat]) (n, m, n, m, ()) m n)

/-! ## 5. Verified Total JSON Codec for `Nat × Nat` (Unbounded Round-Trip Proved) -/

def digitToChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

def charToDigit (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _ => none

theorem charToDigit_digitToChar (d : Nat) (hd : d < 10) :
    charToDigit (digitToChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | d + 10 => omega

/-- Total decimal encoder returning digits in MSB-first order (structural on fuel `n + 1`). -/
def encodeNatAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let c := digitToChar (n % 10)
      if n < 10 then c :: acc
      else encodeNatAux fuel (n / 10) (c :: acc)

def encodeNatChars (n : Nat) : List Char := encodeNatAux (n + 1) n []

def decodeNatAcc (acc : Nat) : List Char → Option (Nat × List Char)
  | [] => some (acc, [])
  | c :: cs =>
      match charToDigit c with
      | some d => decodeNatAcc (acc * 10 + d) cs
      | none => some (acc, c :: cs)

def decodeNatPrefix : List Char → Option (Nat × List Char)
  | [] => none
  | c :: cs =>
      match charToDigit c with
      | some d => decodeNatAcc d cs
      | none => none

private theorem decodeNatAcc_append (acc : Nat) (ds rest : List Char)
    (hnone : match rest with | [] => True | c :: _ => charToDigit c = none) :
    ∀ k, decodeNatAcc acc ds = some (k, []) →
      decodeNatAcc acc (ds ++ rest) = some (k, rest) := by
  induction ds generalizing acc with
  | nil =>
      intro k hk
      simp only [decodeNatAcc, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, _⟩ := hk
      cases rest with
      | nil => rfl
      | cons c cs =>
          simp only at hnone
          simp [decodeNatAcc, hnone]
  | cons c cs ih =>
      intro k hk
      simp only [List.cons_append, decodeNatAcc] at hk ⊢
      cases hd : charToDigit c with
      | none => simp [hd] at hk
      | some d =>
          simp only [hd] at hk ⊢
          exact ih (acc * 10 + d) k hk

private theorem encodeNatAux_nonempty : ∀ (fuel n : Nat) (acc : List Char),
    fuel > n → ∃ c cs, encodeNatAux fuel n acc = c :: cs ∧ charToDigit c ≠ none
  | 0, n, _, h => by omega
  | fuel + 1, n, acc, h => by
      simp only [encodeNatAux]
      split
      · rename_i hlt
        refine ⟨digitToChar (n % 10), acc, rfl, ?_⟩
        rw [charToDigit_digitToChar (n % 10) (Nat.mod_lt n (by decide))]
        simp
      · rename_i hge
        have hlt : n / 10 < fuel := by omega
        exact encodeNatAux_nonempty fuel (n / 10) (digitToChar (n % 10) :: acc) hlt

private theorem decodeNatAcc_encodeNatAux (fuel n : Nat) (acc : List Char)
    (hfuel : fuel > n) (init : Nat) :
    decodeNatAcc init (encodeNatAux fuel n acc) =
      decodeNatAcc (init * 10 ^ ((encodeNatAux fuel n []).length) + n) acc := by
  induction fuel generalizing n acc init with
  | zero => omega
  | succ fuel ih =>
      simp only [encodeNatAux]
      split
      · rename_i hlt
        have hmod : n % 10 = n := Nat.mod_eq_of_lt hlt
        simp only [List.length_singleton, Nat.pow_one, decodeNatAcc, hmod,
          charToDigit_digitToChar n hlt]
      · rename_i hge
        have hlt_div : n / 10 < fuel := by omega
        have hlen : (encodeNatAux fuel (n / 10) [digitToChar (n % 10)]).length =
            (encodeNatAux fuel (n / 10) []).length + 1 := by
          have gen : ∀ (f m : Nat) (a b : List Char), f > m →
              (encodeNatAux f m (a ++ b)).length = (encodeNatAux f m a).length + b.length := by
            intro f
            induction f with
            | zero => intro m _ _ hm; omega
            | succ f ihf =>
                intro m a b hm
                simp only [encodeNatAux]
                split
                · simp; omega
                · exact ihf (m / 10) (digitToChar (m % 10) :: a) b (by omega)
          have := gen fuel (n / 10) [] [digitToChar (n % 10)] hlt_div
          simpa using this
        rw [ih (n / 10) (digitToChar (n % 10) :: acc) hlt_div init]
        simp only [decodeNatAcc, charToDigit_digitToChar (n % 10) (Nat.mod_lt n (by decide))]
        rw [hlen, Nat.pow_succ]
        congr 1
        have hdiv : (n / 10) * 10 + n % 10 = n := by omega
        calc (init * 10 ^ (encodeNatAux fuel (n / 10) []).length + n / 10) * 10 + n % 10
            = init * (10 ^ (encodeNatAux fuel (n / 10) []).length * 10) + ((n / 10) * 10 + n % 10) := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          _ = init * (10 ^ (encodeNatAux fuel (n / 10) []).length * 10) + n := by rw [hdiv]

theorem decodeNatPrefix_encodeNatChars (n : Nat) (rest : List Char)
    (hnone : match rest with | [] => True | c :: _ => charToDigit c = none) :
    decodeNatPrefix (encodeNatChars n ++ rest) = some (n, rest) := by
  have hacc : decodeNatAcc 0 (encodeNatChars n) = some (n, []) := by
    unfold encodeNatChars
    rw [decodeNatAcc_encodeNatAux (n + 1) n [] (Nat.lt_succ_self n) 0]
    simp [decodeNatAcc]
  have hne := encodeNatAux_nonempty (n + 1) n [] (Nat.lt_succ_self n)
  rcases hne with ⟨c, cs, hEq, hdig⟩
  have hfull := decodeNatAcc_append 0 (encodeNatChars n) rest hnone n hacc
  unfold encodeNatChars at hfull ⊢
  rw [hEq] at hfull ⊢
  simp only [List.cons_append, decodeNatPrefix, decodeNatAcc] at hfull ⊢
  cases hc : charToDigit c with
  | none => exact absurd hc hdig
  | some d =>
      simp only [hc, Nat.zero_mul, Nat.zero_add] at hfull ⊢
      exact hfull

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def skipSpaces : List Char → List Char
  | [] => []
  | c :: cs => if isWs c then skipSpaces cs else c :: cs

def expectChars : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs => if p == c then expectChars ps cs else none
  | _ :: _, [] => none

theorem expectChars_append (p rest : List Char) :
    expectChars p (p ++ rest) = some rest := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [expectChars, ih]

/-- Canonical JSON object encoding `{"a":<a>,"b":<b>}` over `List Char`. -/
def encodePairChars (a b : Nat) : List Char :=
  ['{', '"', 'a', '"', ':'] ++ encodeNatChars a ++
  [',', '"', 'b', '"', ':'] ++ encodeNatChars b ++ ['}']

def decodePairChars (cs : List Char) : Except String (Nat × Nat) :=
  let cs := skipSpaces cs
  match expectChars ['{'] cs with
  | none => .error "expected '{'"
  | some cs =>
      match expectChars ['"', 'a', '"', ':'] (skipSpaces cs) with
      | none => .error "expected '\"a\":'"
      | some cs =>
          match decodeNatPrefix (skipSpaces cs) with
          | none => .error "expected natural number for 'a'"
          | some (a, cs) =>
              match expectChars [','] (skipSpaces cs) with
              | none => .error "expected ','"
              | some cs =>
                  match expectChars ['"', 'b', '"', ':'] (skipSpaces cs) with
                  | none => .error "expected '\"b\":'"
                  | some cs =>
                      match decodeNatPrefix (skipSpaces cs) with
                      | none => .error "expected natural number for 'b'"
                      | some (b, cs) =>
                          match expectChars ['}'] (skipSpaces cs) with
                          | none => .error "expected '}'"
                          | some cs =>
                              match skipSpaces cs with
                              | [] => .ok (a, b)
                              | _ => .error "trailing garbage after JSON object"

private theorem isWs_digit_false (c : Char) (h : charToDigit c ≠ none) : isWs c = false := by
  cases h1 : (c == ' ')
  · cases h2 : (c == '\t')
    · cases h3 : (c == '\n')
      · cases h4 : (c == '\r')
        · simp [isWs, h1, h2, h3, h4]
        · have heq := beq_iff_eq.mp h4; rw [heq] at h; simp [charToDigit] at h
      · have heq := beq_iff_eq.mp h3; rw [heq] at h; simp [charToDigit] at h
    · have heq := beq_iff_eq.mp h2; rw [heq] at h; simp [charToDigit] at h
  · have heq := beq_iff_eq.mp h1; rw [heq] at h; simp [charToDigit] at h

private theorem skipSpaces_encodeNatChars (n : Nat) (rest : List Char) :
    skipSpaces (encodeNatChars n ++ rest) = encodeNatChars n ++ rest := by
  rcases encodeNatAux_nonempty (n + 1) n [] (Nat.lt_succ_self n) with ⟨c, cs, hEq, hdig⟩
  unfold encodeNatChars
  rw [hEq]
  simp only [List.cons_append, skipSpaces, isWs_digit_false c hdig, Bool.false_eq_true, ↓reduceIte]

/-- **Verified JSON Boundary Codec Round-Trip (ALL unbounded `a b : Nat`):** -/
theorem decodePairChars_encodePairChars (a b : Nat) :
    decodePairChars (encodePairChars a b) = .ok (a, b) := by
  unfold encodePairChars decodePairChars
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  have hs1 : skipSpaces ('{' :: '"' :: 'a' :: '"' :: ':' ::
      (encodeNatChars a ++ ',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}']))) =
      '{' :: '"' :: 'a' :: '"' :: ':' ::
      (encodeNatChars a ++ ',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}'])) := rfl
  have he1 : expectChars ['{'] ('{' :: '"' :: 'a' :: '"' :: ':' ::
      (encodeNatChars a ++ ',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}']))) =
      some ('"' :: 'a' :: '"' :: ':' ::
      (encodeNatChars a ++ ',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}']))) := rfl
  have hs2 : skipSpaces ('"' :: 'a' :: '"' :: ':' ::
      (encodeNatChars a ++ ',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}']))) =
      '"' :: 'a' :: '"' :: ':' ::
      (encodeNatChars a ++ ',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}'])) := rfl
  have he2 : expectChars ['"', 'a', '"', ':'] ('"' :: 'a' :: '"' :: ':' ::
      (encodeNatChars a ++ ',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}']))) =
      some (encodeNatChars a ++ ',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}'])) := rfl
  simp only [hs1, he1, hs2, he2]
  rw [skipSpaces_encodeNatChars a (',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}']))]
  rw [decodeNatPrefix_encodeNatChars a _ (by rfl)]
  have hs3 : skipSpaces (',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}'])) =
      ',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}']) := rfl
  have he3 : expectChars [','] (',' :: '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}'])) =
      some ('"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}'])) := rfl
  have hs4 : skipSpaces ('"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}'])) =
      '"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}']) := rfl
  have he4 : expectChars ['"', 'b', '"', ':'] ('"' :: 'b' :: '"' :: ':' :: (encodeNatChars b ++ ['}'])) =
      some (encodeNatChars b ++ ['}']) := rfl
  simp only [hs3, he3, hs4, he4]
  rw [skipSpaces_encodeNatChars b ['}']]
  rw [decodeNatPrefix_encodeNatChars b ['}'] (by rfl)]
  rfl

def encodeSumJson (n : Nat) : String :=
  String.ofList (['{', '"', 's', 'u', 'm', '"', ':'] ++ encodeNatChars n ++ ['}'])

/-! ## 6. Self-Certifying Lean Emitter (Pretty-Printer Outside TCB!) -/

def emitVarName (depth idx : Nat) : String := s!"x{depth - 1 - idx}"

def memToNat {Γ : List α} {A : α} : Mem Γ A → Nat
  | .here => 0
  | .there m => memToNat m + 1

def emitIRTy : IRTy → String
  | .unit => "Unit"
  | .bool => "Bool"
  | .nat => "Nat"
  | .prod A B => s!"({emitIRTy A} × {emitIRTy B})"
  | .arr A B => s!"({emitIRTy A} → {emitIRTy B})"

def emitIRExpr {Γ : List IRTy} {A : IRTy} : Nat → IRExpr Γ A → String
  | depth, .var m => emitVarName depth (memToNat m)
  | _, .unitLit => "()"
  | _, .bLit true => "true"
  | _, .bLit false => "false"
  | _, .nLit n => s!"{n}"
  | depth, .succ n => s!"(Nat.succ {emitIRExpr depth n})"
  | depth, .ite c t e =>
      s!"(if {emitIRExpr depth c} then {emitIRExpr depth t} else {emitIRExpr depth e})"
  | depth, .natRec z s n =>
      s!"(Nat.rec {emitIRExpr depth z} (fun k ih => {emitIRExpr depth s} k ih) {emitIRExpr depth n})"
  | depth, .pair a b => s!"({emitIRExpr depth a}, {emitIRExpr depth b})"
  | depth, .fst p => s!"({emitIRExpr depth p}).1"
  | depth, .snd p => s!"({emitIRExpr depth p}).2"
  | depth, .lam body =>
      let v := s!"x{depth}"
      s!"(fun {v} => {emitIRExpr (depth + 1) body})"
  | depth, .app f a => s!"({emitIRExpr depth f} {emitIRExpr depth a})"
  | depth, .letIn e body =>
      let v := s!"x{depth}"
      s!"(let {v} := {emitIRExpr depth e}; {emitIRExpr (depth + 1) body})"

/-- Emits a **self-certifying** Lean 4 module containing:
    1. Native `def exported : Nat → Nat → Nat` emitted from `certAddIR`,
    2. A kernel-checked proof `exported_matches_ir : ∀ m n, exported m n = certAddIR.eval () m n := fun _ _ => rfl`,
    3. Composed end-to-end correctness `exported_correct : ∀ m n, exported m n = m + n`,
    4. Native `main` CLI reading JSON `{"a":<a>,"b":<b>}` and printing `{"sum":<a+b>}`. -/
def emitCertAddModule : String :=
  let body := emitIRExpr 0 certAddIR
  String.intercalate "\n" [
    "import Feijoa.Experiments.NatExtract",
    "open Feijoa.Experiments.NatExtract",
    "",
    "-- Generated by Feijoa PoC 4 self-certifying Lean emitter",
    "set_option linter.unusedVariables false in",
    s!"def exported : {emitIRTy (.arr .nat (.arr .nat .nat))} :=",
    s!"  {body}",
    "",
    "-- Kernel-checked certification of the untrusted pretty-printer (unbounded m, n : Nat):",
    "theorem exported_matches_ir (m n : Nat) : exported m n = certAddIR.eval () m n := rfl",
    "",
    "theorem exported_correct (m n : Nat) : exported m n = m + n := by",
    "  rw [exported_matches_ir]",
    "  exact certAdd_extract_sound m n",
    "",
    "#print axioms exported_matches_ir",
    "#print axioms exported_correct",
    "",
    "def main (args : List String) : IO UInt32 := do",
    "  match args with",
    "  | [json] =>",
    "      match decodePairChars json.toList with",
    "      | .ok (a, b) =>",
    "          IO.println (encodeSumJson (exported a b))",
    "          return 0",
    "      | .error err =>",
    "          IO.eprintln s!\"invalid JSON input: {err}\"",
    "          return 1",
    "  | _ =>",
    "      IO.eprintln \"usage: extracted-add '{\\\"a\\\":17,\\\"b\\\":25}'\"",
    "      return 2",
    ""
  ]

#print axioms lower_sound
#print axioms certAdd_extract_sound
#print axioms fstCertAdd_extract_sound
#print axioms decodePairChars_encodePairChars

end Feijoa.Experiments.NatExtract

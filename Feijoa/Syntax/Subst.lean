import Feijoa.Syntax.Term

/-!
# Zero-Cast Dual-Scope Substitutions (`Feijoa.Syntax.Subst`)

Dimension substitutions (`dsubst`), term renamings (`tren`), parallel term
substitutions (`tsubst`), single/double substitution helpers, closed weakening,
and context lookup/reindexing for Fragment `F1`.
-/

namespace Feijoa.Syntax

/-! ## Term Renamings (`TRen`) -/

/-- Term variable renaming from scope `n` to scope `m`. -/
abbrev TRen (m n : Nat) := Fin n → Fin m

namespace TRen

def id {n : Nat} : TRen n n := fun x => x

def comp {p m n : Nat} (ρ₂ : TRen p m) (ρ₁ : TRen m n) : TRen p n :=
  fun x => ρ₂ (ρ₁ x)

def shift {n : Nat} : TRen (n + 1) n := Fin.succ

def lift {m n : Nat} (ρ : TRen m n) : TRen (m + 1) (n + 1) :=
  Fin.cases 0 (fun x => (ρ x).succ)

def lift2 {m n : Nat} (ρ : TRen m n) : TRen (m + 2) (n + 2) :=
  lift (lift ρ)

/-- Unique renaming from empty term scope `0` to any scope `n`. -/
def closed {n : Nat} : TRen n 0 := Fin.elim0

end TRen

/-! ## Dimension Substitution (`dsubst`) -/

mutual
  def Ty.dsubst {k d n : Nat} (σ : DSub k d) : Ty d n → Ty k n
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.dsubst σ) (B.dsubst σ)
    | .pi A B => .pi (A.dsubst σ) (B.dsubst σ)
    | .sigma A B => .sigma (A.dsubst σ) (B.dsubst σ)
    | .pathP A a0 a1 => .pathP (A.dsubst (DSub.lift σ)) (a0.dsubst σ) (a1.dsubst σ)

  def Tm.dsubst {k d n : Nat} (σ : DSub k d) : Tm d n → Tm k n
    | .var x => .var x
    | .const c => .const c
    | .emptyRec C t => .emptyRec (C.dsubst σ) (t.dsubst σ)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 => .boolRec (C.dsubst σ) (t.dsubst σ) (u0.dsubst σ) (u1.dsubst σ)
    | .zero => .zero
    | .succ t => .succ (t.dsubst σ)
    | .natRec C z s t => .natRec (C.dsubst σ) (z.dsubst σ) (s.dsubst σ) (t.dsubst σ)
    | .inl t => .inl (t.dsubst σ)
    | .inr t => .inr (t.dsubst σ)
    | .sumRec C u v t => .sumRec (C.dsubst σ) (u.dsubst σ) (v.dsubst σ) (t.dsubst σ)
    | .lam A t => .lam (A.dsubst σ) (t.dsubst σ)
    | .app f u => .app (f.dsubst σ) (u.dsubst σ)
    | .pair t u => .pair (t.dsubst σ) (u.dsubst σ)
    | .fst t => .fst (t.dsubst σ)
    | .snd t => .snd (t.dsubst σ)
    | .plam t => .plam (t.dsubst (DSub.lift σ))
    | .papp p r => .papp (p.dsubst σ) (r.subst σ)
    | .abort => .abort
    | .split φ t ψ u => .split (φ.dsubst σ) (t.dsubst σ) (ψ.dsubst σ) (u.dsubst σ)
    | .com A r r' φ t b =>
        .com (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
          (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ)
    | .fhcom A r r' φ t b =>
        .fhcom (A.dsubst σ) (r.subst σ) (r'.subst σ)
          (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ)
    | .ann t A => .ann (t.dsubst σ) (A.dsubst σ)
end

/-! ## Term Variable Renaming (`tren`) -/

mutual
  def Ty.tren {d m n : Nat} (ρ : TRen m n) : Ty d n → Ty d m
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.tren ρ) (B.tren ρ)
    | .pi A B => .pi (A.tren ρ) (B.tren (TRen.lift ρ))
    | .sigma A B => .sigma (A.tren ρ) (B.tren (TRen.lift ρ))
    | .pathP A a0 a1 => .pathP (A.tren ρ) (a0.tren ρ) (a1.tren ρ)

  def Tm.tren {d m n : Nat} (ρ : TRen m n) : Tm d n → Tm d m
    | .var x => .var (ρ x)
    | .const c => .const c
    | .emptyRec C t => .emptyRec (C.tren (TRen.lift ρ)) (t.tren ρ)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 => .boolRec (C.tren (TRen.lift ρ)) (t.tren ρ) (u0.tren ρ) (u1.tren ρ)
    | .zero => .zero
    | .succ t => .succ (t.tren ρ)
    | .natRec C z s t => .natRec (C.tren (TRen.lift ρ)) (z.tren ρ) (s.tren (TRen.lift2 ρ)) (t.tren ρ)
    | .inl t => .inl (t.tren ρ)
    | .inr t => .inr (t.tren ρ)
    | .sumRec C u v t =>
        .sumRec (C.tren (TRen.lift ρ)) (u.tren (TRen.lift ρ)) (v.tren (TRen.lift ρ)) (t.tren ρ)
    | .lam A t => .lam (A.tren ρ) (t.tren (TRen.lift ρ))
    | .app f u => .app (f.tren ρ) (u.tren ρ)
    | .pair t u => .pair (t.tren ρ) (u.tren ρ)
    | .fst t => .fst (t.tren ρ)
    | .snd t => .snd (t.tren ρ)
    | .plam t => .plam (t.tren ρ)
    | .papp p r => .papp (p.tren ρ) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.tren ρ) ψ (u.tren ρ)
    | .com A r r' φ t b => .com (A.tren ρ) r r' φ (t.tren ρ) (b.tren ρ)
    | .fhcom A r r' φ t b => .fhcom (A.tren ρ) r r' φ (t.tren ρ) (b.tren ρ)
    | .ann t A => .ann (t.tren ρ) (A.tren ρ)
end

/-! ## Parallel Term Substitution (`TSub`, `tsubst`) -/

/-- Parallel term substitution mapping `n` term variables to terms in `(d, m)`. -/
abbrev TSub (d m n : Nat) := Fin n → Tm d m

namespace TSub

def id {d n : Nat} : TSub d n n := Tm.var

def ofRen {d m n : Nat} (ρ : TRen m n) : TSub d m n :=
  fun x => .var (ρ x)

def shift {d n : Nat} : TSub d (n + 1) n :=
  ofRen TRen.shift

def lift {d m n : Nat} (γ : TSub d m n) : TSub d (m + 1) (n + 1) :=
  Fin.cases (.var 0) (fun x => (γ x).tren TRen.shift)

def lift2 {d m n : Nat} (γ : TSub d m n) : TSub d (m + 2) (n + 2) :=
  lift (lift γ)

/-- Substitute `u` for the innermost term variable `0`. -/
def single {d n : Nat} (u : Tm d n) : TSub d n (n + 1) :=
  Fin.cases u Tm.var

/-- Replace innermost term variable `0` by `u` in scope `n + 1`, keeping older variables shifted. -/
def replace0 {d n : Nat} (u : Tm d (n + 1)) : TSub d (n + 1) (n + 1) :=
  Fin.cases u (fun x => .var x.succ)

/-- Substitute `u0` for innermost `0` and `u1` for `1` (used in `natRec` β). -/
def pair2 {d n : Nat} (u1 u0 : Tm d n) : TSub d n (n + 2) :=
  Fin.cases u0 (Fin.cases u1 Tm.var)

/-- Apply a dimension substitution pointwise to a term substitution. -/
def dsubst {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) : TSub k m n :=
  fun x => (γ x).dsubst σ

/-- Shift a term substitution under one fresh dimension binder (`γ↑_dim`). -/
def dshift {d m n : Nat} (γ : TSub d m n) : TSub (d + 1) m n :=
  dsubst DSub.shift γ

/-- Unique term substitution from empty term scope `0` to `(d, n)`. -/
def closed {d n : Nat} : TSub d n 0 := Fin.elim0

/-- Substitution `C[succ n / x]` mapping `Γ, x : Nat` into `Γ, n : Nat, r : C`. -/
def natStep {d n : Nat} : TSub d (n + 2) (n + 1) :=
  Fin.cases (.succ (.var 1)) (fun x => .var x.succ.succ)

/-- Substitution `C[inl y / x]` mapping `Γ, x : Sum A B` into `Γ, y : A`. -/
def inlSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inl (.var 0)) (fun x => .var x.succ)

/-- Substitution `C[inr z / x]` mapping `Γ, x : Sum A B` into `Γ, z : B`. -/
def inrSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inr (.var 0)) (fun x => .var x.succ)

end TSub

mutual
  def Ty.tsubst {d m n : Nat} (γ : TSub d m n) : Ty d n → Ty d m
    | .empty => .empty
    | .unit => .unit
    | .bool => .bool
    | .nat => .nat
    | .sum A B => .sum (A.tsubst γ) (B.tsubst γ)
    | .pi A B => .pi (A.tsubst γ) (B.tsubst (TSub.lift γ))
    | .sigma A B => .sigma (A.tsubst γ) (B.tsubst (TSub.lift γ))
    | .pathP A a0 a1 => .pathP (A.tsubst (TSub.dshift γ)) (a0.tsubst γ) (a1.tsubst γ)

  def Tm.tsubst {d m n : Nat} (γ : TSub d m n) : Tm d n → Tm d m
    | .var x => γ x
    | .const c => .const c
    | .emptyRec C t => .emptyRec (C.tsubst (TSub.lift γ)) (t.tsubst γ)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 => .boolRec (C.tsubst (TSub.lift γ)) (t.tsubst γ) (u0.tsubst γ) (u1.tsubst γ)
    | .zero => .zero
    | .succ t => .succ (t.tsubst γ)
    | .natRec C z s t => .natRec (C.tsubst (TSub.lift γ)) (z.tsubst γ) (s.tsubst (TSub.lift2 γ)) (t.tsubst γ)
    | .inl t => .inl (t.tsubst γ)
    | .inr t => .inr (t.tsubst γ)
    | .sumRec C u v t =>
        .sumRec (C.tsubst (TSub.lift γ)) (u.tsubst (TSub.lift γ)) (v.tsubst (TSub.lift γ)) (t.tsubst γ)
    | .lam A t => .lam (A.tsubst γ) (t.tsubst (TSub.lift γ))
    | .app f u => .app (f.tsubst γ) (u.tsubst γ)
    | .pair t u => .pair (t.tsubst γ) (u.tsubst γ)
    | .fst t => .fst (t.tsubst γ)
    | .snd t => .snd (t.tsubst γ)
    | .plam t => .plam (t.tsubst (TSub.dshift γ))
    | .papp p r => .papp (p.tsubst γ) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.tsubst γ) ψ (u.tsubst γ)
    | .com A r r' φ t b =>
        .com (A.tsubst (TSub.dshift γ)) r r' φ (t.tsubst (TSub.dshift γ)) (b.tsubst γ)
    | .fhcom A r r' φ t b =>
        .fhcom (A.tsubst γ) r r' φ (t.tsubst (TSub.dshift γ)) (b.tsubst γ)
    | .ann t A => .ann (t.tsubst γ) (A.tsubst γ)
end

/-- Composition of parallel term substitutions `(δ ∘ γ)(x) := (γ x).tsubst δ`. -/
def TSub.comp {d p m n : Nat} (δ : TSub d p m) (γ : TSub d m n) : TSub d p n :=
  fun x => (γ x).tsubst δ

/-! ## Single-Variable & Closed-Weakening Abbreviations -/

abbrev Ty.dshift {d n : Nat} (A : Ty d n) : Ty (d + 1) n := A.dsubst DSub.shift
abbrev Tm.dshift {d n : Nat} (t : Tm d n) : Tm (d + 1) n := t.dsubst DSub.shift

abbrev Ty.dsubst1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) : Ty d n := A.dsubst (DSub.single r)
abbrev Tm.dsubst1 {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) : Tm d n := t.dsubst (DSub.single r)

abbrev Ty.tshift {d n : Nat} (A : Ty d n) : Ty d (n + 1) := A.tren TRen.shift
abbrev Tm.tshift {d n : Nat} (t : Tm d n) : Tm d (n + 1) := t.tren TRen.shift

abbrev Ty.tsubst1 {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) : Ty d n := A.tsubst (TSub.single u)
abbrev Tm.tsubst1 {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) : Tm d n := t.tsubst (TSub.single u)

abbrev Ty.tsubst2 {d n : Nat} (A : Ty d (n + 2)) (u1 u0 : Tm d n) : Ty d n := A.tsubst (TSub.pair2 u1 u0)
abbrev Tm.tsubst2 {d n : Nat} (t : Tm d (n + 2)) (u1 u0 : Tm d n) : Tm d n := t.tsubst (TSub.pair2 u1 u0)

/-- Weaken a closed type `Ty 0 0` into any `(d, n)` scope. -/
abbrev Ty.closedShift {d n : Nat} (A : Ty 0 0) : Ty d n :=
  (A.dsubst DSub.closed).tren TRen.closed

/-- Weaken a closed term `Tm 0 0` into any `(d, n)` scope. -/
abbrev Tm.closedShift {d n : Nat} (t : Tm 0 0) : Tm d n :=
  (t.dsubst DSub.closed).tren TRen.closed

/-! ## Derived Cubical Operations (`coe`, `hcom`) & Kan `com` Reducts -/

/-- Coercion along a line of types (`rule-sheet.md` §2.3): `coe A r r' b := com A r r' ⊥ abort b`. -/
def Tm.coe {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n :=
  .com A r r' .cbot .abort b

/-- Homogeneous Kan composition (`rule-sheet.md` §2.3): `hcom A r r' φ t b := com (_. A) r r' φ t b`. -/
def Tm.hcom {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .com A.dshift r r' φ t b

/-- Angiuli et al. §2.8: `com (i . Π (x : A) B) r r' φ (i . t) b`. -/
def comPiReduct {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let back : Tm (d + 1) (n + 1) :=
    Tm.coe ((A.tshift).dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)
  let backAtR : Tm d (n + 1) :=
    Tm.coe A.tshift r' r (.var 0)
  let B' : Ty (d + 1) (n + 1) := B.tsubst (TSub.replace0 back)
  let tube : Tm (d + 1) (n + 1) := .app t.tshift back
  let cap : Tm d (n + 1) := .app b.tshift backAtR
  .lam (A.dsubst1 r') (.com B' r r' φ tube cap)

/-- Angiuli et al. §2.9: `com (i . Σ (x : A) B) r r' φ (i . t) b`. -/
def comSigmaReduct {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let fstFill : Tm (d + 1) n :=
    .com (A.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
  let p1 : Tm d n := .com A r r' φ (.fst t) (.fst b)
  let p2 : Tm d n := .com (B.tsubst1 fstFill) r r' φ (.snd t) (.snd b)
  .pair p1 p2

/-- Angiuli et al. §2.10: `com (i . PathP (j . A) a0 a1) r r' φ (i . t) b`. -/
def comPathPReduct {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let φ_ext : Cof (d + 1) := .cor φ.dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
  let tube : Tm (d + 2) n :=
    .split φ.dshift.dshift (.papp (t.dsubst DSub.wk1) (.var 1))
      (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
      (.split (.ceq (.var 1) .zero) (a0.dsubst DSub.wk1)
              (.ceq (.var 1) .one) (a1.dsubst DSub.wk1))
  let cap : Tm (d + 1) n := .papp b.dshift (.var 0)
  .plam (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube cap)

/-- Filler term `fhcom A r↑ i φ↑ t[wk1] b↑` used by eliminators on `fhcom`. -/
def fhcomFill {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) : Tm (d + 1) n :=
  .fhcom A.dshift r.dshift (.var 0) φ.dshift (t.dsubst DSub.wk1) b.dshift

/-! ## Context Lookup and Dimension Reindexing -/

namespace Ctx

/-- Look up variable `x : Fin n` in `Γ : Ctx d n`, weakened to full scope `n`. -/
def lookup {d : Nat} : ∀ {n : Nat}, Ctx d n → Fin n → Ty d n
  | _ + 1, .snoc _ A, ⟨0, _⟩ => A.tshift
  | _ + 1, .snoc Γ _, ⟨k + 1, hk⟩ => (Γ.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩).tshift

@[simp] theorem lookup_zero {d n : Nat} (Γ : Ctx d n) (A : Ty d n) :
    (Ctx.snoc Γ A).lookup 0 = A.tshift := rfl

@[simp] theorem lookup_succ {d n : Nat} (Γ : Ctx d n) (A : Ty d n) (x : Fin n) :
    (Ctx.snoc Γ A).lookup x.succ = (Γ.lookup x).tshift := rfl

/-- Apply a dimension substitution to every type in a local context `Γ`. -/
def dsubst {k d : Nat} (σ : DSub k d) : ∀ {n : Nat}, Ctx d n → Ctx k n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => .snoc (Γ.dsubst σ) (A.dsubst σ)

/-- Shift every type in `Γ` under one fresh dimension binder (`Γ↑_dim`). -/
abbrev dshift {d n : Nat} (Γ : Ctx d n) : Ctx (d + 1) n :=
  Γ.dsubst DSub.shift

end Ctx

end Feijoa.Syntax

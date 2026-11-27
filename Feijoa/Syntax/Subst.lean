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

def lift3 {m n : Nat} (ρ : TRen m n) : TRen (m + 3) (n + 3) :=
  lift (lift2 ρ)

/-- Renaming mapping `Γ, x : List A` into `Γ, h : A, t : List A` via `x ↦ t` (`var 0`),
    weakening older variables by 2 (used for the `rec : C[t]` binder of `listRec`). -/
def listMotive {n : Nat} : TRen (n + 2) (n + 1) :=
  Fin.cases 0 (fun x => x.succ.succ)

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
    | .u l => .u l
    | .el a => .el (a.dsubst σ)
    | .glue φ T e B => .glue (φ.dsubst σ) (T.dsubst σ) (e.dsubst σ) (B.dsubst σ)
    | .list A => .list (A.dsubst σ)
    | .s1 => .s1
    | .susp A => .susp (A.dsubst σ)
    | .trunc A => .trunc (A.dsubst σ)
    | .id A a0 a1 => .id (A.dsubst σ) (a0.dsubst σ) (a1.dsubst σ)

  def Tm.dsubst {k d n : Nat} (σ : DSub k d) : Tm d n → Tm k n
    | .var x => .var x
    | .const c ls => .const c ls
    | .emptyRec C t => .emptyRec (C.dsubst σ) (t.dsubst σ)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 => .boolRec (C.dsubst σ) (t.dsubst σ) (u0.dsubst σ) (u1.dsubst σ)
    | .zero => .zero
    | .natLit k => .natLit k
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
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b => .cSum (a.dsubst σ) (b.dsubst σ)
    | .cPi a b => .cPi (a.dsubst σ) (b.dsubst σ)
    | .cSigma a b => .cSigma (a.dsubst σ) (b.dsubst σ)
    | .cPathP a a0 a1 => .cPathP (a.dsubst (DSub.lift σ)) (a0.dsubst σ) (a1.dsubst σ)
    | .cGlue φ t e b => .cGlue (φ.dsubst σ) (t.dsubst σ) (e.dsubst σ) (b.dsubst σ)
    | .lift a => .lift (a.dsubst σ)
    | .glueTm φ T e B t a =>
        .glueTm (φ.dsubst σ) (T.dsubst σ) (e.dsubst σ) (B.dsubst σ) (t.dsubst σ) (a.dsubst σ)
    | .unglue φ e B g => .unglue (φ.dsubst σ) (e.dsubst σ) (B.dsubst σ) (g.dsubst σ)
    | .nil => .nil
    | .cons h t => .cons (h.dsubst σ) (t.dsubst σ)
    | .listRec C z c xs => .listRec (C.dsubst σ) (z.dsubst σ) (c.dsubst σ) (xs.dsubst σ)
    | .cList a => .cList (a.dsubst σ)
    | .base => .base
    | .loop r => .loop (r.subst σ)
    | .s1Rec C b l x => .s1Rec (C.dsubst σ) (b.dsubst σ) (l.dsubst (DSub.lift σ)) (x.dsubst σ)
    | .cS1 l => .cS1 l
    | .north => .north
    | .south => .south
    | .merid a r => .merid (a.dsubst σ) (r.subst σ)
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.dsubst σ) (nTerm.dsubst σ) (sTerm.dsubst σ) (m.dsubst (DSub.lift σ)) (x.dsubst σ)
    | .coeSusp A r r' b =>
        .coeSusp (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ) (b.dsubst σ)
    | .cSusp a => .cSusp (a.dsubst σ)
    | .inTrunc a => .inTrunc (a.dsubst σ)
    | .squash x y r => .squash (x.dsubst σ) (y.dsubst σ) (r.subst σ)
    | .truncRec C f sq x => .truncRec (C.dsubst σ) (f.dsubst σ) (sq.dsubst σ) (x.dsubst σ)
    | .coeTrunc A r r' b =>
        .coeTrunc (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ) (b.dsubst σ)
    | .cTrunc a => .cTrunc (a.dsubst σ)
    | .idIn φ p => .idIn (φ.dsubst σ) (p.dsubst σ)
    | .idRec A a0 C dTerm e =>
        .idRec (A.dsubst σ) (a0.dsubst σ) (C.dsubst σ) (dTerm.dsubst σ) (e.dsubst σ)
    | .coeId A a0 a1 r r' b =>
        .coeId (A.dsubst (DSub.lift σ)) (a0.dsubst (DSub.lift σ)) (a1.dsubst (DSub.lift σ))
          (r.subst σ) (r'.subst σ) (b.dsubst σ)
    | .cId a a0 a1 => .cId (a.dsubst σ) (a0.dsubst σ) (a1.dsubst σ)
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
    | .u l => .u l
    | .el a => .el (a.tren ρ)
    | .glue φ T e B => .glue φ (T.tren ρ) (e.tren ρ) (B.tren ρ)
    | .list A => .list (A.tren ρ)
    | .s1 => .s1
    | .susp A => .susp (A.tren ρ)
    | .trunc A => .trunc (A.tren ρ)
    | .id A a0 a1 => .id (A.tren ρ) (a0.tren ρ) (a1.tren ρ)

  def Tm.tren {d m n : Nat} (ρ : TRen m n) : Tm d n → Tm d m
    | .var x => .var (ρ x)
    | .const c ls => .const c ls
    | .emptyRec C t => .emptyRec (C.tren (TRen.lift ρ)) (t.tren ρ)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 => .boolRec (C.tren (TRen.lift ρ)) (t.tren ρ) (u0.tren ρ) (u1.tren ρ)
    | .zero => .zero
    | .natLit k => .natLit k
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
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b => .cSum (a.tren ρ) (b.tren ρ)
    | .cPi a b => .cPi (a.tren ρ) (b.tren (TRen.lift ρ))
    | .cSigma a b => .cSigma (a.tren ρ) (b.tren (TRen.lift ρ))
    | .cPathP a a0 a1 => .cPathP (a.tren ρ) (a0.tren ρ) (a1.tren ρ)
    | .cGlue φ t e b => .cGlue φ (t.tren ρ) (e.tren ρ) (b.tren ρ)
    | .lift a => .lift (a.tren ρ)
    | .glueTm φ T e B t a => .glueTm φ (T.tren ρ) (e.tren ρ) (B.tren ρ) (t.tren ρ) (a.tren ρ)
    | .unglue φ e B g => .unglue φ (e.tren ρ) (B.tren ρ) (g.tren ρ)
    | .nil => .nil
    | .cons h t => .cons (h.tren ρ) (t.tren ρ)
    | .listRec C z c xs =>
        .listRec (C.tren (TRen.lift ρ)) (z.tren ρ) (c.tren (TRen.lift3 ρ)) (xs.tren ρ)
    | .cList a => .cList (a.tren ρ)
    | .base => .base
    | .loop r => .loop r
    | .s1Rec C b l x => .s1Rec (C.tren (TRen.lift ρ)) (b.tren ρ) (l.tren ρ) (x.tren ρ)
    | .cS1 l => .cS1 l
    | .north => .north
    | .south => .south
    | .merid a r => .merid (a.tren ρ) r
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.tren (TRen.lift ρ)) (nTerm.tren ρ) (sTerm.tren ρ) (m.tren (TRen.lift ρ)) (x.tren ρ)
    | .coeSusp A r r' b => .coeSusp (A.tren ρ) r r' (b.tren ρ)
    | .cSusp a => .cSusp (a.tren ρ)
    | .inTrunc a => .inTrunc (a.tren ρ)
    | .squash x y r => .squash (x.tren ρ) (y.tren ρ) r
    | .truncRec C f sq x =>
        .truncRec (C.tren (TRen.lift ρ)) (f.tren (TRen.lift ρ)) (sq.tren ρ) (x.tren ρ)
    | .coeTrunc A r r' b => .coeTrunc (A.tren ρ) r r' (b.tren ρ)
    | .cTrunc a => .cTrunc (a.tren ρ)
    | .idIn φ p => .idIn φ (p.tren ρ)
    | .idRec A a0 C dTerm e =>
        .idRec (A.tren ρ) (a0.tren ρ) (C.tren (TRen.lift2 ρ)) (dTerm.tren ρ) (e.tren ρ)
    | .coeId A a0 a1 r r' b => .coeId (A.tren ρ) (a0.tren ρ) (a1.tren ρ) r r' (b.tren ρ)
    | .cId a a0 a1 => .cId (a.tren ρ) (a0.tren ρ) (a1.tren ρ)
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

def lift3 {d m n : Nat} (γ : TSub d m n) : TSub d (m + 3) (n + 3) :=
  lift (lift2 γ)

/-- Substitute `u` for the innermost term variable `0`. -/
def single {d n : Nat} (u : Tm d n) : TSub d n (n + 1) :=
  Fin.cases u Tm.var

/-- Replace innermost term variable `0` by `u` in scope `n + 1`, keeping older variables shifted. -/
def replace0 {d n : Nat} (u : Tm d (n + 1)) : TSub d (n + 1) (n + 1) :=
  Fin.cases u (fun x => .var x.succ)

/-- Substitute `u0` for innermost `0` and `u1` for `1` (used in `natRec` β). -/
def pair2 {d n : Nat} (u1 u0 : Tm d n) : TSub d n (n + 2) :=
  Fin.cases u0 (Fin.cases u1 Tm.var)

/-- Substitute `u0` for `0`, `u1` for `1`, and `u2` for `2` (used in `listRec` β). -/
def pair3 {d n : Nat} (u2 u1 u0 : Tm d n) : TSub d n (n + 3) :=
  Fin.cases u0 (Fin.cases u1 (Fin.cases u2 Tm.var))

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

/-- Substitution `C[cons h t / x]` mapping `Γ, x : List A` into `Γ, h : A, t : List A, r : C[t]`. -/
def listStep {d n : Nat} : TSub d (n + 3) (n + 1) :=
  Fin.cases (.cons (.var 2) (.var 1)) (fun x => .var x.succ.succ.succ)

/-- Substitution `C[inl y / x]` mapping `Γ, x : Sum A B` into `Γ, y : A`. -/
def inlSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inl (.var 0)) (fun x => .var x.succ)

/-- Substitution `C[inr z / x]` mapping `Γ, x : Sum A B` into `Γ, z : B`. -/
def inrSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inr (.var 0)) (fun x => .var x.succ)

/-- Substitution `C↑[merid a i / x]` mapping `Γ↑, x : Susp A↑` into `Γ↑, a : A↑` (dim `0` = `i`). -/
def suspMerid {d n : Nat} : TSub (d + 1) (n + 1) (n + 1) :=
  Fin.cases (.merid (.var 0) (.var 0)) (fun x => .var x.succ)

/-- Substitution `C[inTrunc a / x]` mapping `Γ, x : Trunc A` into `Γ, a : A`. -/
def inTruncSub {d n : Nat} : TSub d (n + 1) (n + 1) :=
  Fin.cases (.inTrunc (.var 0)) (fun x => .var x.succ)

/-- Substitution `C↑[squash x y i / z]` mapping `Γ↑, z : Trunc A↑` into `Γ↑, x, y, u, v` (dim `0` = `i`). -/
def truncSquash {d n : Nat} : TSub (d + 1) (n + 4) (n + 1) :=
  Fin.cases (.squash (.var 3) (.var 2) (.var 0)) (fun x => .var x.succ.succ.succ.succ)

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
    | .u l => .u l
    | .el a => .el (a.tsubst γ)
    | .glue φ T e B => .glue φ (T.tsubst γ) (e.tsubst γ) (B.tsubst γ)
    | .list A => .list (A.tsubst γ)
    | .s1 => .s1
    | .susp A => .susp (A.tsubst γ)
    | .trunc A => .trunc (A.tsubst γ)
    | .id A a0 a1 => .id (A.tsubst γ) (a0.tsubst γ) (a1.tsubst γ)

  def Tm.tsubst {d m n : Nat} (γ : TSub d m n) : Tm d n → Tm d m
    | .var x => γ x
    | .const c ls => .const c ls
    | .emptyRec C t => .emptyRec (C.tsubst (TSub.lift γ)) (t.tsubst γ)
    | .tt => .tt
    | .true => .true
    | .false => .false
    | .boolRec C t u0 u1 => .boolRec (C.tsubst (TSub.lift γ)) (t.tsubst γ) (u0.tsubst γ) (u1.tsubst γ)
    | .zero => .zero
    | .natLit k => .natLit k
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
    | .cEmpty l => .cEmpty l
    | .cUnit l => .cUnit l
    | .cBool l => .cBool l
    | .cNat l => .cNat l
    | .cU l j => .cU l j
    | .cSum a b => .cSum (a.tsubst γ) (b.tsubst γ)
    | .cPi a b => .cPi (a.tsubst γ) (b.tsubst (TSub.lift γ))
    | .cSigma a b => .cSigma (a.tsubst γ) (b.tsubst (TSub.lift γ))
    | .cPathP a a0 a1 => .cPathP (a.tsubst (TSub.dshift γ)) (a0.tsubst γ) (a1.tsubst γ)
    | .cGlue φ t e b => .cGlue φ (t.tsubst γ) (e.tsubst γ) (b.tsubst γ)
    | .lift a => .lift (a.tsubst γ)
    | .glueTm φ T e B t a =>
        .glueTm φ (T.tsubst γ) (e.tsubst γ) (B.tsubst γ) (t.tsubst γ) (a.tsubst γ)
    | .unglue φ e B g => .unglue φ (e.tsubst γ) (B.tsubst γ) (g.tsubst γ)
    | .nil => .nil
    | .cons h t => .cons (h.tsubst γ) (t.tsubst γ)
    | .listRec C z c xs =>
        .listRec (C.tsubst (TSub.lift γ)) (z.tsubst γ) (c.tsubst (TSub.lift3 γ)) (xs.tsubst γ)
    | .cList a => .cList (a.tsubst γ)
    | .base => .base
    | .loop r => .loop r
    | .s1Rec C b l x =>
        .s1Rec (C.tsubst (TSub.lift γ)) (b.tsubst γ) (l.tsubst (TSub.dshift γ)) (x.tsubst γ)
    | .cS1 l => .cS1 l
    | .north => .north
    | .south => .south
    | .merid a r => .merid (a.tsubst γ) r
    | .suspRec C nTerm sTerm m x =>
        .suspRec (C.tsubst (TSub.lift γ)) (nTerm.tsubst γ) (sTerm.tsubst γ)
          (m.tsubst (TSub.lift (TSub.dshift γ))) (x.tsubst γ)
    | .coeSusp A r r' b => .coeSusp (A.tsubst (TSub.dshift γ)) r r' (b.tsubst γ)
    | .cSusp a => .cSusp (a.tsubst γ)
    | .inTrunc a => .inTrunc (a.tsubst γ)
    | .squash x y r => .squash (x.tsubst γ) (y.tsubst γ) r
    | .truncRec C f sq x =>
        .truncRec (C.tsubst (TSub.lift γ)) (f.tsubst (TSub.lift γ)) (sq.tsubst γ) (x.tsubst γ)
    | .coeTrunc A r r' b => .coeTrunc (A.tsubst (TSub.dshift γ)) r r' (b.tsubst γ)
    | .cTrunc a => .cTrunc (a.tsubst γ)
    | .idIn φ p => .idIn φ (p.tsubst γ)
    | .idRec A a0 C dTerm e =>
        .idRec (A.tsubst γ) (a0.tsubst γ) (C.tsubst (TSub.lift2 γ)) (dTerm.tsubst γ) (e.tsubst γ)
    | .coeId A a0 a1 r r' b =>
        .coeId (A.tsubst (TSub.dshift γ)) (a0.tsubst (TSub.dshift γ)) (a1.tsubst (TSub.dshift γ))
          r r' (b.tsubst γ)
    | .cId a a0 a1 => .cId (a.tsubst γ) (a0.tsubst γ) (a1.tsubst γ)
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

abbrev Ty.tsubst3 {d n : Nat} (A : Ty d (n + 3)) (u2 u1 u0 : Tm d n) : Ty d n := A.tsubst (TSub.pair3 u2 u1 u0)
abbrev Tm.tsubst3 {d n : Nat} (t : Tm d (n + 3)) (u2 u1 u0 : Tm d n) : Tm d n := t.tsubst (TSub.pair3 u2 u1 u0)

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

/-- Sterling & Angiuli (LICS 2021, Fig. 11): `s1Rec C b l (fhcom S1 r r' φ t a)`. -/
def s1RecFhcomReduct {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill .s1 r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .s1Rec C.dshift b.dshift (l.dsubst DSub.wk1) t
  let cap : Tm d n := .s1Rec C b l a
  .com C_line r r' φ tube cap

/-- Cavallo & Harper (POPL 2019): `suspRec C n s m (fhcom (Susp A) r r' φ t a)`. -/
def suspRecFhcomReduct {d n : Nat} (A : Ty d n) (C : Ty d (n + 1))
    (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill (.susp A) r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .suspRec C.dshift nTerm.dshift sTerm.dshift (m.dsubst DSub.wk1) t
  let cap : Tm d n := .suspRec C nTerm sTerm m a
  .com C_line r r' φ tube cap

/-- Unconditional Kan `com` decomposition for `Susp A` (`rule-sheet.md` §5.2):
    `com (i. Susp A) r r' φ (i. u) b ≡ fhcom (Susp A⟨r'⟩) r r' φ (j. coeSusp (A[wk1]) j r'↑ u) (coeSusp A r r' b)`. -/
def comSuspReduct {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.susp (A.dsubst1 r')) r r' φ
    (.coeSusp (A.dsubst DSub.wk1) (.var 0) r'.dshift u)
    (.coeSusp A r r' b)

/-- `coeSusp` push-through on `fhcom` (`rule-sheet.md` §5.2):
    `coeSusp A r r' (fhcom (Susp A⟨r⟩) s s' ψ v c) ≡ fhcom (Susp A⟨r'⟩) s s' ψ (j. coeSusp (A[wk1]) r↑ r'↑ v) (coeSusp A r r' c)`. -/
def coeSuspFhcomReduct {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.susp (A.dsubst1 r')) s s' ψ
    (.coeSusp (A.dsubst DSub.wk1) r.dshift r'.dshift v)
    (.coeSusp A r r' c)

/-- Derived squash-witness type for `truncRec` (`rule-sheet.md` §5.3, zero `tsubst4`):
    `Π (x : Trunc A) → Π (y : Trunc A) → Π (u : C[x]) → Π (v : C[y]) → PathP (i. C[squash x y i]) u v`. -/
def truncSqTy {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) : Ty d n :=
  .pi (.trunc A)
    (.pi (.trunc A.tshift)
      (.pi C.tshift
        (.pi (C.tren (TRen.lift TRen.shift)).tshift
          (.pathP (C.dshift.tsubst TSub.truncSquash) (.var 1) (.var 0)))))

/-- `truncRec` computation on `squash x y r` (`rule-sheet.md` §5.3):
    `truncRec C f sq (squash x y r) ≡ (sq x y (truncRec C f sq x) (truncRec C f sq y)) @ r`. -/
def truncRecSquashReduct {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1))
    (sq x y : Tm d n) (r : Dim d) : Tm d n :=
  .papp (.app (.app (.app (.app sq x) y) (.truncRec C f sq x)) (.truncRec C f sq y)) r

/-- Cavallo & Harper (POPL 2019): `truncRec C f sq (fhcom (Trunc A) r r' φ t a)`. -/
def truncRecFhcomReduct {d n : Nat} (A : Ty d n) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill (.trunc A) r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst1 fill
  let tube : Tm (d + 1) n := .truncRec C.dshift f.dshift sq.dshift t
  let cap : Tm d n := .truncRec C f sq a
  .com C_line r r' φ tube cap

/-- Unconditional Kan `com` decomposition for `Trunc A` (`rule-sheet.md` §5.3):
    `com (i. Trunc A) r r' φ (i. u) b ≡ fhcom (Trunc A⟨r'⟩) r r' φ (j. coeTrunc (A[wk1]) j r'↑ u) (coeTrunc A r r' b)`. -/
def comTruncReduct {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.trunc (A.dsubst1 r')) r r' φ
    (.coeTrunc (A.dsubst DSub.wk1) (.var 0) r'.dshift u)
    (.coeTrunc A r r' b)

/-- `coeTrunc` push-through on `fhcom` (`rule-sheet.md` §5.3):
    `coeTrunc A r r' (fhcom (Trunc A⟨r⟩) s s' ψ v c) ≡ fhcom (Trunc A⟨r'⟩) s s' ψ (j. coeTrunc (A[wk1]) r↑ r'↑ v) (coeTrunc A r r' c)`. -/
def coeTruncFhcomReduct {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.trunc (A.dsubst1 r')) s s' ψ
    (.coeTrunc (A.dsubst DSub.wk1) r.dshift r'.dshift v)
    (.coeTrunc A r r' c)

/-- Reflexivity shorthand for Swan's `Id` (`rule-sheet.md` §7.1): `reflId a := idIn ⊤ (<_> a)`. -/
abbrev Tm.reflId {d n : Nat} (a : Tm d n) : Tm d n :=
  .idIn .ctop (.plam a.dshift)

/-- Unconditional Kan `com` decomposition for Swan's `Id` (`rule-sheet.md` §7.2):
    `com (i. Id A a0 a1) r r' φ (i. u) b ≡ fhcom (Id A⟨r'⟩ a0⟨r'⟩ a1⟨r'⟩) r r' φ (j. coeId (A[wk1]) (a0[wk1]) (a1[wk1]) j r'↑ u) (coeId A a0 a1 r r' b)`. -/
def comIdReduct {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) r r' φ
    (.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) (.var 0) r'.dshift u)
    (.coeId A a0 a1 r r' b)

/-- `coeId` computation on `idIn φ p` (`rule-sheet.md` §7.2):
    `coeId A a0 a1 r r' (idIn φ p) ≡ idIn ((r = r') ∧ φ) (<j> com A r r' [j = 0 -> a0 | j = 1 -> a1] (p @ j))`. -/
def coeIdIdInReduct {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (p : Tm d n) : Tm d n :=
  .idIn (.cand (.ceq r r') φ)
    (.plam (.com (A.dsubst DSub.wk1) r.dshift r'.dshift
      (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
      (.split (.ceq (.var 1) .zero) (a0.dsubst DSub.wk1) (.ceq (.var 1) .one) (a1.dsubst DSub.wk1))
      (.papp p.dshift (.var 0))))

/-- `coeId` push-through on `fhcom` (`rule-sheet.md` §7.2). -/
def coeIdFhcomReduct {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')) s s' ψ
    (.coeId (A.dsubst DSub.wk1) (a0.dsubst DSub.wk1) (a1.dsubst DSub.wk1) r.dshift r'.dshift v)
    (.coeId A a0 a1 r r' c)

/-- Swan's `idRec` (`J`) computation on `idIn φ p` (`rule-sheet.md` §7.2):
    connection-free `hcom` filler yielding strict judgmental `J` on `reflId` (`φ = ⊤`) for every motive `C`. -/
def idRecIdInReduct {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) : Tm d n :=
  let φ_i : Cof (d + 1) := .cor φ.dshift (.ceq (.var 0) .zero)
  let φ_ij_l : Cof (d + 2) := φ_i.dshift
  let φ_ij_r : Cof (d + 2) := .ceq (.var 1) .one
  let h : Tm (d + 2) n :=
    .com A.dshift.dshift.dshift .zero (.var 0) (.cor φ_ij_l φ_ij_r)
      (.split φ_ij_l.dshift a0.dshift.dshift.dshift φ_ij_r.dshift
        (.papp p.dshift.dshift.dshift (.var 0)))
      a0.dshift.dshift
  let y : Tm (d + 1) n := h.dsubst1 .one
  let q : Tm (d + 1) n := .idIn φ_i (.plam h)
  .com (C.dshift.tsubst2 y q) .zero .one φ dTerm.dshift dTerm

/-- `idRec` (`J`) computation on `fhcom (Id A a0 a1) r r' φ t a` (`rule-sheet.md` §7.2). -/
def idRecFhcomReduct {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFill (.id A a0 a1) r φ t a
  let C_line : Ty (d + 1) n := C.dshift.tsubst2 a1.dshift fill
  let tube : Tm (d + 1) n := .idRec A.dshift a0.dshift C.dshift dTerm.dshift t
  let cap : Tm d n := .idRec A a0 C dTerm a
  .com C_line r r' φ tube cap

/-! ## Fragment `F3` Equivalences & Angiuli et al. §§2.11–2.12 `com` Reducts (`Glue`, `U l`) -/

/-- Homotopy fiber `hfiber A B fn b := Σ (x : A). PathP (_. B) (fn x) b`. -/
def hfiber {d n : Nat} (A B : Ty d n) (fn b : Tm d n) : Ty d n :=
  .sigma A (.pathP B.dshift.tshift (.app fn.tshift (.var 0)) b.tshift)

/-- Contractibility `isContr C := Σ (c : C). Π (x : C). PathP (_. C) c x`. -/
def isContr {d n : Nat} (C : Ty d n) : Ty d n :=
  .sigma C (.pi C.tshift (.pathP C.dshift.tshift.tshift (.var 1) (.var 0)))

/-- Equivalence witness type `isEquivTy A B fn := Π (b : B). isContr (hfiber A B fn b)`. -/
def isEquivTy {d n : Nat} (A B : Ty d n) (fn : Tm d n) : Ty d n :=
  .pi B (isContr (hfiber A.tshift B.tshift fn.tshift (.var 0)))

/-- Contractible-fiber equivalence `equivTy A B := Σ (f : A → B). isEquivTy A B f`. -/
def equivTy {d n : Nat} (A B : Ty d n) : Ty d n :=
  .sigma (.pi A B.tshift) (isEquivTy A.tshift B.tshift (.var 0))

/-- Identity equivalence `idEquiv A : equivTy A A`, using a single Cartesian `hcom`
    to contract `hfiber A A (λ x. x) y` toward `(y, <_> y)` with exact endpoints. -/
def idEquiv {d n : Nat} (A : Ty d n) : Tm d n :=
  let idFn : Tm d n := .lam A (.var 0)
  let fib : Ty d (n + 1) := hfiber A.tshift A.tshift idFn.tshift (.var 0)
  let A2 : Ty d (n + 2) := A.tshift.tshift
  let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tubeX : Tm (d + 2) (n + 2) :=
    .split (.ceq (.var 1) .zero) (Tm.var 1).dshift.dshift
           (.ceq (.var 1) .one) (.papp (Tm.snd (.var 0)).dshift.dshift (.var 0))
  let xLine : Tm (d + 1) (n + 2) :=
    Tm.hcom A2.dshift .one .zero φi tubeX (Tm.var 1).dshift
  let tubeQ : Tm (d + 3) (n + 2) :=
    .split (.ceq (.var 2) .zero) (Tm.var 1).dshift.dshift.dshift
           (.ceq (.var 2) .one) (.papp (Tm.snd (.var 0)).dshift.dshift.dshift (.var 0))
  let qSq : Tm (d + 2) (n + 2) :=
    Tm.hcom A2.dshift.dshift .one (.var 0) φi.dshift tubeQ (Tm.var 1).dshift.dshift
  .pair idFn
    (.lam A
      (.pair (.pair (.var 0) (.plam (Tm.var 0).dshift))
        (.lam fib (.plam (.pair xLine (.plam qSq))))))

/-- Angiuli et al. §2.11 (`ComGlue`): lift a glued element to a fiber point of `f.1`. -/
def glueToFiber {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) : Tm d n :=
  .pair g (.plam (Tm.unglue α f B g).dshift)

/-- Angiuli et al. §2.11 (`ComGlue`): extend a partial element `x` under `β` in contractible `A`. -/
def contrExtend {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) : Tm d n :=
  .com A.dshift .zero .one β (.papp (.app (Tm.snd contr).dshift x.dshift) (.var 0)) (.fst contr)

/-- Angiuli et al. §2.11 (`ComGlue`): adjust the base of a glued element so `α` and `β` match. -/
def wglue {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) : Tm d n :=
  .glueTm α T f B (.fst h)
    (.com B.dshift .one .zero (.cor α β)
      (.split α.dshift (.papp (Tm.snd h).dshift (.var 0)) β.dshift (Tm.unglue α f B g).dshift)
      b)

/-- Angiuli et al. §2.11 (`ComGlue`): intermediate composition helper assuming `∀ i. α` is in `c`. -/
def icomGlue {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let α' := α.dsubst1 r'
  let T' := T.dsubst1 r'
  let f' := f.dsubst1 r'
  let B' := B.dsubst1 r'
  let b' := .com B r r' c (.unglue α f B t) (.unglue (α.dsubst1 r) (f.dsubst1 r) (B.dsubst1 r) b)
  let δ := .cor c (.ceq r r')
  let g := .split c (t.dsubst1 r') (.ceq r r') b
  let Afib := hfiber T' B' (.fst f') b'
  wglue α' T' f' B' (contrExtend Afib (.app (.snd f') b') δ (glueToFiber α' f' B' g)) b' δ g

/-- Angiuli et al. §2.11: `com (i . Glue α T f B) r r' c (i . t) b`. -/
def comGlueReduct {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n)
    (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let fillT := .com (T.dsubst DSub.wk1) r.dshift (.var 0) c.dshift (t.dsubst DSub.wk1) b.dshift
  icomGlue α T f B r r' (.cor c (.call α)) (.split c.dshift t (Cof.call α).dshift fillT) b

/-- Angiuli et al. §2.12: `com (_. U l) r r' α (i . t) b` reduces to `cGlue (α ∨ r = r')`,
    transporting `snd (idEquiv (El (t⟨r'/i⟩)))` along `j : r' → r` so the overlap `α ∧ r = r'`
    holds judgmentally by `com_refl`. -/
def comUReduct {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let A_line : Ty (d + 1) n := .el t
  let A_r' : Ty d n := .el (t.dsubst1 r')
  let f_j : Tm (d + 1) n :=
    .lam A_r'.dshift (Tm.coe (A_line.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0))
  let f_r : Tm d n :=
    .lam A_r' (Tm.coe A_line.tshift r' r (.var 0))
  let E_line : Ty (d + 1) n := isEquivTy A_r'.dshift A_line f_j
  let e_α : Tm d n := .pair f_r (Tm.coe E_line r' r (.snd (idEquiv A_r')))
  .cGlue (.cor α (.ceq r r'))
    (.split α (t.dsubst1 r') (.ceq r r') b)
    (.split α e_α (.ceq r r') (idEquiv (.el b)))
    b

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

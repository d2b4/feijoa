/-
  PoC 1: Cartesian Cubical Presheaf Model in Lean 4 (without Mathlib).
  Tests ADR-03 and ADR-12:
  - Cartesian cube substitutions (including diagonals)
  - Presheaf contexts (`SemCtx`), dependent families (`SemTy` using `HEq` coherence),
    and natural sections (`SemTm`)
  - Discrete `Empty`, `Bool`, `Nat`, dependent `Sigma`, Kripke `Pi`, and
    `Type`-valued dependent `PathP` (with `Prop`-valued naturality/endpoints)
  - Stress tests: diagonal restriction of an open dependent path, `funext` for paths,
    and sound interpretation of a miniature `F1` calculus -> consistency & ground adequacy
-/

namespace Feijoa.Experiments.PresheafModel

/-! ## 1. The Cartesian Cube Category -/

inductive Dim (k : Nat) where
  | zero
  | one
  | var (i : Fin k)
  deriving DecidableEq, Repr

def Dim.subst {k d : Nat} (r : Dim d) (σ : Fin d → Dim k) : Dim k :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i => σ i

/-- A cube morphism `σ : CubeSub k d` substitutes `d` dimensions into cube `k`. -/
abbrev CubeSub (k d : Nat) := Fin d → Dim k

def CubeSub.id {d : Nat} : CubeSub d d := Dim.var

def CubeSub.comp {m k d : Nat} (τ : CubeSub m k) (σ : CubeSub k d) : CubeSub m d :=
  fun i => (σ i).subst τ

/-- Weakening by one fresh innermost dimension: `k + 1 → k`. -/
def CubeSub.wk {k : Nat} : CubeSub (k + 1) k :=
  fun i => .var i.succ

/-- Extend a substitution by mapping innermost dimension `0` to `r`. -/
def CubeSub.ext {k d : Nat} (σ : CubeSub k d) (r : Dim k) : CubeSub k (d + 1) :=
  Fin.cases r σ

/-- Lift a cube substitution under one fresh dimension binder: `(k + 1) → (d + 1)`. -/
def CubeSub.lift {k d : Nat} (σ : CubeSub k d) : CubeSub (k + 1) (d + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).subst CubeSub.wk)

/-- Endpoint face substitutions: `k → k + 1`. -/
def CubeSub.face0 {k : Nat} : CubeSub k (k + 1) := CubeSub.ext CubeSub.id .zero
def CubeSub.face1 {k : Nat} : CubeSub k (k + 1) := CubeSub.ext CubeSub.id .one

/-- Diagonal substitution identifying dimensions `0` and `1`: `(k + 1) → (k + 2)`. -/
def CubeSub.diag {k : Nat} : CubeSub (k + 1) (k + 2) :=
  Fin.cases (.var 0) (Fin.cases (.var 0) (fun i => .var i.succ))

theorem Dim.subst_id {d : Nat} (r : Dim d) : r.subst CubeSub.id = r := by
  cases r <;> rfl

theorem Dim.subst_comp {m k d : Nat} (τ : CubeSub m k) (σ : CubeSub k d) (r : Dim d) :
    (r.subst σ).subst τ = r.subst (CubeSub.comp τ σ) := by
  cases r <;> rfl

/-- Left identity holds definitionally (`rfl`). -/
theorem CubeSub.id_comp {k d : Nat} (σ : CubeSub k d) :
    CubeSub.comp σ CubeSub.id = σ := rfl

theorem CubeSub.comp_id {k d : Nat} (σ : CubeSub k d) :
    CubeSub.comp CubeSub.id σ = σ := by
  funext i; exact Dim.subst_id (σ i)

theorem CubeSub.comp_assoc {n m k d : Nat}
    (ρ : CubeSub n m) (τ : CubeSub m k) (σ : CubeSub k d) :
    CubeSub.comp ρ (CubeSub.comp τ σ) = CubeSub.comp (CubeSub.comp ρ τ) σ := by
  funext i; exact Dim.subst_comp ρ τ (σ i)

theorem CubeSub.comp_ext {m k d : Nat} (τ : CubeSub m k) (σ : CubeSub k d) (r : Dim k) :
    CubeSub.comp τ (CubeSub.ext σ r) = CubeSub.ext (CubeSub.comp τ σ) (r.subst τ) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem CubeSub.comp_face0_diag {k : Nat} :
    CubeSub.comp (CubeSub.face0 (k := k)) (CubeSub.diag (k := k)) =
      CubeSub.ext (CubeSub.face0 (k := k)) .zero := by
  funext i
  refine Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i

theorem CubeSub.comp_face1_diag {k : Nat} :
    CubeSub.comp (CubeSub.face1 (k := k)) (CubeSub.diag (k := k)) =
      CubeSub.ext (CubeSub.face1 (k := k)) .one := by
  funext i
  refine Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i

/-! ## 2. Presheaf Contexts, Dependent Families (`HEq` Coherence), and Sections -/

/-- Small transport helper: `Eq.rec` preserves `HEq`. -/
private theorem eqRec_heq {α : Sort u} {P : α → Sort v} {x y : α}
    (h : x = y) (a : P x) : HEq (h ▸ a) a := by
  cases h; exact HEq.rfl

private theorem heq_eqRec {α : Sort u} {P : α → Sort v} {x y : α}
    (h : x = y) (a : P x) : HEq a (h ▸ a) := by
  cases h; exact HEq.rfl

/-- A context is a presheaf on `Cube` (data in `Type`, functoriality in `Prop`). -/
structure SemCtx where
  obj : Nat → Type
  res : ∀ {k d : Nat}, CubeSub k d → obj d → obj k
  res_id : ∀ {d : Nat} (γ : obj d), res CubeSub.id γ = γ
  res_comp : ∀ {m k d : Nat} (τ : CubeSub m k) (σ : CubeSub k d) (γ : obj d),
    res τ (res σ γ) = res (CubeSub.comp τ σ) γ

/-- A semantic context morphism (natural transformation of presheaves). -/
structure SemSub (Δ Γ : SemCtx) where
  fn : ∀ {d : Nat}, Δ.obj d → Γ.obj d
  nat : ∀ {k d : Nat} (σ : CubeSub k d) (δ : Δ.obj d),
    Γ.res σ (fn δ) = fn (Δ.res σ δ)

/-- A dependent presheaf family over `Γ`, with coherence stated via `HEq` (`≍`).
    Finding from Trial 1: stating `res_id` and `res_comp` with `HEq` instead of `▸`
    eliminates dependent transport choreography across `Sigma.ext`, `SemTy.subst`,
    `SemTy.pi`, and `SemTy.pathP`. -/
structure SemTy (Γ : SemCtx) where
  fiber : ∀ (d : Nat), Γ.obj d → Type
  res : ∀ {k d : Nat} {γ : Γ.obj d} (σ : CubeSub k d), fiber d γ → fiber k (Γ.res σ γ)
  res_id : ∀ {d : Nat} {γ : Γ.obj d} (a : fiber d γ),
    HEq (res CubeSub.id a) a
  res_comp : ∀ {m k d : Nat} {γ : Γ.obj d} (τ : CubeSub m k) (σ : CubeSub k d)
    (a : fiber d γ),
    HEq (res τ (res σ a)) (res (CubeSub.comp τ σ) a)

private theorem SemTy.res_congr {Γ : SemCtx} (A : SemTy Γ) {k d : Nat} (σ : CubeSub k d)
    {γ₁ γ₂ : Γ.obj d} (hγ : γ₁ = γ₂) {a₁ : A.fiber d γ₁} {a₂ : A.fiber d γ₂}
    (ha : HEq a₁ a₂) : HEq (A.res σ a₁) (A.res σ a₂) := by
  cases hγ; cases eq_of_heq ha; exact HEq.rfl

/-- A semantic term (natural section of `A` over `Γ`). -/
structure SemTm (Γ : SemCtx) (A : SemTy Γ) where
  val : ∀ (d : Nat) (γ : Γ.obj d), A.fiber d γ
  nat : ∀ {k d : Nat} (σ : CubeSub k d) (γ : Γ.obj d),
    A.res σ (val d γ) = val k (Γ.res σ γ)

@[reducible] def SemCtx.empty : SemCtx where
  obj _ := PUnit
  res _ _ := .unit
  res_id _ := rfl
  res_comp _ _ _ := rfl

@[reducible] def SemCtx.ext (Γ : SemCtx) (A : SemTy Γ) : SemCtx where
  obj d := Σ (γ : Γ.obj d), A.fiber d γ
  res σ p := ⟨Γ.res σ p.1, A.res σ p.2⟩
  res_id p := Sigma.ext (Γ.res_id p.1) (A.res_id p.2)
  res_comp τ σ p := Sigma.ext (Γ.res_comp τ σ p.1) (A.res_comp τ σ p.2)

/-- Reindex a dependent family along a context morphism. -/
@[reducible] def SemTy.subst {Δ Γ : SemCtx} (A : SemTy Γ) (θ : SemSub Δ Γ) : SemTy Δ where
  fiber d δ := A.fiber d (θ.fn δ)
  res := fun σ a => θ.nat σ _ ▸ A.res σ a
  res_id := fun a => (eqRec_heq _ _).trans (A.res_id a)
  res_comp := fun {_ _ _ δ} τ σ a =>
    (eqRec_heq (θ.nat τ (Δ.res σ δ)) (A.res τ (θ.nat σ δ ▸ A.res σ a))).trans <|
      (A.res_congr τ (θ.nat σ δ).symm (eqRec_heq (θ.nat σ δ) (A.res σ a))).trans <|
        (A.res_comp τ σ a).trans (heq_eqRec (θ.nat (CubeSub.comp τ σ) δ) (A.res (CubeSub.comp τ σ) a))

def SemTm.subst {Δ Γ : SemCtx} {A : SemTy Γ} (t : SemTm Γ A) (θ : SemSub Δ Γ) :
    SemTm Δ (A.subst θ) where
  val d δ := t.val d (θ.fn δ)
  nat σ δ := by
    apply eq_of_heq
    exact (eqRec_heq _ _).trans <|
      (heq_of_eq (t.nat σ (θ.fn δ))).trans <| by
        rw [θ.nat σ δ]

@[reducible] def SemSub.id {Γ : SemCtx} : SemSub Γ Γ where
  fn γ := γ
  nat _ _ := rfl

@[reducible] def SemSub.wk {Γ : SemCtx} {A : SemTy Γ} : SemSub (Γ.ext A) Γ where
  fn p := p.1
  nat _ _ := rfl

def SemTm.var0 {Γ : SemCtx} {A : SemTy Γ} : SemTm (Γ.ext A) (A.subst SemSub.wk) where
  val _ p := p.2
  nat _ _ := rfl

@[reducible] def SemSub.ext {Δ Γ : SemCtx} {A : SemTy Γ} (θ : SemSub Δ Γ) (t : SemTm Δ (A.subst θ)) :
    SemSub Δ (Γ.ext A) where
  fn δ := ⟨θ.fn δ, t.val _ δ⟩
  nat σ δ := Sigma.ext (θ.nat σ δ) ((heq_eqRec (θ.nat σ δ) _).trans (heq_of_eq (t.nat σ δ)))

/-- Adding a dimension variable to a context: `(Γ × 𝕀).obj d := Γ.obj d × Dim d`. -/
@[reducible] def SemCtx.addDim (Γ : SemCtx) : SemCtx where
  obj d := Γ.obj d × Dim d
  res σ p := (Γ.res σ p.1, p.2.subst σ)
  res_id p := Prod.ext (Γ.res_id p.1) (Dim.subst_id p.2)
  res_comp τ σ p := Prod.ext (Γ.res_comp τ σ p.1) (Dim.subst_comp τ σ p.2)

@[reducible] def SemSub.dimConst {Γ : SemCtx} (r : ∀ {d}, Dim d)
    (hr : ∀ {k d} (σ : CubeSub k d), (r (d := d)).subst σ = r (d := k)) :
    SemSub Γ Γ.addDim where
  fn γ := (γ, r)
  nat σ _ := Prod.ext rfl (hr σ)

@[reducible] def SemSub.dim0 {Γ : SemCtx} : SemSub Γ Γ.addDim :=
  SemSub.dimConst .zero (fun _ => rfl)

@[reducible] def SemSub.dim1 {Γ : SemCtx} : SemSub Γ Γ.addDim :=
  SemSub.dimConst .one (fun _ => rfl)

/-! ## 3. Semantic Type Formers: Empty, Bool, Nat, Sigma, Pi, PathP -/

/-- Discrete constant presheaves: every law holds definitionally (`rfl`). -/
@[reducible] def SemTy.const (Γ : SemCtx) (X : Type) : SemTy Γ where
  fiber _ _ := X
  res := fun _ x => x
  res_id := fun _ => HEq.rfl
  res_comp := fun _ _ _ => HEq.rfl

@[reducible] def SemTy.empty (Γ : SemCtx) : SemTy Γ := SemTy.const Γ Empty
@[reducible] def SemTy.bool (Γ : SemCtx) : SemTy Γ := SemTy.const Γ Bool
@[reducible] def SemTy.nat (Γ : SemCtx) : SemTy Γ := SemTy.const Γ Nat

def SemTm.const {Γ : SemCtx} {X : Type} (x : X) : SemTm Γ (SemTy.const Γ X) where
  val _ _ := x
  nat _ _ := rfl

private theorem sigma_heq {α : Type} {P : α → Type} {Q : (a : α) → P a → Type}
    {a₁ a₂ : α} (ha : a₁ = a₂) {p₁ : P a₁} {p₂ : P a₂} (hp : HEq p₁ p₂)
    {q₁ : Q a₁ p₁} {q₂ : Q a₂ p₂} (hq : HEq q₁ q₂) :
    HEq (⟨p₁, q₁⟩ : Σ p : P a₁, Q a₁ p) (⟨p₂, q₂⟩ : Σ p : P a₂, Q a₂ p) := by
  cases ha; cases eq_of_heq hp; cases eq_of_heq hq; exact HEq.rfl

/-- Dependent pairs (`Σ`). -/
@[reducible] def SemTy.sigma {Γ : SemCtx} (A : SemTy Γ) (B : SemTy (Γ.ext A)) : SemTy Γ where
  fiber d γ := Σ (a : A.fiber d γ), B.fiber d ⟨γ, a⟩
  res := fun σ p => ⟨A.res σ p.1, B.res σ p.2⟩
  res_id := fun {d γ} ⟨a, b⟩ =>
    @sigma_heq (Γ.obj d) (A.fiber d) (fun γ' a' => B.fiber d ⟨γ', a'⟩)
      (Γ.res CubeSub.id γ) γ (Γ.res_id γ)
      (A.res CubeSub.id a) a (A.res_id a)
      (B.res CubeSub.id b) b (B.res_id (γ := ⟨γ, a⟩) b)
  res_comp := fun {m _ _ γ} τ σ ⟨a, b⟩ =>
    @sigma_heq (Γ.obj m) (A.fiber m) (fun γ' a' => B.fiber m ⟨γ', a'⟩)
      (Γ.res τ (Γ.res σ γ)) (Γ.res (CubeSub.comp τ σ) γ)
      (Γ.res_comp τ σ γ)
      (A.res τ (A.res σ a)) (A.res (CubeSub.comp τ σ) a)
      (A.res_comp τ σ a)
      (B.res τ (B.res σ b)) (B.res (CubeSub.comp τ σ) b)
      (B.res_comp (γ := ⟨γ, a⟩) τ σ b)

/-- Kripke dependent function value at `(d, γ)`. -/
structure KPiVal {Γ : SemCtx} (A : SemTy Γ) (B : SemTy (Γ.ext A)) (d : Nat) (γ : Γ.obj d) where
  ap : ∀ {k : Nat} (σ : CubeSub k d) (a : A.fiber k (Γ.res σ γ)),
    B.fiber k ⟨Γ.res σ γ, a⟩
  nat : ∀ {m k : Nat} (τ : CubeSub m k) (σ : CubeSub k d)
    (a : A.fiber k (Γ.res σ γ)),
    HEq (B.res τ (ap σ a))
        (ap (CubeSub.comp τ σ) (Γ.res_comp τ σ γ ▸ A.res τ a))

private theorem kpi_heq {Γ : SemCtx} {A : SemTy Γ} {B : SemTy (Γ.ext A)} {d : Nat}
    {γ₁ γ₂ : Γ.obj d} (hγ : γ₁ = γ₂) {f : KPiVal A B d γ₁} {g : KPiVal A B d γ₂}
    (hap : ∀ {k} (σ : CubeSub k d) (a₁ : A.fiber k (Γ.res σ γ₁)) (a₂ : A.fiber k (Γ.res σ γ₂)),
      HEq a₁ a₂ → HEq (f.ap σ a₁) (g.ap σ a₂)) :
    HEq f g := by
  cases hγ
  apply heq_of_eq
  cases f; cases g; congr
  funext k σ a
  exact eq_of_heq (hap σ a a HEq.rfl)

private theorem KPiVal.ap_congr {Γ : SemCtx} {A : SemTy Γ} {B : SemTy (Γ.ext A)} {d : Nat}
    {γ : Γ.obj d} (f : KPiVal A B d γ) {k : Nat} {σ₁ σ₂ : CubeSub k d} (hσ : σ₁ = σ₂)
    {a₁ : A.fiber k (Γ.res σ₁ γ)} {a₂ : A.fiber k (Γ.res σ₂ γ)} (ha : HEq a₁ a₂) :
    HEq (f.ap σ₁ a₁) (f.ap σ₂ a₂) := by
  cases hσ; cases eq_of_heq ha; exact HEq.rfl

private theorem sigma_pair_eq {Γ : SemCtx} {A : SemTy Γ} {d : Nat}
    {γ₁ γ₂ : Γ.obj d} (hγ : γ₁ = γ₂) (a : A.fiber d γ₁) :
    (⟨γ₂, hγ ▸ a⟩ : (Γ.ext A).obj d) = ⟨γ₁, a⟩ :=
  Sigma.ext hγ.symm (eqRec_heq hγ a)

/-- Dependent functions (`Π`). -/
@[reducible] def SemTy.pi {Γ : SemCtx} (A : SemTy Γ) (B : SemTy (Γ.ext A)) : SemTy Γ where
  fiber d γ := KPiVal A B d γ
  res := fun {_ _ γ} σ f => {
    ap := fun τ a =>
      sigma_pair_eq (Γ.res_comp τ σ γ) a ▸ f.ap (CubeSub.comp τ σ) (Γ.res_comp τ σ γ ▸ a)
    nat := fun ρ τ a =>
      (B.res_congr ρ (sigma_pair_eq (Γ.res_comp τ σ γ) a).symm (eqRec_heq _ _)).trans <|
        (f.nat ρ (CubeSub.comp τ σ) (Γ.res_comp τ σ γ ▸ a)).trans <|
          (f.ap_congr (CubeSub.comp_assoc ρ τ σ) <|
            (eqRec_heq _ _).trans <|
              (A.res_congr ρ (Γ.res_comp τ σ γ).symm (eqRec_heq _ _)).trans <|
                (heq_eqRec _ _).trans (heq_eqRec _ _)).trans <|
            heq_eqRec _ _
  }
  res_id := fun {_ γ} f =>
    kpi_heq (Γ.res_id γ) fun _ _ _ ha =>
      (eqRec_heq _ _).trans <|
        f.ap_congr rfl ((eqRec_heq _ _).trans ha)
  res_comp := fun {_ _ _ γ} τ σ f =>
    kpi_heq (Γ.res_comp τ σ γ) fun ρ _ _ ha =>
      (eqRec_heq _ _).trans <|
        (eqRec_heq _ _).trans <|
          (f.ap_congr (CubeSub.comp_assoc ρ τ σ).symm
            ((eqRec_heq _ _).trans ((eqRec_heq _ _).trans (ha.trans (heq_eqRec _ _))))).trans
            (heq_eqRec _ _)

/-- Dependent path value in Lean `Type` (preserving higher cubical data) with
    naturality and endpoint equations in Lean `Prop`. -/
structure PathVal {Γ : SemCtx} (A : SemTy Γ.addDim)
    (a0 : SemTm Γ (A.subst SemSub.dim0))
    (a1 : SemTm Γ (A.subst SemSub.dim1))
    (d : Nat) (γ : Γ.obj d) where
  line : ∀ {k : Nat} (σ : CubeSub k d) (r : Dim k),
    A.fiber k (Γ.res σ γ, r)
  nat : ∀ {m k : Nat} (τ : CubeSub m k) (σ : CubeSub k d) (r : Dim k),
    HEq (A.res τ (line σ r)) (line (CubeSub.comp τ σ) (r.subst τ))
  atZero : ∀ {k : Nat} (σ : CubeSub k d),
    line σ .zero = a0.val k (Γ.res σ γ)
  atOne : ∀ {k : Nat} (σ : CubeSub k d),
    line σ .one = a1.val k (Γ.res σ γ)

private theorem path_heq {Γ : SemCtx} {A : SemTy Γ.addDim}
    {a0 : SemTm Γ (A.subst SemSub.dim0)} {a1 : SemTm Γ (A.subst SemSub.dim1)}
    {d : Nat} {γ₁ γ₂ : Γ.obj d} (hγ : γ₁ = γ₂)
    {p : PathVal A a0 a1 d γ₁} {q : PathVal A a0 a1 d γ₂}
    (hline : ∀ {k} (σ : CubeSub k d) (r : Dim k), HEq (p.line σ r) (q.line σ r)) :
    HEq p q := by
  cases hγ
  apply heq_of_eq
  cases p; cases q; congr
  funext k σ r
  exact eq_of_heq (hline σ r)

private theorem PathVal.line_congr {Γ : SemCtx} {A : SemTy Γ.addDim}
    {a0 : SemTm Γ (A.subst SemSub.dim0)} {a1 : SemTm Γ (A.subst SemSub.dim1)}
    {d : Nat} {γ : Γ.obj d} (p : PathVal A a0 a1 d γ) {k : Nat}
    {σ₁ σ₂ : CubeSub k d} (hσ : σ₁ = σ₂) (r : Dim k) :
    HEq (p.line σ₁ r) (p.line σ₂ r) := by
  cases hσ; exact HEq.rfl

/-- Dependent path type (`PathP`). -/
@[reducible] def SemTy.pathP {Γ : SemCtx} (A : SemTy Γ.addDim)
    (a0 : SemTm Γ (A.subst SemSub.dim0))
    (a1 : SemTm Γ (A.subst SemSub.dim1)) : SemTy Γ where
  fiber d γ := PathVal A a0 a1 d γ
  res := fun {_ _ γ} σ p => {
    line := fun τ r =>
      (Prod.ext (Γ.res_comp τ σ γ).symm rfl :
        (Γ.res (CubeSub.comp τ σ) γ, r) = (Γ.res τ (Γ.res σ γ), r)) ▸
      p.line (CubeSub.comp τ σ) r
    nat := fun ρ τ r =>
      (A.res_congr ρ (Prod.ext (Γ.res_comp τ σ γ) rfl :
        (Γ.res τ (Γ.res σ γ), r) = (Γ.res (CubeSub.comp τ σ) γ, r)) (eqRec_heq _ _)).trans <|
        (p.nat ρ (CubeSub.comp τ σ) r).trans <|
          (p.line_congr (CubeSub.comp_assoc ρ τ σ) (r.subst ρ)).trans (heq_eqRec _ _)
    atZero := fun τ => by
      apply eq_of_heq
      refine (eqRec_heq _ _).trans <| (heq_of_eq (p.atZero (CubeSub.comp τ σ))).trans ?_
      rw [Γ.res_comp τ σ γ]
    atOne := fun τ => by
      apply eq_of_heq
      refine (eqRec_heq _ _).trans <| (heq_of_eq (p.atOne (CubeSub.comp τ σ))).trans ?_
      rw [Γ.res_comp τ σ γ]
  }
  res_id := fun {_ γ} p =>
    path_heq (Γ.res_id γ) fun _ _ => eqRec_heq _ _
  res_comp := fun {_ _ _ γ} τ σ p =>
    path_heq (Γ.res_comp τ σ γ) fun ρ r =>
      (eqRec_heq _ _).trans <|
        (eqRec_heq _ _).trans <|
          (p.line_congr (CubeSub.comp_assoc ρ τ σ).symm r).trans (heq_eqRec _ _)

/-! ## 4. Semantic Operations & Stress Tests: PathP β/η, Diagonal Restriction, Funext -/

private theorem SemTm.val_congr {Γ : SemCtx} {A : SemTy Γ} (t : SemTm Γ A)
    {d : Nat} {γ₁ γ₂ : Γ.obj d} (hγ : γ₁ = γ₂) : HEq (t.val d γ₁) (t.val d γ₂) := by
  cases hγ; exact HEq.rfl

/-- Path abstraction `⟨i⟩ t`. -/
def SemTm.plam {Γ : SemCtx} {A : SemTy Γ.addDim}
    {a0 : SemTm Γ (A.subst SemSub.dim0)} {a1 : SemTm Γ (A.subst SemSub.dim1)}
    (t : SemTm Γ.addDim A)
    (h0 : ∀ d γ, t.val d (γ, .zero) = a0.val d γ)
    (h1 : ∀ d γ, t.val d (γ, .one) = a1.val d γ) :
    SemTm Γ (SemTy.pathP A a0 a1) where
  val _ γ := {
    line := fun σ r => t.val _ (Γ.res σ γ, r)
    nat := fun τ σ r =>
      (heq_of_eq (t.nat τ (Γ.res σ γ, r))).trans <|
        t.val_congr (Prod.ext (Γ.res_comp τ σ γ) rfl)
    atZero := fun σ => h0 _ (Γ.res σ γ)
    atOne := fun σ => h1 _ (Γ.res σ γ)
  }
  nat σ γ := eq_of_heq <| path_heq rfl fun τ _ =>
    (eqRec_heq _ _).trans <| t.val_congr (Prod.ext (Γ.res_comp τ σ γ).symm rfl)

/-- Path application `p @ r` along a natural dimension `r`. -/
def SemTm.papp {Γ : SemCtx} {A : SemTy Γ.addDim}
    {a0 : SemTm Γ (A.subst SemSub.dim0)} {a1 : SemTm Γ (A.subst SemSub.dim1)}
    (p : SemTm Γ (SemTy.pathP A a0 a1))
    (r : ∀ {d}, Dim d)
    (hr : ∀ {k d} (σ : CubeSub k d), (r (d := d)).subst σ = r (d := k)) :
    SemTm Γ (A.subst (SemSub.dimConst r hr)) where
  val d γ :=
    ((Prod.ext (Γ.res_id γ) rfl : (Γ.res CubeSub.id γ, r) = (γ, r)) ▸
      PathVal.line (p.val d γ) CubeSub.id r : A.fiber d (γ, r))
  nat σ γ := by
    apply eq_of_heq
    refine (eqRec_heq _ _).trans <|
      (A.res_congr σ (Prod.ext (Γ.res_id γ).symm rfl :
        (γ, r) = (Γ.res CubeSub.id γ, r)) (eqRec_heq _ _)).trans <|
      (PathVal.nat (p.val _ γ) σ CubeSub.id r).trans ?_
    rw [hr σ]
    have hp : (SemTy.pathP A a0 a1).res σ (p.val _ γ) = p.val _ (Γ.res σ γ) := p.nat σ γ
    refine HEq.trans ?_ (heq_eqRec _ _)
    have hp2 : HEq (PathVal.line (p.val _ γ) (CubeSub.comp σ CubeSub.id) r)
        (PathVal.line (p.val _ (Γ.res σ γ)) CubeSub.id r) := by
      rw [← hp]
      dsimp only [SemTy.pathP]
      refine HEq.trans ?_ (heq_eqRec _ _)
      exact PathVal.line_congr (p.val _ γ) (CubeSub.comp_id σ).symm r
    exact hp2

/-- Stress Test 1: Endpoint equations hold for any semantic path `p` (even open).
    Note: because `Γ.res CubeSub.id γ = γ` is propositional for general contexts `Γ`,
    the endpoint equation at `CubeSub.id` holds up to `HEq` (and by `Eq` at any context
    whose `res_id` is `rfl`, such as `SemCtx.empty`). -/
theorem SemTm.papp_zero {Γ : SemCtx} {A : SemTy Γ.addDim}
    {a0 : SemTm Γ (A.subst SemSub.dim0)} {a1 : SemTm Γ (A.subst SemSub.dim1)}
    (p : SemTm Γ (SemTy.pathP A a0 a1)) (d : Nat) (γ : Γ.obj d) :
    HEq (PathVal.line (p.val d γ) CubeSub.id .zero) (a0.val d γ) := by
  rw [PathVal.atZero (p.val d γ) CubeSub.id, Γ.res_id]

theorem SemTm.papp_one {Γ : SemCtx} {A : SemTy Γ.addDim}
    {a0 : SemTm Γ (A.subst SemSub.dim0)} {a1 : SemTm Γ (A.subst SemSub.dim1)}
    (p : SemTm Γ (SemTy.pathP A a0 a1)) (d : Nat) (γ : Γ.obj d) :
    HEq (PathVal.line (p.val d γ) CubeSub.id .one) (a1.val d γ) := by
  rw [PathVal.atOne (p.val d γ) CubeSub.id, Γ.res_id]

/-- Stress Test 2: Restrict an open dependent path in a 2-cube along the DIAGONAL `i, j ↦ i`
    and prove both endpoint equations (`@ 0` and `@ 1`). -/
theorem diagonal_path_restriction
    {Γ : SemCtx} {A : SemTy Γ.addDim}
    {a0 : SemTm Γ (A.subst SemSub.dim0)} {a1 : SemTm Γ (A.subst SemSub.dim1)}
    (p : SemTm Γ (SemTy.pathP A a0 a1)) (k : Nat) (γ : Γ.obj (k + 2)) :
    let p_diag : PathVal A a0 a1 (k + 1) (Γ.res (CubeSub.diag (k := k)) γ) :=
      (SemTy.pathP A a0 a1).res (CubeSub.diag (k := k)) (p.val (k + 2) γ)
    HEq (p_diag.line CubeSub.id .zero) (a0.val (k + 1) (Γ.res (CubeSub.diag (k := k)) γ)) ∧
    HEq (p_diag.line CubeSub.id .one)  (a1.val (k + 1) (Γ.res (CubeSub.diag (k := k)) γ)) := by
  intro p_diag
  exact ⟨by rw [p_diag.atZero CubeSub.id, Γ.res_id],
         by rw [p_diag.atOne CubeSub.id, Γ.res_id]⟩

private theorem homotopy_congr {Γ : SemCtx} {A : SemTy Γ} {B : SemTy (Γ.ext A)}
    (H : ∀ (d : Nat) (γ : Γ.obj d) (a : A.fiber d γ) (_r : Dim d), B.fiber d ⟨γ, a⟩)
    {d : Nat} {γ₁ γ₂ : Γ.obj d} (hγ : γ₁ = γ₂)
    {a₁ : A.fiber d γ₁} {a₂ : A.fiber d γ₂} (ha : HEq a₁ a₂) (r : Dim d) :
    HEq (H d γ₁ a₁ r) (H d γ₂ a₂ r) := by
  cases hγ; cases eq_of_heq ha; exact HEq.rfl

/-- Stress Test 3: Function extensionality (`funext`) for paths in the cubical model.
    Constructs a Kripke `Π`-valued line from a pointwise cubical homotopy `H` and
    verifies both endpoints match `f` and `g`. -/
def sem_funext {Γ : SemCtx} {A : SemTy Γ} {B : SemTy (Γ.ext A)}
    (H : ∀ (d : Nat) (γ : Γ.obj d) (a : A.fiber d γ) (_r : Dim d), B.fiber d ⟨γ, a⟩)
    (H_nat : ∀ {k d : Nat} (σ : CubeSub k d) (γ : Γ.obj d) (a : A.fiber d γ) (r : Dim d),
      B.res σ (H d γ a r) = H k (Γ.res σ γ) (A.res σ a) (r.subst σ)) :
    ∀ (d : Nat) (γ : Γ.obj d) (_r : Dim d), KPiVal A B d γ :=
  fun d γ r => {
    ap := fun σ a => H _ (Γ.res σ γ) a (r.subst σ)
    nat := fun τ σ a =>
      (heq_of_eq (H_nat τ (Γ.res σ γ) a (r.subst σ))).trans <| by
        rw [Dim.subst_comp]
        exact homotopy_congr H (Γ.res_comp τ σ γ) (heq_eqRec _ _) _
  }

theorem sem_funext_endpoints {Γ : SemCtx} {A : SemTy Γ} {B : SemTy (Γ.ext A)}
    (f g : SemTm Γ (SemTy.pi A B))
    (H : ∀ (d : Nat) (γ : Γ.obj d) (a : A.fiber d γ) (_r : Dim d), B.fiber d ⟨γ, a⟩)
    (H_nat : ∀ {k d : Nat} (σ : CubeSub k d) (γ : Γ.obj d) (a : A.fiber d γ) (r : Dim d),
      B.res σ (H d γ a r) = H k (Γ.res σ γ) (A.res σ a) (r.subst σ))
    (H0 : ∀ {k d} (σ : CubeSub k d) (γ : Γ.obj d) (a : A.fiber k (Γ.res σ γ)),
      H k (Γ.res σ γ) a .zero = KPiVal.ap (f.val d γ) σ a)
    (H1 : ∀ {k d} (σ : CubeSub k d) (γ : Γ.obj d) (a : A.fiber k (Γ.res σ γ)),
      H k (Γ.res σ γ) a .one = KPiVal.ap (g.val d γ) σ a)
    (d : Nat) (γ : Γ.obj d) :
    sem_funext H H_nat d γ .zero = f.val d γ ∧
    sem_funext H H_nat d γ .one  = g.val d γ := by
  constructor
  · exact eq_of_heq <| kpi_heq rfl fun σ a₁ a₂ ha => by
      cases eq_of_heq ha; exact heq_of_eq (H0 σ γ a₁)
  · exact eq_of_heq <| kpi_heq rfl fun σ a₁ a₂ ha => by
      cases eq_of_heq ha; exact heq_of_eq (H1 σ γ a₁)

/-- Stress Test 4: `PathVal` preserves non-trivial cubical structure in `Type`!
    Over the interval presheaf `I` (`obj d := Dim d`), the identity line `r ↦ r` is a valid
    `PathVal` from `0` to `1` whose interior value at `var 0` is `.var 0 ≠ .zero`. -/
@[reducible] def intervalTy (Γ : SemCtx) : SemTy Γ where
  fiber d _ := Dim d
  res := fun σ r => r.subst σ
  res_id := fun r => heq_of_eq (Dim.subst_id r)
  res_comp := fun τ σ r => heq_of_eq (Dim.subst_comp τ σ r)

def intervalLine : PathVal (intervalTy SemCtx.empty.addDim)
    (a0 := { val := fun _ _ => .zero, nat := fun _ _ => rfl })
    (a1 := { val := fun _ _ => .one,  nat := fun _ _ => rfl }) 1 .unit where
  line := fun _ r => r
  nat := fun _ _ _ => HEq.rfl
  atZero := fun _ => rfl
  atOne := fun _ => rfl

theorem intervalLine_nontrivial : intervalLine.line CubeSub.id (.var 0) ≠ .zero := by
  decide

/-! ## 5. Miniature F1 Calculus: Sound Interpretation, Consistency & Ground Adequacy -/

inductive MTy where
  | empty | bool | nat | arr (A B : MTy)
  deriving DecidableEq

inductive MTm where
  | var (idx : Nat)
  | tt | ff
  | zero | succ (t : MTm)
  | natRec (z s n : MTm)
  | lam (A : MTy) (body : MTm)
  | app (f a : MTm)

inductive Lookup : List MTy → Nat → MTy → Type where
  | zero {Γ A} : Lookup (A :: Γ) 0 A
  | succ {Γ A B n} : Lookup Γ n A → Lookup (B :: Γ) (n + 1) A

inductive HasType : List MTy → MTm → MTy → Type where
  | var {Γ n A} : Lookup Γ n A → HasType Γ (.var n) A
  | tt {Γ} : HasType Γ .tt .bool
  | ff {Γ} : HasType Γ .ff .bool
  | zero {Γ} : HasType Γ .zero .nat
  | succ {Γ t} : HasType Γ t .nat → HasType Γ (.succ t) .nat
  | natRec {Γ A z s n} :
      HasType Γ z A →
      HasType (A :: .nat :: Γ) s A →
      HasType Γ n .nat →
      HasType Γ (.natRec z s n) A
  | lam {Γ A B t} :
      HasType (A :: Γ) t B →
      HasType Γ (.lam A t) (.arr A B)
  | app {Γ A B f a} :
      HasType Γ f (.arr A B) →
      HasType Γ a A →
      HasType Γ (.app f a) B

/-- Interpret `MTy` into a Lean presheaf `SemCtx` (marked `@[reducible]` so `.obj d`
    reduces definitionally to `Empty` / `Bool` / `Nat`!). -/
@[reducible] def interpClosedTy : MTy → SemCtx
  | .empty =>
    { obj := fun _ => Empty
      res := fun _ e => e
      res_id := fun e => nomatch e
      res_comp := fun _ _ e => nomatch e }
  | .bool =>
    { obj := fun _ => Bool
      res := fun _ b => b
      res_id := fun _ => rfl
      res_comp := fun _ _ _ => rfl }
  | .nat =>
    { obj := fun _ => Nat
      res := fun _ n => n
      res_id := fun _ => rfl
      res_comp := fun _ _ _ => rfl }
  | .arr A B =>
    { obj := fun d =>
        { f : ∀ {k}, CubeSub k d → (interpClosedTy A).obj k → (interpClosedTy B).obj k //
          ∀ {m k} (τ : CubeSub m k) (σ : CubeSub k d) (a : (interpClosedTy A).obj k),
            (interpClosedTy B).res τ (f σ a) = f (CubeSub.comp τ σ) ((interpClosedTy A).res τ a) }
      res := fun σ f =>
        ⟨fun τ a => f.1 (CubeSub.comp τ σ) a, fun ρ τ a => by
          rw [f.2 ρ (CubeSub.comp τ σ) a, CubeSub.comp_assoc]⟩
      res_id := fun f => by
        apply Subtype.ext; funext k τ a; rfl
      res_comp := fun τ σ f => by
        apply Subtype.ext; funext m ρ a; dsimp only; rw [CubeSub.comp_assoc] }

@[reducible] def interpCtx : List MTy → SemCtx
  | [] => SemCtx.empty
  | A :: Γ =>
    { obj := fun d => (interpCtx Γ).obj d × (interpClosedTy A).obj d
      res := fun σ p => ((interpCtx Γ).res σ p.1, (interpClosedTy A).res σ p.2)
      res_id := fun p => Prod.ext ((interpCtx Γ).res_id p.1) ((interpClosedTy A).res_id p.2)
      res_comp := fun τ σ p => Prod.ext ((interpCtx Γ).res_comp τ σ p.1) ((interpClosedTy A).res_comp τ σ p.2) }

def interpLookup {Γ n A} (l : Lookup Γ n A) : SemSub (interpCtx Γ) (interpClosedTy A) :=
  match l with
  | .zero => { fn := fun p => p.2, nat := fun _ _ => rfl }
  | .succ l' =>
    let rest := interpLookup l'
    { fn := fun p => rest.fn p.1, nat := fun σ p => rest.nat σ p.1 }

/-- Sound interpretation of `HasType Γ t A` into natural maps `interpCtx Γ → interpClosedTy A`. -/
def interpTerm {Γ t A} (d : HasType Γ t A) : SemSub (interpCtx Γ) (interpClosedTy A) :=
  match d with
  | .var l => interpLookup l
  | .tt => { fn := fun _ => true, nat := fun _ _ => rfl }
  | .ff => { fn := fun _ => false, nat := fun _ _ => rfl }
  | .zero => { fn := fun _ => (0 : Nat), nat := fun _ _ => rfl }
  | .succ h =>
    let ih := interpTerm h
    { fn := fun γ => (ih.fn γ : Nat) + 1
      nat := fun σ γ => congrArg (· + 1) (ih.nat σ γ) }
  | .natRec hz hs hn =>
    let iz := interpTerm hz
    let is := interpTerm hs
    let inat := interpTerm hn
    { fn := fun γ => Nat.rec (iz.fn γ) (fun k acc => is.fn ((γ, k), acc)) (inat.fn γ)
      nat := fun σ γ => by
        have hnat : inat.fn γ = inat.fn ((interpCtx _).res σ γ) := inat.nat σ γ
        rw [← hnat]
        induction inat.fn γ with
        | zero => exact iz.nat σ γ
        | succ k ih =>
          have hstep := is.nat σ ((γ, k), Nat.rec (iz.fn γ) (fun k acc => is.fn ((γ, k), acc)) k)
          dsimp only [interpCtx, interpClosedTy] at hstep ⊢
          rw [hstep, ih] }
  | .lam hbody =>
    let ib := interpTerm hbody
    { fn := fun γ =>
        ⟨fun σ a => ib.fn ((interpCtx _).res σ γ, a),
         fun τ σ a => by
           have hb := ib.nat τ ((interpCtx _).res σ γ, a)
           dsimp only [interpCtx] at hb
           rw [hb, (interpCtx _).res_comp τ σ γ]⟩
      nat := fun σ γ => by
        apply Subtype.ext; funext k τ a
        dsimp only [interpClosedTy]
        rw [(interpCtx _).res_comp τ σ γ] }
  | .app hf ha =>
    let ifun := interpTerm hf
    let iarg := interpTerm ha
    { fn := fun γ => (ifun.fn γ).1 CubeSub.id (iarg.fn γ)
      nat := fun σ γ => by
        rw [(ifun.fn γ).2 σ CubeSub.id (iarg.fn γ), iarg.nat σ γ]
        have hfn := ifun.nat σ γ
        rw [← hfn]
        dsimp only [interpClosedTy]
        rw [CubeSub.comp_id]
        rfl }

/-- Consistency: no closed term inhabits `Empty`. -/
theorem mini_consistency (t : MTm) (d : HasType [] t .empty) : False :=
  nomatch (interpTerm d).fn (d := 0) .unit

/-- Ground adequacy: interpreting closed `add 2 3` evaluates to `5 : Nat` by `rfl`! -/
def miniAdd : HasType [] (.lam .nat (.lam .nat (.natRec (.var 0) (.succ (.var 0)) (.var 1))))
    (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.natRec (.var .zero) (.succ (.var .zero)) (.var (.succ .zero))))

def miniTwo : HasType [] (.succ (.succ .zero)) .nat := .succ (.succ .zero)
def miniThree : HasType [] (.succ (.succ (.succ .zero))) .nat := .succ (.succ (.succ .zero))

theorem mini_adequacy_add :
    (interpTerm (.app (.app miniAdd miniTwo) miniThree)).fn (d := 0) .unit = 5 := rfl

#print axioms diagonal_path_restriction
#print axioms sem_funext_endpoints
#print axioms intervalLine_nontrivial
#print axioms mini_consistency
#print axioms mini_adequacy_add

end Feijoa.Experiments.PresheafModel

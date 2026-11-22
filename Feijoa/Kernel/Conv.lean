import Feijoa.Kernel.Eval

/-!
# Type-Directed Face-Splitting Conversion Checking & Soundness (`Feijoa.Kernel.Conv`)

Fuel-bounded conversion checking for Fragment `F2`:
- `convTy`: face-splitting + unifier-pruning structural type conversion
  (recursing into `PathP` endpoints via `convTm`).
- `convTm`: face-splitting + unifier-pruning type-directed term conversion with
  typed η for `Unit`, `Π`, `Σ`, and `PathP`, fast syntactic short-circuit, lazy
  transparent δ-unfolding, `split` case-splitting, and canonical/neutral comparison.
- `convNeut`: bidirectional neutral comparison synthesizing the shared neutral type
  (including `papp` up to `Φ ⊢ r1 = r2`, `com`, and `fhcom`).
- Soundness (`convTy_sound`, `convTm_sound`, `convNeut_sound`), strictly `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## Callback-Factored Conversion Helpers -/

private abbrev ConvTyFn := {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Ty d n → CheckOutcome Bool
private abbrev ConvTmFn := {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → Ty d n → CheckOutcome Bool
private abbrev ConvNeutFn := {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → CheckOutcome (Option (Ty d n))

private def convAnd (a : CheckOutcome Bool) (b : Unit → CheckOutcome Bool) : CheckOutcome Bool :=
  a.bind fun ok => if ok then b () else .ok false

private theorem convAnd_true {a : CheckOutcome Bool} {b : Unit → CheckOutcome Bool}
    (h : convAnd a b = .ok true) : a = .ok true ∧ b () = .ok true := by
  obtain ⟨ok, ha, hb⟩ := CheckOutcome.bind_ok h
  cases ok with
  | true => exact ⟨ha, hb⟩
  | false => cases hb

private def convBranches {α : Type} : List α → (α → CheckOutcome Bool) → CheckOutcome Bool
  | [], _ => .ok true
  | x :: xs, f => convAnd (f x) fun _ => convBranches xs f

private theorem convBranches_true {α : Type} {xs : List α} {f : α → CheckOutcome Bool}
    (h : convBranches xs f = .ok true) : ∀ x ∈ xs, f x = .ok true := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons x xs ih =>
      obtain ⟨h1, h2⟩ := convAnd_true h
      intro y hy
      cases hy with
      | head => exact h1
      | tail _ ht => exact ih h2 y ht

/-! ## Face-Splitting & Unifier Lifting Helpers -/

private theorem faceCtx_dshift_eq {d : Nat} (Φ : FaceCtx d) :
    Φ.dshift = FaceCtx.dsubst DSub.shift Φ := by
  induction Φ with
  | nil => rfl
  | cons φ Φ ih => exact congrArg (φ.dshift :: ·) ih

private theorem cofEq_dshift {d : Nat} {Φ : FaceCtx d} {φ ψ : Cof d}
    (h : CofEq Φ φ ψ) : CofEq Φ.dshift φ.dshift ψ.dshift := by
  rw [faceCtx_dshift_eq]; exact h.dsubst DSub.shift

private theorem faceEntails_cons_of_cofEq {d : Nat} {Φ : FaceCtx d} {φ₁ φ₂ : Cof d}
    (h : CofEq Φ φ₁ φ₂) : FaceEntails (φ₂ :: Φ) (φ₁ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h.2
  | tail _ h' => exact .hyp (List.mem_cons_of_mem _ h')

private theorem faceEntails_of_choices {d : Nat} {Φ : FaceCtx d} {C : List (DimEqn d)}
    (hC : C ∈ choices (Φ.map cofNf)) : FaceEntails (C.map eqc) Φ := by
  intro c hc
  obtain ⟨C0, hC0, hsub⟩ := choices_pick (Φ.map cofNf) C (cofNf c) hC (List.mem_map_of_mem hc)
  refine (cofNf_equiv c (C.map eqc)).2 (in_dnf hC0 (conj_intro C0 fun e he => ?_))
  exact .hyp (List.mem_map_of_mem (hsub e he))

private theorem faceEntails_empty_unifier {d : Nat} {C : List (DimEqn d)} {θ : DSub d d}
    (hun : ∀ e ∈ C, e.1.subst θ = e.2.subst θ) :
    FaceEntails [] (FaceCtx.dsubst θ (C.map eqc)) := by
  intro χ hχ
  induction C with
  | nil => cases hχ
  | cons e rest ih =>
      cases hχ with
      | head =>
          have heq := hun e List.mem_cons_self
          change CofEntails [] (.ceq (e.1.subst θ) (e.2.subst θ))
          rw [heq]; exact .refl _
      | tail _ ht =>
          exact ih (fun e' he' => hun e' (List.mem_cons_of_mem _ he')) ht

private theorem tyEq_dnf_elim {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} {Ds : List (List (DimEqn d))}
    (h : CofEntails Φ (dnf Ds)) (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (hC : ∀ C ∈ Ds, TyEq S (conj C :: Φ) Γ A B) : TyEq S Φ Γ A B := by
  induction Ds generalizing Φ with
  | nil => exact .absurd h hA hB
  | cons C Ds ih =>
      refine .split h hA hB (hC C List.mem_cons_self) ?_
      refine ih (.head _ _) (hA.faceCons _) (hB.faceCons _) fun C' hC' => ?_
      exact (hC C' (List.mem_cons_of_mem _ hC')).faceWeaken fun _ hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

private theorem tyEq_split_choices {S : Sig} {d n : Nat} {Γ : Ctx d n} {A B : Ty d n}
    (Ds : List (List (List (DimEqn d)))) :
    ∀ (Φ : FaceCtx d),
      (∀ D ∈ Ds, CofEntails Φ (dnf D)) →
      TyWf S Φ Γ A → TyWf S Φ Γ B →
      (∀ C ∈ choices Ds, TyEq S (C.map eqc ++ Φ) Γ A B) →
      TyEq S Φ Γ A B := by
  induction Ds with
  | nil =>
      intro Φ _ _ _ hC
      exact hC [] List.mem_cons_self
  | cons D Ds ih =>
      intro Φ hD hA hB hC
      refine tyEq_dnf_elim (hD D List.mem_cons_self) hA hB fun C0 hC0 => ?_
      refine ih (conj C0 :: Φ) (fun D' hD' => ?_) (hA.faceCons _) (hB.faceCons _) fun C' hC' => ?_
      · exact (hD D' (List.mem_cons_of_mem _ hD')).weaken fun _ hx => List.mem_cons_of_mem _ hx
      · have hmem : C0 ++ C' ∈ choices (D :: Ds) :=
          List.mem_flatMap.mpr ⟨C0, hC0, List.mem_map_of_mem hC'⟩
        refine (hC (C0 ++ C') hmem).faceCut fun x hx => ?_
        rw [List.map_append, List.append_assoc] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
          exact conj_proj he (.hyp (List.mem_append_right _ List.mem_cons_self))
        · rcases List.mem_append.mp h2 with h21 | h22
          · exact .hyp (List.mem_append_left _ h21)
          · exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ h22))

private theorem tmEq_dnf_elim {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} {Ds : List (List (DimEqn d))}
    (h : CofEntails Φ (dnf Ds)) (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (hC : ∀ C ∈ Ds, TmEq S (conj C :: Φ) Γ t u A) : TmEq S Φ Γ t u A := by
  induction Ds generalizing Φ with
  | nil => exact .absurd h ht hu
  | cons C Ds ih =>
      refine .split h ht hu (hC C List.mem_cons_self) ?_
      refine ih (.head _ _) (ht.faceCons _) (hu.faceCons _) fun C' hC' => ?_
      exact (hC C' (List.mem_cons_of_mem _ hC')).faceWeaken fun _ hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

private theorem tmEq_split_choices {S : Sig} {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n}
    (Ds : List (List (List (DimEqn d)))) :
    ∀ (Φ : FaceCtx d),
      (∀ D ∈ Ds, CofEntails Φ (dnf D)) →
      HasType S Φ Γ t A → HasType S Φ Γ u A →
      (∀ C ∈ choices Ds, TmEq S (C.map eqc ++ Φ) Γ t u A) →
      TmEq S Φ Γ t u A := by
  induction Ds with
  | nil =>
      intro Φ _ _ _ hC
      exact hC [] List.mem_cons_self
  | cons D Ds ih =>
      intro Φ hD ht hu hC
      refine tmEq_dnf_elim (hD D List.mem_cons_self) ht hu fun C0 hC0 => ?_
      refine ih (conj C0 :: Φ) (fun D' hD' => ?_) (ht.faceCons _) (hu.faceCons _) fun C' hC' => ?_
      · exact (hD D' (List.mem_cons_of_mem _ hD')).weaken fun _ hx => List.mem_cons_of_mem _ hx
      · have hmem : C0 ++ C' ∈ choices (D :: Ds) :=
          List.mem_flatMap.mpr ⟨C0, hC0, List.mem_map_of_mem hC'⟩
        refine (hC (C0 ++ C') hmem).faceCut fun x hx => ?_
        rw [List.map_append, List.append_assoc] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
          exact conj_proj he (.hyp (List.mem_append_right _ List.mem_cons_self))
        · rcases List.mem_append.mp h2 with h21 | h22
          · exact .hyp (List.mem_append_left _ h21)
          · exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ h22))

/-! ## Step Functions (`convTyStep`, `convNeutStep`, `convTmCanon`, `convTmStep`) -/

private def convTyDirect (cty : ConvTyFn) (ctm : ConvTmFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  match A, B with
  | .sum A1 B1, .sum A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ Γ B1 B2
  | .pi A1 B1, .pi A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
  | .sigma A1 B1, .sigma A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
  | .pathP A1 a0 b0, .pathP A2 a1 b1 =>
      convAnd (cty Φ.dshift Γ.dshift A1 A2) fun _ =>
        convAnd (ctm Φ Γ a0 a1 (A1.dsubst1 .zero)) fun _ =>
          ctm Φ Γ b0 b1 (A1.dsubst1 .one)
  | _, _ => .ok false

private def convTyStep (cty : ConvTyFn) (ctm : ConvTmFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  if A = B then .ok true
  else if Φ.isEmpty then
    convTyDirect cty ctm Φ Γ A B
  else
    convBranches (choices (Φ.map cofNf)) fun C =>
      match cofSolve DSub.id C with
      | none => .ok true
      | some θ => cty [] (Γ.dsubst θ) (A.dsubst θ) (B.dsubst θ)

private def convNeutStep (S : Sig) (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  match t, u with
  | .var x, .var y =>
      if x = y then .ok (some (Γ.lookup x)) else .ok none
  | .const c1, .const c2 =>
      if c1 = c2 then .ok ((S.lookup c1).map (fun decl => decl.ty.closedShift))
      else .ok none
  | .app f1 u1, .app f2 u2 =>
      (cneut Φ Γ f1 f2).bind fun
        | some (.pi Dom Cod) =>
            (ctm Φ Γ u1 u2 Dom).bind fun ok =>
              if ok then .ok (some (Cod.tsubst1 u1)) else .ok none
        | _ => .ok none
  | .fst p1, .fst p2 =>
      (cneut Φ Γ p1 p2).bind fun
        | some (.sigma Dom _) => .ok (some Dom)
        | _ => .ok none
  | .snd p1, .snd p2 =>
      (cneut Φ Γ p1 p2).bind fun
        | some (.sigma _ Cod) => .ok (some (Cod.tsubst1 (.fst p1)))
        | _ => .ok none
  | .papp p1 r1, .papp p2 r2 =>
      if entailsDec d Φ (.ceq r1 r2) then
        (cneut Φ Γ p1 p2).bind fun
          | some (.pathP Body _ _) => .ok (some (Body.dsubst1 r1))
          | _ => .ok none
      else .ok none
  | .emptyRec C1 t1, .emptyRec C2 t2 =>
      (convAnd (cty Φ (.snoc Γ .empty) C1 C2) fun _ => ctm Φ Γ t1 t2 .empty).bind fun ok =>
        if ok then .ok (some (C1.tsubst1 t1)) else .ok none
  | .boolRec C1 t1 u0 v0, .boolRec C2 t2 u1 v1 =>
      let checks :=
        convAnd (cty Φ (.snoc Γ .bool) C1 C2) fun _ =>
          convAnd (ctm Φ Γ t1 t2 .bool) fun _ =>
            convAnd (ctm Φ Γ u0 u1 (C1.tsubst1 .true)) fun _ =>
              ctm Φ Γ v0 v1 (C1.tsubst1 .false)
      checks.bind fun ok => if ok then .ok (some (C1.tsubst1 t1)) else .ok none
  | .natRec C1 z1 s1 t1, .natRec C2 z2 s2 t2 =>
      let checks :=
        convAnd (cty Φ (.snoc Γ .nat) C1 C2) fun _ =>
          convAnd (ctm Φ Γ z1 z2 (C1.tsubst1 .zero)) fun _ =>
            convAnd (ctm Φ (.snoc (.snoc Γ .nat) C1) s1 s2 (C1.tsubst TSub.natStep)) fun _ =>
              ctm Φ Γ t1 t2 .nat
      checks.bind fun ok => if ok then .ok (some (C1.tsubst1 t1)) else .ok none
  | .sumRec C1 u1 v1 t1, .sumRec C2 u2 v2 t2 =>
      (cneut Φ Γ t1 t2).bind fun
        | some (.sum A1 B1) =>
            let checks :=
              convAnd (cty Φ (.snoc Γ (.sum A1 B1)) C1 C2) fun _ =>
                convAnd (ctm Φ (.snoc Γ A1) u1 u2 (C1.tsubst TSub.inlSub)) fun _ =>
                  ctm Φ (.snoc Γ B1) v1 v2 (C1.tsubst TSub.inrSub)
            checks.bind fun ok => if ok then .ok (some (C1.tsubst1 t1)) else .ok none
        | _ => .ok none
  | .com A1 r1 r1' φ1 t1 b1, .com A2 r2 r2' φ2 t2 b2 =>
      if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
        let checks :=
          convAnd (cty Φ.dshift Γ.dshift A1 A2) fun _ =>
            convAnd (ctm (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A1) fun _ =>
              ctm Φ Γ b1 b2 (A1.dsubst1 r1)
        checks.bind fun ok => if ok then .ok (some (A1.dsubst1 r1')) else .ok none
      else .ok none
  | .fhcom A1 r1 r1' φ1 t1 b1, .fhcom A2 r2 r2' φ2 t2 b2 =>
      if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
        let checks :=
          convAnd (cty Φ Γ A1 A2) fun _ =>
            convAnd (ctm (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A1.dshift) fun _ =>
              ctm Φ Γ b1 b2 A1
        checks.bind fun ok => if ok then .ok (some A1) else .ok none
      else .ok none
  | _, _ => .ok none

private def convNeutBool (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : CheckOutcome Bool :=
  (cneut Φ Γ t u).bind fun
    | some _ => .ok true
    | none => .ok false

private def convTmCanonCore (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  match A with
  | .bool =>
      match t, u with
      | .true, .true => .ok true
      | .false, .false => .ok true
      | _, _ => convNeutBool cneut Φ Γ t u
  | .nat =>
      match t, u with
      | .zero, .zero => .ok true
      | .succ k1, .succ k2 => ctm Φ Γ k1 k2 .nat
      | _, _ => convNeutBool cneut Φ Γ t u
  | .sum A1 A2 =>
      match t, u with
      | .inl a1, .inl a2 => ctm Φ Γ a1 a2 A1
      | .inr b1, .inr b2 => ctm Φ Γ b1 b2 A2
      | _, _ => convNeutBool cneut Φ Γ t u
  | _ => convNeutBool cneut Φ Γ t u

private def convTmCanon (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  if t = u then .ok true
  else
    match t with
    | .split φ1 t1 ψ1 u1 =>
        convAnd (ctm (φ1 :: Φ) Γ t1 u A) fun _ => ctm (ψ1 :: Φ) Γ u1 u A
    | _ =>
        match u with
        | .split φ2 t2 ψ2 u2 =>
            convAnd (ctm (φ2 :: Φ) Γ t t2 A) fun _ => ctm (ψ2 :: Φ) Γ t u2 A
        | _ => convTmCanonCore ctm cneut Φ Γ t u A

private def convTmDirect (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  match A with
  | .unit => .ok true
  | .pi Dom Cod =>
      ctm Φ (.snoc Γ Dom) (.app t.tshift (.var 0)) (.app u.tshift (.var 0)) Cod
  | .sigma Dom Cod =>
      convAnd (ctm Φ Γ (.fst t) (.fst u) Dom) fun _ =>
        ctm Φ Γ (.snd t) (.snd u) (Cod.tsubst1 (.fst t))
  | .pathP Body _ _ =>
      ctm Φ.dshift Γ.dshift (.papp t.dshift (.var 0)) (.papp u.dshift (.var 0)) Body
  | .empty | .bool | .nat | .sum _ _ =>
      -- Lazy δ-unfolding: first reduce without unfolding top-level transparent constants.
      (whnfTm fuel false S Φ Γ t).bind fun t1 =>
        (whnfTm fuel false S Φ Γ u).bind fun u1 =>
          if t1 = u1 then .ok true
          else
            (whnfTm fuel true S Φ Γ t1).bind fun t2 =>
              (whnfTm fuel true S Φ Γ u1).bind fun u2 =>
                convTmCanon ctm cneut Φ Γ t2 u2 A

private def convTmStep (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  if t = u then .ok true
  else if Φ.isEmpty then
    convTmDirect fuel S ctm cneut Φ Γ t u A
  else
    convBranches (choices (Φ.map cofNf)) fun C =>
      match cofSolve DSub.id C with
      | none => .ok true
      | some θ => ctm [] (Γ.dsubst θ) (t.dsubst θ) (u.dsubst θ) (A.dsubst θ)

/-! ## Top-Level Fuel Recursion (Structural `Nat` Recursion) -/

private structure ConvFns where
  ty : ConvTyFn
  tm : ConvTmFn
  neut : ConvNeutFn

private def convAll : Nat → Sig → ConvFns
  | 0, _ =>
      { ty := fun _ _ _ _ => .outOfFuel .conv
        tm := fun _ _ _ _ _ => .outOfFuel .conv
        neut := fun _ _ _ _ => .outOfFuel .conv }
  | fuel + 1, S =>
      let prev := convAll fuel S
      { ty := convTyStep prev.ty prev.tm
        tm := convTmStep fuel S prev.tm prev.neut
        neut := convNeutStep S prev.ty prev.tm prev.neut }

/-- Fuel-bounded judgmental type conversion `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A ≡ B`. -/
def convTy (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A B : Ty d n) : CheckOutcome Bool :=
  (convAll fuel S).ty Φ Γ A B

/-- Fuel-bounded type-directed judgmental term conversion `S ∣ Ψ ∣ Φ ∣ Γ ⊢ t ≡ u : A`. -/
def convTm (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  (convAll fuel S).tm Φ Γ t u A

/-- Fuel-bounded structural neutral comparison returning the shared synthesized type. -/
def convNeut (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  (convAll fuel S).neut Φ Γ t u

/-! ## Soundness Proofs (`convTy_sound`, `convTm_sound`, `convNeut_sound`) -/

private abbrev ConvTySound (S : Sig) (cty : ConvTyFn) : Prop :=
  ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n},
    TyWf S Φ Γ A → TyWf S Φ Γ B → cty Φ Γ A B = .ok true → TyEq S Φ Γ A B

private abbrev ConvTmSound (S : Sig) (ctm : ConvTmFn) : Prop :=
  ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
    HasType S Φ Γ t A → HasType S Φ Γ u A → ctm Φ Γ t u A = .ok true → TmEq S Φ Γ t u A

private abbrev ConvNeutSound (S : Sig) (cneut : ConvNeutFn) : Prop :=
  ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {T1 T2 T0 : Ty d n},
    HasType S Φ Γ t T1 → HasType S Φ Γ u T2 → cneut Φ Γ t u = .ok (some T0) →
    TmEq S Φ Γ t u T0 ∧ TyEq S Φ Γ T0 T1 ∧ TyEq S Φ Γ T0 T2

private theorem convTyDirect_sound {S : Sig} {cty : ConvTyFn} {ctm : ConvTmFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) :
    ConvTySound S (convTyDirect cty ctm) := by
  intro d n Φ Γ A B hA hB h
  cases A <;> cases B <;> simp only [convTyDirect] at h
  all_goals first
    | cases h
    | (obtain ⟨h1, h2⟩ := convAnd_true h; cases hA with | sum hA1 hB1 => cases hB with | sum hA2 hB2 => exact .sum (ihTy hA1 hA2 h1) (ihTy hB1 hB2 h2))
    | (obtain ⟨h1, h2⟩ := convAnd_true h
       cases hA with | pi hA1 hB1 => cases hB with | pi hA2 hB2 =>
         have hAeq := ihTy hA1 hA2 h1
         exact .pi hA1 hAeq (ihTy hB1 (hB2.ctxConv1 hA1 hAeq) h2))
    | (obtain ⟨h1, h2⟩ := convAnd_true h
       cases hA with | sigma hA1 hB1 => cases hB with | sigma hA2 hB2 =>
         have hAeq := ihTy hA1 hA2 h1
         exact .sigma hA1 hAeq (ihTy hB1 (hB2.ctxConv1 hA1 hAeq) h2))
    | (obtain ⟨h1, hrest⟩ := convAnd_true h
       obtain ⟨h2, h3⟩ := convAnd_true hrest
       cases hA with | pathP hA1 ha0 hb0 => cases hB with | pathP hA2 ha1 hb1 =>
         have hAeq := ihTy hA1 hA2 h1
         have ha1' := HasType.conv ha1 (hAeq.dsubst1 .zero).sym
         have hb1' := HasType.conv hb1 (hAeq.dsubst1 .one).sym
         exact .pathP hAeq (ihTm ha0 ha1' h2) (ihTm hb0 hb1' h3))

private theorem convTyStep_sound {S : Sig} {cty : ConvTyFn} {ctm : ConvTmFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) :
    ConvTySound S (convTyStep cty ctm) := by
  intro d n Φ Γ A B hA hB h
  unfold convTyStep at h
  by_cases heq : A = B
  · subst heq; exact .refl hA
  · simp only [heq, ↓reduceIte] at h
    cases hempty : Φ.isEmpty with
    | true =>
        simp only [hempty, ↓reduceIte] at h
        exact convTyDirect_sound ihTy ihTm hA hB h
    | false =>
        simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h
        have hAll := convBranches_true h
        refine tyEq_split_choices (Φ.map cofNf) Φ (fun D hD => ?_) hA hB (fun C hC => ?_)
        · rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
          exact (cofNf_equiv c Φ).1 (.hyp hc)
        · have hC_Φ := faceEntails_of_choices hC
          have hAC : TyWf S (C.map eqc) Γ A := hA.faceCut hC_Φ
          have hBC : TyWf S (C.map eqc) Γ B := hB.faceCut hC_Φ
          have hC_self : ∀ e ∈ C, CofEntails (C.map eqc) (eqc e) :=
            fun e he => .hyp (List.mem_map_of_mem he)
          have hsolEnt := cofSolve_entails (C.map eqc) C DSub.id hC_self (fun k => .refl (.var k))
          have hbr := hAll C hC
          cases hsol : cofSolve DSub.id C with
          | none =>
              rw [hsol] at hsolEnt
              exact (TyEq.absurd hsolEnt hAC hBC).faceWeaken (fun _ hm => List.mem_append_left _ hm)
          | some θ =>
              rw [hsol] at hsolEnt hbr
              obtain ⟨_, _, hun⟩ := cofSolve_unifies C DSub.id θ (fun _ => rfl) hsol
              have hEmpty := faceEntails_empty_unifier hun
              have hAθ : TyWf S [] (Γ.dsubst θ) (A.dsubst θ) := (hAC.dsubst θ).faceCut hEmpty
              have hBθ : TyWf S [] (Γ.dsubst θ) (B.dsubst θ) := (hBC.dsubst θ).faceCut hEmpty
              have hEqθ := ihTy hAθ hBθ hbr
              have hθ : DSubEq (C.map eqc) DSub.id θ := fun k => hsolEnt k
              have hEqC := TyEq.of_unifier θ hθ hAC hBC (hEqθ.faceCut (FaceEntails.empty _))
              exact hEqC.faceWeaken (fun _ hm => List.mem_append_left _ hm)

private theorem convNeutBool_sound {S : Sig} {cneut : ConvNeutFn}
    (ihNeut : ConvNeutSound S cneut) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (h : convNeutBool cneut Φ Γ t u = .ok true) : TmEq S Φ Γ t u A := by
  obtain ⟨res, hr, hf⟩ := CheckOutcome.bind_ok h
  cases res with
  | none => cases hf
  | some T0 =>
      obtain ⟨heq0, hT0, _⟩ := ihNeut ht hu hr
      exact .conv heq0 hT0

private theorem convTmCanonCore_sound {S : Sig} (hSig : SigWf S) {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmCanonCore ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  cases A with
  | bool =>
      simp only [convTmCanonCore] at h
      split at h
      · exact .refl ht
      · exact .refl ht
      · exact convNeutBool_sound ihNeut ht hu h
  | nat =>
      simp only [convTmCanonCore] at h
      split at h
      · exact .refl ht
      · exact .succ_cong (ihTm (ht.inv_succ hSig).1 (hu.inv_succ hSig).1 h)
      · exact convNeutBool_sound ihNeut ht hu h
  | sum A1 A2 =>
      simp only [convTmCanonCore] at h
      split at h
      · obtain ⟨_, _, _, _, ha1, hEq1⟩ := ht.inv_inl hSig
        obtain ⟨_, _, _, _, ha2, hEq2⟩ := hu.inv_inl hSig
        cases ht.tyWf hSig with
        | sum hA1 hA2 =>
            exact .inl_cong hA1 hA2
              (ihTm (.conv ha1 (hEq1.sum_inj hSig).1) (.conv ha2 (hEq2.sum_inj hSig).1) h)
      · obtain ⟨_, _, _, _, hb1, hEq1⟩ := ht.inv_inr hSig
        obtain ⟨_, _, _, _, hb2, hEq2⟩ := hu.inv_inr hSig
        cases ht.tyWf hSig with
        | sum hA1 hA2 =>
            exact .inr_cong hA1 hA2
              (ihTm (.conv hb1 (hEq1.sum_inj hSig).2) (.conv hb2 (hEq2.sum_inj hSig).2) h)
      · exact convNeutBool_sound ihNeut ht hu h
  | _ => exact convNeutBool_sound ihNeut ht hu h

private theorem convTmCanon_sound {S : Sig} (hSig : SigWf S) {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmCanon ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmCanon at h
  by_cases heq : t = u
  · subst heq; exact .refl ht
  · simp only [heq, ↓reduceIte] at h
    split at h
    · next φ1 t1 ψ1 u1 =>
        obtain ⟨h1, h2⟩ := convAnd_true h
        obtain ⟨hcov, hA, ht1, hu1, hov⟩ := ht.inv_split hSig
        have hL : TmEq S (φ1 :: Φ) Γ (.split φ1 t1 ψ1 u1) t1 A :=
          .split_l (.head Φ φ1) (hA.faceCons φ1)
            (ht1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
            (hu1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
            (hov.faceWeaken fun _ hx => by
              cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h')))
        have hR : TmEq S (ψ1 :: Φ) Γ (.split φ1 t1 ψ1 u1) u1 A :=
          .split_r (.head Φ ψ1) (hA.faceCons ψ1)
            (ht1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
            (hu1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
            (hov.faceWeaken fun _ hx => by
              cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h')))
        exact .split hcov ht hu (hL.trans (ihTm ht1 (hu.faceCons φ1) h1)) (hR.trans (ihTm hu1 (hu.faceCons ψ1) h2))
    · split at h
      · next φ2 t2 ψ2 u2 =>
          obtain ⟨h1, h2⟩ := convAnd_true h
          obtain ⟨hcov, hA, ht2, hu2, hov⟩ := hu.inv_split hSig
          have hL : TmEq S (φ2 :: Φ) Γ (.split φ2 t2 ψ2 u2) t2 A :=
            .split_l (.head Φ φ2) (hA.faceCons φ2)
              (ht2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hu2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hov.faceWeaken fun _ hx => by
                cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h')))
          have hR : TmEq S (ψ2 :: Φ) Γ (.split φ2 t2 ψ2 u2) u2 A :=
            .split_r (.head Φ ψ2) (hA.faceCons ψ2)
              (ht2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hu2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hov.faceWeaken fun _ hx => by
                cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h')))
          exact .split hcov ht hu ((ihTm (ht.faceCons φ2) ht2 h1).trans hL.sym) ((ihTm (ht.faceCons ψ2) hu2 h2).trans hR.sym)
      · exact convTmCanonCore_sound hSig ihTm ihNeut ht hu h

private theorem convTmDirect_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmDirect fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  cases A with
  | unit => exact .unit_eta ht hu
  | pi Dom Cod =>
      simp only [convTmDirect] at h
      have hPiWf := ht.tyWf hSig
      cases hPiWf with
      | pi hDom _ =>
          have hΓ := ht.ctxWf
          have ht' : HasType S Φ (.snoc Γ Dom) (.app t.tshift (.var 0)) Cod := by
            have happ := HasType.app (ht.tshift hΓ hDom) (.var (.snoc hΓ hDom) 0)
            have hcod : (Cod.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = Cod := by
              rw [Ty.tsubst1, Ty.tsubst_tren]
              have hid : (fun x : Fin (n + 1) => TSub.single (Tm.var (d := d) 0) (TRen.lift TRen.shift x)) = TSub.id := by
                funext x; refine Fin.cases rfl (fun _ => rfl) x
              rw [hid, Ty.tsubst_id]
            rw [hcod] at happ; exact happ
          have hu' : HasType S Φ (.snoc Γ Dom) (.app u.tshift (.var 0)) Cod := by
            have happ := HasType.app (hu.tshift hΓ hDom) (.var (.snoc hΓ hDom) 0)
            have hcod : (Cod.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = Cod := by
              rw [Ty.tsubst1, Ty.tsubst_tren]
              have hid : (fun x : Fin (n + 1) => TSub.single (Tm.var (d := d) 0) (TRen.lift TRen.shift x)) = TSub.id := by
                funext x; refine Fin.cases rfl (fun _ => rfl) x
              rw [hid, Ty.tsubst_id]
            rw [hcod] at happ; exact happ
          exact .pi_eta hDom ht hu (ihTm ht' hu' h)
  | sigma Dom Cod =>
      simp only [convTmDirect] at h
      obtain ⟨h1, h2⟩ := convAnd_true h
      have hSigWf := ht.tyWf hSig
      cases hSigWf with
      | sigma _ hCod =>
          have hfst := ihTm (.fst ht) (.fst hu) h1
          have hBeq := TyEq.tsubst1_cong ht.ctxWf hCod (.fst ht) hfst
          have hsndU : HasType S Φ Γ (.snd u) (Cod.tsubst1 (.fst t)) := .conv (.snd hu) hBeq.sym
          exact .sigma_eta ht hu hfst (ihTm (.snd ht) hsndU h2)
  | pathP Body a0 a1 =>
      simp only [convTmDirect] at h
      have ht' : HasType S Φ.dshift Γ.dshift (.papp t.dshift (.var 0)) Body := by
        have hp := HasType.papp ht.dshift (.var 0)
        have hb : (Body.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = Body := by
          rw [Ty.dsubst1, Ty.dsubst_comp]
          have hid : DSub.comp (DSub.single (Dim.var (d := d + 1) 0)) (DSub.lift DSub.shift) = DSub.id := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [hid, Ty.dsubst_id]
        rw [hb] at hp; exact hp
      have hu' : HasType S Φ.dshift Γ.dshift (.papp u.dshift (.var 0)) Body := by
        have hp := HasType.papp hu.dshift (.var 0)
        have hb : (Body.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = Body := by
          rw [Ty.dsubst1, Ty.dsubst_comp]
          have hid : DSub.comp (DSub.single (Dim.var (d := d + 1) 0)) (DSub.lift DSub.shift) = DSub.id := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [hid, Ty.dsubst_id]
        rw [hb] at hp; exact hp
      exact .pathP_eta ht hu (ihTm ht' hu' h)
  | empty | bool | nat | sum _ _ =>
      simp only [convTmDirect] at h
      obtain ⟨t1, ht1_ok, h⟩ := CheckOutcome.bind_ok h
      obtain ⟨u1, hu1_ok, h⟩ := CheckOutcome.bind_ok h
      obtain ⟨ht1Eq, ht1⟩ := whnfTm_sound hSig fuel false ht ht1_ok
      obtain ⟨hu1Eq, hu1⟩ := whnfTm_sound hSig fuel false hu hu1_ok
      by_cases h1 : t1 = u1
      · subst h1; exact ht1Eq.trans hu1Eq.sym
      · simp only [h1, ↓reduceIte] at h
        obtain ⟨t2, ht2_ok, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨u2, hu2_ok, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨ht2Eq, ht2⟩ := whnfTm_sound hSig fuel true ht1 ht2_ok
        obtain ⟨hu2Eq, hu2⟩ := whnfTm_sound hSig fuel true hu1 hu2_ok
        have hmid := convTmCanon_sound hSig ihTm ihNeut ht2 hu2 h
        exact (ht1Eq.trans ht2Eq).trans (hmid.trans (hu1Eq.trans hu2Eq).sym)

private theorem convTmStep_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmStep fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmStep at h
  by_cases heq : t = u
  · subst heq; exact .refl ht
  · simp only [heq, ↓reduceIte] at h
    cases hempty : Φ.isEmpty with
    | true =>
        simp only [hempty, ↓reduceIte] at h
        exact convTmDirect_sound hSig fuel ihTm ihNeut ht hu h
    | false =>
        simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h
        have hAll := convBranches_true h
        refine tmEq_split_choices (Φ.map cofNf) Φ (fun D hD => ?_) ht hu (fun C hC => ?_)
        · rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
          exact (cofNf_equiv c Φ).1 (.hyp hc)
        · have hC_Φ := faceEntails_of_choices hC
          have htC : HasType S (C.map eqc) Γ t A := ht.faceCut hC_Φ
          have huC : HasType S (C.map eqc) Γ u A := hu.faceCut hC_Φ
          have hAC : TyWf S (C.map eqc) Γ A := htC.tyWf hSig
          have hC_self : ∀ e ∈ C, CofEntails (C.map eqc) (eqc e) :=
            fun e he => .hyp (List.mem_map_of_mem he)
          have hsolEnt := cofSolve_entails (C.map eqc) C DSub.id hC_self (fun k => .refl (.var k))
          have hbr := hAll C hC
          cases hsol : cofSolve DSub.id C with
          | none =>
              rw [hsol] at hsolEnt
              exact (TmEq.absurd hsolEnt htC huC).faceWeaken (fun _ hm => List.mem_append_left _ hm)
          | some θ =>
              rw [hsol] at hsolEnt hbr
              obtain ⟨_, _, hun⟩ := cofSolve_unifies C DSub.id θ (fun _ => rfl) hsol
              have hEmpty := faceEntails_empty_unifier hun
              have htθ : HasType S [] (Γ.dsubst θ) (t.dsubst θ) (A.dsubst θ) := (htC.dsubst θ).faceCut hEmpty
              have huθ : HasType S [] (Γ.dsubst θ) (u.dsubst θ) (A.dsubst θ) := (huC.dsubst θ).faceCut hEmpty
              have hEqθ := ihTm htθ huθ hbr
              have hθ : DSubEq (C.map eqc) DSub.id θ := fun k => hsolEnt k
              have hEqC := TmEq.of_unifier θ hθ hAC htC huC (hEqθ.faceCut (FaceEntails.empty _))
              exact hEqC.faceWeaken (fun _ hm => List.mem_append_left _ hm)

private theorem convNeutStep_sound {S : Sig} (hSig : SigWf S)
    {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvNeutSound S (convNeutStep S cty ctm cneut) := by
  intro d n Φ Γ t u T1 T2 T0 ht hu h
  cases t with
  | var x =>
      cases u with
      | var y =>
          simp only [convNeutStep] at h
          split at h
          · next heq =>
              subst heq; cases h
              exact ⟨.refl (.var ht.ctxWf _), ht.inv_var hSig, hu.inv_var hSig⟩
          · cases h
      | _ => simp only [convNeutStep] at h; cases h
  | const c1 =>
      cases u with
      | const c2 =>
          simp only [convNeutStep] at h
          split at h
          · next heq =>
              subst heq
              obtain ⟨decl, hc, hT1⟩ := ht.inv_const hSig
              obtain ⟨decl', hc', hT2⟩ := hu.inv_const hSig
              rw [hc] at h hc'
              cases hc'; simp only [Option.map_some, CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              exact ⟨.refl (.const ht.ctxWf hc), hT1, hT2⟩
          · cases h
      | _ => simp only [convNeutStep] at h; cases h
  | emptyRec C1 t1 =>
      cases u with
      | emptyRec C2 t2 =>
          simp only [convNeutStep] at h
          obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
          cases ok with
          | false => cases h
          | true =>
              cases h
              obtain ⟨hC_ok, ht_ok⟩ := convAnd_true hok
              obtain ⟨hC1, ht1, hT1⟩ := ht.inv_emptyRec hSig
              obtain ⟨hC2, ht2, hT2⟩ := hu.inv_emptyRec hSig
              have hCEq := ihTy hC1 hC2 hC_ok
              have htEq := ihTm ht1 ht2 ht_ok
              have hEq2 := (TyEq.tsubst1_cong ht1.ctxWf hC1 ht1 htEq).trans ((hCEq.tsubst1 ht2.ctxWf ht2).trans hT2)
              exact ⟨.emptyRec_cong hCEq htEq, hT1, hEq2⟩
      | _ => simp only [convNeutStep] at h; cases h
  | boolRec C1 t1 u0 v0 =>
      cases u with
      | boolRec C2 t2 u1 v1 =>
          simp only [convNeutStep] at h
          obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
          cases ok with
          | false => cases h
          | true =>
              cases h
              obtain ⟨hC_ok, hrest1⟩ := convAnd_true hok
              obtain ⟨ht_ok, hrest2⟩ := convAnd_true hrest1
              obtain ⟨h0_ok, h1_ok⟩ := convAnd_true hrest2
              obtain ⟨hC1, ht1, hu0, hv0, hT1⟩ := ht.inv_boolRec hSig
              obtain ⟨hC2, ht2, hu1, hv1, hT2⟩ := hu.inv_boolRec hSig
              have hCEq := ihTy hC1 hC2 hC_ok
              have htEq := ihTm ht1 ht2 ht_ok
              have hΓ := ht1.ctxWf
              have hu1' := HasType.conv hu1 (hCEq.tsubst1 hΓ (.true hΓ)).sym
              have hv1' := HasType.conv hv1 (hCEq.tsubst1 hΓ (.false hΓ)).sym
              have hEq2 := (TyEq.tsubst1_cong hΓ hC1 ht1 htEq).trans ((hCEq.tsubst1 hΓ ht2).trans hT2)
              exact ⟨.boolRec_cong hCEq htEq (ihTm hu0 hu1' h0_ok) (ihTm hv0 hv1' h1_ok), hT1, hEq2⟩
      | _ => simp only [convNeutStep] at h; cases h
  | natRec C1 z1 s1 t1 =>
      cases u with
      | natRec C2 z2 s2 t2 =>
          simp only [convNeutStep] at h
          obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
          cases ok with
          | false => cases h
          | true =>
              cases h
              obtain ⟨hC_ok, hrest1⟩ := convAnd_true hok
              obtain ⟨hz_ok, hrest2⟩ := convAnd_true hrest1
              obtain ⟨hs_ok, ht_ok⟩ := convAnd_true hrest2
              obtain ⟨hC1, hz1, hs1, ht1, hT1⟩ := ht.inv_natRec hSig
              obtain ⟨hC2, hz2, hs2, ht2, hT2⟩ := hu.inv_natRec hSig
              have hCEq := ihTy hC1 hC2 hC_ok
              have hΓ := ht1.ctxWf
              have hz2' := HasType.conv hz2 (hCEq.tsubst1 hΓ (.zero hΓ)).sym
              have hStepEq : TyEq S Φ (.snoc (.snoc Γ .nat) C1) (C1.tsubst TSub.natStep) (C2.tsubst TSub.natStep) := by
                have hsub : SubValid S Φ (.snoc (.snoc Γ .nat) C1) (.snoc Γ .nat) TSub.natStep := by
                  intro x
                  refine Fin.cases ?_ (fun j => ?_) x
                  · exact .succ (.var (.snoc (.snoc hΓ (.nat hΓ)) hC1) 1)
                  · change HasType S Φ _ (.var j.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.natStep)
                    rw [Ty.tshift, Ty.tsubst_tren]
                    have hren : (fun z : Fin n => TSub.natStep (d := d) (n := n) (TRen.shift z)) =
                        TSub.ofRen (TRen.comp TRen.shift TRen.shift) := by funext z; rfl
                    rw [hren, Ty.tsubst_ofRen, ← Ty.tren_comp]
                    exact .var (.snoc (.snoc hΓ (.nat hΓ)) hC1) j.succ.succ
                exact hCEq.tsubst (.snoc (.snoc hΓ (.nat hΓ)) hC1) hsub
              have hs2' := HasType.conv (hs2.ctxConv1 hC1 hCEq) hStepEq.sym
              have htEq := ihTm ht1 ht2 ht_ok
              have hEq2 := (TyEq.tsubst1_cong hΓ hC1 ht1 htEq).trans ((hCEq.tsubst1 hΓ ht2).trans hT2)
              exact ⟨.natRec_cong hC1 hCEq (ihTm hz1 hz2' hz_ok) (ihTm hs1 hs2' hs_ok) htEq, hT1, hEq2⟩
      | _ => simp only [convNeutStep] at h; cases h
  | sumRec C1 u1 v1 t1 =>
      cases u with
      | sumRec C2 u2 v2 t2 =>
          simp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Ts =>
              cases Ts with
              | sum A0 B0 =>
                  obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
                  cases ok with
                  | false => cases h
                  | true =>
                      cases h
                      obtain ⟨hC_ok, hrest1⟩ := convAnd_true hok
                      obtain ⟨hu_ok, hv_ok⟩ := convAnd_true hrest1
                      obtain ⟨A1, B1, hA1, hB1, hC1, hu1, hv1, ht1, hT1⟩ := ht.inv_sumRec hSig
                      obtain ⟨A2, B2, hA2, hB2, hC2, hu2, hv2, ht2, hT2⟩ := hu.inv_sumRec hSig
                      obtain ⟨htEq, hSum1, hSum2⟩ := ihNeut ht1 ht2 hr
                      obtain ⟨hA01, hB01⟩ := hSum1.sum_inj hSig
                      obtain ⟨hA02, hB02⟩ := hSum2.sum_inj hSig
                      have hA0 := (hA01.tyWfs hSig).1
                      have hB0 := (hB01.tyWfs hSig).1
                      have hΓ := hA0.ctxWf
                      have hC1' := hC1.ctxConv1 (.sum hA0 hB0) hSum1
                      have hC2' := hC2.ctxConv1 (.sum hA0 hB0) hSum2
                      have hCEq := ihTy hC1' hC2' hC_ok
                      have hInlEq : TyEq S Φ (.snoc Γ A0) (C1.tsubst TSub.inlSub) (C2.tsubst TSub.inlSub) := by
                        have hsub : SubValid S Φ (.snoc Γ A0) (.snoc Γ (.sum A0 B0)) TSub.inlSub := by
                          intro x
                          refine Fin.cases ?_ (fun j => ?_) x
                          · change HasType S Φ (.snoc Γ A0) (.inl (.var 0)) ((Ty.sum A0 B0).tshift.tsubst TSub.inlSub)
                            rw [Ty.tshift, Ty.tsubst_tren]
                            have hren : (fun z : Fin n => TSub.inlSub (d := d) (n := n) (TRen.shift z)) =
                                TSub.ofRen TRen.shift := by funext z; rfl
                            rw [hren, Ty.tsubst_ofRen]
                            exact .inl (TyWf.tshift hΓ hA0 hA0) (TyWf.tshift hΓ hA0 hB0) (.var (.snoc hΓ hA0) 0)
                          · change HasType S Φ (.snoc Γ A0) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
                            rw [Ty.tshift, Ty.tsubst_tren]
                            have hren : (fun z : Fin n => TSub.inlSub (d := d) (n := n) (TRen.shift z)) =
                                TSub.ofRen TRen.shift := by funext z; rfl
                            rw [hren, Ty.tsubst_ofRen]
                            exact .var (.snoc hΓ hA0) j.succ
                        exact hCEq.tsubst (.snoc hΓ hA0) hsub
                      have hInrEq : TyEq S Φ (.snoc Γ B0) (C1.tsubst TSub.inrSub) (C2.tsubst TSub.inrSub) := by
                        have hsub : SubValid S Φ (.snoc Γ B0) (.snoc Γ (.sum A0 B0)) TSub.inrSub := by
                          intro x
                          refine Fin.cases ?_ (fun j => ?_) x
                          · change HasType S Φ (.snoc Γ B0) (.inr (.var 0)) ((Ty.sum A0 B0).tshift.tsubst TSub.inrSub)
                            rw [Ty.tshift, Ty.tsubst_tren]
                            have hren : (fun z : Fin n => TSub.inrSub (d := d) (n := n) (TRen.shift z)) =
                                TSub.ofRen TRen.shift := by funext z; rfl
                            rw [hren, Ty.tsubst_ofRen]
                            exact .inr (TyWf.tshift hΓ hB0 hA0) (TyWf.tshift hΓ hB0 hB0) (.var (.snoc hΓ hB0) 0)
                          · change HasType S Φ (.snoc Γ B0) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
                            rw [Ty.tshift, Ty.tsubst_tren]
                            have hren : (fun z : Fin n => TSub.inrSub (d := d) (n := n) (TRen.shift z)) =
                                TSub.ofRen TRen.shift := by funext z; rfl
                            rw [hren, Ty.tsubst_ofRen]
                            exact .var (.snoc hΓ hB0) j.succ
                        exact hCEq.tsubst (.snoc hΓ hB0) hsub
                      have hu1' := hu1.ctxConv1 hA0 hA01
                      have hu2' := HasType.conv (hu2.ctxConv1 hA0 hA02) hInlEq.sym
                      have hv1' := hv1.ctxConv1 hB0 hB01
                      have hv2' := HasType.conv (hv2.ctxConv1 hB0 hB02) hInrEq.sym
                      have ht1' := (htEq.hasTypes hSig).1
                      have ht2' := (htEq.hasTypes hSig).2
                      have hEq2 := (TyEq.tsubst1_cong hΓ hC1' ht1' htEq).trans ((hCEq.tsubst1 hΓ ht2').trans hT2)
                      exact ⟨.sumRec_cong hA0 hB0 hCEq (ihTm hu1' hu2' hu_ok) (ihTm hv1' hv2' hv_ok) htEq, hT1, hEq2⟩
              | _ => cases h
      | _ => simp only [convNeutStep] at h; cases h
  | app f1 u1 =>
      cases u with
      | app f2 u2 =>
          simp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tf =>
              cases Tf with
              | pi Dom Cod =>
                  obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
                  cases ok with
                  | false => cases h
                  | true =>
                      cases h
                      obtain ⟨A1, B1, hf1, hu1, hT1⟩ := ht.inv_app hSig
                      obtain ⟨A2, B2, hf2, hu2, hT2⟩ := hu.inv_app hSig
                      obtain ⟨hfEq, hPi1, hPi2⟩ := ihNeut hf1 hf2 hr
                      obtain ⟨hDom1, hCod1⟩ := hPi1.pi_inj hSig
                      obtain ⟨hDom2, hCod2⟩ := hPi2.pi_inj hSig
                      have hu1' : HasType S Φ Γ _ Dom := .conv hu1 hDom1.sym
                      have hu2' : HasType S Φ Γ _ Dom := .conv hu2 hDom2.sym
                      have huEq := ihTm hu1' hu2' hok
                      have hCodWf : TyWf S Φ (.snoc Γ Dom) Cod := (hCod1.tyWfs hSig).1
                      have hEq1 : TyEq S Φ Γ (Cod.tsubst1 _) T1 :=
                        (hCod1.tsubst1 hu1'.ctxWf hu1').trans hT1
                      have hEq2 : TyEq S Φ Γ (Cod.tsubst1 _) T2 :=
                        (TyEq.tsubst1_cong hu1'.ctxWf hCodWf hu1' huEq).trans
                          ((hCod2.tsubst1 hu2'.ctxWf hu2').trans hT2)
                      exact ⟨.app_cong hfEq huEq, hEq1, hEq2⟩
              | _ => cases h
      | _ => simp only [convNeutStep] at h; cases h
  | fst p1 =>
      cases u with
      | fst p2 =>
          simp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tp =>
              cases Tp with
              | sigma Dom Cod =>
                  cases h
                  obtain ⟨A1, B1, hp1, hT1⟩ := ht.inv_fst hSig
                  obtain ⟨A2, B2, hp2, hT2⟩ := hu.inv_fst hSig
                  obtain ⟨hpEq, hSig1, hSig2⟩ := ihNeut hp1 hp2 hr
                  exact ⟨.fst_cong hpEq, (hSig1.sigma_inj hSig).1.trans hT1, (hSig2.sigma_inj hSig).1.trans hT2⟩
              | _ => cases h
      | _ => simp only [convNeutStep] at h; cases h
  | snd p1 =>
      cases u with
      | snd p2 =>
          simp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tp =>
              cases Tp with
              | sigma Dom Cod =>
                  cases h
                  obtain ⟨A1, B1, hp1, hT1⟩ := ht.inv_snd hSig
                  obtain ⟨A2, B2, hp2, hT2⟩ := hu.inv_snd hSig
                  obtain ⟨hpEq, hSig1, hSig2⟩ := ihNeut hp1 hp2 hr
                  obtain ⟨hDom1, hCod1⟩ := hSig1.sigma_inj hSig
                  obtain ⟨hDom2, hCod2⟩ := hSig2.sigma_inj hSig
                  have hCodWf : TyWf S Φ (.snoc Γ Dom) Cod := (hCod1.tyWfs hSig).1
                  have hp1' : HasType S Φ Γ _ (.sigma Dom Cod) := (hpEq.hasTypes hSig).1
                  have hp2' : HasType S Φ Γ _ (.sigma Dom Cod) := (hpEq.hasTypes hSig).2
                  have hEq1 : TyEq S Φ Γ (Cod.tsubst1 (.fst _)) T1 :=
                    (hCod1.tsubst1 hp1'.ctxWf (.fst hp1')).trans hT1
                  have hEq2 : TyEq S Φ Γ (Cod.tsubst1 (.fst _)) T2 :=
                    (TyEq.tsubst1_cong hp1'.ctxWf hCodWf (.fst hp1') (.fst_cong hpEq)).trans
                      ((hCod2.tsubst1 hp2'.ctxWf (.fst hp2')).trans hT2)
                  exact ⟨.snd_cong hpEq, hEq1, hEq2⟩
              | _ => cases h
      | _ => simp only [convNeutStep] at h; cases h
  | papp p1 r1 =>
      cases u with
      | papp p2 r2 =>
          simp only [convNeutStep] at h
          cases hrDec : entailsDec d Φ (.ceq r1 r2) with
          | false => simp only [hrDec, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hrDec, ↓reduceIte] at h
              obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
              cases res with
              | none => cases h
              | some Tp =>
                  cases Tp with
                  | pathP Body a0 a1 =>
                      cases h
                      obtain ⟨A1, _, _, hp1, hT1⟩ := ht.inv_papp hSig
                      obtain ⟨A2, _, _, hp2, hT2⟩ := hu.inv_papp hSig
                      obtain ⟨hpEq, hP1, hP2⟩ := ihNeut hp1 hp2 hr
                      have hrEq := entailsDec_sound Φ (.ceq r1 r2) hrDec
                      have hBody1 := (hP1.pathP_inj hSig).1
                      have hBody2 := (hP2.pathP_inj hSig).1
                      have hBodyWf := (hBody1.tyWfs hSig).1
                      exact ⟨.papp_cong hpEq hrEq,
                        (hBody1.dsubst1 r1).trans hT1,
                        ((hBodyWf.dsubst1_cong hrEq).trans (hBody2.dsubst1 r2)).trans hT2⟩
                  | _ => cases h
      | _ => simp only [convNeutStep] at h; cases h
  | com A1 r1 r1' φ1 t1 b1 =>
      cases u with
      | com A2 r2 r2' φ2 t2 b2 =>
          simp only [convNeutStep] at h
          cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2) with
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨hr12, hr12'⟩, hφ12⟩ := hcond
              obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
              cases ok with
              | false => cases h
              | true =>
                  cases h
                  obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
                  obtain ⟨ht_ok, hb_ok⟩ := convAnd_true hrest
                  obtain ⟨hA1, ht1, hb1, hcap1, hT1⟩ := ht.inv_com hSig
                  obtain ⟨hA2, ht2, hb2, _, hT2⟩ := hu.inv_com hSig
                  have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
                  have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
                  have hφ := cofEqDec_sound Φ φ1 φ2 hφ12
                  have hAEq := ihTy hA1 hA2 hA_ok
                  have ht2' : HasType S (φ1.dshift :: Φ.dshift) Γ.dshift t2 A1 :=
                    (HasType.conv ht2 (hAEq.sym.faceCons _)).faceCut (faceEntails_cons_of_cofEq (cofEq_dshift (CofEq.symm hφ)))
                  have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
                    (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
                  have hb2' : HasType S Φ Γ b2 (A1.dsubst1 r1) := .conv hb2 hA12r.sym
                  have htEq := ihTm ht1 ht2' ht_ok
                  have hbEq := ihTm hb1 hb2' hb_ok
                  have hEq2 : TyEq S Φ Γ (A1.dsubst1 r1') T2 :=
                    ((hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2')).trans hT2
                  exact ⟨.com_cong hAEq hr hr' hφ htEq hbEq hcap1, hT1, hEq2⟩
      | _ => simp only [convNeutStep] at h; cases h
  | fhcom A1 r1 r1' φ1 t1 b1 =>
      cases u with
      | fhcom A2 r2 r2' φ2 t2 b2 =>
          simp only [convNeutStep] at h
          cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2) with
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨hr12, hr12'⟩, hφ12⟩ := hcond
              obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
              cases ok with
              | false => cases h
              | true =>
                  cases h
                  obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
                  obtain ⟨ht_ok, hb_ok⟩ := convAnd_true hrest
                  obtain ⟨hd1, hA1, ht1, hb1, hcap1, hT1⟩ := ht.inv_fhcom hSig
                  obtain ⟨hd2, hA2, ht2, hb2, _, hT2⟩ := hu.inv_fhcom hSig
                  have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
                  have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
                  have hφ := cofEqDec_sound Φ φ1 φ2 hφ12
                  have hAEq := ihTy hA1 hA2 hA_ok
                  have ht2' : HasType S (φ1.dshift :: Φ.dshift) Γ.dshift t2 T0.dshift :=
                    (HasType.conv ht2 (hAEq.sym.dshift.faceCons _)).faceCut (faceEntails_cons_of_cofEq (cofEq_dshift (CofEq.symm hφ)))
                  have hb2' : HasType S Φ Γ b2 T0 := .conv hb2 hAEq.sym
                  have htEq := ihTm ht1 ht2' ht_ok
                  have hbEq := ihTm hb1 hb2' hb_ok
                  exact ⟨.fhcom_cong hd1 hd2 hAEq hr hr' hφ htEq hbEq hcap1, hT1, hAEq.trans hT2⟩
      | _ => simp only [convNeutStep] at h; cases h
  | tt | true | false | zero | succ _ | inl _ | inr _ | lam _ _ | pair _ _ | plam _
  | abort | split _ _ _ _ | ann _ _ =>
      simp only [convNeutStep] at h; cases h

private theorem conv_sound_all {S : Sig} (hSig : SigWf S) :
    ∀ fuel : Nat,
      ConvTySound S (convAll fuel S).ty ∧
      ConvTmSound S (convAll fuel S).tm ∧
      ConvNeutSound S (convAll fuel S).neut
  | 0 =>
      ⟨fun _ _ h => (by cases h),
       fun _ _ h => (by cases h),
       fun _ _ h => (by cases h)⟩
  | fuel + 1 =>
      let ⟨ihTy, ihTm, ihNeut⟩ := conv_sound_all hSig fuel
      ⟨convTyStep_sound ihTy ihTm,
       convTmStep_sound hSig fuel ihTm ihNeut,
       convNeutStep_sound hSig ihTy ihTm ihNeut⟩

theorem convTy_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (h : convTy fuel S Φ Γ A B = .ok true) : TyEq S Φ Γ A B :=
  (conv_sound_all hSig fuel).1 hA hB h

theorem convTm_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (h : convTm fuel S Φ Γ t u A = .ok true) : TmEq S Φ Γ t u A :=
  (conv_sound_all hSig fuel).2.1 ht hu h

end Feijoa.Kernel

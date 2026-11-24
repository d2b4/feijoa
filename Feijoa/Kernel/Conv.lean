import Feijoa.Kernel.Eval

/-!
# Type-Directed Face-Splitting Conversion Checking & Soundness (`Feijoa.Kernel.Conv`)

Fuel-bounded conversion checking for Fragment `F3`:
- `convTy`: face-splitting + unifier-pruning type conversion normalizing through
  `whnfTy` (decoding `El` codes and reducing `Glue` faces, handling `U l`,
  `Glue`, `El` split/neutral congruence, and `PathP` endpoints via `convTm`).
- `convTm`: face-splitting + unifier-pruning type-directed term conversion
  normalizing the type via `whnfTy`, with typed η for `Unit`, `Π`, `Σ`, `PathP`,
  and `Glue`, fast syntactic short-circuit, lazy transparent δ-unfolding, `split`
  case-splitting, canonical universe-code comparison at `U l`, and neutral comparison.
- `convNeut`: bidirectional neutral comparison synthesizing (and normalizing via
  `whnfTy`) the shared neutral type (including `papp` up to `Φ ⊢ r1 = r2`, `com`,
  `fhcom`, and `unglue`).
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

private def convNeutBool (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : CheckOutcome Bool :=
  (cneut Φ Γ t u).bind fun
    | some _ => .ok true
    | none => .ok false

/-- Zero-fuel lazy head simplifier (no transparent δ-unfolding): strips `.ann`,
    reduces endpoint-reflexive `com`/`fhcom` (`Φ ⊢ r = r'`), and performs 1-step
    head β-reductions on `.app`/`.fst`/`.snd`/`.papp`. -/
private def stripLazyHead {d n : Nat} (Φ : FaceCtx d) : Tm d n → Tm d n
  | .ann e _ => stripLazyHead Φ e
  | .com A r r' φ u b =>
      if entailsDec d Φ (.ceq r r') then stripLazyHead Φ b else .com A r r' φ u b
  | .fhcom A r r' φ u b =>
      if entailsDec d Φ (.ceq r r') then stripLazyHead Φ b else .fhcom A r r' φ u b
  | .app f u =>
      match stripLazyHead Φ f with
      | .lam _ body => body.tsubst1 u
      | f' => .app f' u
  | .fst p =>
      match stripLazyHead Φ p with
      | .pair a _ => a
      | p' => .fst p'
  | .snd p =>
      match stripLazyHead Φ p with
      | .pair _ b => b
      | p' => .snd p'
  | .papp p r =>
      match stripLazyHead Φ p with
      | .plam body => body.dsubst1 r
      | p' => .papp p' r
  | t => t

/-- Zero-fuel 1-step δ-unfolding of the head `.const c` under an elimination
    spine (`.app`/`.fst`/`.snd`/`.papp`). Returns `(c, t')` iff `c` is a
    transparent `defDecl`. -/
private def unfoldConstHeadOnce (S : Sig) {d n : Nat} : Tm d n → Option (DeclId × Tm d n)
  | .const c ls =>
      match S.lookup c with
      | some ⟨_, .defDecl body, u⟩ =>
          if ls.length = u then some (c, (body.lsubst ls).closedShift) else none
      | _ => none
  | .app f u => (unfoldConstHeadOnce S f).map fun (c, f') => (c, .app f' u)
  | .fst p => (unfoldConstHeadOnce S p).map fun (c, p') => (c, .fst p')
  | .snd p => (unfoldConstHeadOnce S p).map fun (c, p') => (c, .snd p')
  | .papp p r => (unfoldConstHeadOnce S p).map fun (c, p') => (c, .papp p' r)
  | _ => none

/-- Zero-fuel structural head check guarding the speculative head-first neutral
    fast path in `convTyDirect` and `convTmDirect`: returns `true` iff `t` and `u`
    share an identical elimination spine headed by the same constant/variable,
    or share a `com`/`fhcom`/`natRec`/`listRec`/`s1Rec` head with syntactically
    identical motive/tube parameters. -/
private def sameFastHead {d n : Nat} : Tm d n → Tm d n → Bool
  | .const c1 ls1, .const c2 ls2 => if c1 = c2 && Lvl.listEqDec ls1 ls2 then true else false
  | .var x1, .var x2 => if x1 = x2 then true else false
  | .app f1 _, .app f2 _ => sameFastHead f1 f2
  | .fst p1, .fst p2 => sameFastHead p1 p2
  | .snd p1, .snd p2 => sameFastHead p1 p2
  | .papp p1 _, .papp p2 _ => sameFastHead p1 p2
  | .com A1 _ _ _ t1 _, .com A2 _ _ _ t2 _ => if A1 = A2 ∧ t1 = t2 then true else false
  | .fhcom A1 _ _ _ t1 _, .fhcom A2 _ _ _ t2 _ => if A1 = A2 ∧ t1 = t2 then true else false
  | .natRec C1 z1 s1 _, .natRec C2 z2 s2 _ => if C1 = C2 ∧ z1 = z2 ∧ s1 = s2 then true else false
  | .listRec C1 z1 c1 _, .listRec C2 z2 c2 _ => if C1 = C2 ∧ z1 = z2 ∧ c1 = c2 then true else false
  | .s1Rec C1 b1 l1 _, .s1Rec C2 b2 l2 _ => if C1 = C2 ∧ b1 = b2 ∧ l1 = l2 then true else false
  | .suspRec C1 n1 s1 m1 _, .suspRec C2 n2 s2 m2 _ =>
      if C1 = C2 ∧ n1 = n2 ∧ s1 = s2 ∧ m1 = m2 then true else false
  | .coeSusp A1 r1 r1' _, .coeSusp A2 r2 r2' _ =>
      if A1 = A2 ∧ r1 = r2 ∧ r1' = r2' then true else false
  | .truncRec C1 f1 sq1 _, .truncRec C2 f2 sq2 _ =>
      if C1 = C2 ∧ f1 = f2 ∧ sq1 = sq2 then true else false
  | .coeTrunc A1 r1 r1' _, .coeTrunc A2 r2 r2' _ =>
      if A1 = A2 ∧ r1 = r2 ∧ r1' = r2' then true else false
  | .idRec A1 a1 C1 d1 _, .idRec A2 a2 C2 d2 _ =>
      if A1 = A2 ∧ a1 = a2 ∧ C1 = C2 ∧ d1 = d2 then true else false
  | .coeId A1 a01 a11 r1 r1' _, .coeId A2 a02 a12 r2 r2' _ =>
      if A1 = A2 ∧ a01 = a02 ∧ a11 = a12 ∧ r1 = r2 ∧ r1' = r2' then true else false
  | _, _ => false

private def convTyFastEl (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) : Ty d n → Ty d n → CheckOutcome Bool
  | .el a1, .el a2 =>
      let a1' := stripLazyHead Φ a1
      let a2' := stripLazyHead Φ a2
      if a1' = a2' then .ok true
      else if sameFastHead a1' a2' then convNeutBool cneut Φ Γ a1' a2'
      else .ok false
  | _, _ => .ok false

private def convTyDirect (fuel : Nat) (S : Sig) (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  (convTyFastEl cneut Φ Γ A B).bind fun okFast =>
    if okFast then .ok true
    else
      (whnfTy fuel S Φ Γ A).bind fun A' =>
        (whnfTy fuel S Φ Γ B).bind fun B' =>
          if A' = B' then .ok true
          else
            match A', B' with
            | .sum A1 B1, .sum A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ Γ B1 B2
            | .list A1, .list A2 => cty Φ Γ A1 A2
            | .susp A1, .susp A2 => cty Φ Γ A1 A2
            | .trunc A1, .trunc A2 => cty Φ Γ A1 A2
            | .id A1 a0 b0, .id A2 a1 b1 =>
                convAnd (cty Φ Γ A1 A2) fun _ =>
                  convAnd (ctm Φ Γ a0 a1 A1) fun _ =>
                    ctm Φ Γ b0 b1 A1
            | .pi A1 B1, .pi A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
            | .sigma A1 B1, .sigma A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
            | .pathP A1 a0 b0, .pathP A2 a1 b1 =>
                convAnd (cty Φ.dshift Γ.dshift A1 A2) fun _ =>
                  convAnd (ctm Φ Γ a0 a1 (A1.dsubst1 .zero)) fun _ =>
                    ctm Φ Γ b0 b1 (A1.dsubst1 .one)
            | .u l1, .u l2 => .ok (Lvl.eqDec l1 l2)
            | .glue φ1 T1 e1 B1, .glue φ2 T2 e2 B2 =>
                if cofEqDec d Φ φ1 φ2 then
                  convAnd (cty (φ1 :: Φ) Γ T1 T2) fun _ =>
                    convAnd (cty Φ Γ B1 B2) fun _ =>
                      ctm (φ1 :: Φ) Γ e1 e2 (equivTy T1 B1)
                else .ok false
            | .el a1, .el a2 =>
                match a1 with
                | .split φ1 t1 ψ1 u1 =>
                    convAnd (cty (φ1 :: Φ) Γ (.el t1) (.el a2)) fun _ =>
                      cty (ψ1 :: Φ) Γ (.el u1) (.el a2)
                | _ =>
                    match a2 with
                    | .split φ2 t2 ψ2 u2 =>
                        convAnd (cty (φ2 :: Φ) Γ (.el a1) (.el t2)) fun _ =>
                          cty (ψ2 :: Φ) Γ (.el a1) (.el u2)
                    | _ => convNeutBool cneut Φ Γ a1 a2
            | _, _ => .ok false

private def convTyStep (fuel : Nat) (S : Sig) (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  if A = B then .ok true
  else if Φ.isEmpty then
    convTyDirect fuel S cty ctm cneut Φ Γ A B
  else
    convBranches (choices (Φ.map cofNf)) fun C =>
      match cofSolve DSub.id C with
      | none => .ok true
      | some θ => cty [] (Γ.dsubst θ) (A.dsubst θ) (B.dsubst θ)

private def convNeutStep (fuel : Nat) (S : Sig) (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  match t with
  | .var x =>
      match u with
      | .var y => if x = y then .ok (some (Γ.lookup x)) else .ok none
      | _ => .ok none
  | .const c1 ls1 =>
      match u with
      | .const c2 ls2 =>
          if c1 = c2 then
            match S.lookup c1 with
            | some decl =>
                if ls1.length = decl.levelParams && Lvl.listEqDec ls1 ls2 then
                  .ok (some (decl.ty.lsubst ls1).closedShift)
                else .ok none
            | none => .ok none
          else .ok none
      | _ => .ok none
  | .app f1 u1 =>
      match u with
      | .app f2 u2 =>
          (cneut Φ Γ f1 f2).bind fun
            | some Tf =>
                (whnfTy fuel S Φ Γ Tf).bind fun
                  | .pi Dom Cod =>
                      (ctm Φ Γ u1 u2 Dom).bind fun ok =>
                        if ok then .ok (some (Cod.tsubst1 u1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .fst p1 =>
      match u with
      | .fst p2 =>
          (cneut Φ Γ p1 p2).bind fun
            | some Tp =>
                (whnfTy fuel S Φ Γ Tp).bind fun
                  | .sigma Dom _ => .ok (some Dom)
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .snd p1 =>
      match u with
      | .snd p2 =>
          (cneut Φ Γ p1 p2).bind fun
            | some Tp =>
                (whnfTy fuel S Φ Γ Tp).bind fun
                  | .sigma _ Cod => .ok (some (Cod.tsubst1 (.fst p1)))
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .papp p1 r1 =>
      match u with
      | .papp p2 r2 =>
          if entailsDec d Φ (.ceq r1 r2) then
            (cneut Φ Γ p1 p2).bind fun
              | some Tp =>
                  (whnfTy fuel S Φ Γ Tp).bind fun
                    | .pathP Body _ _ => .ok (some (Body.dsubst1 r1))
                    | _ => .ok none
              | none => .ok none
          else .ok none
      | _ => .ok none
  | .emptyRec C1 t1 =>
      match u with
      | .emptyRec C2 t2 =>
          (convAnd (cty Φ (.snoc Γ .empty) C1 C2) fun _ => ctm Φ Γ t1 t2 .empty).bind fun ok =>
            if ok then .ok (some (C1.tsubst1 t1)) else .ok none
      | _ => .ok none
  | .boolRec C1 t1 u0 v0 =>
      match u with
      | .boolRec C2 t2 u1 v1 =>
          let checks :=
            convAnd (cty Φ (.snoc Γ .bool) C1 C2) fun _ =>
              convAnd (ctm Φ Γ t1 t2 .bool) fun _ =>
                convAnd (ctm Φ Γ u0 u1 (C1.tsubst1 .true)) fun _ =>
                  ctm Φ Γ v0 v1 (C1.tsubst1 .false)
          checks.bind fun ok => if ok then .ok (some (C1.tsubst1 t1)) else .ok none
      | _ => .ok none
  | .natRec C1 z1 s1 t1 =>
      match u with
      | .natRec C2 z2 s2 t2 =>
          let checks :=
            convAnd (cty Φ (.snoc Γ .nat) C1 C2) fun _ =>
              convAnd (ctm Φ Γ z1 z2 (C1.tsubst1 .zero)) fun _ =>
                convAnd (ctm Φ (.snoc (.snoc Γ .nat) C1) s1 s2 (C1.tsubst TSub.natStep)) fun _ =>
                  ctm Φ Γ t1 t2 .nat
          checks.bind fun ok => if ok then .ok (some (C1.tsubst1 t1)) else .ok none
      | _ => .ok none
  | .sumRec C1 u1 v1 t1 =>
      match u with
      | .sumRec C2 u2 v2 t2 =>
          (cneut Φ Γ t1 t2).bind fun
            | some Ts =>
                (whnfTy fuel S Φ Γ Ts).bind fun
                  | .sum A1 B1 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.sum A1 B1)) C1 C2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A1) u1 u2 (C1.tsubst TSub.inlSub)) fun _ =>
                            ctm Φ (.snoc Γ B1) v1 v2 (C1.tsubst TSub.inrSub)
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst1 t1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .listRec C1 z1 c1 xs1 =>
      match u with
      | .listRec C2 z2 c2 xs2 =>
          (cneut Φ Γ xs1 xs2).bind fun
            | some Ts =>
                (whnfTy fuel S Φ Γ Ts).bind fun
                  | .list A0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.list A0)) C1 C2) fun _ =>
                          convAnd (ctm Φ Γ z1 z2 (C1.tsubst1 .nil)) fun _ =>
                            ctm Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                              c1 c2 (C1.tsubst TSub.listStep)
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst1 xs1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .s1Rec C1 b1 l1 x1 =>
      match u with
      | .s1Rec C2 b2 l2 x2 =>
          let checks :=
            convAnd (cty Φ (.snoc Γ .s1) C1 C2) fun _ =>
              convAnd (ctm Φ Γ b1 b2 (C1.tsubst1 .base)) fun _ =>
                convAnd (ctm Φ.dshift Γ.dshift l1 l2 (C1.dshift.tsubst1 (.loop (.var 0)))) fun _ =>
                  ctm Φ Γ x1 x2 .s1
          checks.bind fun ok => if ok then .ok (some (C1.tsubst1 x1)) else .ok none
      | _ => .ok none
  | .suspRec C1 n1 s1 m1 x1 =>
      match u with
      | .suspRec C2 n2 s2 m2 x2 =>
          (cneut Φ Γ x1 x2).bind fun
            | some Ts =>
                (whnfTy fuel S Φ Γ Ts).bind fun
                  | .susp A0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.susp A0)) C1 C2) fun _ =>
                          convAnd (ctm Φ Γ n1 n2 (C1.tsubst1 .north)) fun _ =>
                            convAnd (ctm Φ Γ s1 s2 (C1.tsubst1 .south)) fun _ =>
                              ctm Φ.dshift (.snoc Γ.dshift A0.dshift) m1 m2 (C1.dshift.tsubst TSub.suspMerid)
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst1 x1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .coeSusp A1 r1 r1' b1 =>
      match u with
      | .coeSusp A2 r2 r2' b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') then
            let checks :=
              convAnd (cty Φ.dshift Γ.dshift A1 A2) fun _ =>
                ctm Φ Γ b1 b2 (.susp (A1.dsubst1 r1))
            checks.bind fun ok => if ok then .ok (some (.susp (A1.dsubst1 r1'))) else .ok none
          else .ok none
      | _ => .ok none
  | .truncRec C1 f1 sq1 x1 =>
      match u with
      | .truncRec C2 f2 sq2 x2 =>
          (cneut Φ Γ x1 x2).bind fun
            | some Ts =>
                (whnfTy fuel S Φ Γ Ts).bind fun
                  | .trunc A0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.trunc A0)) C1 C2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A0) f1 f2 (C1.tsubst TSub.inTruncSub)) fun _ =>
                            ctm Φ Γ sq1 sq2 (truncSqTy A0 C1)
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst1 x1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .coeTrunc A1 r1 r1' b1 =>
      match u with
      | .coeTrunc A2 r2 r2' b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') then
            let checks :=
              convAnd (cty Φ.dshift Γ.dshift A1 A2) fun _ =>
                ctm Φ Γ b1 b2 (.trunc (A1.dsubst1 r1))
            checks.bind fun ok => if ok then .ok (some (.trunc (A1.dsubst1 r1'))) else .ok none
          else .ok none
      | _ => .ok none
  | .idRec A1 a01 C1 d1 e1 =>
      match u with
      | .idRec A2 a02 C2 d2 e2 =>
          (cneut Φ Γ e1 e2).bind fun
            | some Te =>
                (whnfTy fuel S Φ Γ Te).bind fun
                  | .id _ _ a1 =>
                      let checks :=
                        convAnd (cty Φ Γ A1 A2) fun _ =>
                          convAnd (ctm Φ Γ a01 a02 A1) fun _ =>
                            convAnd (cty Φ (.snoc (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0))) C1 C2) fun _ =>
                              ctm Φ Γ d1 d2 (C1.tsubst2 a01 (.reflId a01))
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst2 a1 e1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .coeId A1 a01 a11 r1 r1' b1 =>
      match u with
      | .coeId A2 a02 a12 r2 r2' b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') then
            let checks :=
              convAnd (cty Φ.dshift Γ.dshift A1 A2) fun _ =>
                convAnd (ctm Φ.dshift Γ.dshift a01 a02 A1) fun _ =>
                  convAnd (ctm Φ.dshift Γ.dshift a11 a12 A1) fun _ =>
                    ctm Φ Γ b1 b2 (.id (A1.dsubst1 r1) (a01.dsubst1 r1) (a11.dsubst1 r1))
            checks.bind fun ok =>
              if ok then .ok (some (.id (A1.dsubst1 r1') (a01.dsubst1 r1') (a11.dsubst1 r1'))) else .ok none
          else .ok none
      | _ => .ok none
  | .com A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .com A2 r2 r2' φ2 t2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            let checks :=
              convAnd (cty Φ.dshift Γ.dshift A1 A2) fun _ =>
                convAnd (ctm (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A1) fun _ =>
                  ctm Φ Γ b1 b2 (A1.dsubst1 r1)
            checks.bind fun ok => if ok then .ok (some (A1.dsubst1 r1')) else .ok none
          else .ok none
      | _ => .ok none
  | .fhcom A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .fhcom A2 r2 r2' φ2 t2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            let checks :=
              convAnd (cty Φ Γ A1 A2) fun _ =>
                convAnd (ctm (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A1.dshift) fun _ =>
                  ctm Φ Γ b1 b2 A1
            checks.bind fun ok => if ok then .ok (some A1) else .ok none
          else .ok none
      | _ => .ok none
  | .unglue φ1 e1 B1 g1 =>
      match u with
      | .unglue φ2 e2 B2 g2 =>
          if φ1 = φ2 ∧ e1 = e2 ∧ B1 = B2 then
            (cneut Φ Γ g1 g2).bind fun
              | some _ => .ok (some B1)
              | none => .ok none
          else .ok none
      | _ => .ok none
  | _ => .ok none

/-- Synthesize the universe level `k` of a universe-code term `a : U l`, returning
    `some k` with `HasType S Φ Γ a (.u k)`. Handles all canonical universe codes
    and all neutral terms via `synthNeutralTyWith` + `whnfTy`. -/
private def inferCodeLvl (fuel : Nat) (S : Sig) :
    {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)
  | _, _, _, _, .cEmpty l | _, _, _, _, .cUnit l | _, _, _, _, .cBool l
  | _, _, _, _, .cNat l | _, _, _, _, .cU l _ | _, _, _, _, .cS1 l => .ok (some l)
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvl fuel S Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvl fuel S Φ Γ b).bind fun
              | none => .ok none
              | some l2 => .ok (some (.lmax l1 l2))
  | _, _, Φ, Γ, .cPi a b =>
      (inferCodeLvl fuel S Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvl fuel S Φ (.snoc Γ (.el a)) b).bind fun
              | none => .ok none
              | some l2 => .ok (some (.lmax l1 l2))
  | _, _, Φ, Γ, .cSigma a b =>
      (inferCodeLvl fuel S Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvl fuel S Φ (.snoc Γ (.el a)) b).bind fun
              | none => .ok none
              | some l2 => .ok (some (.lmax l1 l2))
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvl fuel S Φ.dshift Γ.dshift a
  | _, _, Φ, Γ, .cGlue φ t _ b =>
      (inferCodeLvl fuel S (φ :: Φ) Γ t).bind fun
        | none => .ok none
        | some lt =>
            (inferCodeLvl fuel S Φ Γ b).bind fun
              | none => .ok none
              | some lb => if Lvl.eqDec lt lb then .ok (some lb) else .ok none
  | _, _, Φ, Γ, .lift a => (inferCodeLvl fuel S Φ Γ a).map (Option.map .succ)
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cSusp a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvl fuel S Φ Γ a
  | _, _, Φ, Γ, t =>
      (synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ t).bind fun
        | none => .ok none
        | some T =>
            (whnfTy fuel S Φ Γ T).bind fun
              | .u l => .ok (some l)
              | _ => .ok none

private def convTmCanonCore (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  match A with
  | .bool =>
      match t with
      | .true => match u with | .true => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .false => match u with | .false => .ok true | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .nat =>
      match t with
      | .zero => match u with | .zero => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .succ k1 => match u with | .succ k2 => ctm Φ Γ k1 k2 .nat | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .sum A1 A2 =>
      match t with
      | .inl a1 => match u with | .inl a2 => ctm Φ Γ a1 a2 A1 | _ => convNeutBool cneut Φ Γ t u
      | .inr b1 => match u with | .inr b2 => ctm Φ Γ b1 b2 A2 | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .list A1 =>
      match t with
      | .nil => match u with | .nil => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .cons h1 t1 =>
          match u with
          | .cons h2 t2 => convAnd (ctm Φ Γ h1 h2 A1) fun _ => ctm Φ Γ t1 t2 (.list A1)
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .s1 =>
      match t with
      | .base => match u with | .base => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .loop r1 =>
          match u with
          | .loop r2 => if entailsDec d Φ (.ceq r1 r2) then .ok true else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .susp A1 =>
      match t with
      | .north => match u with | .north => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .south => match u with | .south => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .merid a1 r1 =>
          match u with
          | .merid a2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then ctm Φ Γ a1 a2 A1 else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .trunc A1 =>
      match t with
      | .inTrunc a1 =>
          match u with
          | .inTrunc a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBool cneut Φ Γ t u
      | .squash x1 y1 r1 =>
          match u with
          | .squash x2 y2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then
                convAnd (ctm Φ Γ x1 x2 (.trunc A1)) fun _ => ctm Φ Γ y1 y2 (.trunc A1)
              else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .id A1 a0 a1 =>
      match t with
      | .idIn φ1 p1 =>
          match u with
          | .idIn φ2 p2 =>
              if cofEqDec d Φ φ1 φ2 then
                ctm Φ Γ p1 p2 (.pathP A1.dshift a0 a1)
              else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .u l =>
      match t with
      | .cEmpty l1 => match u with | .cEmpty l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cUnit l1 => match u with | .cUnit l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cBool l1 => match u with | .cBool l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cNat l1 => match u with | .cNat l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cU l1 j1 => match u with | .cU l2 j2 => .ok (Lvl.eqDec l1 l2 && Lvl.eqDec j1 j2) | _ => convNeutBool cneut Φ Γ t u
      | .cSum a1 b1 =>
          match u with
          | .cSum a2 b2 =>
              (inferCodeLvl fuel S Φ Γ a1).bind fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    (inferCodeLvl fuel S Φ Γ a2).bind fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          (inferCodeLvl fuel S Φ Γ b1).bind fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                (inferCodeLvl fuel S Φ Γ b2).bind fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ Γ b1 b2 (.u k2)
                                      else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .cPi a1 b1 =>
          match u with
          | .cPi a2 b2 =>
              (inferCodeLvl fuel S Φ Γ a1).bind fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    (inferCodeLvl fuel S Φ Γ a2).bind fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          (inferCodeLvl fuel S Φ (.snoc Γ (.el a1)) b1).bind fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                (inferCodeLvl fuel S Φ (.snoc Γ (.el a2)) b2).bind fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2)
                                      else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .cSigma a1 b1 =>
          match u with
          | .cSigma a2 b2 =>
              (inferCodeLvl fuel S Φ Γ a1).bind fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    (inferCodeLvl fuel S Φ Γ a2).bind fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          (inferCodeLvl fuel S Φ (.snoc Γ (.el a1)) b1).bind fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                (inferCodeLvl fuel S Φ (.snoc Γ (.el a2)) b2).bind fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2)
                                      else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .cPathP a1 u0 v0 =>
          match u with
          | .cPathP a2 u1 v1 =>
              convAnd (ctm Φ.dshift Γ.dshift a1 a2 (.u l)) fun _ =>
                convAnd (ctm Φ Γ u0 u1 (.el (a1.dsubst1 .zero))) fun _ =>
                  ctm Φ Γ v0 v1 (.el (a1.dsubst1 .one))
          | _ => convNeutBool cneut Φ Γ t u
      | .cGlue φ1 t1 e1 b1 =>
          match u with
          | .cGlue φ2 t2 e2 b2 =>
              if cofEqDec d Φ φ1 φ2 then
                convAnd (ctm (φ1 :: Φ) Γ t1 t2 (.u l)) fun _ =>
                  convAnd (ctm Φ Γ b1 b2 (.u l)) fun _ =>
                    ctm (φ1 :: Φ) Γ e1 e2 (equivTy (.el t1) (.el b1))
              else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .cList a1 =>
          match u with
          | .cList a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBool cneut Φ Γ t u
      | .cS1 l1 => match u with | .cS1 l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cSusp a1 =>
          match u with
          | .cSusp a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBool cneut Φ Γ t u
      | .cTrunc a1 =>
          match u with
          | .cTrunc a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBool cneut Φ Γ t u
      | .cId a1 u0 v0 =>
          match u with
          | .cId a2 u1 v1 =>
              convAnd (ctm Φ Γ a1 a2 (.u l)) fun _ =>
                convAnd (ctm Φ Γ u0 u1 (.el a1)) fun _ =>
                  ctm Φ Γ v0 v1 (.el a1)
          | _ => convNeutBool cneut Φ Γ t u
      | .lift a1 =>
          match u with
          | .lift a2 =>
              match l with
              | .succ k => ctm Φ Γ a1 a2 (.u k)
              | _ =>
                  (inferCodeLvl fuel S Φ Γ a1).bind fun
                    | none => convNeutBool cneut Φ Γ t u
                    | some k1 =>
                        (inferCodeLvl fuel S Φ Γ a2).bind fun
                          | none => convNeutBool cneut Φ Γ t u
                          | some k2 =>
                              if Lvl.eqDec k1 k2 && Lvl.eqDec (.succ k1) l then
                                ctm Φ Γ a1 a2 (.u k1)
                              else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | _ => convNeutBool cneut Φ Γ t u

private def convTmCanon (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n : Nat}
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
        | _ => convTmCanonCore fuel S ctm cneut Φ Γ t u A

private def convTmFastNeut (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : CheckOutcome Bool :=
  if sameFastHead t u then convNeutBool cneut Φ Γ t u else .ok false

private def convTmDirectCore (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  (whnfTy fuel S Φ Γ A).bind fun A' =>
    match A' with
    | .unit => .ok true
    | .pi Dom Cod =>
        ctm Φ (.snoc Γ Dom) (.app t.tshift (.var 0)) (.app u.tshift (.var 0)) Cod
    | .sigma Dom Cod =>
        convAnd (ctm Φ Γ (.fst t) (.fst u) Dom) fun _ =>
          ctm Φ Γ (.snd t) (.snd u) (Cod.tsubst1 (.fst t))
    | .pathP Body _ _ =>
        ctm Φ.dshift Γ.dshift (.papp t.dshift (.var 0)) (.papp u.dshift (.var 0)) Body
    | .glue φ T e B =>
        convAnd (ctm (φ :: Φ) Γ t u T) fun _ =>
          ctm Φ Γ (.unglue φ e B t) (.unglue φ e B u) B
    | .empty | .bool | .nat | .sum _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .u _ | .el _ =>
        -- Lazy δ-unfolding: first reduce without unfolding top-level transparent constants.
        (whnfTm fuel false S Φ Γ t).bind fun t1 =>
          (whnfTm fuel false S Φ Γ u).bind fun u1 =>
            if t1 = u1 then .ok true
            else
              (whnfTm fuel true S Φ Γ t1).bind fun t2 =>
                (whnfTm fuel true S Φ Γ u1).bind fun u2 =>
                  convTmCanon fuel S ctm cneut Φ Γ t2 u2 A'

private def convTmDirect (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  let t0 := stripLazyHead Φ t
  let u0 := stripLazyHead Φ u
  if t0 = u0 then .ok true
  else
    (convTmFastNeut cneut Φ Γ t0 u0).bind fun okFast =>
      if okFast then .ok true
      else
        match unfoldConstHeadOnce S t0, unfoldConstHeadOnce S u0 with
        | some (c1, t1), some (c2, u1) =>
            if c1 > c2 then ctm Φ Γ t1 u0 A
            else if c2 > c1 then ctm Φ Γ t0 u1 A
            else convTmDirectCore fuel S ctm cneut Φ Γ t0 u0 A
        | _, _ => convTmDirectCore fuel S ctm cneut Φ Γ t0 u0 A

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
      { ty := convTyStep fuel S prev.ty prev.tm prev.neut
        tm := convTmStep fuel S prev.tm prev.neut
        neut := convNeutStep fuel S prev.ty prev.tm prev.neut }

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

private theorem stripLazyHead_sound {S : Sig} (hSig : SigWf S) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} :
    ∀ {t : Tm d n} {T : Ty d n}, HasType S Φ Γ t T →
      TmEq S Φ Γ t (stripLazyHead Φ t) T ∧ HasType S Φ Γ (stripLazyHead Φ t) T
  | .ann e A, T, ht => by
      obtain ⟨hA, he, hTyEq⟩ := ht.inv_ann hSig
      have hstep : TmEq S Φ Γ (.ann e A) e T := .conv (.ann_beta hA he) hTyEq
      obtain ⟨heq, he'⟩ := stripLazyHead_sound hSig (hstep.hasTypes hSig).2
      exact ⟨hstep.trans heq, he'⟩
  | .com A r r' φ u b, T, ht => by
      simp only [stripLazyHead]
      cases hrr' : entailsDec d Φ (.ceq r r') with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨.refl ht, ht⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨hA, hu, hb, hcap, hTyEq⟩ := ht.inv_com hSig
          have hstep : TmEq S Φ Γ (.com A r r' φ u b) b T :=
            .conv (.com_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq
          obtain ⟨heq, hb'⟩ := stripLazyHead_sound hSig (hstep.hasTypes hSig).2
          exact ⟨hstep.trans heq, hb'⟩
  | .fhcom A r r' φ u b, T, ht => by
      simp only [stripLazyHead]
      cases hrr' : entailsDec d Φ (.ceq r r') with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨.refl ht, ht⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨hd, hA, hu, hb, hcap, hTyEq⟩ := ht.inv_fhcom hSig
          have hstep : TmEq S Φ Γ (.fhcom A r r' φ u b) b T :=
            .conv (.fhcom_refl hd (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq
          obtain ⟨heq, hb'⟩ := stripLazyHead_sound hSig (hstep.hasTypes hSig).2
          exact ⟨hstep.trans heq, hb'⟩
  | .app f u, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, B, hf, hu, hTyEq⟩ := ht.inv_app hSig
      obtain ⟨hfEq, hf'⟩ := stripLazyHead_sound hSig hf
      have hCong : TmEq S Φ Γ (.app f u) (.app (stripLazyHead Φ f) u) T :=
        .conv (.app_cong hfEq (.refl hu)) hTyEq
      cases hsf : stripLazyHead Φ f with
      | lam A' body =>
          rw [hsf] at hCong hf'
          obtain ⟨B', hA', hbody, hPiEq⟩ := hf'.inv_lam hSig
          obtain ⟨hA'A, hB'B⟩ := hPiEq.pi_inj hSig
          have hu' : HasType S Φ Γ u A' := .conv hu hA'A.sym
          have hBeta : TmEq S Φ Γ (.app (.lam A' body) u) (body.tsubst1 u) (B'.tsubst1 u) :=
            .pi_beta hA' hbody hu'
          have hBConv : TyEq S Φ Γ (B'.tsubst1 u) T :=
            (hB'B.tsubst1 hu.ctxWf hu').trans hTyEq
          have hEq := hCong.trans (.conv hBeta hBConv)
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
      | _ =>
          rw [hsf] at hCong
          exact ⟨hCong, (hCong.hasTypes hSig).2⟩
  | .fst p, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_fst hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hCong : TmEq S Φ Γ (.fst p) (.fst (stripLazyHead Φ p)) T :=
        .conv (.fst_cong hpEq) hTyEq
      cases hsp : stripLazyHead Φ p with
      | pair a b =>
          rw [hsp] at hCong hp'
          obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
          obtain ⟨hA'A, _⟩ := hSigEq.sigma_inj hSig
          have hEq := hCong.trans (.conv (.sigma_fst_beta hA' hB' ha hb) (hA'A.trans hTyEq))
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
      | _ =>
          rw [hsp] at hCong
          exact ⟨hCong, (hCong.hasTypes hSig).2⟩
  | .snd p, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_snd hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hCong : TmEq S Φ Γ (.snd p) (.snd (stripLazyHead Φ p)) T :=
        .conv (.snd_cong hpEq) hTyEq
      cases hsp : stripLazyHead Φ p with
      | pair a b =>
          rw [hsp] at hCong hp'
          obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
          obtain ⟨hA'A, hB'B⟩ := hSigEq.sigma_inj hSig
          have hBeta : TmEq S Φ Γ (.snd (.pair a b)) b (B'.tsubst1 a) :=
            .sigma_snd_beta hA' hB' ha hb
          have hBwf := (hSigEq.tyWfs hSig).2
          have hBwf2 : TyWf S Φ (.snoc Γ A) B := by cases hBwf with | sigma _ hB => exact hB
          have hFstP : TmEq S Φ Γ (.fst p) a A :=
            (TmEq.fst_cong hpEq).trans (by rw [hsp]; exact .conv (.sigma_fst_beta hA' hB' ha hb) hA'A)
          have hBConv1 : TyEq S Φ Γ (B'.tsubst1 a) (B.tsubst1 a) := hB'B.tsubst1 ha.ctxWf ha
          have hBConv2 : TyEq S Φ Γ (B.tsubst1 (.fst p)) (B.tsubst1 a) :=
            TyEq.tsubst1_cong hp.ctxWf hBwf2 (.fst hp) hFstP
          have hEq := hCong.trans (.conv hBeta (hBConv1.trans (hBConv2.sym.trans hTyEq)))
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
      | _ =>
          rw [hsp] at hCong
          exact ⟨hCong, (hCong.hasTypes hSig).2⟩
  | .papp p r, T, ht => by
      simp only [stripLazyHead]
      obtain ⟨A, a0, a1, hp, hTyEq⟩ := ht.inv_papp hSig
      obtain ⟨hpEq, hp'⟩ := stripLazyHead_sound hSig hp
      have hCong : TmEq S Φ Γ (.papp p r) (.papp (stripLazyHead Φ p) r) T :=
        .conv (.papp_cong hpEq (.refl r)) hTyEq
      cases hsp : stripLazyHead Φ p with
      | plam body =>
          rw [hsp] at hCong hp'
          obtain ⟨A', a0', a1', hA', hbody, h0', h1', hPathEq⟩ := hp'.inv_plam hSig
          have hA'A := hPathEq.pathP_inj hSig
          have hEq := hCong.trans (.conv (.papp_plam r hA' hbody h0' h1') ((hA'A.dsubst1 r).trans hTyEq))
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
      | _ =>
          rw [hsp] at hCong
          exact ⟨hCong, (hCong.hasTypes hSig).2⟩
  | .var _, _, ht | .const _ _, _, ht | .emptyRec _ _, _, ht | .tt, _, ht
  | .true, _, ht | .false, _, ht | .boolRec _ _ _ _, _, ht | .zero, _, ht
  | .succ _, _, ht | .natRec _ _ _ _, _, ht | .inl _, _, ht | .inr _, _, ht
  | .sumRec _ _ _ _, _, ht | .lam _ _, _, ht | .pair _ _, _, ht | .plam _, _, ht
  | .abort, _, ht | .split _ _ _ _, _, ht | .cEmpty _, _, ht | .cUnit _, _, ht
  | .cBool _, _, ht | .cNat _, _, ht | .cU _ _, _, ht | .cSum _ _, _, ht
  | .cPi _ _, _, ht | .cSigma _ _, _, ht | .cPathP _ _ _, _, ht | .cGlue _ _ _ _, _, ht
  | .lift _, _, ht | .glueTm _ _ _ _ _ _, _, ht | .unglue _ _ _ _, _, ht
  | .nil, _, ht | .cons _ _, _, ht | .listRec _ _ _ _, _, ht | .cList _, _, ht
  | .base, _, ht | .loop _, _, ht | .s1Rec _ _ _ _, _, ht | .cS1 _, _, ht
  | .north, _, ht | .south, _, ht | .merid _ _, _, ht | .suspRec _ _ _ _ _, _, ht
  | .coeSusp _ _ _ _, _, ht | .cSusp _, _, ht
  | .inTrunc _, _, ht | .squash _ _ _, _, ht | .truncRec _ _ _ _, _, ht
  | .coeTrunc _ _ _ _, _, ht | .cTrunc _, _, ht
  | .idIn _ _, _, ht | .idRec _ _ _ _ _, _, ht
  | .coeId _ _ _ _ _ _, _, ht | .cId _ _ _, _, ht =>
      ⟨.refl ht, ht⟩

private theorem unfoldConstHeadOnce_sound {S : Sig} (hSig : SigWf S) {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} :
    ∀ {t t' : Tm d n} {T : Ty d n} {c : DeclId},
      HasType S Φ Γ t T → unfoldConstHeadOnce S t = some (c, t') →
      TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T
  | .const c0 ls, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      obtain ⟨decl, hc, hlen, hTyEq⟩ := ht.inv_const hSig
      rw [hc] at h
      cases decl with
      | mk A kind u =>
          cases kind with
          | defDecl body =>
              simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hEq : TmEq S Φ Γ (.const c0 ls) (body.lsubst ls).closedShift T :=
                .conv (.const_delta ht.ctxWf hc hlen) hTyEq
              exact ⟨hEq, (hEq.hasTypes hSig).2⟩
          | opaqueDecl _ => cases h
          | axiomDecl => cases h
  | .app f u, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      cases hfU : unfoldConstHeadOnce S f with
      | none => rw [hfU] at h; cases h
      | some p =>
          rw [hfU] at h; cases h
          obtain ⟨A, B, hf, hu, hTyEq⟩ := ht.inv_app hSig
          obtain ⟨hfEq, _⟩ := unfoldConstHeadOnce_sound hSig hf hfU
          have hEq : TmEq S Φ Γ (.app f u) (.app p.2 u) T :=
            .conv (.app_cong hfEq (.refl hu)) hTyEq
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
  | .fst p, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      cases hpU : unfoldConstHeadOnce S p with
      | none => rw [hpU] at h; cases h
      | some q =>
          rw [hpU] at h; cases h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_fst hSig
          obtain ⟨hpEq, _⟩ := unfoldConstHeadOnce_sound hSig hp hpU
          have hEq : TmEq S Φ Γ (.fst p) (.fst q.2) T := .conv (.fst_cong hpEq) hTyEq
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
  | .snd p, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      cases hpU : unfoldConstHeadOnce S p with
      | none => rw [hpU] at h; cases h
      | some q =>
          rw [hpU] at h; cases h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_snd hSig
          obtain ⟨hpEq, _⟩ := unfoldConstHeadOnce_sound hSig hp hpU
          have hEq : TmEq S Φ Γ (.snd p) (.snd q.2) T := .conv (.snd_cong hpEq) hTyEq
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
  | .papp p r, t', T, c, ht, h => by
      simp only [unfoldConstHeadOnce] at h
      cases hpU : unfoldConstHeadOnce S p with
      | none => rw [hpU] at h; cases h
      | some q =>
          rw [hpU] at h; cases h
          obtain ⟨A, a0, a1, hp, hTyEq⟩ := ht.inv_papp hSig
          obtain ⟨hpEq, _⟩ := unfoldConstHeadOnce_sound hSig hp hpU
          have hEq : TmEq S Φ Γ (.papp p r) (.papp q.2 r) T :=
            .conv (.papp_cong hpEq (.refl r)) hTyEq
          exact ⟨hEq, (hEq.hasTypes hSig).2⟩
  | .var _, _, _, _, _, h | .emptyRec _ _, _, _, _, _, h | .tt, _, _, _, _, h
  | .true, _, _, _, _, h | .false, _, _, _, _, h | .boolRec _ _ _ _, _, _, _, _, h
  | .zero, _, _, _, _, h | .succ _, _, _, _, _, h | .natRec _ _ _ _, _, _, _, _, h
  | .inl _, _, _, _, _, h | .inr _, _, _, _, _, h | .sumRec _ _ _ _, _, _, _, _, h
  | .lam _ _, _, _, _, _, h | .pair _ _, _, _, _, _, h | .plam _, _, _, _, _, h
  | .abort, _, _, _, _, h | .split _ _ _ _, _, _, _, _, h | .com _ _ _ _ _ _, _, _, _, _, h
  | .fhcom _ _ _ _ _ _, _, _, _, _, h | .ann _ _, _, _, _, _, h
  | .cEmpty _, _, _, _, _, h | .cUnit _, _, _, _, _, h | .cBool _, _, _, _, _, h
  | .cNat _, _, _, _, _, h | .cU _ _, _, _, _, _, h | .cSum _ _, _, _, _, _, h
  | .cPi _ _, _, _, _, _, h | .cSigma _ _, _, _, _, _, h | .cPathP _ _ _, _, _, _, _, h
  | .cGlue _ _ _ _, _, _, _, _, h | .lift _, _, _, _, _, h | .glueTm _ _ _ _ _ _, _, _, _, _, h
  | .unglue _ _ _ _, _, _, _, _, h | .nil, _, _, _, _, h | .cons _ _, _, _, _, _, h
  | .listRec _ _ _ _, _, _, _, _, h | .cList _, _, _, _, _, h | .base, _, _, _, _, h
  | .loop _, _, _, _, _, h | .s1Rec _ _ _ _, _, _, _, _, h | .cS1 _, _, _, _, _, h
  | .north, _, _, _, _, h | .south, _, _, _, _, h | .merid _ _, _, _, _, _, h
  | .suspRec _ _ _ _ _, _, _, _, _, h | .coeSusp _ _ _ _, _, _, _, _, h | .cSusp _, _, _, _, _, h
  | .inTrunc _, _, _, _, _, h | .squash _ _ _, _, _, _, _, h | .truncRec _ _ _ _, _, _, _, _, h
  | .coeTrunc _ _ _ _, _, _, _, _, h | .cTrunc _, _, _, _, _, h
  | .idIn _ _, _, _, _, _, h | .idRec _ _ _ _ _, _, _, _, _, h
  | .coeId _ _ _ _ _ _, _, _, _, _, h | .cId _ _ _, _, _, _, _, h => by
      cases h

private theorem convTyFastEl_sound {S : Sig} (hSig : SigWf S) {cneut : ConvNeutFn}
    (ihNeut : ConvNeutSound S cneut) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (h : convTyFastEl cneut Φ Γ A B = .ok true) : TyEq S Φ Γ A B := by
  cases A with
  | el a1 =>
      cases B with
      | el a2 =>
          simp only [convTyFastEl] at h
          obtain ⟨l1, ha1⟩ := hA.inv_el
          obtain ⟨l2, ha2⟩ := hB.inv_el
          obtain ⟨ha1Eq, ha1'⟩ := stripLazyHead_sound hSig ha1
          obtain ⟨ha2Eq, ha2'⟩ := stripLazyHead_sound hSig ha2
          by_cases hEq : stripLazyHead Φ a1 = stripLazyHead Φ a2
          · rw [hEq] at ha1Eq
            exact (TyEq.el_cong ha1Eq).trans (TyEq.el_cong ha2Eq).sym
          · simp only [hEq, ↓reduceIte] at h
            by_cases hsf : sameFastHead (stripLazyHead Φ a1) (stripLazyHead Φ a2) = true
            · simp only [hsf, ↓reduceIte] at h
              obtain ⟨res, hr, hf⟩ := CheckOutcome.bind_ok h
              cases res with
              | none => cases hf
              | some T0 =>
                  obtain ⟨heq0, hT01, _⟩ := ihNeut ha1' ha2' hr
                  exact (TyEq.el_cong ha1Eq).trans ((TyEq.el_cong (.conv heq0 hT01)).trans (TyEq.el_cong ha2Eq).sym)
            · simp only [hsf] at h; cases h
      | _ => simp only [convTyFastEl] at h; cases h
  | _ => simp only [convTyFastEl] at h; cases h

private theorem convTmFastNeut_sound {S : Sig} {cneut : ConvNeutFn}
    (ihNeut : ConvNeutSound S cneut) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (h : convTmFastNeut cneut Φ Γ t u = .ok true) : TmEq S Φ Γ t u A := by
  unfold convTmFastNeut at h
  by_cases hsf : sameFastHead t u = true
  · simp only [hsf, ↓reduceIte] at h
    exact convNeutBool_sound ihNeut ht hu h
  · simp only [hsf] at h; cases h

private theorem convTyDirect_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTySound S (convTyDirect fuel S cty ctm cneut) := by
  intro d n Φ Γ A B hA hB h
  unfold convTyDirect at h
  obtain ⟨okFast, hFast, h⟩ := CheckOutcome.bind_ok h
  cases okFast with
  | true => exact convTyFastEl_sound hSig ihNeut hA hB hFast
  | false =>
  obtain ⟨A', hA_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨B', hB_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨hAEq, hA'⟩ := whnfTy_sound hSig fuel hA hA_ok
  obtain ⟨hBEq, hB'⟩ := whnfTy_sound hSig fuel hB hB_ok
  by_cases heq : A' = B'
  · subst heq; exact hAEq.trans hBEq.sym
  · simp only [heq, ↓reduceIte] at h
    cases A' with
    | sum A1 B1 =>
        cases B' with
        | sum A2 B2 =>
            obtain ⟨h1, h2⟩ := convAnd_true h
            cases hA' with | sum hA1 hB1 => cases hB' with | sum hA2 hB2 =>
              exact hAEq.trans ((TyEq.sum (ihTy hA1 hA2 h1) (ihTy hB1 hB2 h2)).trans hBEq.sym)
        | _ => cases h
    | list A1 =>
        cases B' with
        | list A2 =>
            cases hA' with | list hA1 => cases hB' with | list hA2 =>
              exact hAEq.trans ((TyEq.list (ihTy hA1 hA2 h)).trans hBEq.sym)
        | _ => cases h
    | susp A1 =>
        cases B' with
        | susp A2 =>
            cases hA' with | susp hA1 => cases hB' with | susp hA2 =>
              exact hAEq.trans ((TyEq.susp (ihTy hA1 hA2 h)).trans hBEq.sym)
        | _ => cases h
    | trunc A1 =>
        cases B' with
        | trunc A2 =>
            cases hA' with | trunc hA1 => cases hB' with | trunc hA2 =>
              exact hAEq.trans ((TyEq.trunc (ihTy hA1 hA2 h)).trans hBEq.sym)
        | _ => cases h
    | id A1 a0 b0 =>
        cases B' with
        | id A2 a1 b1 =>
            obtain ⟨h1, hrest⟩ := convAnd_true h
            obtain ⟨h2, h3⟩ := convAnd_true hrest
            cases hA' with | id hA1 ha0 hb0 => cases hB' with | id hA2 ha1 hb1 =>
              have hAeq := ihTy hA1 hA2 h1
              have ha1' := HasType.conv ha1 hAeq.sym
              have hb1' := HasType.conv hb1 hAeq.sym
              exact hAEq.trans ((TyEq.id hAeq (ihTm ha0 ha1' h2) (ihTm hb0 hb1' h3)).trans hBEq.sym)
        | _ => cases h
    | pi A1 B1 =>
        cases B' with
        | pi A2 B2 =>
            obtain ⟨h1, h2⟩ := convAnd_true h
            cases hA' with | pi hA1 hB1 => cases hB' with | pi hA2 hB2 =>
              have hAeq := ihTy hA1 hA2 h1
              exact hAEq.trans ((TyEq.pi hA1 hAeq (ihTy hB1 (hB2.ctxConv1 hA1 hAeq) h2)).trans hBEq.sym)
        | _ => cases h
    | sigma A1 B1 =>
        cases B' with
        | sigma A2 B2 =>
            obtain ⟨h1, h2⟩ := convAnd_true h
            cases hA' with | sigma hA1 hB1 => cases hB' with | sigma hA2 hB2 =>
              have hAeq := ihTy hA1 hA2 h1
              exact hAEq.trans ((TyEq.sigma hA1 hAeq (ihTy hB1 (hB2.ctxConv1 hA1 hAeq) h2)).trans hBEq.sym)
        | _ => cases h
    | pathP A1 a0 b0 =>
        cases B' with
        | pathP A2 a1 b1 =>
            obtain ⟨h1, hrest⟩ := convAnd_true h
            obtain ⟨h2, h3⟩ := convAnd_true hrest
            cases hA' with | pathP hA1 ha0 hb0 => cases hB' with | pathP hA2 ha1 hb1 =>
              have hAeq := ihTy hA1 hA2 h1
              have ha1' := HasType.conv ha1 (hAeq.dsubst1 .zero).sym
              have hb1' := HasType.conv hb1 (hAeq.dsubst1 .one).sym
              exact hAEq.trans ((TyEq.pathP hAeq (ihTm ha0 ha1' h2) (ihTm hb0 hb1' h3)).trans hBEq.sym)
        | _ => cases h
    | u l1 =>
        cases B' with
        | u l2 =>
            simp only [CheckOutcome.ok.injEq] at h
            exact hAEq.trans ((TyEq.u_cong hA'.ctxWf ((Lvl.eqDec_iff _ _).mp h)).trans hBEq.sym)
        | _ => cases h
    | glue φ1 T1 e1 B1 =>
        cases B' with
        | glue φ2 T2 e2 B2 =>
            cases hφDec : cofEqDec d Φ φ1 φ2 with
            | false => simp only [hφDec, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
                simp only [hφDec, ↓reduceIte] at h
                obtain ⟨h1, hrest⟩ := convAnd_true h
                obtain ⟨h2, h3⟩ := convAnd_true hrest
                cases hA' with | glue hT1 hB1 he1 => cases hB' with | glue hT2 hB2 he2 =>
                  have hφ := cofEqDec_sound Φ φ1 φ2 hφDec
                  have hT2' := hT2.faceCut (faceEntails_cons_of_cofEq (CofEq.symm hφ))
                  have hTEq := ihTy hT1 hT2' h1
                  have hBEq0 := ihTy hB1 hB2 h2
                  have he2_face := he2.faceCut (faceEntails_cons_of_cofEq (CofEq.symm hφ))
                  have hEqTy := equivTy_cong hT1 (hB1.faceCons φ1) hTEq (hBEq0.faceCons φ1)
                  have he2' := HasType.conv he2_face hEqTy.sym
                  exact hAEq.trans ((TyEq.glue_cong hφ hTEq hBEq0 (ihTm he1 he2' h3)).trans hBEq.sym)
        | _ => cases h
    | el a1 =>
        cases B' with
        | el a2 =>
            cases hA' with | el ha1 => cases hB' with | el ha2 =>
              have hNeut : convNeutBool cneut Φ Γ a1 a2 = .ok true → TyEq S Φ Γ A B := fun hn => by
                obtain ⟨res, hr, hf⟩ := CheckOutcome.bind_ok hn
                cases res with
                | none => cases hf
                | some T0 =>
                    obtain ⟨heq0, hT01, _⟩ := ihNeut ha1 ha2 hr
                    exact hAEq.trans ((TyEq.el_cong (.conv heq0 hT01)).trans hBEq.sym)
              have hRhs :
                  (match a2 with
                   | .split φ2 t2 ψ2 u2 =>
                       convAnd (cty (φ2 :: Φ) Γ (.el a1) (.el t2)) fun _ =>
                         cty (ψ2 :: Φ) Γ (.el a1) (.el u2)
                   | _ => convNeutBool cneut Φ Γ a1 a2) = .ok true → TyEq S Φ Γ A B := fun h2 => by
                cases a2 with
                | split φ2 t2 ψ2 u2 =>
                    obtain ⟨h21, h22⟩ := convAnd_true h2
                    obtain ⟨hcov, hU, ht2, hu2, hov⟩ := ha2.inv_split hSig
                    have hL : TyEq S (φ2 :: Φ) Γ (.el (.split φ2 t2 ψ2 u2)) (.el t2) :=
                      .el_cong (.split_l (.head Φ φ2) (hU.faceCons φ2)
                        (ht2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                        (hu2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                        (hov.faceWeaken fun _ hx => by
                          cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h'))))
                    have hR : TyEq S (ψ2 :: Φ) Γ (.el (.split φ2 t2 ψ2 u2)) (.el u2) :=
                      .el_cong (.split_r (.head Φ ψ2) (hU.faceCons ψ2)
                        (ht2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                        (hu2.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                        (hov.faceWeaken fun _ hx => by
                          cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h'))))
                    have hmid := TyEq.split hcov (.el ha1) (.el ha2)
                      ((ihTy (.el (ha1.faceCons φ2)) (.el ht2) h21).trans hL.sym)
                      ((ihTy (.el (ha1.faceCons ψ2)) (.el hu2) h22).trans hR.sym)
                    exact hAEq.trans (hmid.trans hBEq.sym)
                | _ => exact hNeut h2
              cases a1 with
              | split φ1 t1 ψ1 u1 =>
                  obtain ⟨h11, h12⟩ := convAnd_true h
                  obtain ⟨hcov, hU, ht1, hu1, hov⟩ := ha1.inv_split hSig
                  have hL : TyEq S (φ1 :: Φ) Γ (.el (.split φ1 t1 ψ1 u1)) (.el t1) :=
                    .el_cong (.split_l (.head Φ φ1) (hU.faceCons φ1)
                      (ht1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                      (hu1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                      (hov.faceWeaken fun _ hx => by
                        cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h'))))
                  have hR : TyEq S (ψ1 :: Φ) Γ (.el (.split φ1 t1 ψ1 u1)) (.el u1) :=
                    .el_cong (.split_r (.head Φ ψ1) (hU.faceCons ψ1)
                      (ht1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                      (hu1.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
                      (hov.faceWeaken fun _ hx => by
                        cases hx with | head => exact .head _ | tail _ hx2 => cases hx2 with | head => exact .tail _ (.head _) | tail _ h' => exact .tail _ (.tail _ (.tail _ h'))))
                  have hmid := TyEq.split hcov (.el ha1) (.el ha2)
                    (hL.trans (ihTy (.el ht1) (.el (ha2.faceCons φ1)) h11))
                    (hR.trans (ihTy (.el hu1) (.el (ha2.faceCons ψ1)) h12))
                  exact hAEq.trans (hmid.trans hBEq.sym)
              | _ => exact hRhs h
        | _ => cases h
    | empty | unit | bool | nat | s1 => cases h

private theorem convTyStep_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTySound S (convTyStep fuel S cty ctm cneut) := by
  intro d n Φ Γ A B hA hB h
  unfold convTyStep at h
  by_cases heq : A = B
  · subst heq; exact .refl hA
  · simp only [heq, ↓reduceIte] at h
    cases hempty : Φ.isEmpty with
    | true =>
        simp only [hempty, ↓reduceIte] at h
        exact convTyDirect_sound hSig fuel ihTy ihTm ihNeut hA hB h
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

private theorem inferCodeLvl_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) :
    ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {a : Tm d n} {l k : Lvl},
      HasType S Φ Γ a (.u l) →
      inferCodeLvl fuel S Φ Γ a = .ok (some k) →
      HasType S Φ Γ a (.u k)
  | _, _, _, _, .cEmpty l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cEmpty l' ha.ctxWf
  | _, _, _, _, .cUnit l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cUnit l' ha.ctxWf
  | _, _, _, _, .cBool l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cBool l' ha.ctxWf
  | _, _, _, _, .cNat l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cNat l' ha.ctxWf
  | _, _, _, _, .cU l' j, _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cU (ha.inv_cU hSig).1 ha.ctxWf
  | _, _, _, _, .cS1 l', _, _, ha, h => by
      simp only [inferCodeLvl, CheckOutcome.ok.injEq, Option.some.injEq] at h
      subst h; exact .cS1 l' ha.ctxWf
  | _, _, _, _, .cSum a b, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some k2 =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              obtain ⟨_, _, ha1, hb1, _⟩ := ha.inv_cSum hSig
              exact .cSum (inferCodeLvl_sound hSig fuel ha1 ha_ok) (inferCodeLvl_sound hSig fuel hb1 hb_ok)
  | _, _, _, _, .cPi a b, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some k2 =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              obtain ⟨_, _, ha1, hb1, _⟩ := ha.inv_cPi hSig
              exact .cPi (inferCodeLvl_sound hSig fuel ha1 ha_ok) (inferCodeLvl_sound hSig fuel hb1 hb_ok)
  | _, _, _, _, .cSigma a b, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oa, ha_ok, h⟩ := CheckOutcome.bind_ok h
      cases oa with
      | none => cases h
      | some k1 =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some k2 =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              obtain ⟨_, _, ha1, hb1, _⟩ := ha.inv_cSigma hSig
              exact .cSigma (inferCodeLvl_sound hSig fuel ha1 ha_ok) (inferCodeLvl_sound hSig fuel hb1 hb_ok)
  | _, _, _, _, .cPathP a a0 a1, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, h0, h1, _⟩ := ha.inv_cPathP hSig
      exact .cPathP (inferCodeLvl_sound hSig fuel ha1 h) h0 h1
  | _, _, _, _, .cGlue φ t e b, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨ot, ht_ok, h⟩ := CheckOutcome.bind_ok h
      cases ot with
      | none => cases h
      | some kt =>
          obtain ⟨ob, hb_ok, h⟩ := CheckOutcome.bind_ok h
          cases ob with
          | none => cases h
          | some kb =>
              cases heq : Lvl.eqDec kt kb with
              | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [heq, ↓reduceIte, CheckOutcome.ok.injEq, Option.some.injEq] at h
                  subst h
                  obtain ⟨_, ht1, hb1, he1, _⟩ := ha.inv_cGlue hSig
                  have ht_kt := inferCodeLvl_sound hSig fuel ht1 ht_ok
                  have hb_kb := inferCodeLvl_sound hSig fuel hb1 hb_ok
                  exact .cGlue (.conv ht_kt (.u_cong ht_kt.ctxWf ((Lvl.eqDec_iff _ _).mp heq))) hb_kb he1
  | _, _, _, _, .lift a, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oa, ha_ok, hmap⟩ := CheckOutcome.map_ok h
      cases oa with
      | none => cases hmap
      | some k1 =>
          simp only [Option.map_some, Option.some.injEq] at hmap
          subst hmap
          obtain ⟨_, ha1, _⟩ := ha.inv_lift hSig
          exact .lift (inferCodeLvl_sound hSig fuel ha1 ha_ok)
  | _, _, _, _, .cList a, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, _⟩ := ha.inv_cList hSig
      exact .cList (inferCodeLvl_sound hSig fuel ha1 h)
  | _, _, _, _, .cSusp a, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, _⟩ := ha.inv_cSusp hSig
      exact .cSusp (inferCodeLvl_sound hSig fuel ha1 h)
  | _, _, _, _, .cTrunc a, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, _⟩ := ha.inv_cTrunc hSig
      exact .cTrunc (inferCodeLvl_sound hSig fuel ha1 h)
  | _, _, _, _, .cId a a0 a1, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨_, ha1, h0, h1, _⟩ := ha.inv_cId hSig
      exact .cId (inferCodeLvl_sound hSig fuel ha1 h) h0 h1
  | _, _, Φ, Γ, .var x, _, _, ha, h
  | _, _, Φ, Γ, .const _ _, _, _, ha, h
  | _, _, Φ, Γ, .emptyRec _ _, _, _, ha, h
  | _, _, Φ, Γ, .tt, _, _, ha, h
  | _, _, Φ, Γ, .true, _, _, ha, h
  | _, _, Φ, Γ, .false, _, _, ha, h
  | _, _, Φ, Γ, .boolRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .zero, _, _, ha, h
  | _, _, Φ, Γ, .succ _, _, _, ha, h
  | _, _, Φ, Γ, .natRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inl _, _, _, ha, h
  | _, _, Φ, Γ, .inr _, _, _, ha, h
  | _, _, Φ, Γ, .sumRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .lam _ _, _, _, ha, h
  | _, _, Φ, Γ, .app _ _, _, _, ha, h
  | _, _, Φ, Γ, .pair _ _, _, _, ha, h
  | _, _, Φ, Γ, .fst _, _, _, ha, h
  | _, _, Φ, Γ, .snd _, _, _, ha, h
  | _, _, Φ, Γ, .plam _, _, _, ha, h
  | _, _, Φ, Γ, .papp _ _, _, _, ha, h
  | _, _, Φ, Γ, .abort, _, _, ha, h
  | _, _, Φ, Γ, .split _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .com _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .fhcom _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .ann _ _, _, _, ha, h
  | _, _, Φ, Γ, .glueTm _ _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .unglue _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .nil, _, _, ha, h
  | _, _, Φ, Γ, .cons _ _, _, _, ha, h
  | _, _, Φ, Γ, .listRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .base, _, _, ha, h
  | _, _, Φ, Γ, .loop _, _, _, ha, h
  | _, _, Φ, Γ, .s1Rec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .north, _, _, ha, h
  | _, _, Φ, Γ, .south, _, _, ha, h
  | _, _, Φ, Γ, .merid _ _, _, _, ha, h
  | _, _, Φ, Γ, .suspRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .coeSusp _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .inTrunc _, _, _, ha, h
  | _, _, Φ, Γ, .squash _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .truncRec _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .coeTrunc _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .idIn _ _, _, _, ha, h
  | _, _, Φ, Γ, .idRec _ _ _ _ _, _, _, ha, h
  | _, _, Φ, Γ, .coeId _ _ _ _ _ _, _, _, ha, h => by
      simp only [inferCodeLvl] at h
      obtain ⟨oT, hS_ok, h⟩ := CheckOutcome.bind_ok h
      cases oT with
      | none => cases h
      | some T =>
          obtain ⟨T', hW_ok, h⟩ := CheckOutcome.bind_ok h
          cases T' with
          | u k' =>
              simp only [CheckOutcome.ok.injEq, Option.some.injEq] at h
              subst h
              have hEq1 := synthNeutralTyWith_sound hSig (fun hA hw => whnfTy_sound hSig fuel hA hw) ha hS_ok
              have hEq2 := (whnfTy_sound hSig fuel (hEq1.tyWfs hSig).1 hW_ok).1
              exact .conv ha (hEq1.sym.trans hEq2)
          | _ => cases h

private theorem convTmCanonCore_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmCanonCore fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  have hNeut : convNeutBool cneut Φ Γ t u = .ok true → TmEq S Φ Γ t u A :=
    convNeutBool_sound ihNeut ht hu
  cases A with
  | bool =>
      cases t with
      | true => cases u with | true => exact .refl ht | _ => exact hNeut h
      | false => cases u with | false => exact .refl ht | _ => exact hNeut h
      | _ => exact hNeut h
  | nat =>
      cases t with
      | zero => cases u with | zero => exact .refl ht | _ => exact hNeut h
      | succ k1 =>
          cases u with
          | succ k2 => exact .succ_cong (ihTm (ht.inv_succ hSig).1 (hu.inv_succ hSig).1 h)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | sum A1 A2 =>
      cases t with
      | inl a1 =>
          cases u with
          | inl a2 =>
              obtain ⟨_, _, _, _, ha1, hEq1⟩ := ht.inv_inl hSig
              obtain ⟨_, _, _, _, ha2, hEq2⟩ := hu.inv_inl hSig
              cases ht.tyWf hSig with
              | sum hA1 hA2 =>
                  exact .inl_cong hA1 hA2
                    (ihTm (.conv ha1 (hEq1.sum_inj hSig).1) (.conv ha2 (hEq2.sum_inj hSig).1) h)
          | _ => exact hNeut h
      | inr b1 =>
          cases u with
          | inr b2 =>
              obtain ⟨_, _, _, _, hb1, hEq1⟩ := ht.inv_inr hSig
              obtain ⟨_, _, _, _, hb2, hEq2⟩ := hu.inv_inr hSig
              cases ht.tyWf hSig with
              | sum hA1 hA2 =>
                  exact .inr_cong hA1 hA2
                    (ihTm (.conv hb1 (hEq1.sum_inj hSig).2) (.conv hb2 (hEq2.sum_inj hSig).2) h)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | list A1 =>
      cases t with
      | nil => cases u with | nil => exact .refl ht | _ => exact hNeut h
      | cons h1 t1 =>
          cases u with
          | cons h2 t2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨hh_ok, ht_ok⟩ := convAnd_true h
              obtain ⟨_, _, hh1, ht1, hEq1⟩ := ht.inv_cons hSig
              obtain ⟨_, _, hh2, ht2, hEq2⟩ := hu.inv_cons hSig
              exact .cons_cong
                (ihTm (.conv hh1 hEq1.list_inj) (.conv hh2 hEq2.list_inj) hh_ok)
                (ihTm (.conv ht1 hEq1) (.conv ht2 hEq2) ht_ok)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | s1 =>
      cases t with
      | base => cases u with | base => exact .refl ht | _ => exact hNeut h
      | loop r1 =>
          cases u with
          | loop r2 =>
              dsimp only [convTmCanonCore] at h
              cases hr : entailsDec d Φ (.ceq r1 r2) with
              | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true => exact .loop_cong ht.ctxWf (entailsDec_sound Φ (.ceq r1 r2) hr)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | susp A1 =>
      cases t with
      | north => cases u with | north => exact .refl ht | _ => exact hNeut h
      | south => cases u with | south => exact .refl ht | _ => exact hNeut h
      | merid a1 r1 =>
          cases u with
          | merid a2 r2 =>
              dsimp only [convTmCanonCore] at h
              cases hr : entailsDec d Φ (.ceq r1 r2) with
              | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hr, ↓reduceIte] at h
                  obtain ⟨A1', _, ha1, hEq1⟩ := ht.inv_merid hSig
                  obtain ⟨A2', _, ha2, hEq2⟩ := hu.inv_merid hSig
                  have ha1' := HasType.conv ha1 hEq1.susp_inj
                  have ha2' := HasType.conv ha2 hEq2.susp_inj
                  exact .merid_cong (ihTm ha1' ha2' h) (entailsDec_sound Φ (.ceq r1 r2) hr)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | trunc A1 =>
      cases t with
      | inTrunc a1 =>
          cases u with
          | inTrunc a2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨A1', _, ha1, hEq1⟩ := ht.inv_inTrunc hSig
              obtain ⟨A2', _, ha2, hEq2⟩ := hu.inv_inTrunc hSig
              have ha1' := HasType.conv ha1 hEq1.trunc_inj
              have ha2' := HasType.conv ha2 hEq2.trunc_inj
              exact .inTrunc_cong (ihTm ha1' ha2' h)
          | _ => exact hNeut h
      | squash x1 y1 r1 =>
          cases u with
          | squash x2 y2 r2 =>
              dsimp only [convTmCanonCore] at h
              cases hr : entailsDec d Φ (.ceq r1 r2) with
              | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hr, ↓reduceIte] at h
                  obtain ⟨hx_ok, hy_ok⟩ := convAnd_true h
                  obtain ⟨A1', _, hx1, hy1, hEq1⟩ := ht.inv_squash hSig
                  obtain ⟨A2', _, hx2, hy2, hEq2⟩ := hu.inv_squash hSig
                  have hx1' := HasType.conv hx1 hEq1
                  have hx2' := HasType.conv hx2 hEq2
                  have hy1' := HasType.conv hy1 hEq1
                  have hy2' := HasType.conv hy2 hEq2
                  exact .squash_cong (ihTm hx1' hx2' hx_ok) (ihTm hy1' hy2' hy_ok)
                    (entailsDec_sound Φ (.ceq r1 r2) hr)
          | _ => exact hNeut h
      | _ => exact hNeut h
  | id A1 a0 a1 =>
      cases t with
      | idIn φ1 p1 =>
          cases u with
          | idIn φ2 p2 =>
              dsimp only [convTmCanonCore] at h
              cases hφ : cofEqDec d Φ φ1 φ2 with
              | false => simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hφ, ↓reduceIte] at h
                  obtain ⟨A1', a0', a1', _, _, _, hp1, hc1, hId1⟩ := ht.inv_idIn hSig
                  obtain ⟨A2', b0', b1', _, _, _, hp2, _, hId2⟩ := hu.inv_idIn hSig
                  obtain ⟨hA1, ha0, ha1⟩ := (ht.tyWf hSig).inv_id
                  have hAA1 : TyEq S Φ Γ A1' A1 := .id_inj_ty hId1
                  have h001 : TmEq S Φ Γ a0' a0 A1' := .id_inj_left hId1
                  have h111 : TmEq S Φ Γ a1' a1 A1' := .id_inj_right hId1
                  have hAA2 : TyEq S Φ Γ A2' A1 := .id_inj_ty hId2
                  have h002 : TmEq S Φ Γ b0' a0 A2' := .id_inj_left hId2
                  have h112 : TmEq S Φ Γ b1' a1 A2' := .id_inj_right hId2
                  have hp1' : HasType S Φ Γ p1 (.pathP A1.dshift a0 a1) :=
                    .conv hp1 (.pathP hAA1.dshift (by rw [Ty.dsubst1_dshift]; exact h001)
                      (by rw [Ty.dsubst1_dshift]; exact h111))
                  have hp2' : HasType S Φ Γ p2 (.pathP A1.dshift a0 a1) :=
                    .conv hp2 (.pathP hAA2.dshift (by rw [Ty.dsubst1_dshift]; exact h002)
                      (by rw [Ty.dsubst1_dshift]; exact h112))
                  have hc1' : TmEq S (φ1.dshift :: Φ.dshift) Γ.dshift (.papp p1.dshift (.var 0)) a0.dshift A1.dshift :=
                    .conv (hc1.trans (h001.dshift.faceCons _)) (hAA1.dshift.faceCons _)
                  exact .idIn_cong hA1 ha0 ha1 (cofEqDec_sound Φ φ1 φ2 hφ) (ihTm hp1' hp2' h) hc1'
          | _ => exact hNeut h
      | _ => exact hNeut h
  | u l =>
      cases t with
      | cEmpty l1 =>
          cases u with
          | cEmpty l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cEmpty_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cEmpty hSig)
          | _ => exact hNeut h
      | cUnit l1 =>
          cases u with
          | cUnit l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cUnit_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cUnit hSig)
          | _ => exact hNeut h
      | cBool l1 =>
          cases u with
          | cBool l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cBool_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cBool hSig)
          | _ => exact hNeut h
      | cNat l1 =>
          cases u with
          | cNat l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cNat_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cNat hSig)
          | _ => exact hNeut h
      | cU l1 j1 =>
          cases u with
          | cU l2 j2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq, Bool.and_eq_true] at h
              obtain ⟨hlt1, hU1⟩ := ht.inv_cU hSig
              exact .conv (.cU_cong ht.ctxWf hlt1 ((Lvl.eqDec_iff _ _).mp h.1) ((Lvl.eqDec_iff _ _).mp h.2)) hU1
          | _ => exact hNeut h
      | cSum a1 b1 =>
          cases u with
          | cSum a2 b2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨o1, h1_ok, h⟩ := CheckOutcome.bind_ok h
              cases o1 with
              | none => exact hNeut h
              | some k1 =>
                  obtain ⟨o1', h1'_ok, h⟩ := CheckOutcome.bind_ok h
                  cases o1' with
                  | none => exact hNeut h
                  | some k1' =>
                      obtain ⟨o2, h2_ok, h⟩ := CheckOutcome.bind_ok h
                      cases o2 with
                      | none => exact hNeut h
                      | some k2 =>
                          obtain ⟨o2', h2'_ok, h⟩ := CheckOutcome.bind_ok h
                          cases o2' with
                          | none => exact hNeut h
                          | some k2' =>
                              cases hcond : (Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l) with
                              | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
                              | true =>
                                  simp only [hcond, ↓reduceIte] at h
                                  simp only [Bool.and_eq_true] at hcond
                                  obtain ⟨⟨hk1, hk2⟩, hmax⟩ := hcond
                                  obtain ⟨h1, h2⟩ := convAnd_true h
                                  obtain ⟨_, _, ha1_0, hb1_0, _⟩ := ht.inv_cSum hSig
                                  obtain ⟨_, _, ha2_0, hb2_0, _⟩ := hu.inv_cSum hSig
                                  have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                                  have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h1'_ok)
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk1).symm)
                                  have hb1 := inferCodeLvl_sound hSig fuel hb1_0 h2_ok
                                  have hb2 := HasType.conv (inferCodeLvl_sound hSig fuel hb2_0 h2'_ok)
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk2).symm)
                                  exact .conv (.cSum_cong (ihTm ha1 ha2 h1) (ihTm hb1 hb2 h2))
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hmax))
          | _ => exact hNeut h
      | cPi a1 b1 =>
          cases u with
          | cPi a2 b2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨o1, h1_ok, h⟩ := CheckOutcome.bind_ok h
              cases o1 with
              | none => exact hNeut h
              | some k1 =>
                  obtain ⟨o1', h1'_ok, h⟩ := CheckOutcome.bind_ok h
                  cases o1' with
                  | none => exact hNeut h
                  | some k1' =>
                      obtain ⟨o2, h2_ok, h⟩ := CheckOutcome.bind_ok h
                      cases o2 with
                      | none => exact hNeut h
                      | some k2 =>
                          obtain ⟨o2', h2'_ok, h⟩ := CheckOutcome.bind_ok h
                          cases o2' with
                          | none => exact hNeut h
                          | some k2' =>
                              cases hcond : (Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l) with
                              | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
                              | true =>
                                  simp only [hcond, ↓reduceIte] at h
                                  simp only [Bool.and_eq_true] at hcond
                                  obtain ⟨⟨hk1, hk2⟩, hmax⟩ := hcond
                                  obtain ⟨h1, h2⟩ := convAnd_true h
                                  obtain ⟨_, _, ha1_0, hb1_0, _⟩ := ht.inv_cPi hSig
                                  obtain ⟨_, _, ha2_0, hb2_0, _⟩ := hu.inv_cPi hSig
                                  have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                                  have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h1'_ok)
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk1).symm)
                                  have haEq := ihTm ha1 ha2 h1
                                  have hb1 := inferCodeLvl_sound hSig fuel hb1_0 h2_ok
                                  have hb2_raw := inferCodeLvl_sound hSig fuel hb2_0 h2'_ok
                                  have hb2 : HasType S Φ (.snoc Γ (.el a1)) b2 (.u k2) :=
                                    (HasType.conv hb2_raw (.u_cong hb2_raw.ctxWf ((Lvl.eqDec_iff _ _).mp hk2).symm)).ctxConv1
                                      (.el ha1) (.el_cong haEq)
                                  exact .conv (.cPi_cong ha1 haEq (ihTm hb1 hb2 h2))
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hmax))
          | _ => exact hNeut h
      | cSigma a1 b1 =>
          cases u with
          | cSigma a2 b2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨o1, h1_ok, h⟩ := CheckOutcome.bind_ok h
              cases o1 with
              | none => exact hNeut h
              | some k1 =>
                  obtain ⟨o1', h1'_ok, h⟩ := CheckOutcome.bind_ok h
                  cases o1' with
                  | none => exact hNeut h
                  | some k1' =>
                      obtain ⟨o2, h2_ok, h⟩ := CheckOutcome.bind_ok h
                      cases o2 with
                      | none => exact hNeut h
                      | some k2 =>
                          obtain ⟨o2', h2'_ok, h⟩ := CheckOutcome.bind_ok h
                          cases o2' with
                          | none => exact hNeut h
                          | some k2' =>
                              cases hcond : (Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l) with
                              | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
                              | true =>
                                  simp only [hcond, ↓reduceIte] at h
                                  simp only [Bool.and_eq_true] at hcond
                                  obtain ⟨⟨hk1, hk2⟩, hmax⟩ := hcond
                                  obtain ⟨h1, h2⟩ := convAnd_true h
                                  obtain ⟨_, _, ha1_0, hb1_0, _⟩ := ht.inv_cSigma hSig
                                  obtain ⟨_, _, ha2_0, hb2_0, _⟩ := hu.inv_cSigma hSig
                                  have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                                  have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h1'_ok)
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hk1).symm)
                                  have haEq := ihTm ha1 ha2 h1
                                  have hb1 := inferCodeLvl_sound hSig fuel hb1_0 h2_ok
                                  have hb2_raw := inferCodeLvl_sound hSig fuel hb2_0 h2'_ok
                                  have hb2 : HasType S Φ (.snoc Γ (.el a1)) b2 (.u k2) :=
                                    (HasType.conv hb2_raw (.u_cong hb2_raw.ctxWf ((Lvl.eqDec_iff _ _).mp hk2).symm)).ctxConv1
                                      (.el ha1) (.el_cong haEq)
                                  exact .conv (.cSigma_cong ha1 haEq (ihTm hb1 hb2 h2))
                                    (.u_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp hmax))
          | _ => exact hNeut h
      | cPathP a1 u0 v0 =>
          cases u with
          | cPathP a2 u1 v1 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨h1, hrest⟩ := convAnd_true h
              obtain ⟨h2, h3⟩ := convAnd_true hrest
              obtain ⟨_, ha1, hu0, hv0, hEq1⟩ := ht.inv_cPathP hSig
              obtain ⟨_, ha2, hu1, hv1, hEq2⟩ := hu.inv_cPathP hSig
              have haEq := ihTm (.conv ha1 hEq1.dshift) (.conv ha2 hEq2.dshift) h1
              have hu1' := HasType.conv hu1 (TyEq.el_cong (haEq.dsubst1 .zero)).sym
              have hv1' := HasType.conv hv1 (TyEq.el_cong (haEq.dsubst1 .one)).sym
              exact .cPathP_cong haEq (ihTm hu0 hu1' h2) (ihTm hv0 hv1' h3)
          | _ => exact hNeut h
      | cGlue φ1 t1 e1 b1 =>
          cases u with
          | cGlue φ2 t2 e2 b2 =>
              dsimp only [convTmCanonCore] at h
              cases hφDec : cofEqDec d Φ φ1 φ2 with
              | false => simp only [hφDec, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hφDec, ↓reduceIte] at h
                  obtain ⟨h1, hrest⟩ := convAnd_true h
                  obtain ⟨h2, h3⟩ := convAnd_true hrest
                  obtain ⟨_, ht1, hb1, he1, hEq1⟩ := ht.inv_cGlue hSig
                  obtain ⟨_, ht2, hb2, he2, hEq2⟩ := hu.inv_cGlue hSig
                  have hφ := cofEqDec_sound Φ φ1 φ2 hφDec
                  have ht1' := HasType.conv ht1 (hEq1.faceCons φ1)
                  have ht2' := (HasType.conv ht2 (hEq2.faceCons φ2)).faceCut (faceEntails_cons_of_cofEq (CofEq.symm hφ))
                  have htEq := ihTm ht1' ht2' h1
                  have hb1' := HasType.conv hb1 hEq1
                  have hbEq := ihTm hb1' (.conv hb2 hEq2) h2
                  have he2_face := he2.faceCut (faceEntails_cons_of_cofEq (CofEq.symm hφ))
                  have hEqTy := equivTy_cong (TyWf.el ht1') ((TyWf.el hb1').faceCons φ1)
                    (.el_cong htEq) (.el_cong (hbEq.faceCons φ1))
                  have he2' := HasType.conv he2_face hEqTy.sym
                  exact .cGlue_cong hφ htEq hbEq (ihTm he1 he2' h3)
          | _ => exact hNeut h
      | cList a1 =>
          cases u with
          | cList a2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨_, ha1, hEq1⟩ := ht.inv_cList hSig
              obtain ⟨_, ha2, hEq2⟩ := hu.inv_cList hSig
              exact .cList_cong (ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h)
          | _ => exact hNeut h
      | cS1 l1 =>
          cases u with
          | cS1 l2 =>
              dsimp only [convTmCanonCore] at h
              simp only [CheckOutcome.ok.injEq] at h
              exact .conv (.cS1_cong ht.ctxWf ((Lvl.eqDec_iff _ _).mp h)) (ht.inv_cS1 hSig)
          | _ => exact hNeut h
      | cSusp a1 =>
          cases u with
          | cSusp a2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨_, ha1, hEq1⟩ := ht.inv_cSusp hSig
              obtain ⟨_, ha2, hEq2⟩ := hu.inv_cSusp hSig
              exact .cSusp_cong (ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h)
          | _ => exact hNeut h
      | cTrunc a1 =>
          cases u with
          | cTrunc a2 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨_, ha1, hEq1⟩ := ht.inv_cTrunc hSig
              obtain ⟨_, ha2, hEq2⟩ := hu.inv_cTrunc hSig
              exact .cTrunc_cong (ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h)
          | _ => exact hNeut h
      | cId a1 u0 v0 =>
          cases u with
          | cId a2 u1 v1 =>
              dsimp only [convTmCanonCore] at h
              obtain ⟨h1, hrest⟩ := convAnd_true h
              obtain ⟨h2, h3⟩ := convAnd_true hrest
              obtain ⟨_, ha1, hu0, hv0, hEq1⟩ := ht.inv_cId hSig
              obtain ⟨_, ha2, hu1, hv1, hEq2⟩ := hu.inv_cId hSig
              have haEq := ihTm (.conv ha1 hEq1) (.conv ha2 hEq2) h1
              have hu1' := HasType.conv hu1 (TyEq.el_cong haEq).sym
              have hv1' := HasType.conv hv1 (TyEq.el_cong haEq).sym
              exact .cId_cong haEq (ihTm hu0 hu1' h2) (ihTm hv0 hv1' h3)
          | _ => exact hNeut h
      | lift a1 =>
          cases u with
          | lift a2 =>
              dsimp only [convTmCanonCore] at h
              have hLiftFallback : ∀ (l' : Lvl),
                  HasType S Φ Γ (.lift a1) (.u l') →
                  HasType S Φ Γ (.lift a2) (.u l') →
                  (∀ (hc : convNeutBool cneut Φ Γ (.lift a1) (.lift a2) = .ok true),
                    TmEq S Φ Γ (.lift a1) (.lift a2) (.u l')) →
                  ((inferCodeLvl fuel S Φ Γ a1).bind fun
                    | none => convNeutBool cneut Φ Γ (.lift a1) (.lift a2)
                    | some k1 =>
                        (inferCodeLvl fuel S Φ Γ a2).bind fun
                          | none => convNeutBool cneut Φ Γ (.lift a1) (.lift a2)
                          | some k2 =>
                              if Lvl.eqDec k1 k2 && Lvl.eqDec (.succ k1) l' then
                                ctm Φ Γ a1 a2 (.u k1)
                              else .ok false) = .ok true →
                  TmEq S Φ Γ (.lift a1) (.lift a2) (.u l') := by
                intro l' ht' hu' hNeut' h'
                obtain ⟨o1, h1_ok, h'⟩ := CheckOutcome.bind_ok h'
                cases o1 with
                | none => exact hNeut' h'
                | some k1 =>
                    obtain ⟨o2, h2_ok, h'⟩ := CheckOutcome.bind_ok h'
                    cases o2 with
                    | none => exact hNeut' h'
                    | some k2 =>
                        cases hcond : (Lvl.eqDec k1 k2 && Lvl.eqDec (.succ k1) l') with
                        | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h'; cases h'
                        | true =>
                            simp only [hcond, ↓reduceIte] at h'
                            simp only [Bool.and_eq_true] at hcond
                            obtain ⟨hk, hsucc⟩ := hcond
                            obtain ⟨_, ha1_0, _⟩ := ht'.inv_lift hSig
                            obtain ⟨_, ha2_0, _⟩ := hu'.inv_lift hSig
                            have ha1 := inferCodeLvl_sound hSig fuel ha1_0 h1_ok
                            have ha2 := HasType.conv (inferCodeLvl_sound hSig fuel ha2_0 h2_ok)
                              (.u_cong ht'.ctxWf ((Lvl.eqDec_iff _ _).mp hk).symm)
                            exact .conv (.lift_cong (ihTm ha1 ha2 h'))
                              (.u_cong ht'.ctxWf ((Lvl.eqDec_iff _ _).mp hsucc))
              cases l with
              | succ k =>
                  obtain ⟨_, ha1, hEq1⟩ := ht.inv_lift hSig
                  obtain ⟨_, ha2, hEq2⟩ := hu.inv_lift hSig
                  exact .lift_cong (ihTm (.conv ha1 (TyEq.u_pred_inj hEq1)) (.conv ha2 (TyEq.u_pred_inj hEq2)) h)
              | zero => exact hLiftFallback .zero ht hu hNeut h
              | lmax l1 l2 => exact hLiftFallback (.lmax l1 l2) ht hu hNeut h
              | lvar i => exact hLiftFallback (.lvar i) ht hu hNeut h
          | _ => exact hNeut h
      | _ => exact hNeut h
  | _ => exact hNeut h

private theorem convTmCanon_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmCanon fuel S ctm cneut) := by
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
      · exact convTmCanonCore_sound hSig fuel ihTm ihNeut ht hu h

private theorem convTmDirectCore_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmDirectCore fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmDirectCore at h
  obtain ⟨A', hA_ok, h⟩ := CheckOutcome.bind_ok h
  obtain ⟨hAEq, hA'⟩ := whnfTy_sound hSig fuel (ht.tyWf hSig) hA_ok
  have ht0 : HasType S Φ Γ t A' := .conv ht hAEq
  have hu0 : HasType S Φ Γ u A' := .conv hu hAEq
  cases A' with
  | unit => exact .conv (.unit_eta ht0 hu0) hAEq.sym
  | pi Dom Cod =>
      cases hA' with
      | pi hDom _ =>
          have hΓ := ht0.ctxWf
          have ht' : HasType S Φ (.snoc Γ Dom) (.app t.tshift (.var 0)) Cod := by
            have happ := HasType.app (ht0.tshift hΓ hDom) (.var (.snoc hΓ hDom) 0)
            have hcod : (Cod.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = Cod := by
              rw [Ty.tsubst1, Ty.tsubst_tren]
              have hid : (fun x : Fin (n + 1) => TSub.single (Tm.var (d := d) 0) (TRen.lift TRen.shift x)) = TSub.id := by
                funext x; refine Fin.cases rfl (fun _ => rfl) x
              rw [hid, Ty.tsubst_id]
            rw [hcod] at happ; exact happ
          have hu' : HasType S Φ (.snoc Γ Dom) (.app u.tshift (.var 0)) Cod := by
            have happ := HasType.app (hu0.tshift hΓ hDom) (.var (.snoc hΓ hDom) 0)
            have hcod : (Cod.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = Cod := by
              rw [Ty.tsubst1, Ty.tsubst_tren]
              have hid : (fun x : Fin (n + 1) => TSub.single (Tm.var (d := d) 0) (TRen.lift TRen.shift x)) = TSub.id := by
                funext x; refine Fin.cases rfl (fun _ => rfl) x
              rw [hid, Ty.tsubst_id]
            rw [hcod] at happ; exact happ
          exact .conv (.pi_eta hDom ht0 hu0 (ihTm ht' hu' h)) hAEq.sym
  | sigma Dom Cod =>
      obtain ⟨h1, h2⟩ := convAnd_true h
      cases hA' with
      | sigma _ hCod =>
          have hfst := ihTm (.fst ht0) (.fst hu0) h1
          have hBeq := TyEq.tsubst1_cong ht0.ctxWf hCod (.fst ht0) hfst
          have hsndU : HasType S Φ Γ (.snd u) (Cod.tsubst1 (.fst t)) := .conv (.snd hu0) hBeq.sym
          exact .conv (.sigma_eta ht0 hu0 hfst (ihTm (.snd ht0) hsndU h2)) hAEq.sym
  | pathP Body a0 a1 =>
      have ht' : HasType S Φ.dshift Γ.dshift (.papp t.dshift (.var 0)) Body := by
        have hp := HasType.papp ht0.dshift (.var 0)
        have hb : (Body.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = Body := by
          rw [Ty.dsubst1, Ty.dsubst_comp]
          have hid : DSub.comp (DSub.single (Dim.var (d := d + 1) 0)) (DSub.lift DSub.shift) = DSub.id := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [hid, Ty.dsubst_id]
        rw [hb] at hp; exact hp
      have hu' : HasType S Φ.dshift Γ.dshift (.papp u.dshift (.var 0)) Body := by
        have hp := HasType.papp hu0.dshift (.var 0)
        have hb : (Body.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = Body := by
          rw [Ty.dsubst1, Ty.dsubst_comp]
          have hid : DSub.comp (DSub.single (Dim.var (d := d + 1) 0)) (DSub.lift DSub.shift) = DSub.id := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [hid, Ty.dsubst_id]
        rw [hb] at hp; exact hp
      exact .conv (.pathP_eta ht0 hu0 (ihTm ht' hu' h)) hAEq.sym
  | glue φ T e B =>
      obtain ⟨h1, h2⟩ := convAnd_true h
      cases hA' with
      | glue hT hB he =>
          have hFace : TyEq S (φ :: Φ) Γ (.glue φ T e B) T :=
            .glue_face (.head Φ φ)
              (hT.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
              (hB.faceCons φ)
              (he.faceWeaken fun _ hx => by cases hx with | head => exact .head _ | tail _ h' => exact .tail _ (.tail _ h'))
          have htT : HasType S (φ :: Φ) Γ t T := .conv (ht0.faceCons φ) hFace
          have huT : HasType S (φ :: Φ) Γ u T := .conv (hu0.faceCons φ) hFace
          have hTeq := ihTm htT huT h1
          have hBeq := ihTm (.unglue hT hB he ht0) (.unglue hT hB he hu0) h2
          exact .conv (.glue_eta hT hB he ht0 hu0 hTeq hBeq) hAEq.sym
  | empty | bool | nat | sum _ _ | list _ | s1 | susp _ | trunc _ | id _ _ _ | u _ | el _ =>
      obtain ⟨t1, ht1_ok, h⟩ := CheckOutcome.bind_ok h
      obtain ⟨u1, hu1_ok, h⟩ := CheckOutcome.bind_ok h
      obtain ⟨ht1Eq, ht1⟩ := whnfTm_sound hSig fuel false ht0 ht1_ok
      obtain ⟨hu1Eq, hu1⟩ := whnfTm_sound hSig fuel false hu0 hu1_ok
      by_cases h1 : t1 = u1
      · subst h1; exact .conv (ht1Eq.trans hu1Eq.sym) hAEq.sym
      · simp only [h1, ↓reduceIte] at h
        obtain ⟨t2, ht2_ok, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨u2, hu2_ok, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨ht2Eq, ht2⟩ := whnfTm_sound hSig fuel true ht1 ht2_ok
        obtain ⟨hu2Eq, hu2⟩ := whnfTm_sound hSig fuel true hu1 hu2_ok
        have hmid := convTmCanon_sound hSig fuel ihTm ihNeut ht2 hu2 h
        exact .conv ((ht1Eq.trans ht2Eq).trans (hmid.trans (hu1Eq.trans hu2Eq).sym)) hAEq.sym

private theorem convTmDirect_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmDirect fuel S ctm cneut) := by
  intro d n Φ Γ t u A ht hu h
  unfold convTmDirect at h
  obtain ⟨ht0Eq, ht0⟩ := stripLazyHead_sound hSig ht
  obtain ⟨hu0Eq, hu0⟩ := stripLazyHead_sound hSig hu
  by_cases hEq : stripLazyHead Φ t = stripLazyHead Φ u
  · rw [hEq] at ht0Eq
    exact ht0Eq.trans hu0Eq.sym
  · simp only [hEq, ↓reduceIte] at h
    obtain ⟨okFast, hFast, h⟩ := CheckOutcome.bind_ok h
    cases okFast with
    | true =>
        exact ht0Eq.trans ((convTmFastNeut_sound ihNeut ht0 hu0 hFast).trans hu0Eq.sym)
    | false =>
        have hcore := convTmDirectCore_sound hSig fuel ihTm ihNeut ht0 hu0
        cases hU1 : unfoldConstHeadOnce S (stripLazyHead Φ t) with
        | none =>
            rw [hU1] at h
            exact ht0Eq.trans ((hcore h).trans hu0Eq.sym)
        | some p1 =>
            cases hU2 : unfoldConstHeadOnce S (stripLazyHead Φ u) with
            | none =>
                rw [hU1, hU2] at h
                exact ht0Eq.trans ((hcore h).trans hu0Eq.sym)
            | some p2 =>
                rw [hU1, hU2] at h
                by_cases hgt1 : p1.1 > p2.1
                · simp only [hgt1, ↓reduceIte] at h
                  obtain ⟨ht1Eq, ht1⟩ := unfoldConstHeadOnce_sound hSig ht0 hU1
                  exact ht0Eq.trans (ht1Eq.trans ((ihTm ht1 hu0 h).trans hu0Eq.sym))
                · simp only [hgt1, ↓reduceIte] at h
                  by_cases hgt2 : p2.1 > p1.1
                  · simp only [hgt2, ↓reduceIte] at h
                    obtain ⟨hu1Eq, hu1⟩ := unfoldConstHeadOnce_sound hSig hu0 hU2
                    exact ht0Eq.trans ((ihTm ht0 hu1 h).trans (hu0Eq.trans hu1Eq).sym)
                  · simp only [hgt2, ↓reduceIte] at h
                    exact ht0Eq.trans ((hcore h).trans hu0Eq.sym)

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

private theorem convNeutStep_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvNeutSound S (convNeutStep fuel S cty ctm cneut) := by
  intro d n Φ Γ t u T1 T2 T0 ht hu h
  cases t with
  | var x =>
      cases u with
      | var y =>
          dsimp only [convNeutStep] at h
          split at h
          · next heq =>
              subst heq; cases h
              exact ⟨.refl (.var ht.ctxWf _), ht.inv_var hSig, hu.inv_var hSig⟩
          · cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | const c1 ls1 =>
      cases u with
      | const c2 ls2 =>
          dsimp only [convNeutStep] at h
          split at h
          · next heq =>
              subst heq
              obtain ⟨decl, hc, hlen1, hT1⟩ := ht.inv_const hSig
              obtain ⟨decl', hc', _, hT2⟩ := hu.inv_const hSig
              rw [hc] at h hc'
              cases hc'
              cases hcond : (decide (ls1.length = decl.levelParams) && Lvl.listEqDec ls1 ls2) with
              | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hcond, ↓reduceIte, CheckOutcome.ok.injEq, Option.some.injEq] at h
                  subst h
                  simp only [Bool.and_eq_true] at hcond
                  have hListEq := (Lvl.listEqDec_iff _ _).mp hcond.2
                  have hT2' := (((hSig.lookup_tyWf hc).lsubst_cong hListEq).closedShift ht.ctxWf).trans hT2
                  exact ⟨.const_cong ht.ctxWf hc hlen1 hListEq, hT1, hT2'⟩
          · cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | emptyRec C1 t1 =>
      cases u with
      | emptyRec C2 t2 =>
          dsimp only [convNeutStep] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | boolRec C1 t1 u0 v0 =>
      cases u with
      | boolRec C2 t2 u1 v1 =>
          dsimp only [convNeutStep] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | natRec C1 z1 s1 t1 =>
      cases u with
      | natRec C2 z2 s2 t2 =>
          dsimp only [convNeutStep] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | sumRec C1 u1 v1 t1 =>
      cases u with
      | sumRec C2 u2 v2 t2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Ts =>
              obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Ts' with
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
                      obtain ⟨htEq0, hSum10, hSum20⟩ := ihNeut ht1 ht2 hr
                      obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hSum10.tyWfs hSig).1 hwh
                      have htEq := TmEq.conv htEq0 hWhEq
                      have hSum1 := hWhEq.sym.trans hSum10
                      have hSum2 := hWhEq.sym.trans hSum20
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | listRec C1 z1 c1 xs1 =>
      cases u with
      | listRec C2 z2 c2 xs2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Ts =>
              obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Ts' with
              | list A0 =>
                  obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
                  cases ok with
                  | false => cases h
                  | true =>
                      cases h
                      obtain ⟨hC_ok, hrest1⟩ := convAnd_true hok
                      obtain ⟨hz_ok, hc_ok⟩ := convAnd_true hrest1
                      obtain ⟨A1, hA1, hC1, hz1, hc1, hxs1, hT1⟩ := ht.inv_listRec hSig
                      obtain ⟨A2, hA2, hC2, hz2, hc2, hxs2, hT2⟩ := hu.inv_listRec hSig
                      obtain ⟨hxsEq0, hList10, hList20⟩ := ihNeut hxs1 hxs2 hr
                      obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hList10.tyWfs hSig).1 hwh
                      have hxsEq := TmEq.conv hxsEq0 hWhEq
                      have hList1 := hWhEq.sym.trans hList10
                      have hList2 := hWhEq.sym.trans hList20
                      have hA01 := hList1.list_inj
                      have hA02 := hList2.list_inj
                      have hA0 := (hA01.tyWfs hSig).1
                      have hΓ := hA0.ctxWf
                      have hA0s := hA0.tshift hΓ hA0
                      have hΓ2 : CtxWf S Φ (.snoc (.snoc Γ A0) (.list A0.tshift)) := .snoc (.snoc hΓ hA0) (.list hA0s)
                      have hC1' := hC1.ctxConv1 (.list hA0) hList1
                      have hC2' := hC2.ctxConv1 (.list hA0) hList2
                      have hCEq := ihTy hC1' hC2' hC_ok
                      have hz2' := HasType.conv hz2 (hCEq.tsubst1 hΓ (.nil hA0)).sym
                      have hC1m : TyWf S Φ (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive) :=
                        hC1'.tren hΓ2 (RenValid.listMotive Γ A0)
                      have hCEqm : TyEq S Φ (.snoc (.snoc Γ A0) (.list A0.tshift))
                          (C1.tren TRen.listMotive) (C2.tren TRen.listMotive) :=
                        hCEq.tren hΓ2 (RenValid.listMotive Γ A0)
                      have hCtx1 : CtxEq S Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                          (.snoc (.snoc (.snoc Γ A1) (.list A1.tshift)) (C1.tren TRen.listMotive)) :=
                        .snoc (.snoc (.snoc (CtxEq.refl hΓ) hA01) (.list (hA01.tshift hΓ hA0))) (.refl hC1m)
                      have hCtx2 : CtxEq S Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                          (.snoc (.snoc (.snoc Γ A2) (.list A2.tshift)) (C2.tren TRen.listMotive)) :=
                        .snoc (.snoc (.snoc (CtxEq.refl hΓ) hA02) (.list (hA02.tshift hΓ hA0))) hCEqm
                      have hStepEq : TyEq S Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                          (C1.tsubst TSub.listStep) (C2.tsubst TSub.listStep) := by
                        have hsub : SubValid S Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                            (.snoc Γ (.list A0)) TSub.listStep := by
                          intro x
                          refine Fin.cases ?_ (fun j => ?_) x
                          · change HasType S Φ _ (.cons (.var 2) (.var 1)) ((Ty.list A0).tshift.tsubst TSub.listStep)
                            have hrep : (Ty.list A0).tshift.tsubst TSub.listStep = .list A0.tshift.tshift.tshift := by
                              simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
                              exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) (.list A0)
                            rw [hrep]
                            exact .cons (.var (.snoc hΓ2 hC1m) 2) (.var (.snoc hΓ2 hC1m) 1)
                          · change HasType S Φ _ (.var j.succ.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.listStep)
                            have hrep : (Γ.lookup j).tshift.tsubst TSub.listStep = (Γ.lookup j).tshift.tshift.tshift := by
                              simp only [Ty.tshift, Ty.tsubst_tren, Ty.tren_comp]
                              exact Ty.tsubst_ofRen (TRen.comp (TRen.comp TRen.shift TRen.shift) TRen.shift) _
                            rw [hrep]
                            exact .var (.snoc hΓ2 hC1m) j.succ.succ.succ
                        exact hCEq.tsubst (.snoc hΓ2 hC1m) hsub
                      have hc1' := hc1.ctxConv (.snoc hΓ2 hC1m) hCtx1
                      have hc2' := HasType.conv (hc2.ctxConv (.snoc hΓ2 hC1m) hCtx2) hStepEq.sym
                      have hxs1' := (hxsEq.hasTypes hSig).1
                      have hxs2' := (hxsEq.hasTypes hSig).2
                      have hEq2 := (TyEq.tsubst1_cong hΓ hC1' hxs1' hxsEq).trans ((hCEq.tsubst1 hΓ hxs2').trans hT2)
                      exact ⟨.listRec_cong hA0 hC1' hCEq (ihTm hz1 hz2' hz_ok) (ihTm hc1' hc2' hc_ok) hxsEq, hT1, hEq2⟩
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | app f1 u1 =>
      cases u with
      | app f2 u2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tf =>
              obtain ⟨Tf', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Tf' with
              | pi Dom Cod =>
                  obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
                  cases ok with
                  | false => cases h
                  | true =>
                      cases h
                      obtain ⟨A1, B1, hf1, hu1, hT1⟩ := ht.inv_app hSig
                      obtain ⟨A2, B2, hf2, hu2, hT2⟩ := hu.inv_app hSig
                      obtain ⟨hfEq0, hPi10, hPi20⟩ := ihNeut hf1 hf2 hr
                      obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hPi10.tyWfs hSig).1 hwh
                      have hfEq := TmEq.conv hfEq0 hWhEq
                      have hPi1 := hWhEq.sym.trans hPi10
                      have hPi2 := hWhEq.sym.trans hPi20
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | fst p1 =>
      cases u with
      | fst p2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tp =>
              obtain ⟨Tp', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Tp' with
              | sigma Dom Cod =>
                  cases h
                  obtain ⟨A1, B1, hp1, hT1⟩ := ht.inv_fst hSig
                  obtain ⟨A2, B2, hp2, hT2⟩ := hu.inv_fst hSig
                  obtain ⟨hpEq0, hSig10, hSig20⟩ := ihNeut hp1 hp2 hr
                  obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hSig10.tyWfs hSig).1 hwh
                  have hpEq := TmEq.conv hpEq0 hWhEq
                  have hSig1 := hWhEq.sym.trans hSig10
                  have hSig2 := hWhEq.sym.trans hSig20
                  exact ⟨.fst_cong hpEq, (hSig1.sigma_inj hSig).1.trans hT1, (hSig2.sigma_inj hSig).1.trans hT2⟩
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | snd p1 =>
      cases u with
      | snd p2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Tp =>
              obtain ⟨Tp', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Tp' with
              | sigma Dom Cod =>
                  cases h
                  obtain ⟨A1, B1, hp1, hT1⟩ := ht.inv_snd hSig
                  obtain ⟨A2, B2, hp2, hT2⟩ := hu.inv_snd hSig
                  obtain ⟨hpEq0, hSig10, hSig20⟩ := ihNeut hp1 hp2 hr
                  obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hSig10.tyWfs hSig).1 hwh
                  have hpEq := TmEq.conv hpEq0 hWhEq
                  have hSig1 := hWhEq.sym.trans hSig10
                  have hSig2 := hWhEq.sym.trans hSig20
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | papp p1 r1 =>
      cases u with
      | papp p2 r2 =>
          dsimp only [convNeutStep] at h
          cases hrDec : entailsDec d Φ (.ceq r1 r2) with
          | false => simp only [hrDec, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hrDec, ↓reduceIte] at h
              obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
              cases res with
              | none => cases h
              | some Tp =>
                  obtain ⟨Tp', hwh, h⟩ := CheckOutcome.bind_ok h
                  cases Tp' with
                  | pathP Body a0 a1 =>
                      cases h
                      obtain ⟨A1, _, _, hp1, hT1⟩ := ht.inv_papp hSig
                      obtain ⟨A2, _, _, hp2, hT2⟩ := hu.inv_papp hSig
                      obtain ⟨hpEq0, hP10, hP20⟩ := ihNeut hp1 hp2 hr
                      obtain ⟨hWhEq, _⟩ := whnfTy_sound hSig fuel (hP10.tyWfs hSig).1 hwh
                      have hpEq := TmEq.conv hpEq0 hWhEq
                      have hP1 := hWhEq.sym.trans hP10
                      have hP2 := hWhEq.sym.trans hP20
                      have hrEq := entailsDec_sound Φ (.ceq r1 r2) hrDec
                      have hBody1 := hP1.pathP_inj hSig
                      have hBody2 := hP2.pathP_inj hSig
                      have hBodyWf := (hBody1.tyWfs hSig).1
                      exact ⟨.papp_cong hpEq hrEq,
                        (hBody1.dsubst1 r1).trans hT1,
                        ((hBodyWf.dsubst1_cong hrEq).trans (hBody2.dsubst1 r2)).trans hT2⟩
                  | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | s1Rec C1 b1 l1 x1 =>
      cases u with
      | s1Rec C2 b2 l2 x2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
          cases ok with
          | false => cases h
          | true =>
              cases h
              obtain ⟨hC_ok, hrest⟩ := convAnd_true hok
              obtain ⟨hb_ok, hrest⟩ := convAnd_true hrest
              obtain ⟨hl_ok, hx_ok⟩ := convAnd_true hrest
              obtain ⟨hC1, hb1, hl1, hbd0, hbd1, hx1, hT1⟩ := ht.inv_s1Rec hSig
              obtain ⟨hC2, hb2, hl2, _, _, hx2, hT2⟩ := hu.inv_s1Rec hSig
              have hΓ := hb1.ctxWf
              have hCEq := ihTy hC1 hC2 hC_ok
              have hb2' := HasType.conv hb2 (hCEq.sym.tsubst hΓ (SubValid.single hΓ (.base hΓ)))
              have hl2' := HasType.conv hl2 (hCEq.sym.dshift.tsubst hΓ.dshift (SubValid.single hΓ.dshift (.loop (.var 0) hΓ.dshift)))
              have hxEq := ihTm hx1 hx2 hx_ok
              have hEq2 := (TyEq.tsubst1_cong hΓ hC1 hx1 hxEq).trans ((hCEq.tsubst1 hΓ hx2).trans hT2)
              exact ⟨.s1Rec_cong hC1 hCEq (ihTm hb1 hb2' hb_ok) (ihTm hl1 hl2' hl_ok) hbd0 hbd1 hxEq, hT1, hEq2⟩
      | _ => dsimp only [convNeutStep] at h; cases h
  | suspRec C1 n1 s1 m1 x1 =>
      cases u with
      | suspRec C2 n2 s2 m2 x2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Ts =>
              obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Ts' with
              | susp A0 =>
                  obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
                  cases ok with
                  | false => cases h
                  | true =>
                      cases h
                      obtain ⟨hC_ok, hrest⟩ := convAnd_true hok
                      obtain ⟨hn_ok, hrest⟩ := convAnd_true hrest
                      obtain ⟨hs_ok, hm_ok⟩ := convAnd_true hrest
                      obtain ⟨A1, hA1, hC1, hn1, hs1, hm1, hm01, hm11, hx1, hT1⟩ := ht.inv_suspRec hSig
                      obtain ⟨A2, hA2, hC2, hn2, hs2, hm2, _, _, hx2, hT2⟩ := hu.inv_suspRec hSig
                      obtain ⟨hxEq0, hTs10, hTs20⟩ := ihNeut hx1 hx2 hr
                      obtain ⟨hWhEq, hSuspA0⟩ := whnfTy_sound hSig fuel (hTs10.tyWfs hSig).1 hwh
                      have hA0 := hSuspA0.inv_susp
                      have hxEq := TmEq.conv hxEq0 hWhEq
                      have hSusp1 := hWhEq.sym.trans hTs10
                      have hSusp2 := hWhEq.sym.trans hTs20
                      have hA01 := hSusp1.susp_inj
                      have hA02 := hSusp2.susp_inj
                      have hΓ := hn1.ctxWf
                      have hC1' := hC1.ctxConv1 (.susp hA0) hSusp1
                      have hC2' := hC2.ctxConv1 (.susp hA0) hSusp2
                      have hCEq := ihTy hC1' hC2' hC_ok
                      have hn2' := HasType.conv hn2 (hCEq.tsubst1 hΓ (.north hA0)).sym
                      have hs2' := HasType.conv hs2 (hCEq.tsubst1 hΓ (.south hA0)).sym
                      have hm1' := hm1.ctxConv1 hA0.dshift hA01.dshift
                      have hsub : SubValid S Φ.dshift (.snoc Γ.dshift A0.dshift)
                          (.snoc Γ.dshift (.susp A0.dshift)) TSub.suspMerid := by
                        intro x
                        refine Fin.cases ?_ (fun j => ?_) x
                        · change HasType S Φ.dshift (.snoc Γ.dshift A0.dshift)
                            (.merid (.var 0) (.var 0)) ((Ty.susp A0.dshift).tshift.tsubst TSub.suspMerid)
                          have hrep : (Ty.susp A0.dshift).tshift.tsubst TSub.suspMerid = .susp A0.dshift.tshift := by
                            simp only [Ty.tshift, Ty.tsubst_tren]
                            exact Ty.tsubst_ofRen TRen.shift (.susp A0.dshift)
                          rw [hrep]
                          exact .merid (.var 0) (.var (.snoc hΓ.dshift hA0.dshift) 0)
                        · change HasType S Φ.dshift (.snoc Γ.dshift A0.dshift)
                            (.var j.succ) ((Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid)
                          have hrep : (Γ.dshift.lookup j).tshift.tsubst TSub.suspMerid = (Γ.dshift.lookup j).tshift := by
                            simp only [Ty.tshift, Ty.tsubst_tren]
                            exact Ty.tsubst_ofRen TRen.shift _
                          rw [hrep]
                          exact .var (.snoc hΓ.dshift hA0.dshift) j.succ
                      have hMeridEq : TyEq S Φ.dshift (.snoc Γ.dshift A0.dshift)
                          (C1.dshift.tsubst TSub.suspMerid) (C2.dshift.tsubst TSub.suspMerid) :=
                        hCEq.dshift.tsubst (.snoc hΓ.dshift hA0.dshift) hsub
                      have hm2' := HasType.conv (hm2.ctxConv1 hA0.dshift hA02.dshift) hMeridEq.sym
                      have hm01' := hm01.ctxConv1 hA0 hA01
                      have hm11' := hm11.ctxConv1 hA0 hA01
                      have hx1' := (hxEq.hasTypes hSig).1
                      have hx2' := (hxEq.hasTypes hSig).2
                      have hEq2 := (TyEq.tsubst1_cong hΓ hC1' hx1' hxEq).trans ((hCEq.tsubst1 hΓ hx2').trans hT2)
                      exact ⟨.suspRec_cong hA0 hC1' hCEq (ihTm hn1 hn2' hn_ok) (ihTm hs1 hs2' hs_ok)
                        (ihTm hm1' hm2' hm_ok) hm01' hm11' hxEq, hT1, hEq2⟩
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | coeSusp A1 r1 r1' b1 =>
      cases u with
      | coeSusp A2 r2 r2' b2 =>
          dsimp only [convNeutStep] at h
          cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2')) with
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨hr12, hr12'⟩ := hcond
              obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
              cases ok with
              | false => cases h
              | true =>
                  cases h
                  obtain ⟨hA_ok, hb_ok⟩ := convAnd_true hok
                  obtain ⟨hA1, hb1, hT1⟩ := ht.inv_coeSusp hSig
                  obtain ⟨hA2, hb2, hT2⟩ := hu.inv_coeSusp hSig
                  have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
                  have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
                  have hAEq := ihTy hA1 hA2 hA_ok
                  have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
                    (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
                  have hb2' : HasType S Φ Γ b2 (.susp (A1.dsubst1 r1)) := .conv hb2 (TyEq.susp hA12r).sym
                  have hbEq := ihTm hb1 hb2' hb_ok
                  have hEq2 : TyEq S Φ Γ (.susp (A1.dsubst1 r1')) T2 :=
                    (TyEq.susp ((hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2'))).trans hT2
                  exact ⟨.coeSusp_cong hAEq hr hr' hbEq, hT1, hEq2⟩
      | _ => dsimp only [convNeutStep] at h; cases h
  | truncRec C1 f1 sq1 x1 =>
      cases u with
      | truncRec C2 f2 sq2 x2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Ts =>
              obtain ⟨Ts', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Ts' with
              | trunc A0 =>
                  obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
                  cases ok with
                  | false => cases h
                  | true =>
                      cases h
                      obtain ⟨hC_ok, hrest⟩ := convAnd_true hok
                      obtain ⟨hf_ok, hsq_ok⟩ := convAnd_true hrest
                      obtain ⟨A1, hA1, hC1, hf1, hsq1, hx1, hT1⟩ := ht.inv_truncRec hSig
                      obtain ⟨A2, hA2, hC2, hf2, hsq2, hx2, hT2⟩ := hu.inv_truncRec hSig
                      obtain ⟨hxEq0, hTs10, hTs20⟩ := ihNeut hx1 hx2 hr
                      obtain ⟨hWhEq, hTruncA0⟩ := whnfTy_sound hSig fuel (hTs10.tyWfs hSig).1 hwh
                      have hA0 := hTruncA0.inv_trunc
                      have hxEq := TmEq.conv hxEq0 hWhEq
                      have hTrunc1 := hWhEq.sym.trans hTs10
                      have hTrunc2 := hWhEq.sym.trans hTs20
                      have hA01 := hTrunc1.trunc_inj
                      have hA02 := hTrunc2.trunc_inj
                      have hΓ := hA0.ctxWf
                      have hC1' := hC1.ctxConv1 (.trunc hA0) hTrunc1
                      have hC2' := hC2.ctxConv1 (.trunc hA0) hTrunc2
                      have hCEq := ihTy hC1' hC2' hC_ok
                      have hf1' := hf1.ctxConv1 hA0 hA01
                      have hsub : SubValid S Φ (.snoc Γ A0) (.snoc Γ (.trunc A0)) TSub.inTruncSub := by
                        intro x
                        refine Fin.cases ?_ (fun j => ?_) x
                        · change HasType S Φ (.snoc Γ A0)
                            (.inTrunc (.var 0)) ((Ty.trunc A0).tshift.tsubst TSub.inTruncSub)
                          have hrep : (Ty.trunc A0).tshift.tsubst TSub.inTruncSub = .trunc A0.tshift := by
                            simp only [Ty.tshift, Ty.tsubst_tren]
                            exact Ty.tsubst_ofRen TRen.shift (.trunc A0)
                          rw [hrep]
                          exact .inTrunc (.var (.snoc hΓ hA0) 0)
                        · change HasType S Φ (.snoc Γ A0)
                            (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inTruncSub)
                          have hrep : (Γ.lookup j).tshift.tsubst TSub.inTruncSub = (Γ.lookup j).tshift := by
                            simp only [Ty.tshift, Ty.tsubst_tren]
                            exact Ty.tsubst_ofRen TRen.shift _
                          rw [hrep]
                          exact .var (.snoc hΓ hA0) j.succ
                      have hInEq : TyEq S Φ (.snoc Γ A0)
                          (C1.tsubst TSub.inTruncSub) (C2.tsubst TSub.inTruncSub) :=
                        hCEq.tsubst (.snoc hΓ hA0) hsub
                      have hf2' := HasType.conv (hf2.ctxConv1 hA0 hA02) hInEq.sym
                      have hsq1' : HasType S Φ Γ sq1 (truncSqTy A0 C1) :=
                        .conv hsq1 (truncSqTy_tyEq hA0 hA01 hC1' (.refl hC1')).sym
                      have hsq2' : HasType S Φ Γ sq2 (truncSqTy A0 C1) :=
                        .conv hsq2 (truncSqTy_tyEq hA0 hA02 hC1' hCEq).sym
                      have hx1' := (hxEq.hasTypes hSig).1
                      have hx2' := (hxEq.hasTypes hSig).2
                      have hEq2 := (TyEq.tsubst1_cong hΓ hC1' hx1' hxEq).trans ((hCEq.tsubst1 hΓ hx2').trans hT2)
                      exact ⟨.truncRec_cong hA0 hC1' hCEq (ihTm hf1' hf2' hf_ok)
                        (ihTm hsq1' hsq2' hsq_ok) hxEq, hT1, hEq2⟩
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | coeTrunc A1 r1 r1' b1 =>
      cases u with
      | coeTrunc A2 r2 r2' b2 =>
          dsimp only [convNeutStep] at h
          cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2')) with
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨hr12, hr12'⟩ := hcond
              obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
              cases ok with
              | false => cases h
              | true =>
                  cases h
                  obtain ⟨hA_ok, hb_ok⟩ := convAnd_true hok
                  obtain ⟨hA1, hb1, hT1⟩ := ht.inv_coeTrunc hSig
                  obtain ⟨hA2, hb2, hT2⟩ := hu.inv_coeTrunc hSig
                  have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
                  have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
                  have hAEq := ihTy hA1 hA2 hA_ok
                  have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
                    (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
                  have hb2' : HasType S Φ Γ b2 (.trunc (A1.dsubst1 r1)) := .conv hb2 (TyEq.trunc hA12r).sym
                  have hbEq := ihTm hb1 hb2' hb_ok
                  have hEq2 : TyEq S Φ Γ (.trunc (A1.dsubst1 r1')) T2 :=
                    (TyEq.trunc ((hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2'))).trans hT2
                  exact ⟨.coeTrunc_cong hAEq hr hr' hbEq, hT1, hEq2⟩
      | _ => dsimp only [convNeutStep] at h; cases h
  | idRec A1 a01 C1 d1 e1 =>
      cases u with
      | idRec A2 a02 C2 d2 e2 =>
          dsimp only [convNeutStep] at h
          obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
          cases res with
          | none => cases h
          | some Te =>
              obtain ⟨Te', hwh, h⟩ := CheckOutcome.bind_ok h
              cases Te' with
              | id A0 a0_0 a1 =>
                  obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
                  cases ok with
                  | false => cases h
                  | true =>
                      cases h
                      obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
                      obtain ⟨h0_ok, hrest⟩ := convAnd_true hrest
                      obtain ⟨hC_ok, hd_ok⟩ := convAnd_true hrest
                      obtain ⟨a1_1, hA1, h01, hC1, hd1, he1, hT1⟩ := ht.inv_idRec hSig
                      obtain ⟨a1_2, hA2, h02, hC2, hd2, he2, hT2⟩ := hu.inv_idRec hSig
                      obtain ⟨heEq0, hTe10, hTe20⟩ := ihNeut he1 he2 hr
                      obtain ⟨hWhEq, hId0⟩ := whnfTy_sound hSig fuel (hTe10.tyWfs hSig).1 hwh
                      have hId1 : TyEq S Φ Γ (.id A0 a0_0 a1) (.id A1 a01 a1_1) := hWhEq.sym.trans hTe10
                      have hId2 : TyEq S Φ Γ (.id A0 a0_0 a1) (.id A2 a02 a1_2) := hWhEq.sym.trans hTe20
                      have hA01 : TyEq S Φ Γ A0 A1 := .id_inj_ty hId1
                      have ha1_01 : TmEq S Φ Γ a1 a1_1 A1 := .conv (.id_inj_right hId1) hA01
                      have ha1_02 : TmEq S Φ Γ a1 a1_2 A1 := .conv (.id_inj_right hId2) hA01
                      have ha1_in_A1 : HasType S Φ Γ a1 A1 := .conv hId0.inv_id.2.2 hA01
                      have hId_a1_a11 : TyEq S Φ Γ (.id A1 a01 a1) (.id A1 a01 a1_1) :=
                        .id (.refl hA1) (.refl h01) ha1_01
                      have heEq : TmEq S Φ Γ e1 e2 (.id A1 a01 a1) :=
                        .conv (TmEq.conv heEq0 hTe10) hId_a1_a11.sym
                      have hΓ := hA1.ctxWf
                      have hAEq : TyEq S Φ Γ A1 A2 := ihTy hA1 hA2 hA_ok
                      have h02_in_A1 : HasType S Φ Γ a02 A1 := .conv h02 hAEq.sym
                      have h0Eq : TmEq S Φ Γ a01 a02 A1 := ihTm h01 h02_in_A1 h0_ok
                      have hΓ1_1 : CtxWf S Φ (.snoc Γ A1) := .snoc hΓ hA1
                      have hId1_ty : TyWf S Φ (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0)) :=
                        .id (hA1.tshift hΓ hA1) (h01.tshift hΓ hA1) (.var hΓ1_1 0)
                      have hCtxEq : CtxEq S Φ
                          (.snoc (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0)))
                          (.snoc (.snoc Γ A2) (.id A2.tshift a02.tshift (.var 0))) := by
                        have hA_sh : TyEq S Φ (.snoc Γ A1) A1.tshift A2.tshift := hAEq.tshift hΓ hA1
                        have h0_sh : TmEq S Φ (.snoc Γ A1) a01.tshift a02.tshift A1.tshift := h0Eq.tshift hΓ hA1
                        have hv_sh : TmEq S Φ (.snoc Γ A1) (.var 0) (.var 0) A1.tshift := .refl (.var hΓ1_1 0)
                        exact .snoc (.snoc (CtxEq.refl hΓ) hAEq) (.id hA_sh h0_sh hv_sh)
                      have hC2' : TyWf S Φ (.snoc (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0))) C2 :=
                        hC2.ctxConv (.snoc hΓ1_1 hId1_ty) hCtxEq
                      have hCEq : TyEq S Φ (.snoc (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0))) C1 C2 :=
                        ihTy hC1 hC2' hC_ok
                      have hRefl_eq : TmEq S Φ Γ (.reflId a01) (.reflId a02) (.id A1 a01 a01) :=
                        TmEq.reflId_cong hA1 h01 h0Eq
                      have hCd1 : TyEq S Φ Γ (C1.tsubst2 a01 (.reflId a01)) (C1.tsubst2 a02 (.reflId a02)) :=
                        TyEq.tsubst2_cong hΓ hC1 h01 (by rw [ty_id_motive_tsubst1]; exact HasType.reflId hA1 h01)
                          h0Eq (by rw [ty_id_motive_tsubst1]; exact hRefl_eq)
                      have hRefl2_in_A1 : HasType S Φ Γ (.reflId a02) (.id A1 a01 a02) :=
                        .conv (HasType.reflId hA1 h02_in_A1) (.id (.refl hA1) h0Eq.sym (.refl h02_in_A1))
                      have hCd2 : TyEq S Φ Γ (C1.tsubst2 a02 (.reflId a02)) (C2.tsubst2 a02 (.reflId a02)) :=
                        hCEq.tsubst hΓ (SubValid.pair2 hΓ h02_in_A1 (by rw [ty_id_motive_tsubst1]; exact hRefl2_in_A1))
                      have hd2' : HasType S Φ Γ d2 (C1.tsubst2 a01 (.reflId a01)) :=
                        .conv hd2 (hCd1.trans hCd2).sym
                      have hdEq := ihTm hd1 hd2' hd_ok
                      have he1_a1 : HasType S Φ Γ e1 (.id A1 a01 a1) := (heEq.hasTypes hSig).1
                      have he2_a1 : HasType S Φ Γ e2 (.id A1 a01 a1) := (heEq.hasTypes hSig).2
                      have ha1_2_in_A1 : HasType S Φ Γ a1_2 A1 := .conv (he2.tyWf hSig).inv_id.2.2 hAEq.sym
                      have hEq1 : TyEq S Φ Γ (C1.tsubst2 a1 e1) T1 :=
                        (TyEq.tsubst2_cong hΓ hC1 ha1_in_A1 (by rw [ty_id_motive_tsubst1]; exact he1_a1)
                          ha1_01 (by rw [ty_id_motive_tsubst1]; exact .refl he1_a1)).trans hT1
                      have hEq2 : TyEq S Φ Γ (C1.tsubst2 a1 e1) T2 :=
                        ((TyEq.tsubst2_cong hΓ hC1 ha1_in_A1 (by rw [ty_id_motive_tsubst1]; exact he1_a1)
                          ha1_02 (by rw [ty_id_motive_tsubst1]; exact heEq)).trans
                          (hCEq.tsubst hΓ (SubValid.pair2 hΓ ha1_2_in_A1
                            (by rw [ty_id_motive_tsubst1]; exact .conv he2_a1 (.id (.refl hA1) (.refl h01) ha1_02))))).trans hT2
                      exact ⟨.idRec_cong hA1 hAEq h01 h0Eq hC1 hCEq hdEq heEq, hEq1, hEq2⟩
              | _ => cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | coeId A1 a01 a11 r1 r1' b1 =>
      cases u with
      | coeId A2 a02 a12 r2 r2' b2 =>
          dsimp only [convNeutStep] at h
          cases hcond : (entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2')) with
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨hr12, hr12'⟩ := hcond
              obtain ⟨ok, hok, h⟩ := CheckOutcome.bind_ok h
              cases ok with
              | false => cases h
              | true =>
                  cases h
                  obtain ⟨hA_ok, hrest⟩ := convAnd_true hok
                  obtain ⟨h0_ok, hrest⟩ := convAnd_true hrest
                  obtain ⟨h1_ok, hb_ok⟩ := convAnd_true hrest
                  obtain ⟨hA1, h01, h11, hb1, hT1⟩ := ht.inv_coeId hSig
                  obtain ⟨hA2, h02, h12, hb2, hT2⟩ := hu.inv_coeId hSig
                  have hr := entailsDec_sound Φ (.ceq r1 r2) hr12
                  have hr' := entailsDec_sound Φ (.ceq r1' r2') hr12'
                  have hAEq := ihTy hA1 hA2 hA_ok
                  have h0Eq := ihTm h01 (.conv h02 hAEq.sym) h0_ok
                  have h1Eq := ihTm h11 (.conv h12 hAEq.sym) h1_ok
                  have hA12r : TyEq S Φ Γ (A1.dsubst1 r1) (A2.dsubst1 r2) :=
                    (hA1.dsubst1_cong hr).trans (hAEq.dsubst1 r2)
                  have h012r : TmEq S Φ Γ (a01.dsubst1 r1) (a02.dsubst1 r2) (A1.dsubst1 r1) :=
                    (h01.dsubst1_cong hr).trans (.conv (h0Eq.dsubst1 r2) (hA1.dsubst1_cong hr).sym)
                  have h112r : TmEq S Φ Γ (a11.dsubst1 r1) (a12.dsubst1 r2) (A1.dsubst1 r1) :=
                    (h11.dsubst1_cong hr).trans (.conv (h1Eq.dsubst1 r2) (hA1.dsubst1_cong hr).sym)
                  have hb2' : HasType S Φ Γ b2 (.id (A1.dsubst1 r1) (a01.dsubst1 r1) (a11.dsubst1 r1)) :=
                    .conv hb2 (TyEq.id hA12r h012r h112r).sym
                  have hbEq := ihTm hb1 hb2' hb_ok
                  have hA12r' : TyEq S Φ Γ (A1.dsubst1 r1') (A2.dsubst1 r2') :=
                    (hA1.dsubst1_cong hr').trans (hAEq.dsubst1 r2')
                  have h012r' : TmEq S Φ Γ (a01.dsubst1 r1') (a02.dsubst1 r2') (A1.dsubst1 r1') :=
                    (h01.dsubst1_cong hr').trans (.conv (h0Eq.dsubst1 r2') (hA1.dsubst1_cong hr').sym)
                  have h112r' : TmEq S Φ Γ (a11.dsubst1 r1') (a12.dsubst1 r2') (A1.dsubst1 r1') :=
                    (h11.dsubst1_cong hr').trans (.conv (h1Eq.dsubst1 r2') (hA1.dsubst1_cong hr').sym)
                  have hEq2 : TyEq S Φ Γ (.id (A1.dsubst1 r1') (a01.dsubst1 r1') (a11.dsubst1 r1')) T2 :=
                    (TyEq.id hA12r' h012r' h112r').trans hT2
                  exact ⟨.coeId_cong hAEq h0Eq h1Eq hr hr' hbEq, hT1, hEq2⟩
      | _ => dsimp only [convNeutStep] at h; cases h
  | com A1 r1 r1' φ1 t1 b1 =>
      cases u with
      | com A2 r2 r2' φ2 t2 b2 =>
          dsimp only [convNeutStep] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | fhcom A1 r1 r1' φ1 t1 b1 =>
      cases u with
      | fhcom A2 r2 r2' φ2 t2 b2 =>
          dsimp only [convNeutStep] at h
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
      | _ => dsimp only [convNeutStep] at h; cases h
  | unglue φ1 e1 B1 g1 =>
      cases u with
      | unglue φ2 e2 B2 g2 =>
          dsimp only [convNeutStep] at h
          split at h
          · next hmatch =>
              rcases hmatch with ⟨rfl, rfl, rfl⟩
              obtain ⟨res, hr, h⟩ := CheckOutcome.bind_ok h
              cases res with
              | none => cases h
              | some Tg =>
                  cases h
                  obtain ⟨U1, hU1, hB1, he1, hg1, hT1⟩ := ht.inv_unglue hSig
                  obtain ⟨U2, _, _, _, hg2, hT2⟩ := hu.inv_unglue hSig
                  obtain ⟨hgEq, hTg1, _⟩ := ihNeut hg1 hg2 hr
                  exact ⟨.unglue_cong (CofEq.refl Φ φ1) hU1 (.refl hB1) (.refl he1) (.conv hgEq hTg1),
                    hT1, hT2⟩
          · cases h
      | _ => dsimp only [convNeutStep] at h; cases h
  | tt | true | false | zero | succ _ | inl _ | inr _ | lam _ _ | pair _ _ | plam _
  | abort | split _ _ _ _ | ann _ _
  | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
  | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _ | lift _ | glueTm _ _ _ _ _ _
  | nil | cons _ _ | cList _ | base | loop _ | cS1 _
  | north | south | merid _ _ | cSusp _ | inTrunc _ | squash _ _ _ | cTrunc _
  | idIn _ _ | cId _ _ _ =>
      dsimp only [convNeutStep] at h; cases h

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
      ⟨convTyStep_sound hSig fuel ihTy ihTm ihNeut,
       convTmStep_sound hSig fuel ihTm ihNeut,
       convNeutStep_sound hSig fuel ihTy ihTm ihNeut⟩

theorem convTy_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Φ Γ A) (hB : TyWf S Φ Γ B)
    (h : convTy fuel S Φ Γ A B = .ok true) : TyEq S Φ Γ A B :=
  (conv_sound_all hSig fuel).1 hA hB h

theorem convTm_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (ht : HasType S Φ Γ t A) (hu : HasType S Φ Γ u A)
    (h : convTm fuel S Φ Γ t u A = .ok true) : TmEq S Φ Γ t u A :=
  (conv_sound_all hSig fuel).2.1 ht hu h

/-! ## Fuel Monotonicity & Fast Syntactic Reflexivity -/

theorem convTy_refl (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : convTy (fuel + 1) S Φ Γ A A = .ok true := by
  simp [convTy, convAll, convTyStep]

theorem convTm_refl (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (A : Ty d n) : convTm (fuel + 1) S Φ Γ t t A = .ok true := by
  simp [convTm, convAll, convTmStep]

/-- Predicate characterizing terms whose head is unaffected by `stripLazyHead`. -/
def noLazyHead {d n : Nat} : Tm d n → Bool
  | .ann _ _ | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .app _ _ | .fst _ | .snd _ | .papp _ _ => false
  | _ => true

private theorem noLazyHead_dsubst {d' d n : Nat} (θ : DSub d' d) :
    ∀ {t : Tm d n}, noLazyHead t = true → noLazyHead (t.dsubst θ) = true
  | .ann _ _, h | .com _ _ _ _ _ _, h | .fhcom _ _ _ _ _ _, h
  | .app _ _, h | .fst _, h | .snd _, h | .papp _ _, h => by cases h
  | .var _, _ | .const _ _, _ | .emptyRec _ _, _ | .tt, _ | .true, _ | .false, _
  | .boolRec _ _ _ _, _ | .zero, _ | .succ _, _ | .natRec _ _ _ _, _
  | .inl _, _ | .inr _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .pair _ _, _
  | .plam _, _ | .abort, _ | .split _ _ _ _, _
  | .cEmpty _, _ | .cUnit _, _ | .cBool _, _ | .cNat _, _ | .cU _ _, _
  | .cSum _ _, _ | .cPi _ _, _ | .cSigma _ _, _ | .cPathP _ _ _, _ | .cGlue _ _ _ _, _
  | .lift _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _
  | .nil, _ | .cons _ _, _ | .listRec _ _ _ _, _ | .cList _, _
  | .base, _ | .loop _, _ | .s1Rec _ _ _ _, _ | .cS1 _, _
  | .north, _ | .south, _ | .merid _ _, _ | .suspRec _ _ _ _ _, _ | .coeSusp _ _ _ _, _ | .cSusp _, _
  | .inTrunc _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _ | .coeTrunc _ _ _ _, _ | .cTrunc _, _
  | .idIn _ _, _ | .idRec _ _ _ _ _, _ | .coeId _ _ _ _ _ _, _ | .cId _ _ _, _ => rfl

private theorem stripLazyHead_eq_self {d n : Nat} (Φ : FaceCtx d) :
    ∀ {t : Tm d n}, noLazyHead t = true → stripLazyHead Φ t = t
  | .ann _ _, h | .com _ _ _ _ _ _, h | .fhcom _ _ _ _ _ _, h
  | .app _ _, h | .fst _, h | .snd _, h | .papp _ _, h => by cases h
  | .var _, _ | .const _ _, _ | .emptyRec _ _, _ | .tt, _ | .true, _ | .false, _
  | .boolRec _ _ _ _, _ | .zero, _ | .succ _, _ | .natRec _ _ _ _, _
  | .inl _, _ | .inr _, _ | .sumRec _ _ _ _, _ | .lam _ _, _ | .pair _ _, _
  | .plam _, _ | .abort, _ | .split _ _ _ _, _
  | .cEmpty _, _ | .cUnit _, _ | .cBool _, _ | .cNat _, _ | .cU _ _, _
  | .cSum _ _, _ | .cPi _ _, _ | .cSigma _ _, _ | .cPathP _ _ _, _ | .cGlue _ _ _ _, _
  | .lift _, _ | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _
  | .nil, _ | .cons _ _, _ | .listRec _ _ _ _, _ | .cList _, _
  | .base, _ | .loop _, _ | .s1Rec _ _ _ _, _ | .cS1 _, _
  | .north, _ | .south, _ | .merid _ _, _ | .suspRec _ _ _ _ _, _ | .coeSusp _ _ _ _, _ | .cSusp _, _
  | .inTrunc _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _ | .coeTrunc _ _ _ _, _ | .cTrunc _, _
  | .idIn _ _, _ | .idRec _ _ _ _ _, _ | .coeId _ _ _ _ _ _, _ | .cId _ _ _, _ => rfl

private theorem convBranches_ok_true {α : Type} {f : α → CheckOutcome Bool}
    (hf : ∀ x, f x = .ok true) : ∀ xs : List α, convBranches xs f = .ok true
  | [] => rfl
  | x :: xs => by
      simp only [convBranches, hf x]
      exact convBranches_ok_true hf xs

theorem convTm_cbot (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : convTm (fuel + 1) S (.cbot :: Φ) Γ t u A = .ok true := by
  simp only [convTm, convAll, convTmStep]
  split
  · rfl
  · simp only [List.isEmpty, List.map_cons, cofNf, choices, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    induction choices (List.map cofNf Φ) with
    | nil => rfl
    | cons _ _ ih =>
        simp only [List.map_cons, convBranches]
        exact ih

private theorem dsubst_const_path_app {d' d n : Nat} (a0 : Tm d n) (θ : DSub d' (d + 1)) :
    ((a0.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift θ)).dsubst1 (θ 0) =
      a0.dshift.dsubst θ := by
  simp only [Tm.dshift, Tm.dsubst1, Tm.dsubst_comp]
  congr 1; funext j
  simp only [DSub.comp, DSub.shift, DSub.lift, DSub.single, Dim.subst, Fin.cases_succ]
  cases θ j.succ <;> rfl

theorem convTm_papp_plam_const (S : Sig) {d n : Nat} (Φ : FaceCtx (d + 1)) (Γ : Ctx (d + 1) n)
    {a0 : Tm d n} (hn : noLazyHead a0 = true) (A : Ty (d + 1) n) :
    convTm 2 S Φ Γ (.papp (Tm.plam a0.dshift).dshift (.var 0)) a0.dshift A = .ok true := by
  have hdirect : ∀ {d' : Nat} (Γ' : Ctx d' n) (θ : DSub d' (d + 1)) (A' : Ty d' n),
      convTmDirect 0 S (convAll 0 S).tm (convAll 0 S).neut [] Γ'
        ((Tm.papp (Tm.plam a0.dshift).dshift (.var 0)).dsubst θ)
        (a0.dshift.dsubst θ) A' = .ok true := by
    intro d' Γ' θ A'
    have h1 : stripLazyHead [] ((Tm.papp (Tm.plam a0.dshift).dshift (.var 0)).dsubst θ) =
        a0.dshift.dsubst θ := by
      change (((a0.dshift.dsubst (DSub.lift DSub.shift)).dsubst (DSub.lift θ)).dsubst1 (θ 0)) = _
      exact dsubst_const_path_app a0 θ
    have h2 : stripLazyHead [] (a0.dshift.dsubst θ) = a0.dshift.dsubst θ :=
      stripLazyHead_eq_self [] (noLazyHead_dsubst θ (noLazyHead_dsubst DSub.shift hn))
    simp only [convTmDirect, h1, h2, ite_true]
  simp only [convTm, convAll, convTmStep]
  split
  · rfl
  · split
    · next hemp =>
        cases Φ with
        | nil =>
            have h1 : stripLazyHead [] (.papp (Tm.plam a0.dshift).dshift (.var 0)) = a0.dshift := by
              have h := dsubst_const_path_app a0 DSub.id
              simp only [DSub.lift_id, Tm.dsubst_id] at h
              exact h
            have h2 : stripLazyHead [] a0.dshift = a0.dshift :=
              stripLazyHead_eq_self [] (noLazyHead_dsubst DSub.shift hn)
            simp only [convTmDirect, h1, h2, ite_true]
        | cons _ _ => cases hemp
    · refine convBranches_ok_true (fun C => ?_) _
      cases hsol : cofSolve DSub.id C with
      | none => rfl
      | some θ =>
          dsimp only
          split
          · rfl
          · exact hdirect (Γ.dsubst θ) θ (A.dsubst θ)

private theorem convAnd_mono {a₁ a₂ b₁ b₂ : CheckOutcome Bool}
    (ha : OutcomeLe a₁ a₂) (hb : OutcomeLe b₁ b₂) :
    OutcomeLe (convAnd a₁ fun _ => b₁) (convAnd a₂ fun _ => b₂) := by
  refine ha.bind fun ok => ?_
  cases ok
  · exact .refl _
  · exact hb

private theorem convBranches_mono {α : Type} {f₁ f₂ : α → CheckOutcome Bool}
    (hf : ∀ x, OutcomeLe (f₁ x) (f₂ x)) :
    ∀ xs : List α, OutcomeLe (convBranches xs f₁) (convBranches xs f₂)
  | [] => .refl _
  | x :: xs => convAnd_mono (hf x) (convBranches_mono hf xs)

private theorem convNeutBool_mono {c₁ c₂ : ConvNeutFn}
    (hc : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (c₁ Φ Γ t u) (c₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeutBool c₁ Φ Γ t u) (convNeutBool c₂ Φ Γ t u) := by
  refine (hc Φ Γ t u).bind fun res => ?_
  cases res <;> exact .refl _

private theorem inferCodeLvl_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) :
    ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      OutcomeLe (inferCodeLvl f₁ S Φ Γ t) (inferCodeLvl f₂ S Φ Γ t)
  | _, _, _, _, .cEmpty _ | _, _, _, _, .cUnit _ | _, _, _, _, .cBool _
  | _, _, _, _, .cNat _ | _, _, _, _, .cU _ _ | _, _, _, _, .cS1 _ => .refl _
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvl_mono hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_mono hle S Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPi a b =>
      (inferCodeLvl_mono hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a)) b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cSigma a b =>
      (inferCodeLvl_mono hle S Φ Γ a).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a)) b).bind fun _ => .refl _
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvl_mono hle S Φ.dshift Γ.dshift a
  | _, _, Φ, Γ, .cGlue φ t _ b =>
      (inferCodeLvl_mono hle S (φ :: Φ) Γ t).bind fun
        | none => .refl _
        | some _ => (inferCodeLvl_mono hle S Φ Γ b).bind fun _ => .refl _
  | _, _, Φ, Γ, .lift a => (inferCodeLvl_mono hle S Φ Γ a).map _
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cSusp a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvl_mono hle S Φ Γ a
  | _, _, Φ, Γ, .var _ | _, _, Φ, Γ, .const _ _ | _, _, Φ, Γ, .emptyRec _ _
  | _, _, Φ, Γ, .tt | _, _, Φ, Γ, .true | _, _, Φ, Γ, .false | _, _, Φ, Γ, .boolRec _ _ _ _
  | _, _, Φ, Γ, .zero | _, _, Φ, Γ, .succ _ | _, _, Φ, Γ, .natRec _ _ _ _
  | _, _, Φ, Γ, .inl _ | _, _, Φ, Γ, .inr _ | _, _, Φ, Γ, .sumRec _ _ _ _
  | _, _, Φ, Γ, .lam _ _ | _, _, Φ, Γ, .app _ _ | _, _, Φ, Γ, .pair _ _
  | _, _, Φ, Γ, .fst _ | _, _, Φ, Γ, .snd _ | _, _, Φ, Γ, .plam _ | _, _, Φ, Γ, .papp _ _
  | _, _, Φ, Γ, .abort | _, _, Φ, Γ, .split _ _ _ _ | _, _, Φ, Γ, .com _ _ _ _ _ _
  | _, _, Φ, Γ, .fhcom _ _ _ _ _ _ | _, _, Φ, Γ, .ann _ _ | _, _, Φ, Γ, .glueTm _ _ _ _ _ _
  | _, _, Φ, Γ, .unglue _ _ _ _ | _, _, Φ, Γ, .nil | _, _, Φ, Γ, .cons _ _
  | _, _, Φ, Γ, .listRec _ _ _ _ | _, _, Φ, Γ, .base | _, _, Φ, Γ, .loop _
  | _, _, Φ, Γ, .s1Rec _ _ _ _ | _, _, Φ, Γ, .north | _, _, Φ, Γ, .south
  | _, _, Φ, Γ, .merid _ _ | _, _, Φ, Γ, .suspRec _ _ _ _ _ | _, _, Φ, Γ, .coeSusp _ _ _ _
  | _, _, Φ, Γ, .inTrunc _ | _, _, Φ, Γ, .squash _ _ _ | _, _, Φ, Γ, .truncRec _ _ _ _
  | _, _, Φ, Γ, .coeTrunc _ _ _ _
  | _, _, Φ, Γ, .idIn _ _ | _, _, Φ, Γ, .idRec _ _ _ _ _ | _, _, Φ, Γ, .coeId _ _ _ _ _ _ =>
      (synthNeutralTyWith_mono (fun A => whnfTy_mono hle S Φ Γ A) S Γ _).bind fun
        | none => .refl _
        | some T => (whnfTy_mono hle S Φ Γ T).bind fun _ => .refl _

private theorem convTmCanonCore_u_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (l : Lvl) :
    OutcomeLe (convTmCanonCore f₁ S ctm₁ cneut₁ Φ Γ t u (.u l))
      (convTmCanonCore f₂ S ctm₂ cneut₂ Φ Γ t u (.u l)) := by
  have hnb : ∀ {t' u' : Tm d n},
      OutcomeLe (convNeutBool cneut₁ Φ Γ t' u') (convNeutBool cneut₂ Φ Γ t' u') :=
    fun {_ _} => convNeutBool_mono hNeut Φ Γ _ _
  dsimp only [convTmCanonCore]
  split
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_mono hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_mono hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_mono hle S Φ Γ b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_mono hle S Φ Γ b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ Γ b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_mono hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_mono hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a1)) b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a2)) b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 b1 =>
      split
      · next a2 b2 =>
          refine (inferCodeLvl_mono hle S Φ Γ a1).bind fun
            | none => hnb
            | some k1 => (inferCodeLvl_mono hle S Φ Γ a2).bind fun
                | none => hnb
                | some k1' => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a1)) b1).bind fun
                    | none => hnb
                    | some k2 => (inferCodeLvl_mono hle S Φ (.snoc Γ (.el a2)) b2).bind fun
                        | none => hnb
                        | some k2' =>
                            .ite (convAnd_mono (hTm Φ Γ a1 a2 (.u k1)) (hTm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2))) (.refl _)
      · exact hnb
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact convAnd_mono (hTm Φ.dshift Γ.dshift a1 a2 (.u l))
            (convAnd_mono (hTm Φ Γ u0 u1 (.el (a1.dsubst1 .zero)))
              (hTm Φ Γ v0 v1 (.el (a1.dsubst1 .one))))
      · exact hnb
  · next φ1 t1 e1 b1 =>
      split
      · next φ2 t2 e2 b2 =>
          exact .ite
            (convAnd_mono (hTm (φ1 :: Φ) Γ t1 t2 (.u l))
              (convAnd_mono (hTm Φ Γ b1 b2 (.u l))
                (hTm (φ1 :: Φ) Γ e1 e2 (equivTy (.el t1) (.el b1)))))
            (.refl _)
      · exact hnb
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · split <;> first | exact .refl _ | exact hnb
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · next a1 =>
      split
      · next a2 => exact hTm Φ Γ a1 a2 (.u l)
      · exact hnb
  · next a1 u0 v0 =>
      split
      · next a2 u1 v1 =>
          exact convAnd_mono (hTm Φ Γ a1 a2 (.u l))
            (convAnd_mono (hTm Φ Γ u0 u1 (.el a1)) (hTm Φ Γ v0 v1 (.el a1)))
      · exact hnb
  · next a1 =>
      split
      · next a2 =>
          cases l with
          | succ k => exact hTm Φ Γ a1 a2 (.u k)
          | zero | lmax _ _ | lvar _ =>
              refine (inferCodeLvl_mono hle S Φ Γ a1).bind fun
                | none => hnb
                | some k1 => (inferCodeLvl_mono hle S Φ Γ a2).bind fun
                    | none => hnb
                    | some k2 => .ite (hTm Φ Γ a1 a2 (.u k1)) (.refl _)
      · exact hnb
  · exact hnb

private theorem convTmCanonCore_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTmCanonCore f₁ S ctm₁ cneut₁ Φ Γ t u A) (convTmCanonCore f₂ S ctm₂ cneut₂ Φ Γ t u A) := by
  have hnb : ∀ {t' u' : Tm d n},
      OutcomeLe (convNeutBool cneut₁ Φ Γ t' u') (convNeutBool cneut₂ Φ Γ t' u') :=
    fun {_ _} => convNeutBool_mono hNeut Φ Γ _ _
  cases A with
  | bool =>
      cases t with
      | true | false => cases u <;> first | exact .refl _ | exact hnb
      | _ => exact hnb
  | nat =>
      cases t with
      | zero => cases u <;> first | exact .refl _ | exact hnb
      | succ k1 =>
          cases u with
          | succ k2 => exact hTm Φ Γ k1 k2 .nat
          | _ => exact hnb
      | _ => exact hnb
  | sum A1 A2 =>
      cases t with
      | inl a1 =>
          cases u with
          | inl a2 => exact hTm Φ Γ a1 a2 A1
          | _ => exact hnb
      | inr b1 =>
          cases u with
          | inr b2 => exact hTm Φ Γ b1 b2 A2
          | _ => exact hnb
      | _ => exact hnb
  | list A1 =>
      cases t with
      | nil => cases u <;> first | exact .refl _ | exact hnb
      | cons h1 t1 =>
          cases u with
          | cons h2 t2 => exact convAnd_mono (hTm Φ Γ h1 h2 A1) (hTm Φ Γ t1 t2 (.list A1))
          | _ => exact hnb
      | _ => exact hnb
  | s1 =>
      cases t with
      | base | loop _ => cases u <;> first | exact .refl _ | exact hnb
      | _ => exact hnb
  | susp A1 =>
      cases t with
      | north | south => cases u <;> first | exact .refl _ | exact hnb
      | merid a1 r1 =>
          cases u with
          | merid a2 r2 =>
              dsimp only [convTmCanonCore]
              exact .ite (hTm Φ Γ a1 a2 A1) (.refl _)
          | _ => exact hnb
      | _ => exact hnb
  | trunc A1 =>
      cases t with
      | inTrunc a1 =>
          cases u with
          | inTrunc a2 => exact hTm Φ Γ a1 a2 A1
          | _ => exact hnb
      | squash x1 y1 r1 =>
          cases u with
          | squash x2 y2 r2 =>
              dsimp only [convTmCanonCore]
              exact .ite (convAnd_mono (hTm Φ Γ x1 x2 (.trunc A1)) (hTm Φ Γ y1 y2 (.trunc A1))) (.refl _)
          | _ => exact hnb
      | _ => exact hnb
  | id A1 a0 a1 =>
      cases t with
      | idIn φ1 p1 =>
          cases u with
          | idIn φ2 p2 =>
              dsimp only [convTmCanonCore]
              exact .ite (hTm Φ Γ p1 p2 (.pathP A1.dshift a0 a1)) (.refl _)
          | _ => exact hnb
      | _ => exact hnb
  | u l => exact convTmCanonCore_u_mono hle S hTm hNeut Φ Γ t u l
  | _ => exact hnb

private theorem convTmCanon_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTmCanon f₁ S ctm₁ cneut₁ Φ Γ t u A) (convTmCanon f₂ S ctm₂ cneut₂ Φ Γ t u A) := by
  simp only [convTmCanon]
  refine .ite (.refl _) ?_
  have hRhs : ∀ x : Tm d n,
      OutcomeLe
        (match u with
         | .split φ2 t2 ψ2 u2 =>
             convAnd (ctm₁ (φ2 :: Φ) Γ x t2 A) fun _ => ctm₁ (ψ2 :: Φ) Γ x u2 A
         | _ => convTmCanonCore f₁ S ctm₁ cneut₁ Φ Γ x u A)
        (match u with
         | .split φ2 t2 ψ2 u2 =>
             convAnd (ctm₂ (φ2 :: Φ) Γ x t2 A) fun _ => ctm₂ (ψ2 :: Φ) Γ x u2 A
         | _ => convTmCanonCore f₂ S ctm₂ cneut₂ Φ Γ x u A) := fun x => by
    cases u with
    | split φ2 t2 ψ2 u2 =>
        exact convAnd_mono (hTm (φ2 :: Φ) Γ x t2 A) (hTm (ψ2 :: Φ) Γ x u2 A)
    | _ => exact convTmCanonCore_mono hle S hTm hNeut Φ Γ x _ A
  cases t with
  | split φ1 t1 ψ1 u1 =>
      exact convAnd_mono (hTm (φ1 :: Φ) Γ t1 u A) (hTm (ψ1 :: Φ) Γ u1 u A)
  | _ => exact hRhs _

private theorem convTyFastEl_mono {c₁ c₂ : ConvNeutFn}
    (hc : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (c₁ Φ Γ t u) (c₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTyFastEl c₁ Φ Γ A B) (convTyFastEl c₂ Φ Γ A B) := by
  cases A with
  | el a1 =>
      cases B with
      | el a2 =>
          simp only [convTyFastEl]
          exact .ite (.refl _) (.ite (convNeutBool_mono hc Φ Γ _ _) (.refl _))
      | _ => exact .refl _
  | _ => exact .refl _

private theorem convTmFastNeut_mono {c₁ c₂ : ConvNeutFn}
    (hc : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (c₁ Φ Γ t u) (c₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convTmFastNeut c₁ Φ Γ t u) (convTmFastNeut c₂ Φ Γ t u) := by
  simp only [convTmFastNeut]
  exact .ite (convNeutBool_mono hc Φ Γ t u) (.refl _)

private theorem convTyDirect_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {cty₁ cty₂ : ConvTyFn} {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (cty₁ Φ Γ A B) (cty₂ Φ Γ A B))
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTyDirect f₁ S cty₁ ctm₁ cneut₁ Φ Γ A B)
      (convTyDirect f₂ S cty₂ ctm₂ cneut₂ Φ Γ A B) := by
  simp only [convTyDirect]
  refine (convTyFastEl_mono hNeut Φ Γ A B).bind fun okFast => ?_
  refine .ite (.refl _) ?_
  refine (whnfTy_mono hle S Φ Γ A).bind fun A' => ?_
  refine (whnfTy_mono hle S Φ Γ B).bind fun B' => ?_
  refine .ite (.refl _) ?_
  cases A' with
  | sum A1 B1 =>
      cases B' with
      | sum A2 B2 => exact convAnd_mono (hTy Φ Γ A1 A2) (hTy Φ Γ B1 B2)
      | _ => exact .refl _
  | list A1 =>
      cases B' with
      | list A2 => exact hTy Φ Γ A1 A2
      | _ => exact .refl _
  | susp A1 =>
      cases B' with
      | susp A2 => exact hTy Φ Γ A1 A2
      | _ => exact .refl _
  | trunc A1 =>
      cases B' with
      | trunc A2 => exact hTy Φ Γ A1 A2
      | _ => exact .refl _
  | id A1 a0 b0 =>
      cases B' with
      | id A2 a1 b1 =>
          exact convAnd_mono (hTy Φ Γ A1 A2)
            (convAnd_mono (hTm Φ Γ a0 a1 A1) (hTm Φ Γ b0 b1 A1))
      | _ => exact .refl _
  | pi A1 B1 =>
      cases B' with
      | pi A2 B2 => exact convAnd_mono (hTy Φ Γ A1 A2) (hTy Φ (.snoc Γ A1) B1 B2)
      | _ => exact .refl _
  | sigma A1 B1 =>
      cases B' with
      | sigma A2 B2 => exact convAnd_mono (hTy Φ Γ A1 A2) (hTy Φ (.snoc Γ A1) B1 B2)
      | _ => exact .refl _
  | pathP A1 a0 b0 =>
      cases B' with
      | pathP A2 a1 b1 =>
          exact convAnd_mono (hTy Φ.dshift Γ.dshift A1 A2)
            (convAnd_mono (hTm Φ Γ a0 a1 (A1.dsubst1 .zero)) (hTm Φ Γ b0 b1 (A1.dsubst1 .one)))
      | _ => exact .refl _
  | glue φ1 T1 e1 B1 =>
      cases B' with
      | glue φ2 T2 e2 B2 =>
          exact .ite
            (convAnd_mono (hTy (φ1 :: Φ) Γ T1 T2)
              (convAnd_mono (hTy Φ Γ B1 B2) (hTm (φ1 :: Φ) Γ e1 e2 (equivTy T1 B1))))
            (.refl _)
      | _ => exact .refl _
  | el a1 =>
      cases B' with
      | el a2 =>
          have hRhs : ∀ x : Tm d n,
              OutcomeLe
                (match a2 with
                 | .split φ2 t2 ψ2 u2 =>
                     convAnd (cty₁ (φ2 :: Φ) Γ (.el x) (.el t2)) fun _ =>
                       cty₁ (ψ2 :: Φ) Γ (.el x) (.el u2)
                 | _ => convNeutBool cneut₁ Φ Γ x a2)
                (match a2 with
                 | .split φ2 t2 ψ2 u2 =>
                     convAnd (cty₂ (φ2 :: Φ) Γ (.el x) (.el t2)) fun _ =>
                       cty₂ (ψ2 :: Φ) Γ (.el x) (.el u2)
                 | _ => convNeutBool cneut₂ Φ Γ x a2) := fun x => by
            cases a2 with
            | split φ2 t2 ψ2 u2 =>
                exact convAnd_mono (hTy (φ2 :: Φ) Γ (.el x) (.el t2)) (hTy (ψ2 :: Φ) Γ (.el x) (.el u2))
            | _ => exact convNeutBool_mono hNeut Φ Γ x _
          cases a1 with
          | split φ1 t1 ψ1 u1 =>
              exact convAnd_mono (hTy (φ1 :: Φ) Γ (.el t1) (.el a2)) (hTy (ψ1 :: Φ) Γ (.el u1) (.el a2))
          | _ => exact hRhs _
      | _ => exact .refl _
  | u l1 =>
      cases B' with
      | u _ => exact .refl _
      | _ => exact .refl _
  | empty | unit | bool | nat | s1 => exact .refl _

private theorem convNeutStep_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig)
    {cty₁ cty₂ : ConvTyFn} {ctm₁ ctm₂ : ConvTmFn} {cneut₁ cneut₂ : ConvNeutFn}
    (hTy : ∀ {d n} Φ Γ (A B : Ty d n), OutcomeLe (cty₁ Φ Γ A B) (cty₂ Φ Γ A B))
    (hTm : ∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n), OutcomeLe (ctm₁ Φ Γ t u A) (ctm₂ Φ Γ t u A))
    (hNeut : ∀ {d n} Φ Γ (t u : Tm d n), OutcomeLe (cneut₁ Φ Γ t u) (cneut₂ Φ Γ t u))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeutStep f₁ S cty₁ ctm₁ cneut₁ Φ Γ t u)
      (convNeutStep f₂ S cty₂ ctm₂ cneut₂ Φ Γ t u) := by
  dsimp only [convNeutStep]
  cases t with
  | var _ | const _ _ => cases u <;> exact .refl _
  | app f1 u1 =>
      cases u with
      | app f2 u2 =>
          refine (hNeut Φ Γ f1 f2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Tf =>
              refine (whnfTy_mono hle S Φ Γ Tf).bind fun Tf' => ?_
              cases Tf' with
              | pi Dom Cod => exact (hTm Φ Γ u1 u2 Dom).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | fst p1 =>
      cases u with
      | fst p2 =>
          refine (hNeut Φ Γ p1 p2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Tp => exact (whnfTy_mono hle S Φ Γ Tp).bind fun _ => .refl _
      | _ => exact .refl _
  | snd p1 =>
      cases u with
      | snd p2 =>
          refine (hNeut Φ Γ p1 p2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Tp => exact (whnfTy_mono hle S Φ Γ Tp).bind fun _ => .refl _
      | _ => exact .refl _
  | papp p1 r1 =>
      cases u with
      | papp p2 r2 =>
          refine .ite ?_ (.refl _)
          refine (hNeut Φ Γ p1 p2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Tp => exact (whnfTy_mono hle S Φ Γ Tp).bind fun _ => .refl _
      | _ => exact .refl _
  | emptyRec C1 t1 =>
      cases u with
      | emptyRec C2 t2 =>
          exact (convAnd_mono (hTy Φ (.snoc Γ .empty) C1 C2) (hTm Φ Γ t1 t2 .empty)).bind fun _ => .refl _
      | _ => exact .refl _
  | boolRec C1 t1 u0 v0 =>
      cases u with
      | boolRec C2 t2 u1 v1 =>
          exact (convAnd_mono (hTy Φ (.snoc Γ .bool) C1 C2)
            (convAnd_mono (hTm Φ Γ t1 t2 .bool)
              (convAnd_mono (hTm Φ Γ u0 u1 (C1.tsubst1 .true))
                (hTm Φ Γ v0 v1 (C1.tsubst1 .false))))).bind fun _ => .refl _
      | _ => exact .refl _
  | natRec C1 z1 s1 t1 =>
      cases u with
      | natRec C2 z2 s2 t2 =>
          exact (convAnd_mono (hTy Φ (.snoc Γ .nat) C1 C2)
            (convAnd_mono (hTm Φ Γ z1 z2 (C1.tsubst1 .zero))
              (convAnd_mono (hTm Φ (.snoc (.snoc Γ .nat) C1) s1 s2 (C1.tsubst TSub.natStep))
                (hTm Φ Γ t1 t2 .nat)))).bind fun _ => .refl _
      | _ => exact .refl _
  | sumRec C1 u1 v1 t1 =>
      cases u with
      | sumRec C2 u2 v2 t2 =>
          refine (hNeut Φ Γ t1 t2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Ts =>
              refine (whnfTy_mono hle S Φ Γ Ts).bind fun Ts' => ?_
              cases Ts' with
              | sum A1 B1 =>
                  exact (convAnd_mono (hTy Φ (.snoc Γ (.sum A1 B1)) C1 C2)
                    (convAnd_mono (hTm Φ (.snoc Γ A1) u1 u2 (C1.tsubst TSub.inlSub))
                      (hTm Φ (.snoc Γ B1) v1 v2 (C1.tsubst TSub.inrSub)))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | listRec C1 z1 c1 xs1 =>
      cases u with
      | listRec C2 z2 c2 xs2 =>
          refine (hNeut Φ Γ xs1 xs2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Ts =>
              refine (whnfTy_mono hle S Φ Γ Ts).bind fun Ts' => ?_
              cases Ts' with
              | list A0 =>
                  exact (convAnd_mono (hTy Φ (.snoc Γ (.list A0)) C1 C2)
                    (convAnd_mono (hTm Φ Γ z1 z2 (C1.tsubst1 .nil))
                      (hTm Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshift)) (C1.tren TRen.listMotive))
                        c1 c2 (C1.tsubst TSub.listStep)))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | s1Rec C1 b1 l1 x1 =>
      cases u with
      | s1Rec C2 b2 l2 x2 =>
          exact (convAnd_mono (hTy Φ (.snoc Γ .s1) C1 C2)
            (convAnd_mono (hTm Φ Γ b1 b2 (C1.tsubst1 .base))
              (convAnd_mono (hTm Φ.dshift Γ.dshift l1 l2 (C1.dshift.tsubst1 (.loop (.var 0))))
                (hTm Φ Γ x1 x2 .s1)))).bind fun _ => .refl _
      | _ => exact .refl _
  | suspRec C1 n1 s1 m1 x1 =>
      cases u with
      | suspRec C2 n2 s2 m2 x2 =>
          refine (hNeut Φ Γ x1 x2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Ts =>
              refine (whnfTy_mono hle S Φ Γ Ts).bind fun Ts' => ?_
              cases Ts' with
              | susp A0 =>
                  exact (convAnd_mono (hTy Φ (.snoc Γ (.susp A0)) C1 C2)
                    (convAnd_mono (hTm Φ Γ n1 n2 (C1.tsubst1 .north))
                      (convAnd_mono (hTm Φ Γ s1 s2 (C1.tsubst1 .south))
                        (hTm Φ.dshift (.snoc Γ.dshift A0.dshift) m1 m2 (C1.dshift.tsubst TSub.suspMerid))))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | coeSusp A1 r1 _ b1 =>
      cases u with
      | coeSusp A2 _ _ b2 =>
          exact .ite ((convAnd_mono (hTy Φ.dshift Γ.dshift A1 A2)
            (hTm Φ Γ b1 b2 (.susp (A1.dsubst1 r1)))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | truncRec C1 f1 sq1 x1 =>
      cases u with
      | truncRec C2 f2 sq2 x2 =>
          refine (hNeut Φ Γ x1 x2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Ts =>
              refine (whnfTy_mono hle S Φ Γ Ts).bind fun Ts' => ?_
              cases Ts' with
              | trunc A0 =>
                  exact (convAnd_mono (hTy Φ (.snoc Γ (.trunc A0)) C1 C2)
                    (convAnd_mono (hTm Φ (.snoc Γ A0) f1 f2 (C1.tsubst TSub.inTruncSub))
                      (hTm Φ Γ sq1 sq2 (truncSqTy A0 C1)))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | coeTrunc A1 r1 _ b1 =>
      cases u with
      | coeTrunc A2 _ _ b2 =>
          exact .ite ((convAnd_mono (hTy Φ.dshift Γ.dshift A1 A2)
            (hTm Φ Γ b1 b2 (.trunc (A1.dsubst1 r1)))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | idRec A1 a01 C1 d1 e1 =>
      cases u with
      | idRec A2 a02 C2 d2 e2 =>
          refine (hNeut Φ Γ e1 e2).bind fun o => ?_
          cases o with
          | none => exact .refl _
          | some Te =>
              refine (whnfTy_mono hle S Φ Γ Te).bind fun Te' => ?_
              cases Te' with
              | id _ _ _ =>
                  exact (convAnd_mono (hTy Φ Γ A1 A2)
                    (convAnd_mono (hTm Φ Γ a01 a02 A1)
                      (convAnd_mono (hTy Φ (.snoc (.snoc Γ A1) (.id A1.tshift a01.tshift (.var 0))) C1 C2)
                        (hTm Φ Γ d1 d2 (C1.tsubst2 a01 (.reflId a01)))))).bind fun _ => .refl _
              | _ => exact .refl _
      | _ => exact .refl _
  | coeId A1 a01 a11 r1 _ b1 =>
      cases u with
      | coeId A2 a02 a12 _ _ b2 =>
          exact .ite ((convAnd_mono (hTy Φ.dshift Γ.dshift A1 A2)
            (convAnd_mono (hTm Φ.dshift Γ.dshift a01 a02 A1)
              (convAnd_mono (hTm Φ.dshift Γ.dshift a11 a12 A1)
                (hTm Φ Γ b1 b2 (.id (A1.dsubst1 r1) (a01.dsubst1 r1) (a11.dsubst1 r1)))))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | com A1 r1 _ φ1 t1 b1 =>
      cases u with
      | com A2 _ _ _ t2 b2 =>
          exact .ite ((convAnd_mono (hTy Φ.dshift Γ.dshift A1 A2)
            (convAnd_mono (hTm (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A1)
              (hTm Φ Γ b1 b2 (A1.dsubst1 r1)))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | fhcom A1 _ _ φ1 t1 b1 =>
      cases u with
      | fhcom A2 _ _ _ t2 b2 =>
          exact .ite ((convAnd_mono (hTy Φ Γ A1 A2)
            (convAnd_mono (hTm (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A1.dshift)
              (hTm Φ Γ b1 b2 A1))).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | unglue _ _ _ g1 =>
      cases u with
      | unglue _ _ _ g2 =>
          exact .ite ((hNeut Φ Γ g1 g2).bind fun _ => .refl _) (.refl _)
      | _ => exact .refl _
  | tt | true | false | zero | succ _ | inl _ | inr _ | lam _ _ | pair _ _ | plam _
  | abort | split _ _ _ _ | ann _ _
  | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
  | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _ | cGlue _ _ _ _ | lift _ | glueTm _ _ _ _ _ _
  | nil | cons _ _ | cList _ | base | loop _ | cS1 _
  | north | south | merid _ _ | cSusp _ | inTrunc _ | squash _ _ _ | cTrunc _
  | idIn _ _ | cId _ _ _ => exact .refl _

private theorem convAll_mono (S : Sig) :
    ∀ (f₁ : Nat) {f₂ : Nat}, f₁ ≤ f₂ →
      (∀ {d n} Φ Γ (A B : Ty d n),
        OutcomeLe ((convAll f₁ S).ty Φ Γ A B) ((convAll f₂ S).ty Φ Γ A B)) ∧
      (∀ {d n} Φ Γ (t u : Tm d n) (A : Ty d n),
        OutcomeLe ((convAll f₁ S).tm Φ Γ t u A) ((convAll f₂ S).tm Φ Γ t u A)) ∧
      (∀ {d n} Φ Γ (t u : Tm d n),
        OutcomeLe ((convAll f₁ S).neut Φ Γ t u) ((convAll f₂ S).neut Φ Γ t u))
  | 0, _, _ => ⟨fun {_ _} _ _ _ _ => trivial, fun {_ _} _ _ _ _ _ => trivial, fun {_ _} _ _ _ _ => trivial⟩
  | f₁ + 1, 0, hle => absurd hle (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle => by
      have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      have ⟨ihTy, ihTm, ihNeut⟩ := convAll_mono S f₁ hle'
      refine ⟨?_, ?_, ?_⟩
      · intro d n Φ Γ A B
        simp only [convAll, convTyStep]
        refine .ite (.refl _) (.ite (convTyDirect_mono hle' S ihTy ihTm ihNeut Φ Γ A B) ?_)
        refine convBranches_mono (fun C => ?_) _
        cases cofSolve DSub.id C with
        | none => exact .refl _
        | some θ => exact ihTy [] (Γ.dsubst θ) (A.dsubst θ) (B.dsubst θ)
      · intro d n Φ Γ t u A
        simp only [convAll, convTmStep]
        refine .ite (.refl _) (.ite ?_ ?_)
        · have hCore : ∀ (t0 u0 : Tm d n),
              OutcomeLe (convTmDirectCore f₁ S (convAll f₁ S).tm (convAll f₁ S).neut Φ Γ t0 u0 A)
                (convTmDirectCore f₂ S (convAll f₂ S).tm (convAll f₂ S).neut Φ Γ t0 u0 A) := by
            intro t0 u0
            simp only [convTmDirectCore]
            refine (whnfTy_mono hle' S Φ Γ A).bind fun A' => ?_
            cases A' with
            | unit => exact .refl _
            | pi Dom Cod => exact ihTm Φ (.snoc Γ Dom) (.app t0.tshift (.var 0)) (.app u0.tshift (.var 0)) Cod
            | sigma Dom Cod =>
                exact convAnd_mono (ihTm Φ Γ (.fst t0) (.fst u0) Dom)
                  (ihTm Φ Γ (.snd t0) (.snd u0) (Cod.tsubst1 (.fst t0)))
            | pathP Body _ _ =>
                exact ihTm Φ.dshift Γ.dshift (.papp t0.dshift (.var 0)) (.papp u0.dshift (.var 0)) Body
            | glue φ T e B =>
                exact convAnd_mono (ihTm (φ :: Φ) Γ t0 u0 T)
                  (ihTm Φ Γ (.unglue φ e B t0) (.unglue φ e B u0) B)
            | empty | bool | nat | sum _ _ | list _ | s1 | susp _ | trunc _ | id _ _ _ | u _ | el _ =>
                refine (whnfTm_mono hle' false S Φ Γ t0).bind fun t1 => ?_
                refine (whnfTm_mono hle' false S Φ Γ u0).bind fun u1 => ?_
                refine .ite (.refl _) ?_
                refine (whnfTm_mono hle' true S Φ Γ t1).bind fun t2 => ?_
                refine (whnfTm_mono hle' true S Φ Γ u1).bind fun u2 => ?_
                exact convTmCanon_mono hle' S ihTm ihNeut Φ Γ t2 u2 _
          simp only [convTmDirect]
          refine .ite (.refl _) ?_
          refine (convTmFastNeut_mono ihNeut Φ Γ _ _).bind fun okFast => ?_
          refine .ite (.refl _) ?_
          cases unfoldConstHeadOnce S (stripLazyHead Φ t) with
          | none => exact hCore _ _
          | some p1 =>
              cases unfoldConstHeadOnce S (stripLazyHead Φ u) with
              | none => exact hCore _ _
              | some p2 =>
                  exact .ite (ihTm Φ Γ p1.2 _ A) (.ite (ihTm Φ Γ _ p2.2 A) (hCore _ _))
        · refine convBranches_mono (fun C => ?_) _
          cases cofSolve DSub.id C with
          | none => exact .refl _
          | some θ => exact ihTm [] (Γ.dsubst θ) (t.dsubst θ) (u.dsubst θ) (A.dsubst θ)
      · intro d n Φ Γ t u
        exact convNeutStep_mono hle' S ihTy ihTm ihNeut Φ Γ t u

theorem convTy_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    OutcomeLe (convTy f₁ S Φ Γ A B) (convTy f₂ S Φ Γ A B) :=
  (convAll_mono S f₁ hle).1 Φ Γ A B

theorem convTm_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    OutcomeLe (convTm f₁ S Φ Γ t u A) (convTm f₂ S Φ Γ t u A) :=
  (convAll_mono S f₁ hle).2.1 Φ Γ t u A

theorem convNeut_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    OutcomeLe (convNeut f₁ S Φ Γ t u) (convNeut f₂ S Φ Γ t u) :=
  (convAll_mono S f₁ hle).2.2 Φ Γ t u

theorem convTy_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {b : Bool}
    (h : convTy f₁ S Φ Γ A B = .ok b) : convTy f₂ S Φ Γ A B = .ok b :=
  (convTy_mono hle S Φ Γ A B).ok_eq h

theorem convTm_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} {b : Bool}
    (h : convTm f₁ S Φ Γ t u A = .ok b) : convTm f₂ S Φ Γ t u A = .ok b :=
  (convTm_mono hle S Φ Γ t u A).ok_eq h

theorem convNeut_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {res : Option (Ty d n)}
    (h : convNeut f₁ S Φ Γ t u = .ok res) : convNeut f₂ S Φ Γ t u = .ok res :=
  (convNeut_mono hle S Φ Γ t u).ok_eq h

end Feijoa.Kernel

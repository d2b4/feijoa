import Feijoa.Kernel.Eval

/-!
# Type-Directed Conversion Checking & Soundness (`Feijoa.Kernel.Conv`)

Fuel-bounded conversion checking for Fragment `F1`:
- `convTy`: structural type conversion (recursing into `PathP` endpoints via `convTm`).
- `convTm`: type-directed conversion with typed η for `Unit`, `Π`, `Σ`, and `PathP`,
  fast syntactic short-circuit, lazy transparent δ-unfolding, and canonical/neutral comparison.
- `convNeut`: bidirectional neutral comparison synthesizing the shared neutral type.
- Soundness (`convTy_sound`, `convTm_sound`, `convNeut_sound`), strictly `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## Callback-Factored Conversion Helpers -/

private abbrev ConvTyFn := {d n : Nat} → Ctx d n → Ty d n → Ty d n → CheckOutcome Bool
private abbrev ConvTmFn := {d n : Nat} → Ctx d n → Tm d n → Tm d n → Ty d n → CheckOutcome Bool
private abbrev ConvNeutFn := {d n : Nat} → Ctx d n → Tm d n → Tm d n → CheckOutcome (Option (Ty d n))

private def convAnd (a : CheckOutcome Bool) (b : Unit → CheckOutcome Bool) : CheckOutcome Bool :=
  a.bind fun ok => if ok then b () else .ok false

private theorem convAnd_true {a : CheckOutcome Bool} {b : Unit → CheckOutcome Bool}
    (h : convAnd a b = .ok true) : a = .ok true ∧ b () = .ok true := by
  obtain ⟨ok, ha, hb⟩ := CheckOutcome.bind_ok h
  cases ok with
  | true => exact ⟨ha, hb⟩
  | false => cases hb

private def convTyStep (cty : ConvTyFn) (ctm : ConvTmFn) {d n : Nat}
    (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  if A = B then .ok true
  else
    match A, B with
    | .sum A1 B1, .sum A2 B2 => convAnd (cty Γ A1 A2) fun _ => cty Γ B1 B2
    | .pi A1 B1, .pi A2 B2 => convAnd (cty Γ A1 A2) fun _ => cty (.snoc Γ A1) B1 B2
    | .sigma A1 B1, .sigma A2 B2 => convAnd (cty Γ A1 A2) fun _ => cty (.snoc Γ A1) B1 B2
    | .pathP A1 a0 b0, .pathP A2 a1 b1 =>
        convAnd (cty Γ.dshift A1 A2) fun _ =>
          convAnd (ctm Γ a0 a1 (A1.dsubst1 .zero)) fun _ =>
            ctm Γ b0 b1 (A1.dsubst1 .one)
    | _, _ => .ok false

private def convNeutStep (S : Sig) (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Γ : Ctx d n) (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  match t, u with
  | .var x, .var y =>
      if x = y then .ok (some (Γ.lookup x)) else .ok none
  | .const c1, .const c2 =>
      if c1 = c2 then .ok ((S.lookup c1).map (fun decl => decl.ty.closedShift))
      else .ok none
  | .app f1 u1, .app f2 u2 =>
      (cneut Γ f1 f2).bind fun
        | some (.pi Dom Cod) =>
            (ctm Γ u1 u2 Dom).bind fun ok =>
              if ok then .ok (some (Cod.tsubst1 u1)) else .ok none
        | _ => .ok none
  | .fst p1, .fst p2 =>
      (cneut Γ p1 p2).bind fun
        | some (.sigma Dom _) => .ok (some Dom)
        | _ => .ok none
  | .snd p1, .snd p2 =>
      (cneut Γ p1 p2).bind fun
        | some (.sigma _ Cod) => .ok (some (Cod.tsubst1 (.fst p1)))
        | _ => .ok none
  | .papp p1 r1, .papp p2 r2 =>
      if r1 = r2 then
        (cneut Γ p1 p2).bind fun
          | some (.pathP Body _ _) => .ok (some (Body.dsubst1 r1))
          | _ => .ok none
      else .ok none
  | .emptyRec C1 t1, .emptyRec C2 t2 =>
      (convAnd (cty (.snoc Γ .empty) C1 C2) fun _ => ctm Γ t1 t2 .empty).bind fun ok =>
        if ok then .ok (some (C1.tsubst1 t1)) else .ok none
  | .boolRec C1 t1 u0 v0, .boolRec C2 t2 u1 v1 =>
      let checks :=
        convAnd (cty (.snoc Γ .bool) C1 C2) fun _ =>
          convAnd (ctm Γ t1 t2 .bool) fun _ =>
            convAnd (ctm Γ u0 u1 (C1.tsubst1 .true)) fun _ =>
              ctm Γ v0 v1 (C1.tsubst1 .false)
      checks.bind fun ok => if ok then .ok (some (C1.tsubst1 t1)) else .ok none
  | .natRec C1 z1 s1 t1, .natRec C2 z2 s2 t2 =>
      let checks :=
        convAnd (cty (.snoc Γ .nat) C1 C2) fun _ =>
          convAnd (ctm Γ z1 z2 (C1.tsubst1 .zero)) fun _ =>
            convAnd (ctm (.snoc (.snoc Γ .nat) C1) s1 s2 (C1.tsubst TSub.natStep)) fun _ =>
              ctm Γ t1 t2 .nat
      checks.bind fun ok => if ok then .ok (some (C1.tsubst1 t1)) else .ok none
  | .sumRec C1 u1 v1 t1, .sumRec C2 u2 v2 t2 =>
      (cneut Γ t1 t2).bind fun
        | some (.sum A1 B1) =>
            let checks :=
              convAnd (cty (.snoc Γ (.sum A1 B1)) C1 C2) fun _ =>
                convAnd (ctm (.snoc Γ A1) u1 u2 (C1.tsubst TSub.inlSub)) fun _ =>
                  ctm (.snoc Γ B1) v1 v2 (C1.tsubst TSub.inrSub)
            checks.bind fun ok => if ok then .ok (some (C1.tsubst1 t1)) else .ok none
        | _ => .ok none
  | _, _ => .ok none

private def convTmCanon (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n : Nat}
    (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  if t = u then .ok true
  else
    match A, t, u with
    | .bool, .true, .true => .ok true
    | .bool, .false, .false => .ok true
    | .nat, .zero, .zero => .ok true
    | .nat, .succ k1, .succ k2 => ctm Γ k1 k2 .nat
    | .sum A1 _, .inl a1, .inl a2 => ctm Γ a1 a2 A1
    | .sum _ A2, .inr b1, .inr b2 => ctm Γ b1 b2 A2
    | _, _, _ =>
        (cneut Γ t u).bind fun
          | some _ => .ok true
          | none => .ok false

private def convTmStep (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  if t = u then .ok true
  else
    match A with
    | .unit => .ok true
    | .pi Dom Cod =>
        ctm (.snoc Γ Dom) (.app t.tshift (.var 0)) (.app u.tshift (.var 0)) Cod
    | .sigma Dom Cod =>
        convAnd (ctm Γ (.fst t) (.fst u) Dom) fun _ =>
          ctm Γ (.snd t) (.snd u) (Cod.tsubst1 (.fst t))
    | .pathP Body _ _ =>
        ctm Γ.dshift (.papp t.dshift (.var 0)) (.papp u.dshift (.var 0)) Body
    | .empty | .bool | .nat | .sum _ _ =>
        -- Lazy δ-unfolding: first reduce without unfolding top-level transparent constants.
        (whnfTm fuel false S Γ t).bind fun t1 =>
          (whnfTm fuel false S Γ u).bind fun u1 =>
            if t1 = u1 then .ok true
            else
              (whnfTm fuel true S Γ t1).bind fun t2 =>
                (whnfTm fuel true S Γ u1).bind fun u2 =>
                  convTmCanon ctm cneut Γ t2 u2 A

/-! ## Top-Level Fuel Recursion (Structural `Nat` Recursion) -/

private structure ConvFns where
  ty : ConvTyFn
  tm : ConvTmFn
  neut : ConvNeutFn

private def convAll : Nat → Sig → ConvFns
  | 0, _ =>
      { ty := fun _ _ _ => .outOfFuel .conv
        tm := fun _ _ _ _ => .outOfFuel .conv
        neut := fun _ _ _ => .outOfFuel .conv }
  | fuel + 1, S =>
      let prev := convAll fuel S
      { ty := convTyStep prev.ty prev.tm
        tm := convTmStep fuel S prev.tm prev.neut
        neut := convNeutStep S prev.ty prev.tm prev.neut }

/-- Fuel-bounded judgmental type conversion `S ∣ Ψ ∣ Γ ⊢ A ≡ B`. -/
def convTy (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  (convAll fuel S).ty Γ A B

/-- Fuel-bounded type-directed judgmental term conversion `S ∣ Ψ ∣ Γ ⊢ t ≡ u : A`. -/
def convTm (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    CheckOutcome Bool :=
  (convAll fuel S).tm Γ t u A

/-- Fuel-bounded structural neutral comparison returning the shared synthesized type. -/
def convNeut (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (t u : Tm d n) :
    CheckOutcome (Option (Ty d n)) :=
  (convAll fuel S).neut Γ t u

/-! ## Soundness Proofs (`convTy_sound`, `convTm_sound`, `convNeut_sound`) -/

private abbrev ConvTySound (S : Sig) (cty : ConvTyFn) : Prop :=
  ∀ {d n : Nat} {Γ : Ctx d n} {A B : Ty d n},
    TyWf S Γ A → TyWf S Γ B → cty Γ A B = .ok true → TyEq S Γ A B

private abbrev ConvTmSound (S : Sig) (ctm : ConvTmFn) : Prop :=
  ∀ {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n},
    HasType S Γ t A → HasType S Γ u A → ctm Γ t u A = .ok true → TmEq S Γ t u A

private abbrev ConvNeutSound (S : Sig) (cneut : ConvNeutFn) : Prop :=
  ∀ {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {T1 T2 T0 : Ty d n},
    HasType S Γ t T1 → HasType S Γ u T2 → cneut Γ t u = .ok (some T0) →
    TmEq S Γ t u T0 ∧ TyEq S Γ T0 T1 ∧ TyEq S Γ T0 T2

private theorem convTyStep_sound {S : Sig} {cty : ConvTyFn} {ctm : ConvTmFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) :
    ConvTySound S (convTyStep cty ctm) := by
  intro d n Γ A B hA hB h
  simp only [convTyStep] at h
  split at h
  · next heq => subst heq; exact .refl hA
  · cases A <;> cases B <;> simp only at h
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

private theorem convTmCanon_sound {S : Sig} (hSig : SigWf S) {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmCanon ctm cneut) := by
  intro d n Γ t u A ht hu h
  simp only [convTmCanon] at h
  split at h
  · next heq => subst heq; exact .refl ht
  · have fallback :
        ((cneut Γ t u).bind fun | some _ => .ok true | none => .ok false) = .ok true →
        TmEq S Γ t u A := by
      intro hf
      obtain ⟨res, hr, hf⟩ := CheckOutcome.bind_ok hf
      cases res with
      | none => cases hf
      | some T0 =>
          obtain ⟨heq, hT0, _⟩ := ihNeut ht hu hr
          exact .conv heq hT0
    cases A with
    | bool =>
        cases t <;> cases u
        all_goals first
          | exact .refl ht
          | exact fallback h
    | nat =>
        cases t <;> cases u
        all_goals first
          | exact .refl ht
          | exact .succ_cong (ihTm (ht.inv_succ hSig).1 (hu.inv_succ hSig).1 h)
          | exact fallback h
    | sum A1 A2 =>
        cases t <;> cases u
        all_goals first
          | (obtain ⟨A1', A2', _, _, ha1, hEq1⟩ := ht.inv_inl hSig
             obtain ⟨A1'', A2'', _, _, ha2, hEq2⟩ := hu.inv_inl hSig
             have hwf := ht.tyWf hSig
             cases hwf with
             | sum hA1 hA2 =>
                 exact .inl_cong hA1 hA2
                   (ihTm (.conv ha1 (hEq1.sum_inj hSig).1) (.conv ha2 (hEq2.sum_inj hSig).1) h))
          | (obtain ⟨A1', A2', _, _, hb1, hEq1⟩ := ht.inv_inr hSig
             obtain ⟨A1'', A2'', _, _, hb2, hEq2⟩ := hu.inv_inr hSig
             have hwf := ht.tyWf hSig
             cases hwf with
             | sum hA1 hA2 =>
                 exact .inr_cong hA1 hA2
                   (ihTm (.conv hb1 (hEq1.sum_inj hSig).2) (.conv hb2 (hEq2.sum_inj hSig).2) h))
          | exact fallback h
    | _ => exact fallback h

private theorem convTmStep_sound {S : Sig} (hSig : SigWf S) (fuel : Nat)
    {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvTmSound S (convTmStep fuel S ctm cneut) := by
  intro d n Γ t u A ht hu h
  simp only [convTmStep] at h
  split at h
  · next heq => subst heq; exact .refl ht
  · cases A with
    | unit => exact .unit_eta ht hu
    | pi Dom Cod =>
        have hPiWf := ht.tyWf hSig
        cases hPiWf with
        | pi hDom _ =>
            have hΓ := ht.ctxWf
            have ht' : HasType S (.snoc Γ Dom) (.app t.tshift (.var 0)) Cod := by
              have happ := HasType.app (ht.tshift hΓ hDom) (.var (.snoc hΓ hDom) 0)
              have hcod : (Cod.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = Cod := by
                rw [Ty.tsubst1, Ty.tsubst_tren]
                have hid : (fun x : Fin (n + 1) => TSub.single (Tm.var (d := d) 0) (TRen.lift TRen.shift x)) = TSub.id := by
                  funext x; refine Fin.cases rfl (fun _ => rfl) x
                rw [hid, Ty.tsubst_id]
              rw [hcod] at happ; exact happ
            have hu' : HasType S (.snoc Γ Dom) (.app u.tshift (.var 0)) Cod := by
              have happ := HasType.app (hu.tshift hΓ hDom) (.var (.snoc hΓ hDom) 0)
              have hcod : (Cod.tren (TRen.lift TRen.shift)).tsubst1 (.var 0) = Cod := by
                rw [Ty.tsubst1, Ty.tsubst_tren]
                have hid : (fun x : Fin (n + 1) => TSub.single (Tm.var (d := d) 0) (TRen.lift TRen.shift x)) = TSub.id := by
                  funext x; refine Fin.cases rfl (fun _ => rfl) x
                rw [hid, Ty.tsubst_id]
              rw [hcod] at happ; exact happ
            exact .pi_eta hDom ht hu (ihTm ht' hu' h)
    | sigma Dom Cod =>
        obtain ⟨h1, h2⟩ := convAnd_true h
        have hSigWf := ht.tyWf hSig
        cases hSigWf with
        | sigma _ hCod =>
            have hfst := ihTm (.fst ht) (.fst hu) h1
            have hBeq := TyEq.tsubst1_cong ht.ctxWf hCod (.fst ht) hfst
            have hsndU : HasType S Γ (.snd u) (Cod.tsubst1 (.fst t)) := .conv (.snd hu) hBeq.sym
            exact .sigma_eta ht hu hfst (ihTm (.snd ht) hsndU h2)
    | pathP Body a0 a1 =>
        have ht' : HasType S Γ.dshift (.papp t.dshift (.var 0)) Body := by
          have hp := HasType.papp ht.dshift (.var 0)
          have hb : (Body.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = Body := by
            rw [Ty.dsubst1, Ty.dsubst_comp]
            have hid : DSub.comp (DSub.single (Dim.var (d := d + 1) 0)) (DSub.lift DSub.shift) = DSub.id := by
              funext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [hid, Ty.dsubst_id]
          rw [hb] at hp; exact hp
        have hu' : HasType S Γ.dshift (.papp u.dshift (.var 0)) Body := by
          have hp := HasType.papp hu.dshift (.var 0)
          have hb : (Body.dsubst (DSub.lift DSub.shift)).dsubst1 (.var 0) = Body := by
            rw [Ty.dsubst1, Ty.dsubst_comp]
            have hid : DSub.comp (DSub.single (Dim.var (d := d + 1) 0)) (DSub.lift DSub.shift) = DSub.id := by
              funext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [hid, Ty.dsubst_id]
          rw [hb] at hp; exact hp
        exact .pathP_eta ht hu (ihTm ht' hu' h)
    | empty | bool | nat | sum _ _ =>
        obtain ⟨t1, ht1_ok, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨u1, hu1_ok, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨ht1Eq, ht1⟩ := whnfTm_sound hSig fuel false ht ht1_ok
        obtain ⟨hu1Eq, hu1⟩ := whnfTm_sound hSig fuel false hu hu1_ok
        split at h
        · next heq => subst heq; exact ht1Eq.trans hu1Eq.sym
        · obtain ⟨t2, ht2_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨u2, hu2_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨ht2Eq, ht2⟩ := whnfTm_sound hSig fuel true ht1 ht2_ok
          obtain ⟨hu2Eq, hu2⟩ := whnfTm_sound hSig fuel true hu1 hu2_ok
          have hmid := convTmCanon_sound hSig ihTm ihNeut ht2 hu2 h
          exact (ht1Eq.trans ht2Eq).trans (hmid.trans (hu1Eq.trans hu2Eq).sym)

private theorem convNeutStep_sound {S : Sig} (hSig : SigWf S)
    {cty : ConvTyFn} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    (ihTy : ConvTySound S cty) (ihTm : ConvTmSound S ctm) (ihNeut : ConvNeutSound S cneut) :
    ConvNeutSound S (convNeutStep S cty ctm cneut) := by
  intro d n Γ t u T1 T2 T0 ht hu h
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
              have hStepEq : TyEq S (.snoc (.snoc Γ .nat) C1) (C1.tsubst TSub.natStep) (C2.tsubst TSub.natStep) := by
                have hsub : SubValid S (.snoc (.snoc Γ .nat) C1) (.snoc Γ .nat) TSub.natStep := by
                  intro x
                  refine Fin.cases ?_ (fun j => ?_) x
                  · exact .succ (.var (.snoc (.snoc hΓ (.nat hΓ)) hC1) 1)
                  · change HasType S _ (.var j.succ.succ) ((Γ.lookup j).tshift.tsubst TSub.natStep)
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
                      have hInlEq : TyEq S (.snoc Γ A0) (C1.tsubst TSub.inlSub) (C2.tsubst TSub.inlSub) := by
                        have hsub : SubValid S (.snoc Γ A0) (.snoc Γ (.sum A0 B0)) TSub.inlSub := by
                          intro x
                          refine Fin.cases ?_ (fun j => ?_) x
                          · change HasType S (.snoc Γ A0) (.inl (.var 0)) ((Ty.sum A0 B0).tshift.tsubst TSub.inlSub)
                            rw [Ty.tshift, Ty.tsubst_tren]
                            have hren : (fun z : Fin n => TSub.inlSub (d := d) (n := n) (TRen.shift z)) =
                                TSub.ofRen TRen.shift := by funext z; rfl
                            rw [hren, Ty.tsubst_ofRen]
                            exact .inl (TyWf.tshift hΓ hA0 hA0) (TyWf.tshift hΓ hA0 hB0) (.var (.snoc hΓ hA0) 0)
                          · change HasType S (.snoc Γ A0) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inlSub)
                            rw [Ty.tshift, Ty.tsubst_tren]
                            have hren : (fun z : Fin n => TSub.inlSub (d := d) (n := n) (TRen.shift z)) =
                                TSub.ofRen TRen.shift := by funext z; rfl
                            rw [hren, Ty.tsubst_ofRen]
                            exact .var (.snoc hΓ hA0) j.succ
                        exact hCEq.tsubst (.snoc hΓ hA0) hsub
                      have hInrEq : TyEq S (.snoc Γ B0) (C1.tsubst TSub.inrSub) (C2.tsubst TSub.inrSub) := by
                        have hsub : SubValid S (.snoc Γ B0) (.snoc Γ (.sum A0 B0)) TSub.inrSub := by
                          intro x
                          refine Fin.cases ?_ (fun j => ?_) x
                          · change HasType S (.snoc Γ B0) (.inr (.var 0)) ((Ty.sum A0 B0).tshift.tsubst TSub.inrSub)
                            rw [Ty.tshift, Ty.tsubst_tren]
                            have hren : (fun z : Fin n => TSub.inrSub (d := d) (n := n) (TRen.shift z)) =
                                TSub.ofRen TRen.shift := by funext z; rfl
                            rw [hren, Ty.tsubst_ofRen]
                            exact .inr (TyWf.tshift hΓ hB0 hA0) (TyWf.tshift hΓ hB0 hB0) (.var (.snoc hΓ hB0) 0)
                          · change HasType S (.snoc Γ B0) (.var j.succ) ((Γ.lookup j).tshift.tsubst TSub.inrSub)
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
                      have hu1' : HasType S Γ _ Dom := .conv hu1 hDom1.sym
                      have hu2' : HasType S Γ _ Dom := .conv hu2 hDom2.sym
                      have huEq := ihTm hu1' hu2' hok
                      have hCodWf : TyWf S (.snoc Γ Dom) Cod := (hCod1.tyWfs hSig).1
                      have hEq1 : TyEq S Γ (Cod.tsubst1 _) T1 :=
                        (hCod1.tsubst1 hu1'.ctxWf hu1').trans hT1
                      have hEq2 : TyEq S Γ (Cod.tsubst1 _) T2 :=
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
                  have hCodWf : TyWf S (.snoc Γ Dom) Cod := (hCod1.tyWfs hSig).1
                  have hp1' : HasType S Γ _ (.sigma Dom Cod) := (hpEq.hasTypes hSig).1
                  have hp2' : HasType S Γ _ (.sigma Dom Cod) := (hpEq.hasTypes hSig).2
                  have hEq1 : TyEq S Γ (Cod.tsubst1 (.fst _)) T1 :=
                    (hCod1.tsubst1 hp1'.ctxWf (.fst hp1')).trans hT1
                  have hEq2 : TyEq S Γ (Cod.tsubst1 (.fst _)) T2 :=
                    (TyEq.tsubst1_cong hp1'.ctxWf hCodWf (.fst hp1') (.fst_cong hpEq)).trans
                      ((hCod2.tsubst1 hp2'.ctxWf (.fst hp2')).trans hT2)
                  exact ⟨.snd_cong hpEq, hEq1, hEq2⟩
              | _ => cases h
      | _ => simp only [convNeutStep] at h; cases h
  | papp p1 r1 =>
      cases u with
      | papp p2 r2 =>
          simp only [convNeutStep] at h
          split at h
          · next hrEq =>
              subst hrEq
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
                      exact ⟨.papp_cong _ hpEq,
                        ((hP1.pathP_inj hSig).1.dsubst1 _).trans hT1,
                        ((hP2.pathP_inj hSig).1.dsubst1 _).trans hT2⟩
                  | _ => cases h
          · cases h
      | _ => simp only [convNeutStep] at h; cases h
  | tt | true | false | zero | succ _ | inl _ | inr _ | lam _ _ | pair _ _ | plam _ | ann _ _ =>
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

theorem convTy_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Γ : Ctx d n}
    {A B : Ty d n} (hA : TyWf S Γ A) (hB : TyWf S Γ B)
    (h : convTy fuel S Γ A B = .ok true) : TyEq S Γ A B :=
  (conv_sound_all hSig fuel).1 hA hB h

theorem convTm_sound {S : Sig} (hSig : SigWf S) (fuel : Nat) {d n : Nat} {Γ : Ctx d n}
    {t u : Tm d n} {A : Ty d n} (ht : HasType S Γ t A) (hu : HasType S Γ u A)
    (h : convTm fuel S Γ t u A = .ok true) : TmEq S Γ t u A :=
  (conv_sound_all hSig fuel).2.1 ht hu h

end Feijoa.Kernel

import Feijoa.Kernel.Conv.Rename

/-!
# Renaming in the levels of codes (`Feijoa.Kernel.Conv.RenameLevels`)

The level that is read from a code doesn't depend on the names of variables.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

variable [cmp : GlueCmp]

/-- A reading of levels that answers a renamed code like the code itself. -/
structure LevelsOk (f : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)) : Prop where
  same : ∀ {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}, Renames ρ Δ Γ → ∀ (Φ : FaceCtx d) {t : Tm d n} {t' : Tm d m},
    t' = t.tren ρ → f Φ Δ t' = f Φ Γ t

section
variable {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}

omit cmp in
theorem then_same {α β : Type} {o o' : CheckOutcome α} {f f' : α → CheckOutcome β} (h : o' = o) (hf : ∀ a, f' a = f a) :
    o'.bind f' = o.bind f := by
  rw [h, funext hf]

omit cmp in
private theorem two {f f' g g' : CheckOutcome (Option Lvl)} {k : Lvl → Lvl → CheckOutcome (Option Lvl)} (hf : f' = f) (hg : g' = g) :
    (f'.bind fun
      | none => .ok none
      | some l1 => g'.bind fun
        | none => .ok none
        | some l2 => k l1 l2) =
    f.bind fun
      | none => .ok none
      | some l1 => g.bind fun
        | none => .ok none
        | some l2 => k l1 l2 := by rw [hf, hg]

omit cmp in
private theorem three {f f' g g' p p' : CheckOutcome (Option Lvl)} {k : Lvl → Lvl → Lvl → CheckOutcome (Option Lvl)} (hf : f' = f)
    (hg : g' = g) (hp : p' = p) :
    (f'.bind fun
      | none => .ok none
      | some l1 => g'.bind fun
        | none => .ok none
        | some l2 => p'.bind fun
          | none => .ok none
          | some l3 => k l1 l2 l3) =
    f.bind fun
      | none => .ok none
      | some l1 => g.bind fun
        | none => .ok none
        | some l2 => p.bind fun
          | none => .ok none
          | some l3 => k l1 l2 l3 := by rw [hf, hg, hp]

private theorem byType_tren (hc : cmp.head = .terms) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (t : Tm d n)
    {r r' : CheckOutcome (Option Lvl)} (hr : r' = r) :
    ((synthNeutralTyWith (headTy fuel S Φ Δ) S Δ (t.tren ρ)).bind fun
      | some T => (headTy fuel S Φ Δ T).bind fun
        | .u l => .ok (some l)
        | _ => r'
      | none => r') =
    (synthNeutralTyWith (headTy fuel S Φ Γ) S Γ t).bind fun
      | some T => (headTy fuel S Φ Γ T).bind fun
        | .u l => .ok (some l)
        | _ => r
      | none => r := by
  subst hr
  refine CheckOutcome.bind_same (synthNeutralTyWith_tren (fun A => headTy_tren hc h fuel S Φ A) h S t) fun T => ?_
  cases T with
  | none => rfl
  | some T =>
      refine CheckOutcome.bind_same (headTy_tren hc h fuel S Φ T) fun T => ?_
      cases T with
      | leaf a => cases a <;> rfl
      | _ => rfl

private theorem exactStep_tren (hc : cmp.head = .terms) (fuel : Nat) (S : Sig)
    {rec : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)} (hrec : LevelsOk rec) :
    ∀ {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}, Renames ρ Δ Γ → ∀ (Φ : FaceCtx d) (t : Tm d n),
    inferCodeLvlExactStep fuel S rec Φ Δ (t.tren ρ) = inferCodeLvlExactStep fuel S rec Φ Γ t
  | _, _, _, _, _, _, h, Φ, .cEmpty _ | _, _, _, _, _, _, h, Φ, .cUnit _ | _, _, _, _, _, _, h, Φ, .cBool _
  | _, _, _, _, _, _, h, Φ, .cNat _ | _, _, _, _, _, _, h, Φ, .cU _ _ | _, _, _, _, _, _, h, Φ, .cS1 _ => rfl
  | _, _, _, _, _, _, h, Φ, .cPi _ _ | _, _, _, _, _, _, h, Φ, .cSigma _ _ | _, _, _, _, _, _, h, Φ, .cQuot _ _ => rfl
  | _, _, _, _, _, _, h, Φ, .cSum a b => two (exactStep_tren hc fuel S hrec h Φ a) (exactStep_tren hc fuel S hrec h Φ b)
  | _, _, _, _, _, _, h, Φ, .cPushout a b c _ _ => three (exactStep_tren hc fuel S hrec h Φ a) (exactStep_tren hc fuel S hrec h Φ b) (exactStep_tren hc fuel S hrec h Φ c)
  | _, _, _, _, _, _, h, Φ, .cPathP a _ _ => exactStep_tren hc fuel S hrec h.dshiftFast Φ.dshiftFast a
  | _, _, _, _, _, _, h, Φ, .cGlue _ _ _ b => exactStep_tren hc fuel S hrec h Φ b
  | _, _, _, _, _, _, h, Φ, .lift a => congrArg (CheckOutcome.map (Option.map Lvl.succ)) (exactStep_tren hc fuel S hrec h Φ a)
  | _, _, _, _, _, _, h, Φ, .cList a | _, _, _, _, _, _, h, Φ, .cTrunc a | _, _, _, _, _, _, h, Φ, .cId a _ _ =>
      exactStep_tren hc fuel S hrec h Φ a
  | _, _, _, _, _, _, h, Φ, .app f u => by
      have fb := byType_tren hc h fuel S Φ (.app f u) (hrec.same h Φ (t := .app f u) rfl)
      cases f with
      | lam A b => cases b with
        | var x =>
            revert fb
            refine Fin.cases (fun _ => ?_) (fun _ fb => ?_) x
            · refine CheckOutcome.bind_same (headTy_tren hc h fuel S Φ A) fun T => ?_
              have again := hrec.same h Φ (t := .app (.lam A (.var 0)) u) rfl
              cases T with
              | leaf a => cases a <;> first | rfl | exact again
              | _ => exact again
            · exact fb
        | _ => exact fb
      | _ => exact fb
  | _, _, _, _, _, _, h, Φ, .var a => byType_tren hc h fuel S Φ (.var a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .const a b => byType_tren hc h fuel S Φ (.const a b) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .tt => byType_tren hc h fuel S Φ (.tt) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .true => byType_tren hc h fuel S Φ (.true) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .false => byType_tren hc h fuel S Φ (.false) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .zero => byType_tren hc h fuel S Φ (.zero) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .natLit a => byType_tren hc h fuel S Φ (.natLit a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .nil => byType_tren hc h fuel S Φ (.nil) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .base => byType_tren hc h fuel S Φ (.base) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .abort => byType_tren hc h fuel S Φ (.abort) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .fst a => byType_tren hc h fuel S Φ (.fst a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .snd a => byType_tren hc h fuel S Φ (.snd a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .succ a => byType_tren hc h fuel S Φ (.succ a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .inl a => byType_tren hc h fuel S Φ (.inl a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .inr a => byType_tren hc h fuel S Φ (.inr a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .inTrunc a => byType_tren hc h fuel S Φ (.inTrunc a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .quotIn a => byType_tren hc h fuel S Φ (.quotIn a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .inlP a => byType_tren hc h fuel S Φ (.inlP a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .inrP a => byType_tren hc h fuel S Φ (.inrP a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .pair a b => byType_tren hc h fuel S Φ (.pair a b) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .cons a b => byType_tren hc h fuel S Φ (.cons a b) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .papp a b => byType_tren hc h fuel S Φ (.papp a b) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .quotEq a b c d => byType_tren hc h fuel S Φ (.quotEq a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .glueP a b c d => byType_tren hc h fuel S Φ (.glueP a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .coeHit a b c d => byType_tren hc h fuel S Φ (.coeHit a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .emptyRec a b => byType_tren hc h fuel S Φ (.emptyRec a b) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .boolRec a b c d => byType_tren hc h fuel S Φ (.boolRec a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .natRec a b c d => byType_tren hc h fuel S Φ (.natRec a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .sumRec a b c d => byType_tren hc h fuel S Φ (.sumRec a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .lam a b => byType_tren hc h fuel S Φ (.lam a b) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .plam a => byType_tren hc h fuel S Φ (.plam a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .split a b c d => byType_tren hc h fuel S Φ (.split a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .com a b c d e f => byType_tren hc h fuel S Φ (.com a b c d e f) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .fhcom a b c d e f => byType_tren hc h fuel S Φ (.fhcom a b c d e f) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .ann a b => byType_tren hc h fuel S Φ (.ann a b) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .glueTm a b c d e f => byType_tren hc h fuel S Φ (.glueTm a b c d e f) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .unglue a b c d => byType_tren hc h fuel S Φ (.unglue a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .listRec a b c d => byType_tren hc h fuel S Φ (.listRec a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .loop a => byType_tren hc h fuel S Φ (.loop a) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .s1Rec a b c d => byType_tren hc h fuel S Φ (.s1Rec a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .squash a b c => byType_tren hc h fuel S Φ (.squash a b c) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .truncRec a b c d => byType_tren hc h fuel S Φ (.truncRec a b c d) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .idIn a b => byType_tren hc h fuel S Φ (.idIn a b) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .idRec a b c d e => byType_tren hc h fuel S Φ (.idRec a b c d e) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .quotTrunc a b c d e f => byType_tren hc h fuel S Φ (.quotTrunc a b c d e f) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .quotRec a b c d e => byType_tren hc h fuel S Φ (.quotRec a b c d e) (hrec.same h Φ rfl)
  | _, _, _, _, _, _, h, Φ, .pushoutRec a b c d e => byType_tren hc h fuel S Φ (.pushoutRec a b c d e) (hrec.same h Φ rfl)

private theorem inferCodeLvlExact_tren (hc : cmp.head = .terms) (S : Sig) : ∀ fuel : Nat,
    LevelsOk (fun Φ Γ t => inferCodeLvlExact fuel S Φ Γ t)
  | 0 => ⟨fun h Φ t _ e => by subst e; exact exactStep_tren hc 0 S ⟨fun _ _ _ _ _ => rfl⟩ h Φ t⟩
  | fuel + 1 => ⟨fun h Φ t _ e => by
      subst e
      refine exactStep_tren hc (fuel + 1) S ⟨fun h Φ t _ e => ?_⟩ h Φ t
      subst e
      refine CheckOutcome.bind_same (headTm_tren hc h (fuel + 1) true S Φ t) fun t1 => ?_
      simp only [h.tm_inj]
      split
      · rfl
      · exact (inferCodeLvlExact_tren hc S fuel).same h Φ rfl⟩

omit cmp in
private theorem levels_equal {f f' g g' : CheckOutcome (Option Lvl)} (hf : f' = f) (hg : g' = g) :
    (f'.bind fun
      | none => .ok none
      | some l1 => g'.bind fun
        | none => .ok none
        | some l2 => if Lvl.eqDec l1 l2 then .ok (some l2) else .ok none) =
    f.bind fun
      | none => .ok none
      | some l1 => g.bind fun
        | none => .ok none
        | some l2 => if Lvl.eqDec l1 l2 then .ok (some l2) else .ok none := by rw [hf, hg]

mutual
private theorem inferCodeLvl_same (hc : cmp.head = .terms) (fuel : Nat) (S : Sig) :
    ∀ {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}, Renames ρ Δ Γ → ∀ (Φ : FaceCtx d) (t : Tm d n),
    inferCodeLvl fuel S Φ Δ (t.tren ρ) = inferCodeLvl fuel S Φ Γ t
  | _, _, _, _, _, _, h, Φ, .cEmpty _ | _, _, _, _, _, _, h, Φ, .cUnit _ | _, _, _, _, _, _, h, Φ, .cBool _ | _, _, _, _, _, _, h, Φ, .cNat _ | _, _, _, _, _, _, h, Φ, .cU _ _ | _, _, _, _, _, _, h, Φ, .cS1 _ => rfl
  | _, _, _, _, _, _, h, Φ, .cSum a b => two (inferCodeLvl_same hc fuel S h Φ a) (inferCodeLvl_same hc fuel S h Φ b)
  | _, _, _, _, _, _, h, Φ, .cPi a b => two (inferCodeLvl_same hc fuel S h Φ a) (inferCodeLvl_same hc fuel S (h.snoc (.el a)) Φ b)
  | _, _, _, _, _, _, h, Φ, .cSigma a b => two (inferCodeLvl_same hc fuel S h Φ a) (inferCodeLvl_same hc fuel S (h.snoc (.el a)) Φ b)
  | _, _, _, _, _, _, h, Φ, .cPathP a _ _ => inferCodeLvl_same hc fuel S h.dshiftFast Φ.dshiftFast a
  | _, _, _, _, _, _, h, Φ, .cGlue φ t _ b => levels_equal (inferCodeLvl_same hc fuel S h (φ :: Φ) t) (inferCodeLvl_same hc fuel S h Φ b)
  | _, _, _, _, _, _, h, Φ, .lift a => congrArg (CheckOutcome.map (Option.map Lvl.succ)) (inferCodeLvl_same hc fuel S h Φ a)
  | _, _, _, _, _, _, h, Φ, .cList a | _, _, _, _, _, _, h, Φ, .cTrunc a | _, _, _, _, _, _, h, Φ, .cId a _ _ =>
      inferCodeLvl_same hc fuel S h Φ a
  | _, _, _, _, _, _, h, Φ, .cQuot a r => two (inferCodeLvl_same hc fuel S h Φ a)
      (inferCodeLvl_same hc fuel S ((h.snoc (.el a)).snoc_eq (A := (Ty.el a).tshiftFast) (by rename_in)) Φ r)
  | _, _, _, _, _, _, h, Φ, .cPushout a b c _ _ => three (inferCodeLvl_same hc fuel S h Φ a) (inferCodeLvl_same hc fuel S h Φ b)
      (inferCodeLvl_same hc fuel S h Φ c)
  | _, _, _, _, _, _, h, Φ, .app f u => by
      refine then_same ((inferCodeLvlExact_tren hc S fuel).same h Φ (t := .app f u) rfl) fun l => ?_
      cases l with
      | some _ => rfl
      | none =>
          have b := inferBodyLvl_same hc fuel S h 0 Φ f
          simp only []
          split
          · rfl
          · rfl
          · exact b
  | _, _, _, _, _, _, h, Φ, .var a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .var a) rfl
  | _, _, _, _, _, _, h, Φ, .const a b => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .const a b) rfl
  | _, _, _, _, _, _, h, Φ, .tt => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .tt) rfl
  | _, _, _, _, _, _, h, Φ, .true => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .true) rfl
  | _, _, _, _, _, _, h, Φ, .false => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .false) rfl
  | _, _, _, _, _, _, h, Φ, .zero => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .zero) rfl
  | _, _, _, _, _, _, h, Φ, .natLit a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .natLit a) rfl
  | _, _, _, _, _, _, h, Φ, .nil => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .nil) rfl
  | _, _, _, _, _, _, h, Φ, .base => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .base) rfl
  | _, _, _, _, _, _, h, Φ, .abort => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .abort) rfl
  | _, _, _, _, _, _, h, Φ, .fst a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .fst a) rfl
  | _, _, _, _, _, _, h, Φ, .snd a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .snd a) rfl
  | _, _, _, _, _, _, h, Φ, .succ a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .succ a) rfl
  | _, _, _, _, _, _, h, Φ, .inl a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .inl a) rfl
  | _, _, _, _, _, _, h, Φ, .inr a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .inr a) rfl
  | _, _, _, _, _, _, h, Φ, .inTrunc a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .inTrunc a) rfl
  | _, _, _, _, _, _, h, Φ, .quotIn a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .quotIn a) rfl
  | _, _, _, _, _, _, h, Φ, .inlP a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .inlP a) rfl
  | _, _, _, _, _, _, h, Φ, .inrP a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .inrP a) rfl
  | _, _, _, _, _, _, h, Φ, .pair a b => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .pair a b) rfl
  | _, _, _, _, _, _, h, Φ, .cons a b => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .cons a b) rfl
  | _, _, _, _, _, _, h, Φ, .papp a b => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .papp a b) rfl
  | _, _, _, _, _, _, h, Φ, .quotEq a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .quotEq a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .glueP a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .glueP a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .coeHit a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .coeHit a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .emptyRec a b => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .emptyRec a b) rfl
  | _, _, _, _, _, _, h, Φ, .boolRec a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .boolRec a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .natRec a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .natRec a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .sumRec a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .sumRec a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .lam a b => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .lam a b) rfl
  | _, _, _, _, _, _, h, Φ, .plam a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .plam a) rfl
  | _, _, _, _, _, _, h, Φ, .split a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .split a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .com a b c d e f => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .com a b c d e f) rfl
  | _, _, _, _, _, _, h, Φ, .fhcom a b c d e f => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .fhcom a b c d e f) rfl
  | _, _, _, _, _, _, h, Φ, .ann a b => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .ann a b) rfl
  | _, _, _, _, _, _, h, Φ, .glueTm a b c d e f => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .glueTm a b c d e f) rfl
  | _, _, _, _, _, _, h, Φ, .unglue a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .unglue a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .listRec a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .listRec a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .loop a => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .loop a) rfl
  | _, _, _, _, _, _, h, Φ, .s1Rec a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .s1Rec a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .squash a b c => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .squash a b c) rfl
  | _, _, _, _, _, _, h, Φ, .truncRec a b c d => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .truncRec a b c d) rfl
  | _, _, _, _, _, _, h, Φ, .idIn a b => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .idIn a b) rfl
  | _, _, _, _, _, _, h, Φ, .idRec a b c d e => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .idRec a b c d e) rfl
  | _, _, _, _, _, _, h, Φ, .quotTrunc a b c d e f => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .quotTrunc a b c d e f) rfl
  | _, _, _, _, _, _, h, Φ, .quotRec a b c d e => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .quotRec a b c d e) rfl
  | _, _, _, _, _, _, h, Φ, .pushoutRec a b c d e => (inferCodeLvlExact_tren hc S fuel).same h Φ (t := .pushoutRec a b c d e) rfl

private theorem inferBodyLvl_same (hc : cmp.head = .terms) (fuel : Nat) (S : Sig) :
    ∀ {d m n : Nat} {ρ : TRen m n} {Δ : Ctx d m} {Γ : Ctx d n}, Renames ρ Δ Γ → ∀ (k : Nat) (Φ : FaceCtx d) (t : Tm d n),
    inferBodyLvl fuel S k Φ Δ (t.tren ρ) = inferBodyLvl fuel S k Φ Γ t
  | _, _, _, _, _, _, h, k, Φ, .app f _ => inferBodyLvl_same hc fuel S h (k + 1) Φ f
  | _, _, _, _, _, _, h, k + 1, Φ, .lam _ b => inferBodyLvl_same hc fuel S (h.snoc_eq rfl) k Φ b
  | _, _, _, _, _, _, h, 0, Φ, .lam _ b => inferCodeLvl_same hc fuel S (h.snoc_eq rfl) Φ b
  | _, _, _, _, _, _, _, _, _, .var _ | _, _, _, _, _, _, _, _, _, .const _ _ | _, _, _, _, _, _, _, _, _, .tt
  | _, _, _, _, _, _, _, _, _, .true | _, _, _, _, _, _, _, _, _, .false | _, _, _, _, _, _, _, _, _, .zero
  | _, _, _, _, _, _, _, _, _, .natLit _ | _, _, _, _, _, _, _, _, _, .nil | _, _, _, _, _, _, _, _, _, .base
  | _, _, _, _, _, _, _, _, _, .abort | _, _, _, _, _, _, _, _, _, .cEmpty _ | _, _, _, _, _, _, _, _, _, .cUnit _
  | _, _, _, _, _, _, _, _, _, .cBool _ | _, _, _, _, _, _, _, _, _, .cNat _ | _, _, _, _, _, _, _, _, _, .cS1 _
  | _, _, _, _, _, _, _, _, _, .cU _ _ | _, _, _, _, _, _, _, _, _, .fst _ | _, _, _, _, _, _, _, _, _, .snd _
  | _, _, _, _, _, _, _, _, _, .succ _ | _, _, _, _, _, _, _, _, _, .inl _ | _, _, _, _, _, _, _, _, _, .inr _
  | _, _, _, _, _, _, _, _, _, .inTrunc _ | _, _, _, _, _, _, _, _, _, .cTrunc _ | _, _, _, _, _, _, _, _, _, .cList _
  | _, _, _, _, _, _, _, _, _, .lift _ | _, _, _, _, _, _, _, _, _, .quotIn _ | _, _, _, _, _, _, _, _, _, .inlP _
  | _, _, _, _, _, _, _, _, _, .inrP _ | _, _, _, _, _, _, _, _, _, .pair _ _ | _, _, _, _, _, _, _, _, _, .cons _ _
  | _, _, _, _, _, _, _, _, _, .cSum _ _ | _, _, _, _, _, _, _, _, _, .cPi _ _ | _, _, _, _, _, _, _, _, _, .cSigma _ _
  | _, _, _, _, _, _, _, _, _, .papp _ _ | _, _, _, _, _, _, _, _, _, .quotEq _ _ _ _
  | _, _, _, _, _, _, _, _, _, .glueP _ _ _ _ | _, _, _, _, _, _, _, _, _, .coeHit _ _ _ _
  | _, _, _, _, _, _, _, _, _, .emptyRec _ _ | _, _, _, _, _, _, _, _, _, .boolRec _ _ _ _
  | _, _, _, _, _, _, _, _, _, .natRec _ _ _ _ | _, _, _, _, _, _, _, _, _, .sumRec _ _ _ _
  | _, _, _, _, _, _, _, _, _, .plam _ | _, _, _, _, _, _, _, _, _, .split _ _ _ _
  | _, _, _, _, _, _, _, _, _, .com _ _ _ _ _ _ | _, _, _, _, _, _, _, _, _, .fhcom _ _ _ _ _ _
  | _, _, _, _, _, _, _, _, _, .ann _ _ | _, _, _, _, _, _, _, _, _, .cPathP _ _ _
  | _, _, _, _, _, _, _, _, _, .cGlue _ _ _ _ | _, _, _, _, _, _, _, _, _, .glueTm _ _ _ _ _ _
  | _, _, _, _, _, _, _, _, _, .unglue _ _ _ _ | _, _, _, _, _, _, _, _, _, .listRec _ _ _ _
  | _, _, _, _, _, _, _, _, _, .loop _ | _, _, _, _, _, _, _, _, _, .s1Rec _ _ _ _
  | _, _, _, _, _, _, _, _, _, .squash _ _ _ | _, _, _, _, _, _, _, _, _, .truncRec _ _ _ _
  | _, _, _, _, _, _, _, _, _, .idIn _ _ | _, _, _, _, _, _, _, _, _, .idRec _ _ _ _ _
  | _, _, _, _, _, _, _, _, _, .cId _ _ _ | _, _, _, _, _, _, _, _, _, .quotTrunc _ _ _ _ _ _
  | _, _, _, _, _, _, _, _, _, .quotRec _ _ _ _ _ | _, _, _, _, _, _, _, _, _, .cQuot _ _
  | _, _, _, _, _, _, _, _, _, .pushoutRec _ _ _ _ _ | _, _, _, _, _, _, _, _, _, .cPushout _ _ _ _ _ => rfl
end

/-- The level of a renamed code is the level of the code. -/
theorem inferCodeLvl_tren (hc : cmp.head = .terms) (h : Renames ρ Δ Γ) (fuel : Nat) (S : Sig) (Φ : FaceCtx d) {t : Tm d n} {t' : Tm d m}
    (e : t' = t.tren ρ) : inferCodeLvl fuel S Φ Δ t' = inferCodeLvl fuel S Φ Γ t := e ▸ inferCodeLvl_same hc fuel S h Φ t

end

end Feijoa.Kernel

import Feijoa.Extract.Residualize.ExtRel

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 6. Type-Directed Verified Lowerer (`lowerTmWith`, `lowerTm`) -/

/-- Result of lowering a core term `t : Tm 0 n` in erased context `irΓ`. -/
structure LowerRes (n : Nat) (irΓ : List IRTy) where
  ty : Ty 0 n
  irTy : Option IRTy
  expr : OptIRExpr irΓ irTy

/-- Cast a lowered expression's `irTy` along a type equality witness `h : e1 = e2`. -/
def castOptIR {irΓ : List IRTy} {e1 e2 : Option IRTy} (h : e1 = e2)
    (o : OptIRExpr irΓ e1) : OptIRExpr irΓ e2 :=
  h ▸ o

/-- Finalize a synthesized `LowerRes` against an optional expected core type `E`. -/
def finishLower {n : Nat} {irΓ : List IRTy}
    (expected : Option (Ty 0 n)) (res : LowerRes n irΓ) :
    Except ExtractErr (LowerRes n irΓ) :=
  match expected with
  | none => .ok res
  | some E => do
      let shE ← eraseCoreShape E
      if eraseShape res.ty = shE then
        if h : res.irTy = shE.toIR then
          .ok { ty := E, irTy := shE.toIR, expr := castOptIR h res.expr }
        else
          .error .irTypeMismatch
      else
        .error .irTypeMismatch

/-- Require a `LowerRes` to have a specific `IRTy` `T`. -/
def expectIR {n : Nat} {irΓ : List IRTy} (T : IRTy) (res : LowerRes n irΓ) :
    Except ExtractErr (IRExpr irΓ T) :=
  match res with
  | ⟨_, none, .erased⟩ => .error .irTypeMismatch
  | ⟨_, some T', .kept e⟩ =>
      if h : T' = T then .ok (h ▸ e) else .error .irTypeMismatch

theorem expectIR_ok {n : Nat} {irΓ : List IRTy} {T : IRTy} {res : LowerRes n irΓ}
    {e : IRExpr irΓ T} (h : expectIR T res = .ok e) :
    res = { ty := res.ty, irTy := some T, expr := .kept e } := by
  cases res with
  | mk rty rir rex =>
      cases rex with
      | erased => simp [expectIR] at h
      | kept e' =>
          rename_i T'
          simp only [expectIR] at h
          by_cases hT : T' = T
          · subst hT
            simp only [↓reduceDIte, Except.ok.injEq] at h
            subst h; rfl
          · simp [hT] at h

/-- Soundness predicate for a lowered result `res` of term `t : T_true` in context `ec`. -/
def LowerSound (S : Sig) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (T_true : Ty 0 n)
    (expected : Option (Ty 0 n)) (res : LowerRes n irΓ) : Prop :=
  res.irTy = eraseTyOpt res.ty ∧
  TyEq S [] Γ res.ty T_true ∧
  (∀ E, expected = some E → E.isF2Skeleton = true → res.ty = E) ∧
  (∀ γ ρ, SubExtRel S ec γ ρ →
    ExtRelSh S (res.ty.tsubst γ) (t.tsubst γ) (eraseShape res.ty) res.irTy (res.expr.eval ρ))

theorem finishLower_sound {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} (expected : Option (Ty 0 n))
    (hExp : ∀ E, expected = some E → T_true = E)
    {res out : LowerRes n irΓ}
    (hRes : LowerSound S ec t T_true none res)
    (hFin : finishLower expected res = .ok out) :
    LowerSound S ec t T_true expected out := by
  obtain ⟨hIr, hTyEq, _, hRel⟩ := hRes
  cases expected with
  | none =>
      simp only [finishLower, Except.ok.injEq] at hFin
      subst hFin
      exact ⟨hIr, hTyEq, (fun _ h _ => by cases h), hRel⟩
  | some E =>
      simp only [finishLower] at hFin
      obtain ⟨shE, hEraseE, h1⟩ := except_ok_bind hFin
      by_cases hSh : eraseShape res.ty = shE
      · simp only [hSh, ↓reduceIte] at h1
        by_cases heq : res.irTy = shE.toIR
        · simp only [heq, ↓reduceDIte, Except.ok.injEq] at h1
          subst h1
          have hTE : T_true = E := hExp E rfl
          subst T_true
          have hShE : shE = eraseShape E := (eraseCoreShape_ok_eq hEraseE).1
          refine ⟨by dsimp only; rw [hShE]; rfl, .refl (hTyEq.tyWfs hSig).2, fun _ hE _ => by cases hE; rfl, ?_⟩
          intro γ ρ hρ
          have hRel0 := hRel γ ρ hρ
          have hTySub : TyEq S [] .nil (res.ty.tsubst γ) (E.tsubst γ) := hTyEq.tsubst .nil hρ.subValid
          have hConv := ExtRelSh.conv hTySub hRel0
          rw [hSh, hShE] at hConv
          cases res with
          | mk rty rir rex =>
              dsimp only at heq hConv ⊢
              cases heq
              exact hConv
        · simp [heq] at h1
      · simp [hSh] at h1

theorem lowerSound_of_tmRed {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t t' : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)} {res : LowerRes n irΓ}
    (ht : HasType S [] Γ t T_true) (hred : TmRed S t t')
    (hS : LowerSound S ec t' T_true exp res) :
    LowerSound S ec t T_true exp res := by
  obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := hS
  refine ⟨hIr, hRTy, hRExp, fun γ ρ hρ => ?_⟩
  have hOrigTy : HasType S [] .nil (t.tsubst γ) (res.ty.tsubst γ) :=
    (HasType.conv ht hRTy.sym).tsubst .nil hρ.subValid
  have hStep : CStep S (t.tsubst γ) (t'.tsubst γ) := .red (hred.tsubst γ)
  obtain ⟨hTmEq, _⟩ := hStep.preserves hSig hOrigTy
  exact ExtRelSh.expand hSig hOrigTy (.single hStep) hTmEq (hRRel γ ρ hρ)

theorem tyEq_closedShift {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A B : Ty 0 0} (hΓ : CtxWf S [] Γ) (h : TyEq S [] .nil A B) :
    TyEq S [] Γ (A.closedShift (d := d) (n := n)) (B.closedShift (d := d) (n := n)) := by
  unfold Ty.closedShift
  exact (h.dsubst DSub.closed).tren hΓ (fun x => Fin.elim0 x)

theorem lowerRes_ir_extRelSh {S : Sig}
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Ty 0 n)} {res : LowerRes n irΓ}
    {T : IRTy} {e : IRExpr irΓ T}
    (hS : LowerSound S ec t T_true exp res) (hEx : expectIR T res = .ok e)
    {γ : TSub 0 0 n} {ρ : EnvIR irΓ} (hρ : SubExtRel S ec γ ρ) :
    ExtRelSh S (T_true.tsubst γ) (t.tsubst γ) (eraseShape res.ty) (some T) (e.eval ρ) := by
  obtain ⟨_, hTyEq, _, hRel⟩ := hS
  have hEq := expectIR_ok hEx
  have hConv := ExtRelSh.conv (hTyEq.tsubst .nil hρ.subValid) (hRel γ ρ hρ)
  rw [hEq] at hConv
  exact hConv

theorem extRelSh_erased {S : Sig} {n : Nat} {A : Ty 0 0} {B : Ty 0 n} {t : Tm 0 0}
    (hEr : eraseTyOpt B = none) (ht : HasType S [] .nil t A) :
    ExtRelSh S A t (eraseShape B) none () := by
  rw [eraseShape_eq_erased_of_toIR_none hEr]; exact ht

/-- Helper lowering one branch of `sumRec` into `IRExpr (eX.getD .unit :: irΓ) T`. -/
def lowerSumBranch {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (X : Ty 0 n) (eX : Option IRTy) (hX : eraseTyOpt X = eX)
    (T : IRTy)
    (run : {irΓ' : List IRTy} → ECtx (n + 1) (.snoc Γ X) irΓ' → Except ExtractErr (LowerRes (n + 1) irΓ')) :
    Except ExtractErr (IRExpr (eX.getD .unit :: irΓ) T) :=
  match eX, hX with
  | some _, h => do
      let r ← run (.keep h ec)
      expectIR T r
  | none, h => do
      let r ← run (.drop h ec)
      let ir0 ← expectIR T r
      .ok (ir0.weaken1 (B := .unit))

/-- Helper lowering the `cons` branch of `listRec` into
    `IRExpr (T :: .list (eA.getD .unit) :: eA.getD .unit :: irΓ) T`. -/
def lowerListBranch {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (A : Ty 0 n) (C' : Ty 0 (n + 1))
    (eA : Option IRTy) (hA : eraseTyOpt A = eA)
    (T : IRTy) (hC : eraseTyOpt C' = some T)
    (run : {irΓ' : List IRTy} →
      ECtx (n + 3) (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive)) irΓ' →
      Except ExtractErr (LowerRes (n + 3) irΓ')) :
    Except ExtractErr (IRExpr (T :: .list (eA.getD .unit) :: eA.getD .unit :: irΓ) T) :=
  match eA, hA with
  | some tA, h =>
      let ec1 : ECtx (n + 1) (.snoc Γ A) (tA :: irΓ) := .keep h ec
      let hLA : eraseTyOpt (.list A.tshift) = some (.list tA) := by
        simp only [eraseTyOpt, eraseShape, EShape.toIR, eraseShape_tshift]
        rw [show (eraseShape A).toIR = some tA from h]; rfl
      let ec2 : ECtx (n + 2) (.snoc (.snoc Γ A) (.list A.tshift)) (.list tA :: tA :: irΓ) :=
        .keep hLA ec1
      let hCm : eraseTyOpt (C'.tren TRen.listMotive) = some T := by
        rw [eraseTyOpt_tren]; exact hC
      let ec3 : ECtx (n + 3) (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive))
          (T :: .list tA :: tA :: irΓ) := .keep hCm ec2
      do
        let r ← run ec3
        expectIR T r
  | none, h =>
      let ec1 : ECtx (n + 1) (.snoc Γ A) irΓ := .drop h ec
      let hLA : eraseTyOpt (.list A.tshift) = some (.list .unit) := by
        simp only [eraseTyOpt, eraseShape, EShape.toIR, eraseShape_tshift]
        rw [show (eraseShape A).toIR = none from h]; rfl
      let ec2 : ECtx (n + 2) (.snoc (.snoc Γ A) (.list A.tshift)) (.list .unit :: irΓ) :=
        .keep hLA ec1
      let hCm : eraseTyOpt (C'.tren TRen.listMotive) = some T := by
        rw [eraseTyOpt_tren]; exact hC
      let ec3 : ECtx (n + 3) (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive))
          (T :: .list .unit :: irΓ) := .keep hCm ec2
      do
        let r ← run ec3
        let ir0 ← expectIR T r
        .ok (ir0.rename (IRRen.lift (IRRen.lift (fun m => .there m))))

/-- Lower a core term `t : Tm 0 n` structurally on `t`, performing `F3` type normalization,
    static `Glue`/`ua`/`com`/`Π`/`Σ` residualization, `IRExpr.letIn` β-sharing, and
    opt-in `--lift-bool` hoisting (`liftBool = true`), delegating recursive reductions
    and `.const` unfolding to `lowerNext`. -/
def lowerTmWith (liftBool : Bool) (normFuel : Nat)
    (lowerNext : List DeclId → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ))
    (S : Sig) (chain : List DeclId)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (expected : Option (Ty 0 n)) :
    Except ExtractErr (LowerRes n irΓ) :=
  -- Short-circuit: normalize expected type (decoding `El`/static `Glue`) and erase irrelevant types directly!
  match expected with
  | some E =>
      match extNormTy normFuel S E with
      | none => .error (.fuelExhausted chain)
      | some E' =>
          match eraseCoreTy E' with
          | .error err => .error err
          | .ok none => .ok { ty := E', irTy := none, expr := .erased }
          | .ok (some _) => lowerBody t (some E')
  | none => lowerBody t none
where
  lowerBody : Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)
    | .var x, exp =>
        match ec.lookup x with
        | .erased _ =>
            finishLower exp { ty := Γ.lookupFast x, irTy := none, expr := .erased }
        | .kept T _ m =>
            finishLower exp { ty := Γ.lookupFast x, irTy := some T, expr := .kept (.var m) }
    | .const c ls, exp =>
        match S.lookup c with
        | none => .error (.unknownEntry c)
        | some ⟨_, .axiomDecl, _⟩ => .error (.dependsOnAxiom (chain ++ [c]) c)
        | some ⟨_, .opaqueDecl _, _⟩ => .error (.dependsOnOpaque (chain ++ [c]) c)
        | some ⟨A, .defDecl body, u⟩ =>
            if ls.length = u then
              let A_inst := A.lsubst ls
              let body_inst := body.lsubst ls
              match extNormTy normFuel S A_inst with
              | none => .error (.fuelExhausted (chain ++ [c]))
              | some A' =>
                  match eraseCoreTy A' with
                  | .error err => .error err
                  | .ok none =>
                      finishLower exp { ty := A'.closedShiftFast, irTy := none, expr := .erased }
                  | .ok (some _) => do
                      let res ← lowerNext (chain ++ [c]) .nil body_inst (some A')
                      finishLower exp
                        { ty := A'.closedShiftFast, irTy := res.irTy, expr := res.expr.weakenClosed }
            else
              .error .nonDataExportType
    | .emptyRec _ _, _ => .error .unsupportedEmptyType
    | .tt, exp => finishLower exp { ty := .unit, irTy := some .unit, expr := .kept .unitLit }
    | .true, exp => finishLower exp { ty := .bool, irTy := some .bool, expr := .kept (.bLit true) }
    | .false, exp => finishLower exp { ty := .bool, irTy := some .bool, expr := .kept (.bLit false) }
    | .boolRec C scr u0 u1, exp =>
        match extNormTy normFuel S C with
        | none => .error (.fuelExhausted chain)
        | some C' => do
            let eC ← eraseCoreTy C'
            match eC with
            | none => finishLower exp { ty := C'.tsubst1Fast scr, irTy := none, expr := .erased }
            | some T => do
                let rScr ← lowerNext chain ec scr (some .bool)
                let irScr ← expectIR .bool rScr
                let r0 ← lowerNext chain ec u0 (some (C'.tsubst1Fast .true))
                let ir0 ← expectIR T r0
                let r1 ← lowerNext chain ec u1 (some (C'.tsubst1Fast .false))
                let ir1 ← expectIR T r1
                finishLower exp { ty := C'.tsubst1Fast scr, irTy := some T, expr := .kept (.ite irScr ir0 ir1) }
    | .zero, exp => finishLower exp { ty := .nat, irTy := some .nat, expr := .kept (.nLit 0) }
    | .natLit k, exp => finishLower exp { ty := .nat, irTy := some .nat, expr := .kept (.nLit k) }
    | .succ u, exp => do
        let rU ← lowerNext chain ec u (some .nat)
        let irU ← expectIR .nat rU
        finishLower exp { ty := .nat, irTy := some .nat, expr := .kept (.succ irU) }
    | .natRec C z s scr, exp =>
        match extNormTy normFuel S C with
        | none => .error (.fuelExhausted chain)
        | some C' =>
            match hC : eraseCoreTy C' with
            | .error err => .error err
            | .ok none => finishLower exp { ty := C'.tsubst1Fast scr, irTy := none, expr := .erased }
            | .ok (some T) => do
                let rScr ← lowerNext chain ec scr (some .nat)
                let irScr ← expectIR .nat rScr
                let rZ ← lowerNext chain ec z (some (C'.tsubst1Fast .zero))
                let irZ ← expectIR T rZ
                let ec1 : ECtx (n + 1) (.snoc Γ .nat) (.nat :: irΓ) := .keep rfl ec
                let ec2 : ECtx (n + 2) (.snoc (.snoc Γ .nat) C') (T :: .nat :: irΓ) :=
                  .keep (eraseCoreTy_ok_eq hC).symm ec1
                let rS ← lowerNext chain ec2 s (some (C'.tsubstFast .natStep))
                let irS ← expectIR T rS
                finishLower exp
                  { ty := C'.tsubst1Fast scr, irTy := some T, expr := .kept (.natFold irZ irS irScr) }
    | .inl u, some (.sum A B) => do
        let eA ← eraseCoreTy A
        let eB ← eraseCoreTy B
        let tB := eB.getD .unit
        match eA with
        | none => .ok { ty := .sum A B, irTy := some (.sum .unit tB), expr := .kept (.inl .unitLit) }
        | some tA => do
            let rU ← lowerNext chain ec u (some A)
            let irU ← expectIR tA rU
            .ok { ty := .sum A B, irTy := some (.sum tA tB), expr := .kept (.inl irU) }
    | .inl _, some _ => .error .expectedSum
    | .inl _, none => .error .cannotInfer
    | .inr v, some (.sum A B) => do
        let eA ← eraseCoreTy A
        let eB ← eraseCoreTy B
        let tA := eA.getD .unit
        match eB with
        | none => .ok { ty := .sum A B, irTy := some (.sum tA .unit), expr := .kept (.inr .unitLit) }
        | some tB => do
            let rV ← lowerNext chain ec v (some B)
            let irV ← expectIR tB rV
            .ok { ty := .sum A B, irTy := some (.sum tA tB), expr := .kept (.inr irV) }
    | .inr _, some _ => .error .expectedSum
    | .inr _, none => .error .cannotInfer
    | .sumRec C u v scr, exp =>
        match extNormTy normFuel S C with
        | none => .error (.fuelExhausted chain)
        | some C' => do
            let eC ← eraseCoreTy C'
            match eC with
            | none => finishLower exp { ty := C'.tsubst1Fast scr, irTy := none, expr := .erased }
            | some T => do
                let rScr ← lowerNext chain ec scr none
                match rScr.ty with
                | .sum A B =>
                    match hA : eraseCoreTy A, hB : eraseCoreTy B with
                    | .error err, _ => .error err
                    | _, .error err => .error err
                    | .ok eA, .ok eB => do
                        let irScr ← expectIR (.sum (eA.getD .unit) (eB.getD .unit)) rScr
                        let irU ← lowerSumBranch ec A eA (eraseCoreTy_ok_eq hA).symm T
                          (fun ecA => lowerNext chain ecA u (some (C'.tsubstFast .inlSub)))
                        let irV ← lowerSumBranch ec B eB (eraseCoreTy_ok_eq hB).symm T
                          (fun ecB => lowerNext chain ecB v (some (C'.tsubstFast .inrSub)))
                        finishLower exp
                          { ty := C'.tsubst1Fast scr, irTy := some T, expr := .kept (.sumCase irU irV irScr) }
                | _ => .error .expectedSum
    | .lam A body, exp =>
        match extNormTy normFuel S A with
        | none => .error (.fuelExhausted chain)
        | some A' =>
            match hA : eraseCoreTy A' with
            | .error err => .error err
            | .ok (some tA) =>
                let ecA : ECtx (n + 1) (.snoc Γ A') (tA :: irΓ) :=
                  .keep (eraseCoreTy_ok_eq hA).symm ec
                match exp with
                | some (.pi A0 B0) => do
                    let rB ← lowerNext chain ecA body (some B0)
                    let lamRes : LowerRes n irΓ :=
                      match rB with
                      | ⟨_, none, .erased⟩ => { ty := .pi A' B0, irTy := none, expr := .erased }
                      | ⟨_, some tB, .kept eB⟩ =>
                          { ty := .pi A' B0, irTy := some (.arr tA tB), expr := .kept (.lam eB) }
                    finishLower (some (.pi A0 B0)) lamRes
                | some _ => .error .expectedPi
                | none => do
                    let rB ← lowerNext chain ecA body none
                    match rB with
                    | ⟨rBty, none, .erased⟩ => .ok { ty := .pi A' rBty, irTy := none, expr := .erased }
                    | ⟨rBty, some tB, .kept eB⟩ =>
                        .ok { ty := .pi A' rBty, irTy := some (.arr tA tB), expr := .kept (.lam eB) }
            | .ok none =>
                let ecA : ECtx (n + 1) (.snoc Γ A') irΓ :=
                  .drop (eraseCoreTy_ok_eq hA).symm ec
                match exp with
                | some (.pi A0 B0) => do
                    let rB ← lowerNext chain ecA body (some B0)
                    finishLower (some (.pi A0 B0))
                      { ty := .pi A' B0, irTy := rB.irTy, expr := rB.expr }
                | some _ => .error .expectedPi
                | none => do
                    let rB ← lowerNext chain ecA body none
                    .ok { ty := .pi A' rB.ty, irTy := rB.irTy, expr := rB.expr }
    | .app f u, exp =>
        match f with
        | .lam A body =>
            match extNormTy normFuel S A with
            | none => .error (.fuelExhausted chain)
            | some A' =>
                match hA : eraseCoreTy A' with
                | .ok (some tA) => do
                    let rU ← lowerNext chain ec u (some A')
                    let irU ← expectIR tA rU
                    let ecA : ECtx (n + 1) (.snoc Γ A') (tA :: irΓ) :=
                      .keep (eraseCoreTy_ok_eq hA).symm ec
                    match lowerNext chain ecA body none with
                    | .ok ⟨rBty, none, .erased⟩ =>
                        finishLower exp { ty := rBty.tsubst1Fast u, irTy := none, expr := .erased }
                    | .ok ⟨rBty, some tB, .kept eB⟩ =>
                        finishLower exp
                          { ty := rBty.tsubst1Fast u, irTy := some tB, expr := .kept (.letIn irU eB) }
                    | .error .cannotInfer | .error (.liveCubicalOp _) =>
                        lowerNext chain ec (body.tsubst1Fast u) exp
                    | .error err => .error err
                | _ => lowerNext chain ec (body.tsubst1Fast u) exp
        | _ =>
            let appDirect : Except ExtractErr (LowerRes n irΓ) :=
              match lowerNext chain ec f none with
              | .ok rF =>
                  match rF.ty with
                  | .pi A B => do
                      let eA ← eraseCoreTy A
                      let eB ← eraseCoreTy B
                      match eB with
                      | none => finishLower exp { ty := B.tsubst1Fast u, irTy := none, expr := .erased }
                      | some tB =>
                          match eA with
                          | none => do
                              let irF ← expectIR tB rF
                              finishLower exp { ty := B.tsubst1Fast u, irTy := some tB, expr := .kept irF }
                          | some tA => do
                              let irF ← expectIR (.arr tA tB) rF
                              let rU ← lowerNext chain ec u (some A)
                              let irU ← expectIR tA rU
                              finishLower exp
                                { ty := B.tsubst1Fast u, irTy := some tB, expr := .kept (.app irF irU) }
                  | _ => .error .expectedPi
              | .error err => .error err
            match appDirect with
            | .ok res => .ok res
            | .error (.liveCubicalOp _) | .error .cannotInfer | .error .irTypeMismatch | .error .expectedPi =>
                match extWhnfTm normFuel S f with
                | none => .error (.fuelExhausted chain)
                | some f' =>
                    if f' = f then appDirect
                    else lowerNext chain ec (.app f' u) exp
            | .error err => .error err
    | .pair u v, some (.sigma A B) => do
        let eA ← eraseCoreTy A
        let eB ← eraseCoreTy B
        match eA, eB with
        | none, none => .ok { ty := .sigma A B, irTy := none, expr := .erased }
        | some tA, none => do
            let rU ← lowerNext chain ec u (some A)
            let irU ← expectIR tA rU
            .ok { ty := .sigma A B, irTy := some tA, expr := .kept irU }
        | none, some tB => do
            let rV ← lowerNext chain ec v (some (B.tsubst1Fast u))
            let irV ← expectIR tB rV
            .ok { ty := .sigma A B, irTy := some tB, expr := .kept irV }
        | some tA, some tB => do
            let rU ← lowerNext chain ec u (some A)
            let irU ← expectIR tA rU
            let rV ← lowerNext chain ec v (some (B.tsubst1Fast u))
            let irV ← expectIR tB rV
            .ok { ty := .sigma A B, irTy := some (.pair tA tB), expr := .kept (.pair irU irV) }
    | .pair _ _, some _ => .error .expectedSigma
    | .pair _ _, none => .error .cannotInfer
    | .fst p, exp =>
        match extWhnfTm normFuel S p with
        | none => .error (.fuelExhausted chain)
        | some (.pair a _) => lowerNext chain ec a exp
        | some p' =>
            match lowerNext chain ec p none with
            | .ok rP =>
                match rP.ty with
                | .sigma A B => do
                    let eA ← eraseCoreTy A
                    let eB ← eraseCoreTy B
                    match eA, eB with
                    | none, _ => finishLower exp { ty := A, irTy := none, expr := .erased }
                    | some tA, none => do
                        let irP ← expectIR tA rP
                        finishLower exp { ty := A, irTy := some tA, expr := .kept irP }
                    | some tA, some tB => do
                        let irP ← expectIR (.pair tA tB) rP
                        finishLower exp { ty := A, irTy := some tA, expr := .kept (.fst irP) }
                | _ => .error .expectedSigma
            | .error (.liveCubicalOp _) =>
                if p' = p then .error (.liveCubicalOp chain)
                else lowerNext chain ec (.fst p') exp
            | .error err => .error err
    | .snd p, exp =>
        match extWhnfTm normFuel S p with
        | none => .error (.fuelExhausted chain)
        | some (.pair _ b) => lowerNext chain ec b exp
        | some p' =>
            match lowerNext chain ec p none with
            | .ok rP =>
                match rP.ty with
                | .sigma A B => do
                    let eA ← eraseCoreTy A
                    let eB ← eraseCoreTy B
                    match eA, eB with
                    | _, none => finishLower exp { ty := B.tsubst1Fast (.fst p), irTy := none, expr := .erased }
                    | none, some tB => do
                        let irP ← expectIR tB rP
                        finishLower exp { ty := B.tsubst1Fast (.fst p), irTy := some tB, expr := .kept irP }
                    | some tA, some tB => do
                        let irP ← expectIR (.pair tA tB) rP
                        finishLower exp { ty := B.tsubst1Fast (.fst p), irTy := some tB, expr := .kept (.snd irP) }
                | _ => .error .expectedSigma
            | .error (.liveCubicalOp _) =>
                if p' = p then .error (.liveCubicalOp chain)
                else lowerNext chain ec (.snd p') exp
            | .error err => .error err
    | .plam _, _ => .error .cannotInfer
    | .papp p r, exp =>
        match p with
        | .plam body => lowerNext chain ec (body.dsubst1Fast r) exp
        | _ =>
            match extWhnfTm normFuel S p with
            | none => .error (.fuelExhausted chain)
            | some (.plam body) => lowerNext chain ec (body.dsubst1Fast r) exp
            | some _ => .error (.liveCubicalOp chain)
    | .abort, _ => .error (.liveCubicalOp chain)
    | .split φ t ψ u, exp =>
        if extCofEval0 φ then
          lowerNext chain ec t exp
        else if extCofEval0 ψ then
          lowerNext chain ec u exp
        else
          .error (.liveCubicalOp chain)
    | .com A r r' φ t b, exp =>
        if r = r' then
          lowerNext chain ec b exp
        else if extCofEval0 φ then
          lowerNext chain ec (t.dsubst1Fast r') exp
        else
          match extNormTy normFuel S A with
          | none => .error (.fuelExhausted chain)
          | some A' =>
              if isRefutable0 φ && A'.isF2Skeleton then do
                let rB ← lowerNext chain ec b (some (A'.dsubst1Fast r))
                finishLower exp { ty := A'.dsubst1Fast r', irTy := rB.irTy, expr := rB.expr }
              else
                match A' with
                | .glue α T e B =>
                    lowerNext chain ec (comGlueReduct α T e B r r' φ t b) exp
                | .pi A1 B1 =>
                    lowerNext chain ec (comPiReduct A1 B1 r r' φ t b) exp
                | .sigma A1 B1 =>
                    lowerNext chain ec (comSigmaReduct A1 B1 r r' φ t b) exp
                | .u _ =>
                    lowerNext chain ec (comUReduct r r' φ t b) exp
                | .el (.papp (.boolRec C scr p1 p2) (.var 0)) =>
                    if liftBool && isRefutable0 φ then
                      match tryUnshiftTm0 scr, tryUnshiftTyVar0 C with
                      | some scr0, some _ => do
                          let rScr ← lowerNext chain ec scr0 (some .bool)
                          let irScr ← expectIR .bool rScr
                          let r0 ← lowerNext chain ec (.com (.el (.papp p1 (.var 0))) r r' φ t b) exp
                          let r1 ← lowerNext chain ec (.com (.el (.papp p2 (.var 0))) r r' φ t b) (some r0.ty)
                          match r0 with
                          | ⟨r0ty, none, .erased⟩ =>
                              finishLower exp { ty := r0ty, irTy := none, expr := .erased }
                          | ⟨r0ty, some T, .kept ir0⟩ => do
                              if eraseShape r1.ty = eraseShape r0ty then
                                let ir1 ← expectIR T r1
                                finishLower exp { ty := r0ty, irTy := some T, expr := .kept (.ite irScr ir0 ir1) }
                              else
                                .error .irTypeMismatch
                      | _, _ => .error (.liveCubicalOp chain)
                    else
                      .error (.liveCubicalOp chain)
                | _ => .error (.liveCubicalOp chain)
    | .fhcom A r r' φ t b, exp =>
        if r = r' then
          lowerNext chain ec b exp
        else if extCofEval0 φ then
          lowerNext chain ec (t.dsubst1Fast r') exp
        else if isRefutable0 φ && A.isF2Skeleton then do
          let rB ← lowerNext chain ec b (some A)
          finishLower exp rB
        else
          .error (.liveCubicalOp chain)
    | .ann u A, exp =>
        match extNormTy normFuel S A with
        | none => .error (.fuelExhausted chain)
        | some A' => do
            let rU ← lowerNext chain ec u (some A')
            finishLower exp rU
    | .glueTm φ _ _ _ u _, exp =>
        if extCofEval0 φ then
          lowerNext chain ec u exp
        else
          .error (.liveCubicalOp chain)
    | .unglue φ e B g, exp =>
        if extCofEval0 φ then
          lowerNext chain ec (.app (.fst e) g) exp
        else
          match extWhnfTm normFuel S g with
          | none => .error (.fuelExhausted chain)
          | some (.glueTm φ' _ e' B' _ a) =>
              if φ' = φ && e' = e && B' = B then
                lowerNext chain ec a exp
              else
                .error (.liveCubicalOp chain)
          | some _ => .error (.liveCubicalOp chain)
    | .nil, some (.list A) => do
        let eA ← eraseCoreTy A
        .ok { ty := .list A, irTy := some (.list (eA.getD .unit)), expr := .kept .nil }
    | .nil, some _ => .error .expectedList
    | .nil, none => .error .cannotInfer
    | .cons h t, some (.list A) => do
        let eA ← eraseCoreTy A
        match eA with
        | none => do
            let rT ← lowerNext chain ec t (some (.list A))
            let irT ← expectIR (.list .unit) rT
            .ok { ty := .list A, irTy := some (.list .unit), expr := .kept (.cons .unitLit irT) }
        | some tA => do
            let rH ← lowerNext chain ec h (some A)
            let irH ← expectIR tA rH
            let rT ← lowerNext chain ec t (some (.list A))
            let irT ← expectIR (.list tA) rT
            .ok { ty := .list A, irTy := some (.list tA), expr := .kept (.cons irH irT) }
    | .cons _ _, some _ => .error .expectedList
    | .cons h t, none =>
        match lowerNext chain ec h none with
        | .ok rH => do
            let A := rH.ty
            let eA ← eraseCoreTy A
            match eA with
            | none => do
                let rT ← lowerNext chain ec t (some (.list A))
                let irT ← expectIR (.list .unit) rT
                .ok { ty := .list A, irTy := some (.list .unit), expr := .kept (.cons .unitLit irT) }
            | some tA => do
                let irH ← expectIR tA rH
                let rT ← lowerNext chain ec t (some (.list A))
                let irT ← expectIR (.list tA) rT
                .ok { ty := .list A, irTy := some (.list tA), expr := .kept (.cons irH irT) }
        | .error .cannotInfer => do
            let rT ← lowerNext chain ec t none
            match rT.ty with
            | .list A => do
                let eA ← eraseCoreTy A
                match eA with
                | none => do
                    let irT ← expectIR (.list .unit) rT
                    .ok { ty := .list A, irTy := some (.list .unit), expr := .kept (.cons .unitLit irT) }
                | some tA => do
                    let rH ← lowerNext chain ec h (some A)
                    let irH ← expectIR tA rH
                    let irT ← expectIR (.list tA) rT
                    .ok { ty := .list A, irTy := some (.list tA), expr := .kept (.cons irH irT) }
            | _ => .error .expectedList
        | .error err => .error err
    | .listRec C z c scr, exp =>
        match extNormTy normFuel S C with
        | none => .error (.fuelExhausted chain)
        | some C' =>
            match hC : eraseCoreTy C' with
            | .error err => .error err
            | .ok none => finishLower exp { ty := C'.tsubst1Fast scr, irTy := none, expr := .erased }
            | .ok (some T) => do
                let rScr ← lowerNext chain ec scr none
                match rScr.ty with
                | .list A =>
                    match hA : eraseCoreTy A with
                    | .error err => .error err
                    | .ok eA => do
                        let irScr ← expectIR (.list (eA.getD .unit)) rScr
                        let rZ ← lowerNext chain ec z (some (C'.tsubst1Fast .nil))
                        let irZ ← expectIR T rZ
                        let irC ← lowerListBranch ec A C' eA (eraseCoreTy_ok_eq hA).symm T
                          (eraseCoreTy_ok_eq hC).symm
                          (fun ecC => lowerNext chain ecC c (some (C'.tsubstFast .listStep)))
                        finishLower exp
                          { ty := C'.tsubst1Fast scr, irTy := some T, expr := .kept (.listFold irZ irC irScr) }
                | _ => .error .expectedList
    | .s1Rec C b l x, exp =>
        match extWhnfTm normFuel S (.s1Rec C b l x) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .s1Rec C b l x then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .suspRec C nTerm sTerm m x, exp =>
        match extWhnfTm normFuel S (.suspRec C nTerm sTerm m x) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .suspRec C nTerm sTerm m x then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .coeSusp A r r' b, exp =>
        match extWhnfTm normFuel S (.coeSusp A r r' b) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .coeSusp A r r' b then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .truncRec C f sq x, exp =>
        match extWhnfTm normFuel S (.truncRec C f sq x) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .truncRec C f sq x then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .coeTrunc A r r' b, exp =>
        match extWhnfTm normFuel S (.coeTrunc A r r' b) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .coeTrunc A r r' b then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .idRec A a0 C dTerm e, exp =>
        match extWhnfTm normFuel S (.idRec A a0 C dTerm e) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .idRec A a0 C dTerm e then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .coeId A a0 a1 r r' b, exp =>
        match extWhnfTm normFuel S (.coeId A a0 a1 r r' b) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .coeId A a0 a1 r r' b then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .quotRec C f eq tr x, exp =>
        match extWhnfTm normFuel S (.quotRec C f eq tr x) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .quotRec C f eq tr x then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .coeQuot A R r r' b, exp =>
        match extWhnfTm normFuel S (.coeQuot A R r r' b) with
        | none => .error (.fuelExhausted chain)
        | some t' =>
            if t' = .coeQuot A R r r' b then .error (.liveCubicalOp chain)
            else lowerNext chain ec t' exp
    | .cEmpty _, _ | .cUnit _, _ | .cBool _, _ | .cNat _, _ | .cU _ _, _
    | .cSum _ _, _ | .cPi _ _, _ | .cSigma _ _, _ | .cPathP _ _ _, _ | .cGlue _ _ _ _, _
    | .lift _, _ | .cList _, _ | .base, _ | .loop _, _ | .cS1 _, _
    | .north, _ | .south, _ | .merid _ _, _ | .cSusp _, _
    | .inTrunc _, _ | .squash _ _ _, _ | .cTrunc _, _
    | .idIn _ _, _ | .cId _ _ _, _
    | .quotIn _, _ | .quotEq _ _ _ _, _ | .quotTrunc _ _ _ _ _ _, _ | .cQuot _ _, _ =>
        .error (.liveCubicalOp chain)

/-- Fuel-bounded certified lowerer (`fuel` bounds transparent `.const` unfolding,
    static cubical residualization, and `F3` type normalization; strictly lazy in `fuel`). -/
def lowerTm (liftBool : Bool := false) : Nat → Sig → List DeclId → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
    ECtx n Γ irΓ → Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)
  | 0, _, chain, _, _, _, _, _, _ => .error (.fuelExhausted chain)
  | fuel + 1, S, chain, _, _, _, ec, t, expected =>
      lowerTmWith liftBool (fuel + 1)
        (fun ch {_ _ _} ec' t' exp' => lowerTm liftBool fuel S ch ec' t' exp')
        S chain ec t expected



end Feijoa.Extract

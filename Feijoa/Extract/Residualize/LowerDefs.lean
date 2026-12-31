import Feijoa.Extract.Residualize.PartOfCall
import Feijoa.Extract.Residualize.Recast

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel (liveTube)

/-! ## 6. Type-Directed Verified Lowerer (`lowerTmWith`, `lowerTm`) -/

/-- Result of lowering a core term `t : Tm 0 n` in erased context `irΓ`.

    `sh` is the shape of `ty`, and `irTy` belongs to it. The shape has a field of its own because `ty` can be a type
    `C` with a term put for its variable, and `sh` is the shape of `C`. For `C := El x` the two can differ: with `Fin n`
    for `x`, the program still holds nothing for the value. -/
structure LowerRes (n : Nat) (irΓ : List IRTy) where
  ty : Ty 0 n
  sh : EShape := eraseShape ty
  irTy : Option IRTy
  expr : OptIRExpr irΓ irTy

/-- An expected type at its own shape. -/
abbrev Expected.of {n : Nat} (A : Ty 0 n) : Expected n := ⟨A, eraseShape A⟩

/-- Cast a lowered expression's `irTy` along a type equality witness `h : e1 = e2`. -/
def castOptIR {irΓ : List IRTy} {e1 e2 : Option IRTy} (h : e1 = e2)
    (o : OptIRExpr irΓ e1) : OptIRExpr irΓ e2 :=
  h ▸ o

/-- Some value of the type, for code that never runs. -/
def dflt {Γ : List IRTy} : (T : IRTy) → IRExpr Γ T
  | .unit => .unitLit
  | .bool => .bLit false
  | .nat => .nLit 0
  | .pair A B => .pair (dflt A) (dflt B)
  | .sum A _ => .inl (dflt A)
  | .arr _ B => .lam (dflt B)
  | .list _ => .nil

/-- The expression of a result, with its type. It is `none` if programs leave the result out. -/
def LowerRes.someExpr {n : Nat} {irΓ : List IRTy} (res : LowerRes n irΓ) : Option (SomeExpr irΓ) :=
  match res with
  | ⟨_, _, _, .erased⟩ => none
  | ⟨_, _, some T, .kept e⟩ => some ⟨T, e⟩

/-- The result at a type that is equal to its own type but may be written in another way. If the two ways give the
    values other forms in a program, `EShape.recast` converts them. -/
def LowerRes.retype {n : Nat} {irΓ : List IRTy} (E : Expected n) (res : LowerRes n irΓ) :
    Except ExtractErr (LowerRes n irΓ) :=
  if E.sh = .erased then .ok { ty := E.ty, sh := E.sh, irTy := none, expr := .erased }
  else if res.sh.agrees false E.sh then
    if h : res.irTy = E.sh.toIR then .ok { ty := E.ty, sh := E.sh, irTy := E.sh.toIR, expr := castOptIR h res.expr }
    else .error .irTypeMismatch
  else
    match (EShape.recast res.sh.size).part res.sh E.sh res.someExpr with
    | none => .error (.liveCubicalOp [])
    | some ⟨T, e⟩ =>
        if E.sh.toIR = some T then .ok { ty := E.ty, sh := E.sh, irTy := some T, expr := .kept e } else .error .irTypeMismatch

/-- The result in the form that its type says. -/
def LowerRes.settle {n : Nat} {irΓ : List IRTy} (res : LowerRes n irΓ) : Except ExtractErr (LowerRes n irΓ) :=
  res.retype (.of res.ty)

/-- Finish a result: at the expected type, or else at its own type, evaluated. The type can need evaluation when a
    function gets its argument, as `P x` does with a family for `P`. -/
def finishLower (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) {irΓ : List IRTy}
    (expected : Option (Ty 0 n)) (res : LowerRes n irΓ) :
    Except ExtractErr (LowerRes n irΓ) :=
  match expected with
  | none =>
      match extNormTy fin fuel S Γ res.ty with
      | none => .error (.fuelExhausted [])
      | some D =>
          match res.retype (.of D), D with
          | .ok res, _ => .ok res
          -- A function keeps its form until it gets its argument.
          | .error _, .pi _ _ => .ok { res with ty := D }
          | .error err, _ => .error err
  | some E => res.retype (.of E)

/-- Require a `LowerRes` to have a specific `IRTy` `T`. -/
def expectIR {n : Nat} {irΓ : List IRTy} (T : IRTy) (res : LowerRes n irΓ) :
    Except ExtractErr (IRExpr irΓ T) :=
  match res with
  | ⟨_, _, none, .erased⟩ => .error .irTypeMismatch
  | ⟨_, _, some T', .kept e⟩ =>
      if h : T' = T then .ok (h ▸ e) else .error .irTypeMismatch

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

/-- Whether the evaluated term waits for a variable. -/
def _root_.Feijoa.Syntax.Tm.waits {d n : Nat} : Tm d n → Bool
  | .var _ => true
  | .app f _ | .fst f | .snd f | .papp f _ => f.waits
  | .natRec _ _ _ t | .boolRec _ t _ _ | .sumRec _ _ _ t | .listRec _ _ _ t | .emptyRec _ t => t.waits
  | _ => false

/-- Whether the value of the term stays unknown, because it depends on a variable. -/
def isUnknown (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) : Bool :=
  match extWhnfTm fuel S Γ t with
  | some t' => t'.waits
  | none => false

/-- The function that a call calls. -/
def _root_.Feijoa.Syntax.Tm.callee? {d n : Nat} : Tm d n → Option (DeclId × List Lvl)
  | .const c ls => some (c, ls)
  | .app f _ => f.callee?
  | _ => none

/-- The arguments of a call. -/
def _root_.Feijoa.Syntax.Tm.args {d n : Nat} : Tm d n → List (Tm d n)
  | .app f u => u :: f.args
  | _ => []

/-- Whether `f` is a call of a function that cannot be translated for unknown arguments. -/
def callsFailed (failed : Failed) {n : Nat} (f : Tm 0 n) : Bool :=
  match f.callee? with
  | some (c, ls) => failed.consts.any fun e => e.1 = c && e.2.1 = ls
  | none => false

/-- Whether `f` is a function whose body cannot be translated for unknown arguments, with only such arguments. -/
def isKnownToFail (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (failed : Failed) (f : Tm 0 n) : Bool :=
  callsFailed failed f && f.args.all (isUnknown fuel S Γ)

/-- Whether `f`, which could not be translated, is a function with a body that cannot be evaluated further. -/
def isStuckFn (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (failed : Failed) : Tm 0 n → Bool
  | .ann (.lam _ _) _ => true
  | f => isKnownToFail fuel S Γ failed f

/-- Lower `f u` after a first attempt failed with `err`, by evaluating `f`. The flag says that `f` itself failed. -/
def evaluateFn (fin : Bool) (normFuel : Nat)
    (lowerNext : Trail → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Expected n) → Except ExtractErr (LowerRes n irΓ))
    (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (f u : Tm 0 n)
    (exp : Option (Ty 0 n)) (inFn : Bool) (err : ExtractErr) : Except ExtractErr (LowerRes n irΓ) :=
  if err.isStuck then
    match extWhnfTm normFuel S Γ f with
    | none => .error (.fuelExhausted tr.chain)
    | some f' =>
        if f' = f then .error err
        else if inFn && isStuckFn normFuel S Γ (err.failed tr) f then
          -- The body of `f` is stuck for an unknown argument, so only a known one can help.
          if isUnknown normFuel S Γ u then .error err
          else
            match f' with
            | .lam _ body => err.retry tr fun tr => lowerNext tr ec (body.tsubst1Fast u) (exp.map .of)
            | _ => err.retry tr fun tr => lowerNext tr ec (.app f' u) (exp.map .of)
        else err.retry tr fun tr => lowerNext tr ec (.app (withSpineTy fin normFuel S Γ f f') u) (exp.map .of)
  else .error err

/-- Lower `f u`, where `f` is not a lambda. -/
def lowerApp (fin : Bool) (normFuel : Nat)
    (lowerNext : Trail → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Expected n) → Except ExtractErr (LowerRes n irΓ))
    (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (f u : Tm 0 n)
    (exp : Option (Ty 0 n)) : Except ExtractErr (LowerRes n irΓ) :=
  let evaluate := evaluateFn fin normFuel lowerNext S tr ec f u exp
  let resF :=
    if isKnownToFail normFuel S Γ tr.failed f then .error (.liveCubicalOp tr.chain) else lowerNext tr ec f none
  match resF with
  | .error err => evaluate true err
  | .ok rF =>
      match rF.ty with
      | .pi A B =>
          match eraseCoreTy fin A, eraseCoreTy fin B with
          | .error err, _ | _, .error err => evaluate false err
          | .ok _, .ok _ =>
              -- The form of `f` says what it takes and gives.
              match rF.sh with
              | .erased => finishLower fin normFuel S Γ exp { ty := B.tsubst1Fast u, sh := .erased, irTy := none, expr := .erased }
              | .piDrop s2 =>
                  match finishLower fin normFuel S Γ exp
                      { ty := B.tsubst1Fast u, sh := s2, irTy := rF.irTy, expr := rF.expr } with
                  -- Elements of an unknown type are left out, and those of the type that `f` gets here need not be.
                  | .error err => evaluate false (if holdsType A then .liveCubicalOp tr.chain else err)
                  | .ok res => .ok res
              | .piKeep s1 s2 =>
                  match s1.toIR, s2.toIR with
                  | some T1, some T2 => do
                      -- If `u` cannot be translated, to evaluate `f` does not help.
                      let rU ← lowerNext tr ec u (some ⟨A, s1⟩)
                      match (do let irF ← expectIR (.arr T1 T2) rF
                                let irU ← expectIR T1 rU
                                finishLower fin normFuel S Γ exp
                                  { ty := B.tsubst1Fast u, sh := s2, irTy := some T2, expr := .kept (.app irF irU) }) with
                      | .error err => evaluate false err
                      | .ok res => .ok res
                  | _, _ => evaluate false .irTypeMismatch
              | _ => evaluate false .irTypeMismatch
      | _ => evaluate false .expectedPi

/-- Whether `let x := v in b`, which `t` is as an applied function, failed because `b` is stuck on an unknown `x`, and `v`
    is unknown too. Then to put `v` in place of `x` does not help. -/
def isStuckLet (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (tr : Trail) (t : Tm 0 n) (err : ExtractErr) : Bool :=
  match t with
  | .app f v =>
      -- An error about types may need the value.
      (err.isLive || !err.isStuck) && isUnknown fuel S Γ v &&
        ((err.failed tr).why? Γ f none).isSome
  | _ => false

/-- Whether a recursion on `scr`, or a match, is translated for unknown types if its type `A` holds types. It is if the
    caller expects that. It is too if `scr` is unknown, because then it cannot be unfolded: `decidable_sigma_fin n P` of
    `Combinatorics.FiniteSubset` calls itself with another family `P`. -/
def typesUnknown (fuel : Nat) (S : Sig) {n m : Nat} {α : Type} (Γ : Ctx 0 n) (exp : Option α) (A : Ty 0 m)
    (scr : Tm 0 n) : Bool :=
  exp.isSome || (holdsType A && isUnknown fuel S Γ scr)

/-- Whether the signature declares an axiom. -/
def _root_.Feijoa.Syntax.Sig.hasAxiom (S : Sig) : Bool :=
  S.decls.toList.any fun d => match d.kind with | .axiomDecl => true | _ => false

/-- The domain at which a function with the written domain `A` is lowered: the expected one, if there is one. The two
    are equal, but the shape of the expected one can be `proof` where the written one is `Unit`. -/
def lamDomain {n : Nat} (expected : Option (Ty 0 n)) (A : Ty 0 n) : Ty 0 n :=
  match expected with
  | some (.pi A1 _) => A1
  | _ => A

/-- Whether the term uses neither the place on a line nor one of the `k` innermost variables. -/
def isFixed (k : Nat) {d n : Nat} (t : Tm d n) : Bool :=
  (t.dsubst fun _ => .zero).tsubst (fun x => if x.val < k then .true else .var x) = t

/-- Whether each part `Fin i` of a line of types has the same `i` at every point. `k` counts the variables that
    the type itself binds, because their values can change along the line. -/
def sameFin (k : Nat) {d n : Nat} : Ty d n → Bool
  | .sum A B => sameFin k A && sameFin k B
  | .binder _ A B => sameFin k A && sameFin (k + 1) B
  | .list A => sameFin k A
  | .el c => match finIndex? (.el c) with
    | some (_, i) => isFixed k i
    | none => true
  | _ => true

/-- The number `i`, with its successors evaluated one after the other, so that a number that the program writes in
    another way becomes one without variables. -/
def evalIndex (normFuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) : Nat → Tm d n → Tm d n
  | 0, i => i
  | fuel + 1, i => match extWhnfTm normFuel S Γ i with
    | some (.succ j) => .succ (evalIndex normFuel S Γ fuel j)
    | some i' => i'
    | none => i

/-- The type with the number `i` of each part `Fin i` evaluated. -/
def evalFins (normFuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) : Ty d n → Ty d n
  | .sum A B => .sum (evalFins normFuel S Γ A) (evalFins normFuel S Γ B)
  | .pi A B => .pi (evalFins normFuel S Γ A) (evalFins normFuel S (.snoc Γ A) B)
  | .sigma A B => .sigma (evalFins normFuel S Γ A) (evalFins normFuel S (.snoc Γ A) B)
  | .list A => .list (evalFins normFuel S Γ A)
  | .el c => match finIndex? (.el c) with
    | some (L, i) => finTy L (evalIndex normFuel S Γ normFuel i)
    | none => .el c
  | A => A

/-- `extNormTy` for a line of types. In `Fin (p @ i)` with `p : Path Nat 3 3` the number changes along the line only as
    it is written, so the numbers are evaluated if they are not the same everywhere (`sameFin`). -/
def extNormLine (fin : Bool) (normFuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (A : Ty d n) : Option (Ty d n) :=
  (extNormTy fin normFuel S Γ A).map fun A' => if sameFin 0 A' then A' else evalFins normFuel S Γ A'

theorem eraseTyOpt_finTy {d n : Nat} (L : Lvl × Lvl × Lvl) (i : Tm d n) : eraseTyOpt (finTy L i) = some .nat := rfl

/-- Renaming that puts one more value below the innermost one. -/
def overPred {Γ : List IRTy} {X Y : IRTy} : IRRen (Y :: X :: Γ) (X :: Γ)
  | _, .here => .there .here
  | _, .there m => .there (.there m)

/-- The case split on an element `n` of `Fin (succ j)`, for a number `n` up to `j`: `last` if `n` is `j`, and `below`
    of `n` otherwise. -/
def finCase {Γ : List IRTy} {T : IRTy} (below : IRExpr (.nat :: Γ) T) (last : IRExpr (.unit :: Γ) T)
    (n j : IRExpr Γ .nat) : IRExpr Γ T :=
  .letIn n (.natCase (.letIn .unitLit (last.rename (IRRen.lift (fun m => .there m))))
    (below.rename overPred) (.natOp .sub j.weaken1 (.var .here)))

/-- Lower a core term `t : Tm 0 n` structurally on `t`, performing `F3` type normalization,
    static `Glue`/`ua`/`com`/`Π`/`Σ` residualization, `IRExpr.letIn` β-sharing, and
    opt-in `--lift-bool` hoisting (`liftBool = true`), delegating recursive reductions
    and `.const` unfolding to `lowerNext`. With `fin`, a program holds an element of `Fin i` as a number; the signature
    must then have no axioms. -/
def lowerTmWith (liftBool fin : Bool) (normFuel : Nat)
    (lowerNext : Trail → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
      ECtx n Γ irΓ → Tm 0 n → Option (Expected n) → Except ExtractErr (LowerRes n irΓ))
    (S : Sig) (tr : Trail)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (expected : Option (Expected n)) :
    Except ExtractErr (LowerRes n irΓ) :=
  match expected with
  | some E =>
      if E.sh = .erased then .ok { ty := E.ty, sh := E.sh, irTy := none, expr := .erased } else
      -- A proof is the unit value, whatever the term is.
      if E.sh.isUnit then .ok { ty := E.ty, sh := E.sh, irTy := some .unit, expr := .kept .unitLit } else
      match extNormTy fin normFuel S Γ E.ty with
      | none => .error (.fuelExhausted tr.chain)
      | some E' =>
          -- No closed term has the type, so this code never runs.
          if fin && isFinZero normFuel S Γ E' then
            { ty := E', sh := .fin, irTy := some .nat, expr := .kept (.nLit 0) : LowerRes n irΓ }.retype E
          else
          match eraseCoreTy fin E' with
          | .error err => .error err
          | .ok none => .error .irTypeMismatch
          | .ok (some _) => do
              let res ← lowerBody t (some E')
              res.retype E
  | none => lowerBody t none
where
  lowerBody : Tm 0 n → Option (Ty 0 n) → Except ExtractErr (LowerRes n irΓ)
    | .var x, exp =>
        match ec.lookup x with
        | .erased _ =>
            finishLower fin normFuel S Γ exp { ty := Γ.lookupFast x, irTy := none, expr := .erased }
        | .kept T _ m =>
            finishLower fin normFuel S Γ exp { ty := Γ.lookupFast x, irTy := some T, expr := .kept (.var m) }
    | .const c ls, exp =>
        match S.lookup c with
        | none => .error (.unknownEntry c)
        | some ⟨_, .axiomDecl, _⟩ => .error (.dependsOnAxiom (tr.chain ++ [c]) c)
        | some ⟨_, .opaqueDecl _, _⟩ => .error (.dependsOnOpaque (tr.chain ++ [c]) c)
        | some ⟨A, .defDecl body, u⟩ =>
            if ls.length = u then
              let A_inst := A.lsubst ls
              let body_inst := body.lsubst ls
              match extNormTy fin normFuel S .nil A_inst with
              | none => .error (.fuelExhausted (tr.chain ++ [c]))
              | some A' =>
                  match eraseTermTy exp.isSome fin A' with
                  | .error err => .error err
                  | .ok none =>
                      finishLower fin normFuel S Γ exp { ty := A'.closedShiftFast, irTy := none, expr := .erased }
                  | .ok (some _) =>
                    match tr.failed.consts.find? fun f => f.1 = c && f.2.1 = ls with
                    | some f => .error f.2.2.toErr
                    | none => do
                      let res ← (lowerNext (tr.into c) .nil body_inst (some (.of A'))).mapError (.inBody tr c ls)
                      finishLower fin normFuel S Γ exp
                        { ty := A'.closedShiftFast, irTy := res.irTy, expr := res.expr.weakenClosed }
            else
              .error .nonDataExportType
    -- No closed term has the type `Empty` if there are no axioms, so this code never runs (#410).
    | .emptyRec C e, exp =>
        match extNormTy fin normFuel S Γ (C.tsubst1Fast e) with
        | none => .error (.fuelExhausted tr.chain)
        | some D => do
            match ← eraseCoreTy fin D with
            | none => finishLower fin normFuel S Γ exp { ty := D, irTy := none, expr := .erased }
            | some T =>
                if S.hasAxiom then .error .unsupportedEmptyType
                else finishLower fin normFuel S Γ exp { ty := D, irTy := some T, expr := .kept (dflt T) }
    | .tt, exp => finishLower fin normFuel S Γ exp { ty := .unit, irTy := some .unit, expr := .kept .unitLit }
    | .true, exp => finishLower fin normFuel S Γ exp { ty := .bool, irTy := some .bool, expr := .kept (.bLit true) }
    | .false, exp => finishLower fin normFuel S Γ exp { ty := .bool, irTy := some .bool, expr := .kept (.bLit false) }
    | .boolRec C scr u0 u1, exp =>
        match extNormTy fin normFuel S (.snoc Γ .bool) C with
        | none => .error (.fuelExhausted tr.chain)
        | some C' => do
            let eC ← eraseTermTy (typesUnknown normFuel S Γ exp C' scr) fin C'
            match eC with
            | none => finishLower fin normFuel S Γ exp { ty := C'.tsubst1Fast scr, sh := eraseShape C', irTy := none, expr := .erased }
            | some T => do
                let rScr ← lowerNext tr ec scr (some (.of .bool))
                let irScr ← expectIR .bool rScr
                let r0 ← lowerNext tr ec u0 (some ⟨C'.tsubst1Fast .true, eraseShape C'⟩)
                let ir0 ← expectIR T r0
                let r1 ← lowerNext tr ec u1 (some ⟨C'.tsubst1Fast .false, eraseShape C'⟩)
                let ir1 ← expectIR T r1
                finishLower fin normFuel S Γ exp { ty := C'.tsubst1Fast scr, sh := eraseShape C', irTy := some T, expr := .kept (.ite irScr ir0 ir1) }
    | .zero, exp => finishLower fin normFuel S Γ exp { ty := .nat, irTy := some .nat, expr := .kept (.nLit 0) }
    | .natLit k, exp => finishLower fin normFuel S Γ exp { ty := .nat, irTy := some .nat, expr := .kept (.nLit k) }
    | .succ u, exp => do
        let rU ← lowerNext tr ec u (some (.of .nat))
        let irU ← expectIR .nat rU
        finishLower fin normFuel S Γ exp { ty := .nat, irTy := some .nat, expr := .kept (.succ irU) }
    | .natRec C z s scr, exp =>
        match extNormTy fin normFuel S (.snoc Γ .nat) C with
        | none => .error (.fuelExhausted tr.chain)
        | some C' =>
            match hC : eraseTermTy (typesUnknown normFuel S Γ exp C' scr) fin C' with
            | .error err => .error err
            | .ok none => finishLower fin normFuel S Γ exp { ty := C'.tsubst1Fast scr, sh := eraseShape C', irTy := none, expr := .erased }
            | .ok (some T) => do
                let rScr ← lowerNext tr ec scr (some (.of .nat))
                let irScr ← expectIR .nat rScr
                let rZ ← lowerNext tr ec z (some ⟨C'.tsubst1Fast .zero, eraseShape C'⟩)
                let irZ ← expectIR T rZ
                let ec1 : ECtx (n + 1) (.snoc Γ .nat) (.nat :: irΓ) := .keep rfl ec
                let ec2 : ECtx (n + 2) (.snoc (.snoc Γ .nat) C') (T :: .nat :: irΓ) :=
                  .keep (eraseTermTy_ok_eq hC).symm ec1
                let rS ← lowerNext tr ec2 s (some ⟨C'.tsubstFast .natStep, eraseShape C'⟩)
                let irS ← expectIR T rS
                finishLower fin normFuel S Γ exp
                  { ty := C'.tsubst1Fast scr, sh := eraseShape C', irTy := some T, expr := .kept (.natFold irZ irS irScr) }
    | .inl u, some (.sum A B) => do
        let eA ← eraseCoreTy fin A
        let eB ← eraseCoreTy fin B
        let tB := eB.getD .unit
        match eA with
        | none => .ok { ty := .sum A B, irTy := some (.sum .unit tB), expr := .kept (.inl .unitLit) }
        | some tA => do
            let rU ← lowerNext tr ec u (some (.of A))
            let irU ← expectIR tA rU
            .ok { ty := .sum A B, irTy := some (.sum tA tB), expr := .kept (.inl irU) }
    -- `inl` of the element with the number `v` has the number `v`, and `inr` has the number below the index.
    | .inl u, some E =>
        match finIndex? E with
        | none => .error .expectedSum
        | some (L, i) =>
            match predIndex? normFuel S Γ i with
            | none => .error .expectedSum
            | some j => do
                let rU ← lowerNext tr ec u (some ⟨finTy L j, .fin⟩)
                let irU ← expectIR .nat rU
                .ok { ty := E, sh := .fin, irTy := some .nat, expr := .kept irU }
    | .inl _, none => .error .cannotInfer
    | .inr v, some (.sum A B) => do
        let eA ← eraseCoreTy fin A
        let eB ← eraseCoreTy fin B
        let tA := eA.getD .unit
        match eB with
        | none => .ok { ty := .sum A B, irTy := some (.sum tA .unit), expr := .kept (.inr .unitLit) }
        | some tB => do
            let rV ← lowerNext tr ec v (some (.of B))
            let irV ← expectIR tB rV
            .ok { ty := .sum A B, irTy := some (.sum tA tB), expr := .kept (.inr irV) }
    | .inr _, some E =>
        match finIndex? E with
        | none => .error .expectedSum
        | some (_, i) =>
            match predIndex? normFuel S Γ i with
            | none => .error .expectedSum
            | some j => do
                let rJ ← lowerNext tr ec j (some (.of .nat))
                let irJ ← expectIR .nat rJ
                .ok { ty := E, sh := .fin, irTy := some .nat, expr := .kept irJ }
    | .inr _, none => .error .cannotInfer
    | .sumRec C u v scr, exp =>
        -- The context of `C` holds the type of `scr`, which is known only once `scr` is lowered. If the
        -- type of the whole term erases, `scr` need not be lowered at all.
        match extNormTy fin normFuel S Γ (C.tsubst1Fast scr) with
        | none => .error (.fuelExhausted tr.chain)
        | some D => do
            let eD ← eraseTermTy (typesUnknown normFuel S Γ exp D scr) fin D
            match eD with
            | none => finishLower fin normFuel S Γ exp { ty := D, irTy := none, expr := .erased }
            | some _ => do
                let rScr ← lowerNext tr ec scr none
                match rScr.ty with
                | .sum A B =>
                    match extNormTy fin normFuel S (.snoc Γ (.sum A B)) C with
                    | none => .error (.fuelExhausted tr.chain)
                    | some C' => do
                        let eC ← eraseCoreTy fin C'
                        match eC with
                        | none => .error .irTypeMismatch
                        | some T =>
                            match hA : eraseCoreTy fin A, hB : eraseCoreTy fin B with
                            | .error err, _ => .error err
                            | _, .error err => .error err
                            | .ok eA, .ok eB => do
                                let irScr ← expectIR (.sum (eA.getD .unit) (eB.getD .unit)) rScr
                                let irU ← lowerSumBranch ec A eA (eraseCoreTy_ok_eq hA).symm T
                                  (fun ecA => lowerNext tr ecA u (some ⟨C'.tsubstFast .inlSub, eraseShape C'⟩))
                                let irV ← lowerSumBranch ec B eB (eraseCoreTy_ok_eq hB).symm T
                                  (fun ecB => lowerNext tr ecB v (some ⟨C'.tsubstFast .inrSub, eraseShape C'⟩))
                                finishLower fin normFuel S Γ exp
                                  { ty := C'.tsubst1Fast scr, sh := eraseShape C', irTy := some T, expr := .kept (.sumCase irU irV irScr) }
                | F =>
                    match finIndex? F with
                    | none => .error .expectedSum
                    | some (L, i) =>
                        match fin, predIndex? normFuel S Γ i, extNormTy fin normFuel S (.snoc Γ F) C with
                        | true, some j, some C' => do
                            match ← eraseCoreTy fin C' with
                            | none => .error .irTypeMismatch
                            | some T => do
                                let irScr ← expectIR .nat rScr
                                let rJ ← lowerNext tr ec j (some (.of .nat))
                                let irJ ← expectIR .nat rJ
                                let rU ← lowerNext tr (.keep (T := .nat) (eraseTyOpt_finTy L j) ec) u
                                  (some ⟨C'.tsubstFast .inlSub, eraseShape C'⟩)
                                let irU ← expectIR T rU
                                let rV ← lowerNext tr (.keep (A := .unit) (T := .unit) rfl ec) v
                                  (some ⟨C'.tsubstFast .inrSub, eraseShape C'⟩)
                                let irV ← expectIR T rV
                                finishLower fin normFuel S Γ exp
                                  { ty := C'.tsubst1Fast scr, sh := eraseShape C', irTy := some T,
                                    expr := .kept (finCase irU irV irScr irJ) }
                        | _, _, none => .error (.fuelExhausted tr.chain)
                        | _, _, _ => .error .expectedSum
    | .lam A body, exp =>
        match extNormTy fin normFuel S Γ (lamDomain exp A) with
        | none => .error (.fuelExhausted tr.chain)
        | some A' =>
            -- As in `eraseTermTy`.
            if exp.isNone && holdsType A' then .error (.liveCubicalOp []) else
            match hA : eraseCoreTy fin A' with
            | .error err => .error err
            | .ok (some tA) =>
                let ecA : ECtx (n + 1) (.snoc Γ A') (tA :: irΓ) :=
                  .keep (eraseCoreTy_ok_eq hA).symm ec
                match exp with
                | some (.pi A0 B0) => do
                    let rB ← lowerNext tr ecA body (some (.of B0))
                    let lamRes : LowerRes n irΓ :=
                      match rB with
                      | ⟨_, _, none, .erased⟩ => { ty := .pi A' B0, irTy := none, expr := .erased }
                      | ⟨_, _, some tB, .kept eB⟩ =>
                          { ty := .pi A' B0, irTy := some (.arr tA tB), expr := .kept (.lam eB) }
                    finishLower fin normFuel S Γ (some (.pi A0 B0)) lamRes
                | some _ => .error .expectedPi
                | none => do
                    let rB ← lowerNext tr ecA body none
                    match ← rB.settle with
                    | ⟨rBty, _, none, .erased⟩ => .ok { ty := .pi A' rBty, irTy := none, expr := .erased }
                    | ⟨rBty, _, some tB, .kept eB⟩ =>
                        .ok { ty := .pi A' rBty, irTy := some (.arr tA tB), expr := .kept (.lam eB) }
            | .ok none =>
                let ecA : ECtx (n + 1) (.snoc Γ A') irΓ :=
                  .drop (eraseCoreTy_ok_eq hA).symm ec
                match exp with
                | some (.pi A0 B0) => do
                    let rB ← lowerNext tr ecA body (some (.of B0))
                    finishLower fin normFuel S Γ (some (.pi A0 B0))
                      { ty := .pi A' B0, irTy := rB.irTy, expr := rB.expr }
                | some _ => .error .expectedPi
                | none => do
                    let rB ← lowerNext tr ecA body none
                    let rB ← rB.settle
                    .ok { ty := .pi A' rB.ty, irTy := rB.irTy, expr := rB.expr }
    | .app f u, exp =>
        match f with
        | .lam A body =>
            match extNormTy fin normFuel S Γ A with
            | none => .error (.fuelExhausted tr.chain)
            | some A' =>
                match hA : eraseTermTy false fin A' with
                | .ok (some tA) =>
                    let ecA : ECtx (n + 1) (.snoc Γ A') (tA :: irΓ) :=
                      .keep (eraseTermTy_ok_eq hA).symm ec
                    -- The value comes after the body: where the body needs the value itself, the program does not compute it.
                    match lowerNext tr ecA body none with
                    | .ok ⟨rBty, sB, none, .erased⟩ => do
                        let rU ← lowerNext tr ec u (some (.of A'))
                        let _ ← expectIR tA rU
                        finishLower fin normFuel S Γ exp { ty := rBty.tsubst1Fast u, sh := sB, irTy := none, expr := .erased }
                    | .ok ⟨rBty, sB, some tB, .kept eB⟩ => do
                        let rU ← lowerNext tr ec u (some (.of A'))
                        let irU ← expectIR tA rU
                        finishLower fin normFuel S Γ exp
                          { ty := rBty.tsubst1Fast u, sh := sB, irTy := some tB, expr := .kept (.letIn irU eB) }
                    | .error err =>
                        -- What is stuck on an unknown value stays stuck when that value is put in.
                        if err.isLiveOrUntyped && !(err.isLive && isUnknown normFuel S Γ u) then
                          err.retry tr fun tr => lowerNext tr ec (body.tsubst1Fast u) (exp.map .of)
                        else .error err
                | _ => lowerNext tr ec (body.tsubst1Fast u) (exp.map .of)
        | _ =>
            lowerApp fin normFuel lowerNext S tr ec f u exp
    | .pair u v, some (.sigma A B) => do
        let eA ← eraseCoreTy fin A
        let eB ← eraseCoreTy fin B
        match eA, eB with
        | none, none => .ok { ty := .sigma A B, irTy := none, expr := .erased }
        | some tA, none => do
            let rU ← lowerNext tr ec u (some (.of A))
            let irU ← expectIR tA rU
            .ok { ty := .sigma A B, irTy := some tA, expr := .kept irU }
        | none, some tB => do
            let rV ← lowerNext tr ec v (some ⟨B.tsubst1Fast u, eraseShape B⟩)
            let irV ← expectIR tB rV
            .ok { ty := .sigma A B, irTy := some tB, expr := .kept irV }
        | some tA, some tB => do
            let rU ← lowerNext tr ec u (some (.of A))
            let irU ← expectIR tA rU
            let rV ← lowerNext tr ec v (some ⟨B.tsubst1Fast u, eraseShape B⟩)
            let irV ← expectIR tB rV
            .ok { ty := .sigma A B, irTy := some (.pair tA tB), expr := .kept (.pair irU irV) }
    | .pair _ _, some _ => .error .expectedSigma
    | .pair _ _, none => .error .cannotInfer
    | .fst p, exp =>
        let projFst := fun (rP : LowerRes n irΓ) => show Except ExtractErr (LowerRes n irΓ) from
          match rP.ty with
          | .sigma A B => do
              let eA ← eraseCoreTy fin A
              let eB ← eraseCoreTy fin B
              match eA, eB with
              | none, _ => finishLower fin normFuel S Γ exp { ty := A, irTy := none, expr := .erased }
              | some tA, none => do
                  let irP ← expectIR tA rP
                  finishLower fin normFuel S Γ exp { ty := A, irTy := some tA, expr := .kept irP }
              | some tA, some tB => do
                  let irP ← expectIR (.pair tA tB) rP
                  finishLower fin normFuel S Γ exp { ty := A, irTy := some tA, expr := .kept (.fst irP) }
          | _ => .error .expectedSigma
        match extWhnfTm normFuel S Γ p with
        | none => .error (.fuelExhausted tr.chain)
        -- Taking the part out of the evaluated pair copies what the call shares (#593), so `partOfCall` looks first.
        | some (.pair a _) =>
            let C? := callTy fin normFuel S Γ (.fst p)
            let part := partAt fin normFuel S Γ C? a exp
            match partOfCall fin normFuel S Γ true C? p with
            | .part => lowerNext tr ec part (exp.map .of)
            | .shared t =>
                match lowerNext tr ec t (exp.map .of) with
                | .ok res => .ok res
                | .error err =>
                    if isStuckLet normFuel S Γ tr t err then .error err
                    else err.retry tr fun tr => lowerNext tr ec part (exp.map .of)
            | .whole =>
                match lowerNext tr ec p none with
                | .ok rP => projFst rP
                | .error err => err.retry tr fun tr => lowerNext tr ec part (exp.map .of)
        | some p' =>
            match lowerNext tr ec p none with
            | .ok rP => projFst rP
            | .error err =>
                if err.isLive && p' ≠ p then err.retry tr fun tr => lowerNext tr ec (.fst p') (exp.map .of)
                else .error err
    | .snd p, exp =>
        let projSnd := fun (rP : LowerRes n irΓ) => show Except ExtractErr (LowerRes n irΓ) from
          match rP.ty with
          | .sigma A B => do
              let eA ← eraseCoreTy fin A
              let eB ← eraseCoreTy fin B
              match eA, eB with
              | _, none => finishLower fin normFuel S Γ exp { ty := B.tsubst1Fast (.fst p), sh := eraseShape B, irTy := none, expr := .erased }
              | none, some tB => do
                  let irP ← expectIR tB rP
                  finishLower fin normFuel S Γ exp { ty := B.tsubst1Fast (.fst p), sh := eraseShape B, irTy := some tB, expr := .kept irP }
              | some tA, some tB => do
                  let irP ← expectIR (.pair tA tB) rP
                  finishLower fin normFuel S Γ exp { ty := B.tsubst1Fast (.fst p), sh := eraseShape B, irTy := some tB, expr := .kept (.snd irP) }
          | _ => .error .expectedSigma
        match extWhnfTm normFuel S Γ p with
        | none => .error (.fuelExhausted tr.chain)
        | some (.pair _ b) =>
            let C? := sndTy fin normFuel S Γ p
            let part := partAt fin normFuel S Γ C? b exp
            match partOfCall fin normFuel S Γ false C? p with
            | .part => lowerNext tr ec part (exp.map .of)
            | .shared t =>
                match lowerNext tr ec t (exp.map .of) with
                | .ok res => .ok res
                | .error err =>
                    if isStuckLet normFuel S Γ tr t err then .error err
                    else err.retry tr fun tr => lowerNext tr ec part (exp.map .of)
            | .whole =>
                match lowerNext tr ec p none with
                | .ok rP => projSnd rP
                | .error err => err.retry tr fun tr => lowerNext tr ec part (exp.map .of)
        | some p' =>
            match lowerNext tr ec p none with
            | .ok rP => projSnd rP
            | .error err =>
                if err.isLive && p' ≠ p then err.retry tr fun tr => lowerNext tr ec (.snd p') (exp.map .of)
                else .error err
    | .plam _, _ => .error .cannotInfer
    | .papp p r, exp =>
        match p with
        | .plam body => lowerNext tr ec (body.dsubst1Fast r) (exp.map .of)
        | _ =>
            match extWhnfTm normFuel S Γ p with
            | none => .error (.fuelExhausted tr.chain)
            | some (.plam body) => lowerNext tr ec (body.dsubst1Fast r) (exp.map .of)
            | some _ => .error (.liveCubicalOp tr.chain)
    | .abort, _ => .error (.liveCubicalOp tr.chain)
    | .split φ t ψ u, exp =>
        if extCofEval0 φ then
          lowerNext tr ec t (exp.map .of)
        else if extCofEval0 ψ then
          lowerNext tr ec u (exp.map .of)
        else
          .error (.liveCubicalOp tr.chain)
    | .com A r r' φ t b, exp =>
        if r = r' then
          lowerNext tr ec b (exp.map .of)
        else if extCofEval0 φ then
          lowerNext tr ec (t.dsubst1Fast r') (exp.map .of)
        else
          match extNormLine fin normFuel S Γ.dshiftFast A with
          | none => .error (.fuelExhausted tr.chain)
          | some A' =>
              if isRefutable0 φ && isFixedLine A' && sameFin 0 A' then do
                let rB ← lowerNext tr ec b (some (.of (A'.dsubst1Fast r)))
                finishLower fin normFuel S Γ exp { ty := A'.dsubst1Fast r', irTy := rB.irTy, expr := rB.expr }
              else
                match A' with
                | .glue α T e B =>
                    lowerNext tr ec (comGlueReduct α T e B r r' φ (liveTube [] φ t) b) (exp.map .of)
                | .pi A1 B1 =>
                    lowerNext tr ec (comPiReduct A1 B1 r r' φ t b) (exp.map .of)
                | .sigma A1 B1 =>
                    lowerNext tr ec (comSigmaReduct A1 B1 r r' φ t b) (exp.map .of)
                | .u _ =>
                    lowerNext tr ec (comUReduct r r' φ t b) (exp.map .of)
                | .el (.papp (.boolRec C scr p1 p2) (.var 0)) =>
                    if liftBool && isRefutable0 φ then
                      match tryUnshiftTm0 scr, tryUnshiftTyVar0 C with
                      | some scr0, some _ => do
                          let rScr ← lowerNext tr ec scr0 (some (.of .bool))
                          let irScr ← expectIR .bool rScr
                          let r0 ← lowerNext tr ec (.com (.el (.papp p1 (.var 0))) r r' φ t b) (exp.map .of)
                          let r1 ← lowerNext tr ec (.com (.el (.papp p2 (.var 0))) r r' φ t b) (some ⟨r0.ty, r0.sh⟩)
                          match r0 with
                          | ⟨r0ty, s0, none, .erased⟩ =>
                              finishLower fin normFuel S Γ exp { ty := r0ty, sh := s0, irTy := none, expr := .erased }
                          | ⟨r0ty, s0, some T, .kept ir0⟩ => do
                              let ir1 ← expectIR T r1
                              finishLower fin normFuel S Γ exp { ty := r0ty, sh := s0, irTy := some T, expr := .kept (.ite irScr ir0 ir1) }
                      | _, _ => .error (.liveCubicalOp tr.chain)
                    else
                      .error (.liveCubicalOp tr.chain)
                | _ => .error (.liveCubicalOp tr.chain)
    | .fhcom A r r' φ t b, exp =>
        if r = r' then
          lowerNext tr ec b (exp.map .of)
        else if extCofEval0 φ then
          lowerNext tr ec (t.dsubst1Fast r') (exp.map .of)
        else if isRefutable0 φ && isShaped A && sameFin 0 A.dshiftFast then do
          let rB ← lowerNext tr ec b (some (.of A))
          finishLower fin normFuel S Γ exp rB
        else
          .error (.liveCubicalOp tr.chain)
    | .ann u A, exp =>
        match extNormTy fin normFuel S Γ A with
        | none => .error (.fuelExhausted tr.chain)
        | some A' => do
            let _ ← eraseTermTy exp.isSome fin A'
            let rU ← lowerNext tr ec u (some (.of A'))
            finishLower fin normFuel S Γ exp rU
    | .glueTm φ _ _ _ u _, exp =>
        if extCofEval0 φ then
          lowerNext tr ec u (exp.map .of)
        else
          .error (.liveCubicalOp tr.chain)
    | .unglue φ e B g, exp =>
        if extCofEval0 φ then
          lowerNext tr ec (.app (.fst e) g) (exp.map .of)
        else
          match extWhnfTm normFuel S Γ g with
          | none => .error (.fuelExhausted tr.chain)
          | some (.glueTm φ' _ e' B' _ a) =>
              match extSameGlue normFuel S Γ φ e B φ' e' B' with
              | none => .error (.fuelExhausted tr.chain)
              | some true => lowerNext tr ec a (exp.map .of)
              | some false => .error (.liveCubicalOp tr.chain)
          | some _ => .error (.liveCubicalOp tr.chain)
    | .nil, some (.list A) => do
        let eA ← eraseCoreTy fin A
        .ok { ty := .list A, irTy := some (.list (eA.getD .unit)), expr := .kept .nil }
    | .nil, some _ => .error .expectedList
    | .nil, none => .error .cannotInfer
    | .cons h t, some (.list A) => do
        let eA ← eraseCoreTy fin A
        match eA with
        | none => do
            let rT ← lowerNext tr ec t (some (.of (.list A)))
            let irT ← expectIR (.list .unit) rT
            .ok { ty := .list A, irTy := some (.list .unit), expr := .kept (.cons .unitLit irT) }
        | some tA => do
            let rH ← lowerNext tr ec h (some (.of A))
            let irH ← expectIR tA rH
            let rT ← lowerNext tr ec t (some (.of (.list A)))
            let irT ← expectIR (.list tA) rT
            .ok { ty := .list A, irTy := some (.list tA), expr := .kept (.cons irH irT) }
    | .cons _ _, some _ => .error .expectedList
    | .cons h t, none =>
        match lowerNext tr ec h none with
        | .ok rH => do
            let A := rH.ty
            let eA ← eraseCoreTy fin A
            match eA with
            | none => do
                let rT ← lowerNext tr ec t (some (.of (.list A)))
                let irT ← expectIR (.list .unit) rT
                .ok { ty := .list A, irTy := some (.list .unit), expr := .kept (.cons .unitLit irT) }
            | some tA => do
                let irH ← expectIR tA (← rH.settle)
                let rT ← lowerNext tr ec t (some (.of (.list A)))
                let irT ← expectIR (.list tA) rT
                .ok { ty := .list A, irTy := some (.list tA), expr := .kept (.cons irH irT) }
        | .error err =>
          if err.reason = .cannotInfer then err.retry tr fun tr => do
            let rT ← lowerNext tr ec t none
            match rT.ty with
            | .list A => do
                let eA ← eraseCoreTy fin A
                match eA with
                | none => do
                    let irT ← expectIR (.list .unit) rT
                    .ok { ty := .list A, irTy := some (.list .unit), expr := .kept (.cons .unitLit irT) }
                | some tA => do
                    let rH ← lowerNext tr ec h (some (.of A))
                    let irH ← expectIR tA rH
                    let irT ← expectIR (.list tA) rT
                    .ok { ty := .list A, irTy := some (.list tA), expr := .kept (.cons irH irT) }
            | _ => .error .expectedList
          else .error err
    | .listRec C z c scr, exp =>
        match extNormTy fin normFuel S Γ (C.tsubst1Fast scr) with
        | none => .error (.fuelExhausted tr.chain)
        | some D => do
            let eD ← eraseTermTy (typesUnknown normFuel S Γ exp D scr) fin D
            match eD with
            | none => finishLower fin normFuel S Γ exp { ty := D, irTy := none, expr := .erased }
            | some _ => do
                let rScr ← lowerNext tr ec scr none
                match rScr.ty with
                | .list A =>
                    match extNormTy fin normFuel S (.snoc Γ (.list A)) C with
                    | none => .error (.fuelExhausted tr.chain)
                    | some C' =>
                        match hC : eraseCoreTy fin C' with
                        | .error err => .error err
                        | .ok none => .error .irTypeMismatch
                        | .ok (some T) =>
                            match hA : eraseCoreTy fin A with
                            | .error err => .error err
                            | .ok eA => do
                                let irScr ← expectIR (.list (eA.getD .unit)) rScr
                                let rZ ← lowerNext tr ec z (some ⟨C'.tsubst1Fast .nil, eraseShape C'⟩)
                                let irZ ← expectIR T rZ
                                let irC ← lowerListBranch ec A C' eA (eraseCoreTy_ok_eq hA).symm T
                                  (eraseCoreTy_ok_eq hC).symm
                                  (fun ecC => lowerNext tr ecC c (some ⟨C'.tsubstFast .listStep, eraseShape C'⟩))
                                finishLower fin normFuel S Γ exp
                                  { ty := C'.tsubst1Fast scr, sh := eraseShape C', irTy := some T, expr := .kept (.listFold irZ irC irScr) }
                | _ => .error .expectedList
    | .s1Rec C b l x, exp =>
        match extWhnfTm normFuel S Γ (.s1Rec C b l x) with
        | none => .error (.fuelExhausted tr.chain)
        | some t' =>
            if t' = .s1Rec C b l x then .error (.liveCubicalOp tr.chain)
            else lowerNext tr ec t' (exp.map .of)
    | .truncRec C f sq x, exp =>
        match extWhnfTm normFuel S Γ (.truncRec C f sq x) with
        | none => .error (.fuelExhausted tr.chain)
        | some t' =>
            if t' = .truncRec C f sq x then .error (.liveCubicalOp tr.chain)
            else lowerNext tr ec t' (exp.map .of)
    | .idRec A a0 C dTerm e, exp =>
        match extWhnfTm normFuel S Γ (.idRec A a0 C dTerm e) with
        | none => .error (.fuelExhausted tr.chain)
        | some t' =>
            if t' = .idRec A a0 C dTerm e then .error (.liveCubicalOp tr.chain)
            else lowerNext tr ec t' (exp.map .of)
    | .quotRec C f eq st x, exp =>
        match extWhnfTm normFuel S Γ (.quotRec C f eq st x) with
        | none => .error (.fuelExhausted tr.chain)
        | some t' =>
            if t' = .quotRec C f eq st x then .error (.liveCubicalOp tr.chain)
            else lowerNext tr ec t' (exp.map .of)
    | .pushoutRec M fl fr fg x, exp =>
        match extWhnfTm normFuel S Γ (.pushoutRec M fl fr fg x) with
        | none => .error (.fuelExhausted tr.chain)
        | some t' =>
            if t' = .pushoutRec M fl fr fg x then .error (.liveCubicalOp tr.chain)
            else lowerNext tr ec t' (exp.map .of)
    | .coeHit A r r' b, exp =>
        match extWhnfTm normFuel S Γ (.coeHit A r r' b) with
        | none => .error (.fuelExhausted tr.chain)
        | some t' =>
            if t' = .coeHit A r r' b then .error (.liveCubicalOp tr.chain)
            else lowerNext tr ec t' (exp.map .of)
    | .cEmpty _, _ | .cUnit _, _ | .cBool _, _ | .cNat _, _ | .cU _ _, _
    | .cSum _ _, _ | .cPi _ _, _ | .cSigma _ _, _ | .cPathP _ _ _, _ | .cGlue _ _ _ _, _
    | .lift _, _ | .cList _, _ | .base, _ | .loop _, _ | .cS1 _, _
    | .inTrunc _, _ | .squash _ _ _, _ | .cTrunc _, _
    | .idIn _ _, _ | .cId _ _ _, _
    | .quotIn _, _ | .quotEq _ _ _ _, _ | .quotTrunc _ _ _ _ _ _, _ | .cQuot _ _, _
    | .inlP _, _ | .inrP _, _ | .glueP _ _ _ _, _ | .cPushout _ _ _ _ _, _ =>
        .error (.liveCubicalOp tr.chain)

/-- Fuel-bounded certified lowerer (`fuel` bounds transparent `.const` unfolding,
    static cubical residualization, and `F3` type normalization; strictly lazy in `fuel`). -/
def lowerTm (liftBool fin : Bool) : Nat → Sig → Trail → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
    ECtx n Γ irΓ → Tm 0 n → Option (Expected n) → Except ExtractErr (LowerRes n irΓ)
  | 0, _, tr, _, _, _, _, _, _ => .error (.fuelExhausted tr.chain)
  | fuel + 1, S, tr, _, Γ, _, ec, t, expected =>
      match tr.failed.why? Γ t expected with
      | some why => .error why.toErr
      | none =>
          (lowerTmWith liftBool fin (fuel + 1)
            (fun ch {_ _ _} ec' t' exp' => lowerTm liftBool fin fuel S ch ec' t' exp')
            S tr ec t expected).mapError (.inTerm tr Γ t expected)

end Feijoa.Extract

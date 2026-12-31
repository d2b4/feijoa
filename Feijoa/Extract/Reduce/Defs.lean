import Feijoa.Rules.CofDec.Defs
import Feijoa.Syntax.FastSubst.Reducts
import Feijoa.Syntax.TermEq
import Feijoa.Syntax.LvlSubst.Defs
import Feijoa.Kernel.Eval.Head

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel

/-! ## 1. Complete Constructive Cofibration Satisfaction & Refutation -/

/-- Linear-time `O(|a|)` constructive boolean evaluator for `CofSat ρ a`. -/
def extCofSatBool {k d : Nat} (ρ : DSub k d) : Cof d → Bool
  | .ceq r s => decide (r.subst ρ = s.subst ρ)
  | .cor a b => extCofSatBool ρ a || extCofSatBool ρ b
  | .cand a b => extCofSatBool ρ a && extCofSatBool ρ b
  | .call a => extCofSatBool (DSub.lift ρ) a

/-- `extCofSatBool DSub.id` without the `DSub.lift` closure under `∀` (issue #125):
    `DSub.lift DSub.id = DSub.id`, so the assignment stays the identity
    (`extCofSatIdBool_eq`). `∨` and `∧` short-circuit as `||` and `&&` do, and `Dim.beq` compares
    endpoints in constant time without the derived `DecidableEq` instance's `decide`. -/
def extCofSatIdBool {d : Nat} : Cof d → Bool
  | .ceq r s => r.beq s
  | .cor a b =>
      match extCofSatIdBool a with
      | true => true
      | false => extCofSatIdBool b
  | .cand a b =>
      match extCofSatIdBool a with
      | true => extCofSatIdBool b
      | false => false
  | .call a => extCofSatIdBool a

theorem extCofSatIdBool_ceq {d : Nat} (r s : Dim d) :
    extCofSatIdBool (.ceq r s) = decide (r = s) := Dim.beq_eq_decide r s

theorem extCofSatIdBool_cor {d : Nat} (a b : Cof d) :
    extCofSatIdBool (.cor a b) = (extCofSatIdBool a || extCofSatIdBool b) := by
  show (match extCofSatIdBool a with | true => true | false => extCofSatIdBool b) = _
  cases extCofSatIdBool a <;> rfl

theorem extCofSatIdBool_cand {d : Nat} (a b : Cof d) :
    extCofSatIdBool (.cand a b) = (extCofSatIdBool a && extCofSatIdBool b) := by
  show (match extCofSatIdBool a with | true => extCofSatIdBool b | false => false) = _
  cases extCofSatIdBool a <;> rfl

theorem extCofSatIdBool_call {d : Nat} (a : Cof (d + 1)) :
    extCofSatIdBool (.call a) = extCofSatIdBool a := rfl

/-- Constructive boolean truth value of a 0-dimensional cofibration `φ : Cof 0` (`[] ⊢ φ`). -/
def extCofEval0 (φ : Cof 0) : Bool :=
  extCofSatIdBool φ

def isRefutable0 (φ : Cof 0) : Bool :=
  entailsDec 0 [φ] .cbot

/-! ## 2. Dimension & Binder Unshifting (`tryUnshiftTm0`, `tryUnshiftTyVar0`, for `--lift-bool`) -/

/-- Certified dimension unshift: recovers `t0 : Tm 0 n` from `t : Tm 1 n` when `t` does not
    mention dimension variable `0` (`t0.dshift = t` checked by decidable equality; zero
    `WellFounded.fix` so it reduces directly in Lean's kernel by `rfl`). -/
def tryUnshiftTm0 {n : Nat} (t : Tm 1 n) : Option (Tm 0 n) :=
  let t0 := t.dsubst1Fast .zero
  if t0.dshiftFast = t then some t0 else none

def tryUnshiftTyVar0 {d n : Nat} (C : Ty d (n + 1)) : Option (Ty d n) :=
  let C0 := C.tsubst1Fast .true
  if C0.tshiftFast = C then some C0 else none

/-! ## 3. Evaluating with the kernel's evaluator (`extWhnfTm`, `extNormTy`) -/

/-- Evaluate a term to weak head normal form with the kernel's `headTm`, or `none` if the fuel runs
    out. The extractor has no evaluator of its own (ADR-30). It works under no face, and it lets an
    `unglue` compute on a `glueTm` whose annotations agree only after evaluation (`GlueCmp`). -/
def extWhnfTm (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (t : Tm d n) : Option (Tm d n) :=
  match headTm (cmp := .evaluated) fuel true S [] Γ t with
  | .ok t' => some t'
  | _ => none

/-- Evaluate a type to weak head normal form with the kernel's `headTy`. -/
def extWhnfTy (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (A : Ty d n) : Option (Ty d n) :=
  match headTy (cmp := .evaluated) fuel S [] Γ A with
  | .ok A' => some A'
  | _ => none

/-- Whether an `unglue` with the annotations `φ`, `e`, `B` computes on a `glueTm` with the
    annotations `φ'`, `e'`, `B'`, as the kernel decides it (`sameGlueWith`). -/
def extSameGlue (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (φ : Cof d) (e : Tm d n)
    (B : Ty d n) (φ' : Cof d) (e' : Tm d n) (B' : Ty d n) : Option Bool :=
  match sameGlueWith (headTy (cmp := .evaluated) fuel S) (headTm (cmp := .evaluated) fuel true S)
      fuel [] Γ φ e B φ' e' B' with
  | .ok b => some b
  | _ => none

/-- Whether evaluation of the term waits for the value of a variable. The type `El` of such a term belongs to a type
    argument, or to the smaller argument of a recursion. Nothing is known about its elements. -/
def isVarHeaded {d n : Nat} : Tm d n → Bool
  | .var _ => true
  | .app f _ => isVarHeaded f
  | .fst p | .snd p | .papp p _ => isVarHeaded p
  | _ => false

/-- What a program keeps of the values of a type: whether it can be the unit value (`kept`), and whether it can be
    nothing (`dropped`). Both hold for `Empty`, which has no values. -/
structure ProofForm where
  kept : Bool
  dropped : Bool
  deriving DecidableEq, Repr

/-- The form that fits both. -/
def ProofForm.and (a b : ProofForm) : ProofForm := ⟨a.kept && b.kept, a.dropped && b.dropped⟩

/-- The form of a pair. Two unit values make a pair, not a unit value, so at most one part can be kept. -/
def ProofForm.pair (a b : ProofForm) : ProofForm :=
  ⟨(a.kept && b.dropped) || (a.dropped && b.kept), a.dropped && b.dropped⟩

/-- The form in which a program can hold a proof of any type that the code can stand for. An example is the code
    `leq n m`, a recursion on numbers in which every case is `Empty`, `Unit` or `leq` of smaller numbers: its proofs can be
    kept as the unit value.

    `keep` is the form that is tried for the recursive result, and `k` counts the variables that the code itself binds.
    Another variable is a type argument, and programs leave out its elements. -/
def proofForm (keep : Bool) : (k : Nat) → {d n : Nat} → Tm d n → ProofForm
  | _, _, _, .cEmpty _ => ⟨true, true⟩
  | _, _, _, .cUnit _ => ⟨true, false⟩
  | _, _, _, .cPathP _ _ _ | _, _, _, .cId _ _ _ => ⟨false, true⟩
  | k, _, _, .cPi _ b => ⟨false, (proofForm keep (k + 1) b).dropped⟩
  | k, _, _, .lam _ b => proofForm keep (k + 1) b
  | k, _, _, .cSigma a b => (proofForm keep k a).pair (proofForm keep (k + 1) b)
  | k, _, _, .natRec _ u v _ => ((proofForm keep k u).and (proofForm keep (k + 2) v)).and ⟨keep, !keep⟩
  | k, _, _, .listRec _ u v _ => ((proofForm keep k u).and (proofForm keep (k + 3) v)).and ⟨keep, !keep⟩
  | k, _, _, .boolRec _ _ u v => (proofForm keep k u).and (proofForm keep k v)
  | k, _, _, .sumRec _ u v _ => (proofForm keep (k + 1) u).and (proofForm keep (k + 1) v)
  | k, _, _, .app f _ | k, _, _, .lift f => proofForm keep k f
  | k, _, _, .var x => if x.val < k then ⟨keep, !keep⟩ else ⟨false, true⟩
  | _, _, _, t => ⟨false, isVarHeaded t⟩

/-- Whether programs leave out the proofs of every type that the code can stand for. -/
def isDroppedCode {d n : Nat} (c : Tm d n) : Bool := (proofForm false 0 c).dropped

/-- Whether programs hold the unit value for the proofs of every type that the code can stand for. -/
def isKeptCode {d n : Nat} (c : Tm d n) : Bool := !isDroppedCode c && (proofForm true 0 c).kept

/-- Whether programs hold proofs of all the types that the code can stand for in one form. -/
def isProofCode {d n : Nat} (c : Tm d n) : Bool := isDroppedCode c || (proofForm true 0 c).kept

/-- Whether the term is a recursion or a case split, possibly applied to arguments. -/
def isRecHeaded {d n : Nat} : Tm d n → Bool
  | .natRec _ _ _ _ | .boolRec _ _ _ _ | .sumRec _ _ _ _ | .listRec _ _ _ _ => true
  | .app f _ | .lift f => isRecHeaded f
  | _ => false

/-- Whether the term is the innermost variable. -/
def _root_.Feijoa.Syntax.Tm.isVar0 {d n : Nat} : Tm d n → Bool
  | .var x => match x.val with | 0 => true | _ + 1 => false
  | _ => false

/-- The type `Fin i`: `Empty` for zero, and `Sum (Fin j) Unit` for the successor of `j`. The levels are those that a
    program has written in the codes. -/
def finTy {d n : Nat} (L : Lvl × Lvl × Lvl) (i : Tm d n) : Ty d n :=
  .el (.natRec (.u L.1) (.cEmpty L.2.1) (.cSum (.var 0) (.cUnit L.2.2)) i)

def uLvl? {d n : Nat} : Ty d n → Option Lvl
  | .u l => some l
  | _ => none

def cEmptyLvl? {d n : Nat} : Tm d n → Option Lvl
  | .cEmpty l => some l
  | _ => none

def cUnitLvl? {d n : Nat} : Tm d n → Option Lvl
  | .cUnit l => some l
  | _ => none

def finStepLvl? {d n : Nat} : Tm d n → Option Lvl
  | .cSum a b => if a.isVar0 then cUnitLvl? b else none
  | _ => none

/-- The levels, if the three parts are those of the recursion in `finTy`. -/
def finLvls? {d n : Nat} (C : Ty d (n + 1)) (z : Tm d n) (s : Tm d (n + 2)) : Option (Lvl × Lvl × Lvl) :=
  match uLvl? C, cEmptyLvl? z, finStepLvl? s with
  | some l, some l0, some l1 => some (l, l0, l1)
  | _, _, _ => none

/-- The levels and the number `i`, if the type is `finTy`. -/
def finIndex? {d n : Nat} : Ty d n → Option ((Lvl × Lvl × Lvl) × Tm d n)
  | .el (.natRec C z s i) => (finLvls? C z s).map (·, i)
  | _ => none

private theorem finIndex?_tren_natRec {d m n : Nat} (ρ : TRen m n) (C : Ty d (n + 1)) (z : Tm d n) (s : Tm d (n + 2))
    (i : Tm d n) : finIndex? ((Ty.el (.natRec C z s i)).tren ρ) =
      (finIndex? (.el (.natRec C z s i))).map fun p => (p.1, p.2.tren ρ) := by
  have hC : uLvl? (C.tren (TRen.lift ρ)) = uLvl? C := by cases C with | leaf k => cases k <;> rfl | _ => rfl
  have hz : cEmptyLvl? (z.tren ρ) = cEmptyLvl? z := by cases z with | leaf k => cases k <;> rfl | _ => rfl
  have hs : finStepLvl? (s.tren (TRen.lift2 ρ)) = finStepLvl? s := by
    cases s with
    | binOp op a b =>
        cases op with
        | cSum =>
            have ha : (a.tren (TRen.lift2 ρ)).isVar0 = a.isVar0 := by
              cases a with
              | var x => exact Fin.cases rfl (fun j => by simp [Tm.tren, TRen.lift2, TRen.lift, Tm.isVar0]) x
              | _ => rfl
            have hb : cUnitLvl? (b.tren (TRen.lift2 ρ)) = cUnitLvl? b := by
              cases b with | leaf k => cases k <;> rfl | _ => rfl
            show (if _ then _ else _) = (if _ then _ else _)
            rw [ha, hb]
        | _ => rfl
    | _ => rfl
  simp only [Ty.tren, Tm.tren, finIndex?, finLvls?, hC, hz, hs, Option.map_map]; rfl

/-- Renaming variables changes the number, and nothing else. -/
theorem finIndex?_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d n) :
    finIndex? (A.tren ρ) = (finIndex? A).map fun p => (p.1, p.2.tren ρ) := by
  cases A with
  | el c => cases c with | natRec C z s i => exact finIndex?_tren_natRec ρ C z s i | _ => rfl
  | _ => rfl

private theorem finIndex?_dsubst_natRec {k d n : Nat} (σ : DSub k d) (C : Ty d (n + 1)) (z : Tm d n) (s : Tm d (n + 2))
    (i : Tm d n) : finIndex? ((Ty.el (.natRec C z s i)).dsubst σ) =
      (finIndex? (.el (.natRec C z s i))).map fun p => (p.1, p.2.dsubst σ) := by
  have hC : uLvl? (C.dsubst σ) = uLvl? C := by cases C with | leaf k => cases k <;> rfl | _ => rfl
  have hz : cEmptyLvl? (z.dsubst σ) = cEmptyLvl? z := by cases z with | leaf k => cases k <;> rfl | _ => rfl
  have hs : finStepLvl? (s.dsubst σ) = finStepLvl? s := by
    cases s with
    | binOp op a b =>
        cases op with
        | cSum =>
            have ha : (a.dsubst σ).isVar0 = a.isVar0 := by cases a <;> rfl
            have hb : cUnitLvl? (b.dsubst σ) = cUnitLvl? b := by
              cases b with | leaf k => cases k <;> rfl | _ => rfl
            show (if _ then _ else _) = (if _ then _ else _)
            rw [ha, hb]
        | _ => rfl
    | _ => rfl
  simp only [Ty.dsubst, Tm.dsubst, finIndex?, finLvls?, hC, hz, hs, Option.map_map]; rfl

/-- So does a change of the dimension variables. -/
theorem finIndex?_dsubst {k d n : Nat} (σ : DSub k d) (A : Ty d n) :
    finIndex? (A.dsubst σ) = (finIndex? A).map fun p => (p.1, p.2.dsubst σ) := by
  cases A with
  | el c => cases c with | natRec C z s i => exact finIndex?_dsubst_natRec σ C z s i | _ => rfl
  | _ => rfl

private theorem lift_lt {m n : Nat} {ρ : TRen m n} {k : Nat} (h : ∀ x, (ρ x).val < k ↔ x.val < k) :
    ∀ x, (TRen.lift ρ x).val < k + 1 ↔ x.val < k + 1 :=
  Fin.cases (by simp [TRen.lift]) fun j => by simp [TRen.lift, h]

theorem isVarHeaded_tren {d m n : Nat} (ρ : TRen m n) (t : Tm d n) : isVarHeaded (t.tren ρ) = isVarHeaded t := by
  cases t with
  | binOp op f u => cases op <;> first | exact isVarHeaded_tren ρ f | rfl
  | unOp op p => cases op <;> first | exact isVarHeaded_tren ρ p | rfl
  | dim1 op p r => cases op <;> first | exact isVarHeaded_tren ρ p | rfl
  | _ => rfl

theorem isRecHeaded_tren {d m n : Nat} (ρ : TRen m n) (t : Tm d n) : isRecHeaded (t.tren ρ) = isRecHeaded t := by
  cases t with
  | binOp op f u => cases op <;> first | exact isRecHeaded_tren ρ f | rfl
  | unOp op p => cases op <;> first | exact isRecHeaded_tren ρ p | rfl
  | _ => rfl

theorem proofForm_tren (keep : Bool) (k : Nat) {d m n : Nat} (ρ : TRen m n) (h : ∀ x, (ρ x).val < k ↔ x.val < k)
    (t : Tm d n) : proofForm keep k (t.tren ρ) = proofForm keep k t := by
  have hv := congrArg (ProofForm.mk false) (isVarHeaded_tren ρ t)
  cases t with
  | var x => simp only [Tm.tren, proofForm, h]
  | leaf l => cases l <;> rfl
  | binOp op f u => cases op <;> first | exact proofForm_tren keep k ρ h f | rfl
  | unOp op p =>
      cases op <;> first | exact proofForm_tren keep k ρ h p | exact hv
  | dim1 op p r => cases op <;> exact hv
  | cBinder op a b =>
      cases op
      · simp only [Tm.tren, proofForm, proofForm_tren keep (k + 1) _ (lift_lt h) b]
      · simp only [Tm.tren, proofForm, proofForm_tren keep k ρ h a, proofForm_tren keep (k + 1) _ (lift_lt h) b]
  | lam A b => exact proofForm_tren keep (k + 1) _ (lift_lt h) b
  | natRec C u v t =>
      simp only [Tm.tren, proofForm, proofForm_tren keep k ρ h u, proofForm_tren keep (k + 2) _ (lift_lt (lift_lt h)) v,
        TRen.lift2]
  | listRec C u v t =>
      have hv := proofForm_tren keep (k + 3) (TRen.lift3 ρ) (lift_lt (lift_lt (lift_lt h))) v
      simp only [Tm.tren, proofForm, proofForm_tren keep k ρ h u, hv]
  | boolRec C t u v => simp only [Tm.tren, proofForm, proofForm_tren keep k ρ h u, proofForm_tren keep k ρ h v]
  | sumRec C u v t =>
      simp only [Tm.tren, proofForm, proofForm_tren keep (k + 1) _ (lift_lt h) u, proofForm_tren keep (k + 1) _ (lift_lt h) v]
  | _ => rfl

theorem isKeptCode_tren {d m n : Nat} (ρ : TRen m n) (c : Tm d n) : isKeptCode (c.tren ρ) = isKeptCode c := by
  have h (keep : Bool) : proofForm keep 0 (c.tren ρ) = proofForm keep 0 c :=
    proofForm_tren keep 0 ρ (fun x => ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩) c
  simp only [isKeptCode, isDroppedCode, h]

theorem isVarHeaded_dsubst {k d n : Nat} (σ : DSub k d) (t : Tm d n) : isVarHeaded (t.dsubst σ) = isVarHeaded t := by
  cases t with
  | binOp op f u => cases op <;> first | exact isVarHeaded_dsubst σ f | rfl
  | unOp op p => cases op <;> first | exact isVarHeaded_dsubst σ p | rfl
  | dim1 op p r => cases op <;> first | exact isVarHeaded_dsubst σ p | rfl
  | _ => rfl

theorem isRecHeaded_dsubst {k d n : Nat} (σ : DSub k d) (t : Tm d n) : isRecHeaded (t.dsubst σ) = isRecHeaded t := by
  cases t with
  | binOp op f u => cases op <;> first | exact isRecHeaded_dsubst σ f | rfl
  | unOp op p => cases op <;> first | exact isRecHeaded_dsubst σ p | rfl
  | _ => rfl

theorem proofForm_dsubst (keep : Bool) {k d : Nat} (σ : DSub k d) :
    ∀ (j : Nat) {n : Nat} (t : Tm d n), proofForm keep j (t.dsubst σ) = proofForm keep j t
  | _, _, .leaf l => by cases l <;> rfl
  | j, _, .binOp op f u => by cases op <;> first | exact proofForm_dsubst keep σ j f | rfl
  | j, _, .unOp op p => by
      cases op <;> first
        | exact proofForm_dsubst keep σ j p
        | exact congrArg (ProofForm.mk false) (isVarHeaded_dsubst σ p)
        | rfl
  | _, _, .dim1 op p r => by cases op <;> first | exact congrArg (ProofForm.mk false) (isVarHeaded_dsubst σ p) | rfl
  | j, _, .cPi a b => by simp only [Tm.dsubst, proofForm, proofForm_dsubst keep σ (j + 1) b]
  | j, _, .cSigma a b => by
      simp only [Tm.dsubst, proofForm, proofForm_dsubst keep σ j a, proofForm_dsubst keep σ (j + 1) b]
  | j, _, .lam A b => proofForm_dsubst keep σ (j + 1) b
  | j, _, .natRec C u v t => by
      simp only [Tm.dsubst, proofForm, proofForm_dsubst keep σ j u, proofForm_dsubst keep σ (j + 2) v]
  | j, _, .listRec C u v t => by
      simp only [Tm.dsubst, proofForm, proofForm_dsubst keep σ j u, proofForm_dsubst keep σ (j + 3) v]
  | j, _, .boolRec C t u v => by
      simp only [Tm.dsubst, proofForm, proofForm_dsubst keep σ j u, proofForm_dsubst keep σ j v]
  | j, _, .sumRec C u v t => by
      simp only [Tm.dsubst, proofForm, proofForm_dsubst keep σ (j + 1) u, proofForm_dsubst keep σ (j + 1) v]
  | _, _, .var _ | _, _, .const _ _ | _, _, .triDim1 _ _ _ _ _ | _, _, .coeHit _ _ _ _ | _, _, .emptyRec _ _
  | _, _, .plam _ | _, _, .split _ _ _ _ | _, _, .com _ _ _ _ _ _ | _, _, .fhcom _ _ _ _ _ _ | _, _, .ann _ _
  | _, _, .cPathP _ _ _ | _, _, .cGlue _ _ _ _ | _, _, .glueTm _ _ _ _ _ _ | _, _, .unglue _ _ _ _
  | _, _, .loop _ | _, _, .s1Rec _ _ _ _ | _, _, .squash _ _ _ | _, _, .truncRec _ _ _ _ | _, _, .idIn _ _
  | _, _, .idRec _ _ _ _ _ | _, _, .cId _ _ _ | _, _, .quotTrunc _ _ _ _ _ _ | _, _, .quotRec _ _ _ _ _
  | _, _, .cQuot _ _ | _, _, .pushoutRec _ _ _ _ _ | _, _, .cPushout _ _ _ _ _ => rfl

theorem isKeptCode_dsubst {k d n : Nat} (σ : DSub k d) (c : Tm d n) : isKeptCode (c.dsubst σ) = isKeptCode c := by
  have h (keep : Bool) : proofForm keep 0 (c.dsubst σ) = proofForm keep 0 c := proofForm_dsubst keep σ 0 c
  simp only [isKeptCode, isDroppedCode, h]

/-- Whether erasure can read what a program keeps of a value of type `A` from `A` as it stands. A type and an
    element of a type argument are left out, and a proof whose type is a recursion is left out or held as the unit value, so
    `A` need not be evaluated there. An element of `Fin i` is kept as a number. -/
def isShaped {d n : Nat} : Ty d n → Bool
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .id _ _ _ | .u _ => true
  | .sum A B | .binder _ A B => isShaped A && isShaped B
  | .list A => isShaped A
  | .el c => isVarHeaded c || (isRecHeaded c && isProofCode c) || (finIndex? (.el c)).isSome
  | .glue _ _ _ _ | .s1 | .trunc _ | .quot _ _ | .pushout _ _ _ _ _ => false

/-- Whether the code is a type argument, a part of one, or one applied to arguments. Unlike `isVarHeaded`, it does not
    take `p @ i`: the ends of a path `p` can be known types. -/
def isTypeVar {d n : Nat} : Tm d n → Bool
  | .var _ => true
  | .app f _ => isTypeVar f
  | .fst p | .snd p => isTypeVar p
  | _ => false

/-- Whether a program keeps the same of a value at both ends of a line of types, so that a transport along the line
    keeps the value. Whether each `Fin i` has the same `i` everywhere is a question of its own (`sameFin`). -/
def isFixedLine {d n : Nat} : Ty d n → Bool
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .id _ _ _ | .u _ => true
  | .sum A B | .binder _ A B => isFixedLine A && isFixedLine B
  | .list A => isFixedLine A
  | .el c => isTypeVar c || (isRecHeaded c && isProofCode c) || (finIndex? (.el c)).isSome
  | .glue _ _ _ _ | .s1 | .trunc _ | .quot _ _ | .pushout _ _ _ _ _ => false

/-- Whether a value of the type takes a type as an argument, or has one as a part. -/
def holdsType {d n : Nat} : Ty d n → Bool
  | .u _ => true
  | .sum A B | .binder _ A B => holdsType A || holdsType B
  | .list A => holdsType A
  | _ => false

/-- `Fin (succ i)`, if the sum is what it evaluates to. -/
def foldFin {d n : Nat} (A B : Ty d n) : Ty d n :=
  match B with
  | .unit =>
      match A with
      | .empty => finTy (.zero, .zero, .zero) (.succ .zero)
      | A =>
          match finIndex? A with
          | some (L, i) => finTy L (.succ i)
          | none => .sum A .unit
  | B => .sum A B

/-- Whether `extNormTy` leaves the type as it is. With `fin`, every type `Fin i` has to be written with `finTy`, so
    that a program keeps the elements of equal types in the same way. Without it, no type is. -/
def isNormTy (fin : Bool) {d n : Nat} : Ty d n → Bool
  | .sum A B =>
      isNormTy fin A && isNormTy fin B && !(fin && B matches .unit && (A matches .empty || (finIndex? A).isSome))
  | .binder _ A B => isNormTy fin A && isNormTy fin B
  | .list A => isNormTy fin A
  | A => isShaped A && (fin || (finIndex? A).isNone)

/-- Whether the type is written as `Nat` or as a name, which can stand for `Nat`. Most functions into types take
    something else, and evaluating its type to find out took a third of the time to extract a service. -/
def canBeNat {d n : Nat} : Ty d n → Bool
  | .nat | .el (.cNat _) | .el (.const _ _) | .el (.lift _) => true
  | _ => false

/-- `Fin i`, if the code is a function `Fin` applied to `i`. The body of the function is evaluated with a variable for
    `i`, because `Fin 1000` would unfold to a sum of 1,000 types. -/
def exposeFin (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) : Tm d n → Option (Ty d n)
  | .app g i =>
      match extWhnfTm fuel S Γ g with
      | some (.lam A b) =>
          if !canBeNat A then none else
          match extWhnfTy fuel S Γ A with
          | some .nat =>
              match extWhnfTm fuel S (.snoc Γ .nat) b with
              | some c =>
                  match finIndex? (.el c) with
                  | some (L, .var x) => if x.val = 0 then some (finTy L i) else none
                  | _ => none
              | none => none
          | _ => none
      | _ => none
  | .lift a => if (finIndex? (.el a)).isSome then some (.el a) else exposeFin fuel S Γ a
  | _ => none

def extNormTyAux (stop : {d n : Nat} → Ty d n → Bool) (fin : Bool) : Nat → Sig → {d n : Nat} → Ctx d n → Ty d n → Option (Ty d n)
  | 0, _, _, _, _, _ => none
  | fuel + 1, S, _, _, Γ, A =>
      if stop A then some A
      else
        match (match A with | .el c => if fin then exposeFin (fuel + 1) S Γ c else none | _ => none) with
        | some F => some F
        | none =>
        (extWhnfTy (fuel + 1) S Γ A).bind fun A' =>
          match A' with
          | .sum A1 A2 => do
              let B1 ← extNormTyAux stop fin fuel S Γ A1
              let B2 ← extNormTyAux stop fin fuel S Γ A2
              some (if fin then foldFin B1 B2 else .sum B1 B2)
          | .pi A1 A2 => do
              let B1 ← extNormTyAux stop fin fuel S Γ A1
              let B2 ← extNormTyAux stop fin fuel S (.snoc Γ A1) A2
              some (.pi B1 B2)
          | .sigma A1 A2 => do
              let B1 ← extNormTyAux stop fin fuel S Γ A1
              let B2 ← extNormTyAux stop fin fuel S (.snoc Γ A1) A2
              some (.sigma B1 B2)
          | .list A1 => do
              let B1 ← extNormTyAux stop fin fuel S Γ A1
              some (.list B1)
          | _ => some A'

/-- Evaluate the type `A` and the types inside it, as far as erasure looks at them: what is inside a
    path, identity or `Glue` type stays as it is. A type that already has the shape that erasure
    needs (`isNormTy`) is not evaluated. With `fin`, the types `Fin i` are found and written with `finTy`. -/
def extNormTy (fin : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (A : Ty d n) : Option (Ty d n) :=
  if isNormTy fin A then some A else extNormTyAux (isNormTy fin) fin fuel S Γ A

/-- Evaluate the type of an entry. Callers must be able to read it, so a recursion in it is evaluated too: `Tagged 2`
    may be `Nat * Unit`, whose second part a caller writes as `null`. -/
def extEntryTy (fuel : Nat) (S : Sig) (A : Ty 0 0) : Option (Ty 0 0) :=
  if A.isF2Skeleton then some A else extNormTyAux Ty.isF2Skeleton false fuel S .nil A

/-- The number before `i`, if `i` evaluates to a successor. -/
def predIndex? (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (i : Tm d n) : Option (Tm d n) :=
  match extWhnfTm fuel S Γ i with
  | some (.succ j) => some j
  | some (.natLit (k + 1)) => some (.natLit k)
  | _ => none

/-- Whether the type is `Fin` of a number that evaluates to zero, so that it has no elements. -/
def isFinZero (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (A : Ty d n) : Bool :=
  match finIndex? A with
  | some (_, i) =>
      match extWhnfTm fuel S Γ i with
      | some .zero | some (.natLit 0) => true
      | _ => false
  | none => false

end Feijoa.Extract

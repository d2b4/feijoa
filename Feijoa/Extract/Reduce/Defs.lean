import Feijoa.Rules.CofDec.Defs
import Feijoa.Syntax.FastSubst.Reducts
import Feijoa.Syntax.TermEq
import Feijoa.Syntax.LvlSubst.Defs
import Feijoa.Kernel.Eval.Base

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

/-- Evaluate a term to weak head normal form with the kernel's `whnfTm`, or `none` if the fuel runs
    out. The extractor has no evaluator of its own (ADR-30). It works under no face, and it lets an
    `unglue` compute on a `glueTm` whose annotations agree only after evaluation (`GlueCmp`). -/
def extWhnfTm (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (t : Tm d n) : Option (Tm d n) :=
  match whnfTm (cmp := .evaluated) fuel true S [] Γ t with
  | .ok t' => some t'
  | _ => none

/-- Evaluate a type to weak head normal form with the kernel's `whnfTy`. -/
def extWhnfTy (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (A : Ty d n) : Option (Ty d n) :=
  match whnfTy (cmp := .evaluated) fuel S [] Γ A with
  | .ok A' => some A'
  | _ => none

/-- Whether an `unglue` with the annotations `φ`, `e`, `B` computes on a `glueTm` with the
    annotations `φ'`, `e'`, `B'`, as the kernel decides it (`sameGlueWith`). -/
def extSameGlue (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (φ : Cof d) (e : Tm d n)
    (B : Ty d n) (φ' : Cof d) (e' : Tm d n) (B' : Ty d n) : Option Bool :=
  match sameGlueWith (whnfTy (cmp := .evaluated) fuel S) (whnfTm (cmp := .evaluated) fuel true S)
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

/-- Whether every type that the code can stand for holds only proofs, or belongs to a type argument. An example is
    the code `leq n m`, a recursion on numbers in which every case is `Empty`, `Unit` or `leq` of smaller numbers. -/
def isProofCode {d n : Nat} : Tm d n → Bool
  | .cEmpty _ | .cUnit _ | .cPathP _ _ _ | .cId _ _ _ => true
  | .cPi _ b | .lam _ b => isProofCode b
  | .cSigma a b => isProofCode a && isProofCode b
  | .natRec _ u v _ | .boolRec _ _ u v | .sumRec _ u v _ | .listRec _ u v _ => isProofCode u && isProofCode v
  | .app f _ | .lift f => isProofCode f
  | t => isVarHeaded t

/-- Whether the term is a recursion or a case split, possibly applied to arguments. -/
def isRecHeaded {d n : Nat} : Tm d n → Bool
  | .natRec _ _ _ _ | .boolRec _ _ _ _ | .sumRec _ _ _ _ | .listRec _ _ _ _ => true
  | .app f _ | .lift f => isRecHeaded f
  | _ => false

/-- Whether erasure can read what a program keeps of a value of type `A` from `A` as it stands. Types, elements of a
    type argument and proofs whose type is a recursion are left out, so `A` need not be evaluated there. -/
def isShaped {d n : Nat} : Ty d n → Bool
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .id _ _ _ | .u _ => true
  | .sum A B | .binder _ A B => isShaped A && isShaped B
  | .list A => isShaped A
  | .el c => isVarHeaded c || (isRecHeaded c && isProofCode c)
  | .glue _ _ _ _ | .s1 | .trunc _ | .quot _ _ | .pushout _ _ _ _ _ => false

/-- Whether the code is a type argument, a part of one, or one applied to arguments. Unlike `isVarHeaded`, it does not
    take `p @ i`: the ends of a path `p` can be known types. -/
def isTypeVar {d n : Nat} : Tm d n → Bool
  | .var _ => true
  | .app f _ => isTypeVar f
  | .fst p | .snd p => isTypeVar p
  | _ => false

/-- Whether a program keeps the same of a value at both ends of a line of types, so that a transport along the line
    keeps the value. -/
def isFixedLine {d n : Nat} : Ty d n → Bool
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .id _ _ _ | .u _ => true
  | .sum A B | .binder _ A B => isFixedLine A && isFixedLine B
  | .list A => isFixedLine A
  | .el c => isTypeVar c || (isRecHeaded c && isProofCode c)
  | .glue _ _ _ _ | .s1 | .trunc _ | .quot _ _ | .pushout _ _ _ _ _ => false

/-- Whether a value of the type takes a type as an argument, or has one as a part. -/
def holdsType {d n : Nat} : Ty d n → Bool
  | .u _ => true
  | .sum A B | .binder _ A B => holdsType A || holdsType B
  | .list A => holdsType A
  | _ => false

def extNormTyAux (stop : {d n : Nat} → Ty d n → Bool) : Nat → Sig → {d n : Nat} → Ctx d n → Ty d n → Option (Ty d n)
  | 0, _, _, _, _, _ => none
  | fuel + 1, S, _, _, Γ, A =>
      if stop A then some A
      else
        (extWhnfTy (fuel + 1) S Γ A).bind fun A' =>
          match A' with
          | .sum A1 A2 => do
              let B1 ← extNormTyAux stop fuel S Γ A1
              let B2 ← extNormTyAux stop fuel S Γ A2
              some (.sum B1 B2)
          | .pi A1 A2 => do
              let B1 ← extNormTyAux stop fuel S Γ A1
              let B2 ← extNormTyAux stop fuel S (.snoc Γ A1) A2
              some (.pi B1 B2)
          | .sigma A1 A2 => do
              let B1 ← extNormTyAux stop fuel S Γ A1
              let B2 ← extNormTyAux stop fuel S (.snoc Γ A1) A2
              some (.sigma B1 B2)
          | .list A1 => do
              let B1 ← extNormTyAux stop fuel S Γ A1
              some (.list B1)
          | _ => some A'

/-- Evaluate the type `A` and the types inside it, as far as erasure looks at them: what is inside a
    path, identity or `Glue` type stays as it is. A type that already has the shape that erasure
    needs (`isShaped`) is not evaluated. -/
def extNormTy (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) (A : Ty d n) : Option (Ty d n) :=
  if isShaped A then some A else extNormTyAux isShaped fuel S Γ A

/-- Evaluate the type of an entry. Callers must be able to read it, so a recursion in it is evaluated too: `Tagged 2`
    may be `Nat * Unit`, whose second part a caller writes as `null`. -/
def extEntryTy (fuel : Nat) (S : Sig) (A : Ty 0 0) : Option (Ty 0 0) :=
  if A.isF2Skeleton then some A else extNormTyAux Ty.isF2Skeleton fuel S .nil A

end Feijoa.Extract

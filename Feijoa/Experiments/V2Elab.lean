import Feijoa.Experiments.V2ElabCore
import Feijoa.CLI.Check

/-!
# PoC 7: Bounded `V2` Certifying Elaborator, Face-Monotonic Miller Unification & Benchmarks (`Feijoa/Experiments/V2Elab.lean`)

Gates **ADR-15** (`docs/decisions.md`) and **PoC 7** (`docs/pocs.md`).
Implements:
1. Compact total `V2` lexer & parser supporting `V2` parameter telescopes (`{A : U 0}`,
   `(x y : T)`), `A -> B`, `A * B`, `Path A a0 a1`, `a = b`, `let`, `match ... with ... end`,
   `_`, `?h`, `@f`, preserving `rec` as an identifier and `Examples.Path` module paths.
2. Scoped `(d, Φ, Γ)` metavariable store + **face-monotonic Miller pattern unification**
   using mainline `Feijoa.Kernel.entailsDec` to freeze metas under stronger faces.
3. Bidirectional `V2 → V1` elaborator (`El`/code reification, implicit argument insertion,
   dual `let` lowering, `match` motive inference, structural `Nat`/`List` recursion).
4. Canonical `V1` pretty-printer (`prettySModule`) for `--emit-v1` → mainline `V1` round-trip.
5. Real benchmark excerpts from `NatPaths.fj`, `List.fj`, and `Circle.fj` + all **5 mandatory
   negative tests** (statement tampering, transparent-`def` tampering, term/dim scope escape,
   cubical face-strength escape, and unresolved hole `?h`).
-/

namespace Feijoa.Experiments.V2Elab

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel
open Feijoa.Frontend
open Feijoa.CLI

/-! ## 1. Elaboration IR (`ETm` with Unscoped Indices & Scoped Metavariables) -/

/-- Unscoped elaboration dimension term (index `0` = innermost binder). -/
inductive EDim where
  | zero
  | one
  | var (idx : Nat)
  deriving DecidableEq, Repr

/-- Unscoped elaboration cofibration. -/
inductive ECof where
  | eq (r s : EDim)
  | or (a b : ECof)
  | and (a b : ECof)
  | all (a : ECof)
  deriving DecidableEq, Repr

/-- Unified elaboration type/term IR with unscoped de Bruijn indices and display names. -/
inductive ETm where
  | empty | unit | bool | nat | s1
  | u (l : Nat)
  | el (a : ETm)
  | lift (a : ETm)
  | sum (A B : ETm)
  | list (A : ETm)
  | pi (mode : BinderMode) (x : Name) (A B : ETm)
  | sigma (x : Name) (A B : ETm)
  | pathP (i : Name) (A a0 a1 : ETm)
  | glue (φ : ECof) (T e B : ETm)
  | cEmpty (l : Nat) | cUnit (l : Nat) | cBool (l : Nat) | cNat (l : Nat) | cS1 (l : Nat)
  | cU (l j : Nat)
  | cSum (a b : ETm) | cList (a : ETm)
  | cPi (x : Name) (a b : ETm) | cSigma (x : Name) (a b : ETm)
  | cPathP (i : Name) (a a0 a1 : ETm)
  | cGlue (φ : ECof) (t e b : ETm)
  | lvar (idx : Nat)
  | gvar (mod : Option ModName) (name : Name)
  | tt | true | false | zero
  | succ (t : ETm)
  | inl (t : ETm) | inr (t : ETm)
  | nil | cons (h t : ETm)
  | base | loop (r : EDim)
  | lam (x : Name) (A body : ETm)
  | app (f u : ETm)
  | pair (t u : ETm) | fst (p : ETm) | snd (p : ETm)
  | plam (i : Name) (t : ETm) | papp (p : ETm) (r : EDim)
  | ann (t A : ETm)
  | abort | split (φ : ECof) (t : ETm) (ψ : ECof) (u : ETm)
  | com (i : Name) (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | fhcom (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | coe (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | hcom (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | glueTm (φ : ECof) (T e t B a : ETm)
  | unglue (φ : ECof) (e B g : ETm)
  | emptyRec (x : Name) (C t : ETm)
  | boolRec (x : Name) (C t u0 u1 : ETm)
  | natRec (x : Name) (C z : ETm) (k r : Name) (s t : ETm)
  | sumRec (x : Name) (C : ETm) (a : Name) (u : ETm) (b : Name) (v t : ETm)
  | listRec (x : Name) (C z : ETm) (h t r : Name) (c xs : ETm)
  | s1Rec (x : Name) (C b : ETm) (i : Name) (l sc : ETm)
  | emeta (id : Nat) (dSpine : List EDim) (tSpine : List ETm)
  deriving BEq, Repr

/-! ## 2. Shifting, Substitution & Core Cofibration Conversion -/

def EDim.shift (c : Nat) (k : Nat := 1) : EDim → EDim
  | .zero => .zero
  | .one => .one
  | .var i => .var (if i >= c then i + k else i)

def EDim.dsubst1 (c : Nat) (r : EDim) : EDim → EDim
  | .zero => .zero
  | .one => .one
  | .var i =>
      if i == c then r
      else if i > c then .var (i - 1)
      else .var i

def ECof.dshift (c : Nat) (k : Nat := 1) : ECof → ECof
  | .eq r s => .eq (r.shift c k) (s.shift c k)
  | .or a b => .or (a.dshift c k) (b.dshift c k)
  | .and a b => .and (a.dshift c k) (b.dshift c k)
  | .all a => .all (a.dshift (c + 1) k)

def ECof.dsubst1 (c : Nat) (r : EDim) : ECof → ECof
  | .eq a b => .eq (a.dsubst1 c r) (b.dsubst1 c r)
  | .or a b => .or (a.dsubst1 c r) (b.dsubst1 c r)
  | .and a b => .and (a.dsubst1 c r) (b.dsubst1 c r)
  | .all a => .all (a.dsubst1 (c + 1) (r.shift 0 1))

def EDim.toCore (d : Nat) : EDim → Option (Dim d)
  | .zero => some .zero
  | .one => some .one
  | .var i => if h : i < d then some (.var ⟨i, h⟩) else none

def ECof.toCore (d : Nat) : ECof → Option (Cof d)
  | .eq r s => do return .ceq (← r.toCore d) (← s.toCore d)
  | .or a b => do return .cor (← a.toCore d) (← b.toCore d)
  | .and a b => do return .cand (← a.toCore d) (← b.toCore d)
  | .all a => do return .call (← a.toCore (d + 1))

/-- Apply a dimension-variable substitution `σ_d` (mapping meta dim index `i` to `σ_d[i]`) to an `ECof`. -/
def EDim.applySpine (σ : List EDim) : EDim → EDim
  | .zero => .zero
  | .one => .one
  | .var i => σ.getD i .zero

def ECof.applySpine (σ : List EDim) : ECof → ECof
  | .eq r s => .eq (r.applySpine σ) (s.applySpine σ)
  | .or a b => .or (a.applySpine σ) (b.applySpine σ)
  | .and a b => .and (a.applySpine σ) (b.applySpine σ)
  | .all a => .all (a.applySpine (.var 0 :: σ.map (·.shift 0 1)))

/-- **Face-strength monotonicity check using verified mainline `Feijoa.Kernel.entailsDec`:**
    returns `true` iff every face assumption `ψ ∈ Φ_cur` is ALREADY entailed by `Φ_m`
    (transported along the metavariable's dimension spine `σ_d`).
    If `false`, `Φ_cur` is strictly stronger than `?m`'s creation face, so `?m` MUST stay frozen! -/
def faceMonotonic (dCur : Nat) (Φm : List ECof) (σd : List EDim) (Φcur : List ECof) : Bool :=
  let ΦmLifted := Φm.map (·.applySpine σd)
  match ΦmLifted.mapM (ECof.toCore dCur), Φcur.mapM (ECof.toCore dCur) with
  | some coreΦm, some coreΦcur =>
      coreΦcur.all (fun ψ => entailsDec dCur coreΦm ψ)
  | _, _ => false

def ETm.tshift (c : Nat) (k : Nat := 1) : ETm → ETm
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u l | .el a => .el (a.tshift c k) | .lift a => .lift (a.tshift c k)
  | .sum A B => .sum (A.tshift c k) (B.tshift c k)
  | .list A => .list (A.tshift c k)
  | .pi m x A B => .pi m x (A.tshift c k) (B.tshift (c + 1) k)
  | .sigma x A B => .sigma x (A.tshift c k) (B.tshift (c + 1) k)
  | .pathP i A a0 a1 => .pathP i (A.tshift c k) (a0.tshift c k) (a1.tshift c k)
  | .glue φ T e B => .glue φ (T.tshift c k) (e.tshift c k) (B.tshift c k)
  | .cEmpty l => .cEmpty l | .cUnit l => .cUnit l | .cBool l => .cBool l
  | .cNat l => .cNat l | .cS1 l => .cS1 l | .cU l j => .cU l j
  | .cSum a b => .cSum (a.tshift c k) (b.tshift c k) | .cList a => .cList (a.tshift c k)
  | .cPi x a b => .cPi x (a.tshift c k) (b.tshift (c + 1) k)
  | .cSigma x a b => .cSigma x (a.tshift c k) (b.tshift (c + 1) k)
  | .cPathP i a a0 a1 => .cPathP i (a.tshift c k) (a0.tshift c k) (a1.tshift c k)
  | .cGlue φ t e b => .cGlue φ (t.tshift c k) (e.tshift c k) (b.tshift c k)
  | .lvar idx => .lvar (if idx >= c then idx + k else idx)
  | .gvar m nm => .gvar m nm
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero
  | .succ t => .succ (t.tshift c k) | .inl t => .inl (t.tshift c k) | .inr t => .inr (t.tshift c k)
  | .nil => .nil | .cons h t => .cons (h.tshift c k) (t.tshift c k)
  | .base => .base | .loop r => .loop r
  | .lam x A b => .lam x (A.tshift c k) (b.tshift (c + 1) k)
  | .app f arg => .app (f.tshift c k) (arg.tshift c k)
  | .pair t arg => .pair (t.tshift c k) (arg.tshift c k)
  | .fst p => .fst (p.tshift c k) | .snd p => .snd (p.tshift c k)
  | .plam i t => .plam i (t.tshift c k) | .papp p r => .papp (p.tshift c k) r
  | .ann t A => .ann (t.tshift c k) (A.tshift c k)
  | .abort => .abort | .split φ t ψ arg => .split φ (t.tshift c k) ψ (arg.tshift c k)
  | .com i A r r' φ j t b => .com i (A.tshift c k) r r' φ j (t.tshift c k) (b.tshift c k)
  | .fhcom A r r' φ j t b => .fhcom (A.tshift c k) r r' φ j (t.tshift c k) (b.tshift c k)
  | .coe i A r r' b => .coe i (A.tshift c k) r r' (b.tshift c k)
  | .hcom A r r' φ j t b => .hcom (A.tshift c k) r r' φ j (t.tshift c k) (b.tshift c k)
  | .glueTm φ T e t B a =>
      .glueTm φ (T.tshift c k) (e.tshift c k) (t.tshift c k) (B.tshift c k) (a.tshift c k)
  | .unglue φ e B g => .unglue φ (e.tshift c k) (B.tshift c k) (g.tshift c k)
  | .emptyRec x C t => .emptyRec x (C.tshift (c + 1) k) (t.tshift c k)
  | .boolRec x C t u0 u1 => .boolRec x (C.tshift (c + 1) k) (t.tshift c k) (u0.tshift c k) (u1.tshift c k)
  | .natRec x C z k' r s t =>
      .natRec x (C.tshift (c + 1) k) (z.tshift c k) k' r (s.tshift (c + 2) k) (t.tshift c k)
  | .sumRec x C a u0 b v t =>
      .sumRec x (C.tshift (c + 1) k) a (u0.tshift (c + 1) k) b (v.tshift (c + 1) k) (t.tshift c k)
  | .listRec x C z h t r col xs =>
      .listRec x (C.tshift (c + 1) k) (z.tshift c k) h t r (col.tshift (c + 3) k) (xs.tshift c k)
  | .s1Rec x C b i l sc => .s1Rec x (C.tshift (c + 1) k) (b.tshift c k) i (l.tshift c k) (sc.tshift c k)
  | .emeta id ds ts => .emeta id ds (ts.map (·.tshift c k))

def ETm.dshift (c : Nat) (k : Nat := 1) : ETm → ETm
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u l | .el a => .el (a.dshift c k) | .lift a => .lift (a.dshift c k)
  | .sum A B => .sum (A.dshift c k) (B.dshift c k)
  | .list A => .list (A.dshift c k)
  | .pi m x A B => .pi m x (A.dshift c k) (B.dshift c k)
  | .sigma x A B => .sigma x (A.dshift c k) (B.dshift c k)
  | .pathP i A a0 a1 => .pathP i (A.dshift (c + 1) k) (a0.dshift c k) (a1.dshift c k)
  | .glue φ T e B => .glue (φ.dshift c k) (T.dshift c k) (e.dshift c k) (B.dshift c k)
  | .cEmpty l => .cEmpty l | .cUnit l => .cUnit l | .cBool l => .cBool l
  | .cNat l => .cNat l | .cS1 l => .cS1 l | .cU l j => .cU l j
  | .cSum a b => .cSum (a.dshift c k) (b.dshift c k) | .cList a => .cList (a.dshift c k)
  | .cPi x a b => .cPi x (a.dshift c k) (b.dshift c k)
  | .cSigma x a b => .cSigma x (a.dshift c k) (b.dshift c k)
  | .cPathP i a a0 a1 => .cPathP i (a.dshift (c + 1) k) (a0.dshift c k) (a1.dshift c k)
  | .cGlue φ t e b => .cGlue (φ.dshift c k) (t.dshift c k) (e.dshift c k) (b.dshift c k)
  | .lvar idx => .lvar idx
  | .gvar m nm => .gvar m nm
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero
  | .succ t => .succ (t.dshift c k) | .inl t => .inl (t.dshift c k) | .inr t => .inr (t.dshift c k)
  | .nil => .nil | .cons h t => .cons (h.dshift c k) (t.dshift c k)
  | .base => .base | .loop r => .loop (r.shift c k)
  | .lam x A b => .lam x (A.dshift c k) (b.dshift c k)
  | .app f arg => .app (f.dshift c k) (arg.dshift c k)
  | .pair t arg => .pair (t.dshift c k) (arg.dshift c k)
  | .fst p => .fst (p.dshift c k) | .snd p => .snd (p.dshift c k)
  | .plam i t => .plam i (t.dshift (c + 1) k) | .papp p r => .papp (p.dshift c k) (r.shift c k)
  | .ann t A => .ann (t.dshift c k) (A.dshift c k)
  | .abort => .abort | .split φ t ψ arg => .split (φ.dshift c k) (t.dshift c k) (ψ.dshift c k) (arg.dshift c k)
  | .com i A r r' φ j t b =>
      .com i (A.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (φ.dshift c k) j
        (t.dshift (c + 1) k) (b.dshift c k)
  | .fhcom A r r' φ j t b =>
      .fhcom (A.dshift c k) (r.shift c k) (r'.shift c k) (φ.dshift c k) j
        (t.dshift (c + 1) k) (b.dshift c k)
  | .coe i A r r' b => .coe i (A.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
  | .hcom A r r' φ j t b =>
      .hcom (A.dshift c k) (r.shift c k) (r'.shift c k) (φ.dshift c k) j
        (t.dshift (c + 1) k) (b.dshift c k)
  | .glueTm φ T e t B a =>
      .glueTm (φ.dshift c k) (T.dshift c k) (e.dshift c k) (t.dshift c k) (B.dshift c k) (a.dshift c k)
  | .unglue φ e B g => .unglue (φ.dshift c k) (e.dshift c k) (B.dshift c k) (g.dshift c k)
  | .emptyRec x C t => .emptyRec x (C.dshift c k) (t.dshift c k)
  | .boolRec x C t u0 u1 => .boolRec x (C.dshift c k) (t.dshift c k) (u0.dshift c k) (u1.dshift c k)
  | .natRec x C z k' r s t => .natRec x (C.dshift c k) (z.dshift c k) k' r (s.dshift c k) (t.dshift c k)
  | .sumRec x C a u0 b v t => .sumRec x (C.dshift c k) a (u0.dshift c k) b (v.dshift c k) (t.dshift c k)
  | .listRec x C z h t r col xs =>
      .listRec x (C.dshift c k) (z.dshift c k) h t r (col.dshift c k) (xs.dshift c k)
  | .s1Rec x C b i l sc => .s1Rec x (C.dshift c k) (b.dshift c k) i (l.dshift (c + 1) k) (sc.dshift c k)
  | .emeta id ds ts => .emeta id (ds.map (·.shift c k)) (ts.map (·.dshift c k))

def ETm.tsubst1 (t : ETm) (c : Nat) (val : ETm) : ETm :=
  match t with
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u l | .el a => .el (a.tsubst1 c val) | .lift a => .lift (a.tsubst1 c val)
  | .sum A B => .sum (A.tsubst1 c val) (B.tsubst1 c val)
  | .list A => .list (A.tsubst1 c val)
  | .pi m x A B => .pi m x (A.tsubst1 c val) (B.tsubst1 (c + 1) (val.tshift 0 1))
  | .sigma x A B => .sigma x (A.tsubst1 c val) (B.tsubst1 (c + 1) (val.tshift 0 1))
  | .pathP i A a0 a1 => .pathP i (A.tsubst1 c (val.dshift 0 1)) (a0.tsubst1 c val) (a1.tsubst1 c val)
  | .glue φ T e B => .glue φ (T.tsubst1 c val) (e.tsubst1 c val) (B.tsubst1 c val)
  | .cEmpty l => .cEmpty l | .cUnit l => .cUnit l | .cBool l => .cBool l
  | .cNat l => .cNat l | .cS1 l => .cS1 l | .cU l j => .cU l j
  | .cSum a b => .cSum (a.tsubst1 c val) (b.tsubst1 c val) | .cList a => .cList (a.tsubst1 c val)
  | .cPi x a b => .cPi x (a.tsubst1 c val) (b.tsubst1 (c + 1) (val.tshift 0 1))
  | .cSigma x a b => .cSigma x (a.tsubst1 c val) (b.tsubst1 (c + 1) (val.tshift 0 1))
  | .cPathP i a a0 a1 => .cPathP i (a.tsubst1 c (val.dshift 0 1)) (a0.tsubst1 c val) (a1.tsubst1 c val)
  | .cGlue φ t e b => .cGlue φ (t.tsubst1 c val) (e.tsubst1 c val) (b.tsubst1 c val)
  | .lvar idx =>
      if idx == c then val
      else if idx > c then .lvar (idx - 1)
      else .lvar idx
  | .gvar m nm => .gvar m nm
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero
  | .succ t => .succ (t.tsubst1 c val) | .inl t => .inl (t.tsubst1 c val) | .inr t => .inr (t.tsubst1 c val)
  | .nil => .nil | .cons h t => .cons (h.tsubst1 c val) (t.tsubst1 c val)
  | .base => .base | .loop r => .loop r
  | .lam x A b => .lam x (A.tsubst1 c val) (b.tsubst1 (c + 1) (val.tshift 0 1))
  | .app f arg => .app (f.tsubst1 c val) (arg.tsubst1 c val)
  | .pair t arg => .pair (t.tsubst1 c val) (arg.tsubst1 c val)
  | .fst p => .fst (p.tsubst1 c val) | .snd p => .snd (p.tsubst1 c val)
  | .plam i t => .plam i (t.tsubst1 c (val.dshift 0 1)) | .papp p r => .papp (p.tsubst1 c val) r
  | .ann t A => .ann (t.tsubst1 c val) (A.tsubst1 c val)
  | .abort => .abort | .split φ t ψ arg => .split φ (t.tsubst1 c val) ψ (arg.tsubst1 c val)
  | .com i A r r' φ j t b =>
      .com i (A.tsubst1 c (val.dshift 0 1)) r r' φ j (t.tsubst1 c (val.dshift 0 1)) (b.tsubst1 c val)
  | .fhcom A r r' φ j t b =>
      .fhcom (A.tsubst1 c val) r r' φ j (t.tsubst1 c (val.dshift 0 1)) (b.tsubst1 c val)
  | .coe i A r r' b => .coe i (A.tsubst1 c (val.dshift 0 1)) r r' (b.tsubst1 c val)
  | .hcom A r r' φ j t b =>
      .hcom (A.tsubst1 c val) r r' φ j (t.tsubst1 c (val.dshift 0 1)) (b.tsubst1 c val)
  | .glueTm φ T e t B a =>
      .glueTm φ (T.tsubst1 c val) (e.tsubst1 c val) (t.tsubst1 c val) (B.tsubst1 c val) (a.tsubst1 c val)
  | .unglue φ e B g => .unglue φ (e.tsubst1 c val) (B.tsubst1 c val) (g.tsubst1 c val)
  | .emptyRec x C t => .emptyRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (t.tsubst1 c val)
  | .boolRec x C t u0 u1 =>
      .boolRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (t.tsubst1 c val) (u0.tsubst1 c val) (u1.tsubst1 c val)
  | .natRec x C z k' r s t =>
      .natRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (z.tsubst1 c val) k' r
        (s.tsubst1 (c + 2) (val.tshift 0 2)) (t.tsubst1 c val)
  | .sumRec x C a u0 b v t =>
      .sumRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) a (u0.tsubst1 (c + 1) (val.tshift 0 1))
        b (v.tsubst1 (c + 1) (val.tshift 0 1)) (t.tsubst1 c val)
  | .listRec x C z h t r col xs =>
      .listRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (z.tsubst1 c val) h t r
        (col.tsubst1 (c + 3) (val.tshift 0 3)) (xs.tsubst1 c val)
  | .s1Rec x C b i l sc =>
      .s1Rec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (b.tsubst1 c val) i
        (l.tsubst1 c (val.dshift 0 1)) (sc.tsubst1 c val)
  | .emeta id ds ts => .emeta id ds (ts.map (·.tsubst1 c val))

def ETm.dsubst1 (c : Nat) (r : EDim) : ETm → ETm
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u l | .el a => .el (a.dsubst1 c r) | .lift a => .lift (a.dsubst1 c r)
  | .sum A B => .sum (A.dsubst1 c r) (B.dsubst1 c r) | .list A => .list (A.dsubst1 c r)
  | .pi m x A B => .pi m x (A.dsubst1 c r) (B.dsubst1 c r)
  | .sigma x A B => .sigma x (A.dsubst1 c r) (B.dsubst1 c r)
  | .pathP i A a0 a1 => .pathP i (A.dsubst1 (c + 1) (r.shift 0 1)) (a0.dsubst1 c r) (a1.dsubst1 c r)
  | .glue φ T e B => .glue (φ.dsubst1 c r) (T.dsubst1 c r) (e.dsubst1 c r) (B.dsubst1 c r)
  | .cEmpty l => .cEmpty l | .cUnit l => .cUnit l | .cBool l => .cBool l
  | .cNat l => .cNat l | .cS1 l => .cS1 l | .cU l j => .cU l j
  | .cSum a b => .cSum (a.dsubst1 c r) (b.dsubst1 c r) | .cList a => .cList (a.dsubst1 c r)
  | .cPi x a b => .cPi x (a.dsubst1 c r) (b.dsubst1 c r)
  | .cSigma x a b => .cSigma x (a.dsubst1 c r) (b.dsubst1 c r)
  | .cPathP i a a0 a1 => .cPathP i (a.dsubst1 (c + 1) (r.shift 0 1)) (a0.dsubst1 c r) (a1.dsubst1 c r)
  | .cGlue φ t e b => .cGlue (φ.dsubst1 c r) (t.dsubst1 c r) (e.dsubst1 c r) (b.dsubst1 c r)
  | .lvar idx => .lvar idx | .gvar m nm => .gvar m nm
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero
  | .succ t => .succ (t.dsubst1 c r) | .inl t => .inl (t.dsubst1 c r) | .inr t => .inr (t.dsubst1 c r)
  | .nil => .nil | .cons h t => .cons (h.dsubst1 c r) (t.dsubst1 c r)
  | .base => .base | .loop s => .loop (s.dsubst1 c r)
  | .lam x A b => .lam x (A.dsubst1 c r) (b.dsubst1 c r)
  | .app f arg => .app (f.dsubst1 c r) (arg.dsubst1 c r)
  | .pair t arg => .pair (t.dsubst1 c r) (arg.dsubst1 c r)
  | .fst p => .fst (p.dsubst1 c r) | .snd p => .snd (p.dsubst1 c r)
  | .plam i t => .plam i (t.dsubst1 (c + 1) (r.shift 0 1)) | .papp p s => .papp (p.dsubst1 c r) (s.dsubst1 c r)
  | .ann t A => .ann (t.dsubst1 c r) (A.dsubst1 c r)
  | .abort => .abort | .split φ t ψ arg => .split (φ.dsubst1 c r) (t.dsubst1 c r) (ψ.dsubst1 c r) (arg.dsubst1 c r)
  | .com i A s s' φ j t b =>
      .com i (A.dsubst1 (c + 1) (r.shift 0 1)) (s.dsubst1 c r) (s'.dsubst1 c r) (φ.dsubst1 c r) j
        (t.dsubst1 (c + 1) (r.shift 0 1)) (b.dsubst1 c r)
  | .fhcom A s s' φ j t b =>
      .fhcom (A.dsubst1 c r) (s.dsubst1 c r) (s'.dsubst1 c r) (φ.dsubst1 c r) j
        (t.dsubst1 (c + 1) (r.shift 0 1)) (b.dsubst1 c r)
  | .coe i A s s' b => .coe i (A.dsubst1 (c + 1) (r.shift 0 1)) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
  | .hcom A s s' φ j t b =>
      .hcom (A.dsubst1 c r) (s.dsubst1 c r) (s'.dsubst1 c r) (φ.dsubst1 c r) j
        (t.dsubst1 (c + 1) (r.shift 0 1)) (b.dsubst1 c r)
  | .glueTm φ T e t B a =>
      .glueTm (φ.dsubst1 c r) (T.dsubst1 c r) (e.dsubst1 c r) (t.dsubst1 c r) (B.dsubst1 c r) (a.dsubst1 c r)
  | .unglue φ e B g => .unglue (φ.dsubst1 c r) (e.dsubst1 c r) (B.dsubst1 c r) (g.dsubst1 c r)
  | .emptyRec x C t => .emptyRec x (C.dsubst1 c r) (t.dsubst1 c r)
  | .boolRec x C t u0 u1 => .boolRec x (C.dsubst1 c r) (t.dsubst1 c r) (u0.dsubst1 c r) (u1.dsubst1 c r)
  | .natRec x C z k' s' s t => .natRec x (C.dsubst1 c r) (z.dsubst1 c r) k' s' (s.dsubst1 c r) (t.dsubst1 c r)
  | .sumRec x C a u0 b v t => .sumRec x (C.dsubst1 c r) a (u0.dsubst1 c r) b (v.dsubst1 c r) (t.dsubst1 c r)
  | .listRec x C z h t s' col xs =>
      .listRec x (C.dsubst1 c r) (z.dsubst1 c r) h t s' (col.dsubst1 c r) (xs.dsubst1 c r)
  | .s1Rec x C b i l sc =>
      .s1Rec x (C.dsubst1 c r) (b.dsubst1 c r) i (l.dsubst1 (c + 1) (r.shift 0 1)) (sc.dsubst1 c r)
  | .emeta id ds ts => .emeta id (ds.map (·.dsubst1 c r)) (ts.map (·.dsubst1 c r))

/-- Simultaneous spine instantiation for a solved metavariable: replaces dim var `i` with `ds[i]`
    and term var `j` with `ts[j]`. -/
def ETm.instSpine (ds : List EDim) (ts : List ETm) : ETm → ETm
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u l | .el a => .el (a.instSpine ds ts) | .lift a => .lift (a.instSpine ds ts)
  | .sum A B => .sum (A.instSpine ds ts) (B.instSpine ds ts)
  | .list A => .list (A.instSpine ds ts)
  | .pi m x A B => .pi m x (A.instSpine ds ts) (B.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1)))
  | .sigma x A B => .sigma x (A.instSpine ds ts) (B.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1)))
  | .pathP i A a0 a1 =>
      .pathP i (A.instSpine (.var 0 :: ds.map (·.shift 0 1)) (ts.map (·.dshift 0 1)))
        (a0.instSpine ds ts) (a1.instSpine ds ts)
  | .glue φ T e B => .glue (φ.applySpine ds) (T.instSpine ds ts) (e.instSpine ds ts) (B.instSpine ds ts)
  | .cEmpty l => .cEmpty l | .cUnit l => .cUnit l | .cBool l => .cBool l
  | .cNat l => .cNat l | .cS1 l => .cS1 l | .cU l j => .cU l j
  | .cSum a b => .cSum (a.instSpine ds ts) (b.instSpine ds ts) | .cList a => .cList (a.instSpine ds ts)
  | .cPi x a b => .cPi x (a.instSpine ds ts) (b.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1)))
  | .cSigma x a b => .cSigma x (a.instSpine ds ts) (b.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1)))
  | .cPathP i a a0 a1 =>
      .cPathP i (a.instSpine (.var 0 :: ds.map (·.shift 0 1)) (ts.map (·.dshift 0 1)))
        (a0.instSpine ds ts) (a1.instSpine ds ts)
  | .cGlue φ t e b => .cGlue (φ.applySpine ds) (t.instSpine ds ts) (e.instSpine ds ts) (b.instSpine ds ts)
  | .lvar idx => ts.getD idx (.lvar idx)
  | .gvar m nm => .gvar m nm
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero
  | .succ t => .succ (t.instSpine ds ts) | .inl t => .inl (t.instSpine ds ts) | .inr t => .inr (t.instSpine ds ts)
  | .nil => .nil | .cons h t => .cons (h.instSpine ds ts) (t.instSpine ds ts)
  | .base => .base | .loop r => .loop (r.applySpine ds)
  | .lam x A b => .lam x (A.instSpine ds ts) (b.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1)))
  | .app f arg => .app (f.instSpine ds ts) (arg.instSpine ds ts)
  | .pair t arg => .pair (t.instSpine ds ts) (arg.instSpine ds ts)
  | .fst p => .fst (p.instSpine ds ts) | .snd p => .snd (p.instSpine ds ts)
  | .plam i t => .plam i (t.instSpine (.var 0 :: ds.map (·.shift 0 1)) (ts.map (·.dshift 0 1)))
  | .papp p r => .papp (p.instSpine ds ts) (r.applySpine ds)
  | .ann t A => .ann (t.instSpine ds ts) (A.instSpine ds ts)
  | .abort => .abort | .split φ t ψ arg => .split (φ.applySpine ds) (t.instSpine ds ts) (ψ.applySpine ds) (arg.instSpine ds ts)
  | .com i A r r' φ j t b =>
      let ds' := .var 0 :: ds.map (·.shift 0 1)
      let ts' := ts.map (·.dshift 0 1)
      .com i (A.instSpine ds' ts') (r.applySpine ds) (r'.applySpine ds) (φ.applySpine ds) j
        (t.instSpine ds' ts') (b.instSpine ds ts)
  | .fhcom A r r' φ j t b =>
      let ds' := .var 0 :: ds.map (·.shift 0 1)
      let ts' := ts.map (·.dshift 0 1)
      .fhcom (A.instSpine ds ts) (r.applySpine ds) (r'.applySpine ds) (φ.applySpine ds) j
        (t.instSpine ds' ts') (b.instSpine ds ts)
  | .coe i A r r' b =>
      .coe i (A.instSpine (.var 0 :: ds.map (·.shift 0 1)) (ts.map (·.dshift 0 1)))
        (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
  | .hcom A r r' φ j t b =>
      let ds' := .var 0 :: ds.map (·.shift 0 1)
      let ts' := ts.map (·.dshift 0 1)
      .hcom (A.instSpine ds ts) (r.applySpine ds) (r'.applySpine ds) (φ.applySpine ds) j
        (t.instSpine ds' ts') (b.instSpine ds ts)
  | .glueTm φ T e t B a =>
      .glueTm (φ.applySpine ds) (T.instSpine ds ts) (e.instSpine ds ts) (t.instSpine ds ts)
        (B.instSpine ds ts) (a.instSpine ds ts)
  | .unglue φ e B g => .unglue (φ.applySpine ds) (e.instSpine ds ts) (B.instSpine ds ts) (g.instSpine ds ts)
  | .emptyRec x C t => .emptyRec x (C.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1))) (t.instSpine ds ts)
  | .boolRec x C t u0 u1 =>
      .boolRec x (C.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1)))
        (t.instSpine ds ts) (u0.instSpine ds ts) (u1.instSpine ds ts)
  | .natRec x C z k r s t =>
      let ts2 := .lvar 0 :: .lvar 1 :: ts.map (·.tshift 0 2)
      .natRec x (C.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1))) (z.instSpine ds ts) k r
        (s.instSpine ds ts2) (t.instSpine ds ts)
  | .sumRec x C a u0 b v t =>
      let ts1 := .lvar 0 :: ts.map (·.tshift 0 1)
      .sumRec x (C.instSpine ds ts1) a (u0.instSpine ds ts1) b (v.instSpine ds ts1) (t.instSpine ds ts)
  | .listRec x C z h t r col xs =>
      let ts3 := .lvar 0 :: .lvar 1 :: .lvar 2 :: ts.map (·.tshift 0 3)
      .listRec x (C.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1))) (z.instSpine ds ts) h t r
        (col.instSpine ds ts3) (xs.instSpine ds ts)
  | .s1Rec x C b i l sc =>
      .s1Rec x (C.instSpine ds (.lvar 0 :: ts.map (·.tshift 0 1))) (b.instSpine ds ts) i
        (l.instSpine (.var 0 :: ds.map (·.shift 0 1)) (ts.map (·.dshift 0 1))) (sc.instSpine ds ts)
  | .emeta id ds' ts' => .emeta id (ds'.map (·.applySpine ds)) (ts'.map (·.instSpine ds ts))

/-! ## 3. Scoped `(d, Φ, Γ)` Metavariable Store & Face-Monotonic Miller Unification -/

inductive ElabErr where
  | outOfFuel
  | unsolvedMeta (id : Nat)
  | unsolvedHole (name : Name)
  | metaScopeEscape (id : Nat)
  | metaFaceEscape (id : Nat)
  | cannotUnify
  | unknownName (x : Name)
  | unknownDim (i : Name)
  | cannotInfer (msg : String)
  | badMatch (msg : String)
  | parseErr (msg : String)
  deriving DecidableEq, Repr

structure MetaEntry where
  id : Nat
  d : Nat
  Φ : List ECof
  n : Nat
  sol : Option ETm := none
  deriving Repr

structure Constraint where
  d : Nat
  Φ : List ECof
  lhs : ETm
  rhs : ETm
  deriving Repr

structure ElabState where
  metas : List MetaEntry := []
  nextId : Nat := 0
  postponed : List Constraint := []
  sawFaceBlock : Bool := false
  sawScopeEscape : Bool := false
  deriving Repr

def lookupMeta (st : ElabState) (id : Nat) : Option MetaEntry :=
  st.metas.find? (·.id == id)

def solveMetaEntry (st : ElabState) (id : Nat) (sol : ETm) : ElabState :=
  { st with metas := st.metas.map fun m => if m.id == id then { m with sol := some sol } else m }

def freshMeta (st : ElabState) (d : Nat) (Φ : List ECof) (n : Nat) : ElabState × ETm :=
  let id := st.nextId
  let ds := (List.range d).map EDim.var
  let ts := (List.range n).map ETm.lvar
  let entry : MetaEntry := { id := id, d := d, Φ := Φ, n := n, sol := none }
  ({ st with metas := entry :: st.metas, nextId := id + 1 }, .emeta id ds ts)

/-- Unfold all solved metavariables in `t` up to `fuel`. -/
def zonk (fuel : Nat) (st : ElabState) (t : ETm) : ETm :=
  match fuel with
  | 0 => t
  | fuel + 1 =>
      let z := zonk fuel st
      match t with
      | .emeta id ds ts =>
          match lookupMeta st id with
          | some m =>
              match m.sol with
              | some sol => z (sol.instSpine ds (ts.map z))
              | none => .emeta id ds (ts.map z)
          | none => .emeta id ds (ts.map z)
      | .el a => .el (z a) | .lift a => .lift (z a)
      | .sum A B => .sum (z A) (z B) | .list A => .list (z A)
      | .pi m x A B => .pi m x (z A) (z B) | .sigma x A B => .sigma x (z A) (z B)
      | .pathP i A a0 a1 => .pathP i (z A) (z a0) (z a1)
      | .glue φ T e B => .glue φ (z T) (z e) (z B)
      | .cSum a b => .cSum (z a) (z b) | .cList a => .cList (z a)
      | .cPi x a b => .cPi x (z a) (z b) | .cSigma x a b => .cSigma x (z a) (z b)
      | .cPathP i a a0 a1 => .cPathP i (z a) (z a0) (z a1)
      | .cGlue φ t' e b => .cGlue φ (z t') (z e) (z b)
      | .succ t' => .succ (z t') | .inl t' => .inl (z t') | .inr t' => .inr (z t')
      | .cons h t' => .cons (z h) (z t')
      | .lam x A b => .lam x (z A) (z b) | .app f u => .app (z f) (z u)
      | .pair a b => .pair (z a) (z b) | .fst p => .fst (z p) | .snd p => .snd (z p)
      | .plam i b => .plam i (z b) | .papp p r => .papp (z p) r
      | .ann a A => .ann (z a) (z A)
      | .split φ a ψ b => .split φ (z a) ψ (z b)
      | .com i A r r' φ j t' b => .com i (z A) r r' φ j (z t') (z b)
      | .fhcom A r r' φ j t' b => .fhcom (z A) r r' φ j (z t') (z b)
      | .coe i A r r' b => .coe i (z A) r r' (z b)
      | .hcom A r r' φ j t' b => .hcom (z A) r r' φ j (z t') (z b)
      | .glueTm φ T e t' B a => .glueTm φ (z T) (z e) (z t') (z B) (z a)
      | .unglue φ e B g => .unglue φ (z e) (z B) (z g)
      | .emptyRec x C t' => .emptyRec x (z C) (z t')
      | .boolRec x C t' u0 u1 => .boolRec x (z C) (z t') (z u0) (z u1)
      | .natRec x C z0 k r s t' => .natRec x (z C) (z z0) k r (z s) (z t')
      | .sumRec x C a u b v t' => .sumRec x (z C) a (z u) b (z v) (z t')
      | .listRec x C z0 h t' r c xs => .listRec x (z C) (z z0) h t' r (z c) (z xs)
      | .s1Rec x C b i l sc => .s1Rec x (z C) (z b) i (z l) (z sc)
      | other => other

/-- Check occurs check for meta `id`. -/
def occursMeta (id : Nat) : ETm → Bool
  | .emeta id' _ ts => id' == id || ts.any (occursMeta id)
  | .el a | .lift a | .list a | .cList a | .succ a | .inl a | .inr a
  | .fst a | .snd a | .plam _ a | .papp a _ => occursMeta id a
  | .sum a b | .pi _ _ a b | .sigma _ a b | .cSum a b | .cPi _ a b | .cSigma _ a b
  | .cons a b | .lam _ a b | .app a b | .pair a b | .ann a b | .split _ a _ b
  | .coe _ a _ _ b | .emptyRec _ a b => occursMeta id a || occursMeta id b
  | .pathP _ a b c | .glue _ a b c | .cPathP _ a b c | .cGlue _ a b c
  | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c
  | .unglue _ a b c => occursMeta id a || occursMeta id b || occursMeta id c
  | .boolRec _ a b c d | .natRec _ a b _ _ c d | .sumRec _ a _ b _ c d
  | .listRec _ a b _ _ _ c d | .s1Rec _ a b _ c d =>
      occursMeta id a || occursMeta id b || occursMeta id c || occursMeta id d
  | .glueTm _ a b c d e =>
      occursMeta id a || occursMeta id b || occursMeta id c || occursMeta id d || occursMeta id e
  | _ => false

def findIdxNat (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if x == y then some 0 else (findIdxNat x ys).map (· + 1)

def allDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && allDistinctNat xs

/-- Extract a strict Miller dimension-variable spine (rejects endpoints `0`/`1` and duplicates). -/
def extractDimPattern (ds : List EDim) : Option (List Nat) :=
  let rec go : List EDim → Option (List Nat)
    | [] => some []
    | .var i :: rest => (go rest).map (i :: ·)
    | _ => none
  match go ds with
  | some is => if allDistinctNat is then some is else none
  | none => none

/-- Extract a strict Miller term-variable spine (rejects non-vars and duplicates). -/
def extractTermPattern (ts : List ETm) : Option (List Nat) :=
  let rec go : List ETm → Option (List Nat)
    | [] => some []
    | .lvar x :: rest => (go rest).map (x :: ·)
    | _ => none
  match go ts with
  | some xs => if allDistinctNat xs then some xs else none
  | none => none

def invertDim (dDepth : Nat) (dPat : List Nat) : EDim → Option EDim
  | .zero => some .zero
  | .one => some .one
  | .var i =>
      if i < dDepth then some (.var i)
      else (findIdxNat (i - dDepth) dPat).map fun pos => .var (pos + dDepth)

def invertCof (dDepth : Nat) (dPat : List Nat) : ECof → Option ECof
  | .eq r s => do return .eq (← invertDim dDepth dPat r) (← invertDim dDepth dPat s)
  | .or a b => do return .or (← invertCof dDepth dPat a) (← invertCof dDepth dPat b)
  | .and a b => do return .and (← invertCof dDepth dPat a) (← invertCof dDepth dPat b)
  | .all a => do return .all (← invertCof (dDepth + 1) dPat a)

/-- Invert `rhs` through Miller pattern `(dPat, tPat)`, returning `none` on any term- or dim-scope escape! -/
def invertPattern (dDepth tDepth : Nat) (dPat tPat : List Nat) : ETm → Option ETm
  | .empty => some .empty | .unit => some .unit | .bool => some .bool
  | .nat => some .nat | .s1 => some .s1 | .u l => some (.u l)
  | .cEmpty l => some (.cEmpty l) | .cUnit l => some (.cUnit l) | .cBool l => some (.cBool l)
  | .cNat l => some (.cNat l) | .cS1 l => some (.cS1 l) | .cU l j => some (.cU l j)
  | .tt => some .tt | .true => some .true | .false => some .false
  | .zero => some .zero | .nil => some .nil | .base => some .base | .abort => some .abort
  | .gvar m nm => some (.gvar m nm)
  | .lvar x =>
      if x < tDepth then some (.lvar x)
      else (findIdxNat (x - tDepth) tPat).map fun pos => .lvar (pos + tDepth)
  | .loop r => do return .loop (← invertDim dDepth dPat r)
  | .el a => do return .el (← invertPattern dDepth tDepth dPat tPat a)
  | .lift a => do return .lift (← invertPattern dDepth tDepth dPat tPat a)
  | .list a => do return .list (← invertPattern dDepth tDepth dPat tPat a)
  | .cList a => do return .cList (← invertPattern dDepth tDepth dPat tPat a)
  | .succ a => do return .succ (← invertPattern dDepth tDepth dPat tPat a)
  | .inl a => do return .inl (← invertPattern dDepth tDepth dPat tPat a)
  | .inr a => do return .inr (← invertPattern dDepth tDepth dPat tPat a)
  | .fst a => do return .fst (← invertPattern dDepth tDepth dPat tPat a)
  | .snd a => do return .snd (← invertPattern dDepth tDepth dPat tPat a)
  | .sum A B => do
      return .sum (← invertPattern dDepth tDepth dPat tPat A) (← invertPattern dDepth tDepth dPat tPat B)
  | .cSum a b => do
      return .cSum (← invertPattern dDepth tDepth dPat tPat a) (← invertPattern dDepth tDepth dPat tPat b)
  | .cons h t => do
      return .cons (← invertPattern dDepth tDepth dPat tPat h) (← invertPattern dDepth tDepth dPat tPat t)
  | .pair a b => do
      return .pair (← invertPattern dDepth tDepth dPat tPat a) (← invertPattern dDepth tDepth dPat tPat b)
  | .app f u => do
      return .app (← invertPattern dDepth tDepth dPat tPat f) (← invertPattern dDepth tDepth dPat tPat u)
  | .ann t A => do
      return .ann (← invertPattern dDepth tDepth dPat tPat t) (← invertPattern dDepth tDepth dPat tPat A)
  | .pi m x A B => do
      return .pi m x (← invertPattern dDepth tDepth dPat tPat A)
        (← invertPattern dDepth (tDepth + 1) dPat tPat B)
  | .cPi x a b => do
      return .cPi x (← invertPattern dDepth tDepth dPat tPat a)
        (← invertPattern dDepth (tDepth + 1) dPat tPat b)
  | .sigma x A B => do
      return .sigma x (← invertPattern dDepth tDepth dPat tPat A)
        (← invertPattern dDepth (tDepth + 1) dPat tPat B)
  | .cSigma x a b => do
      return .cSigma x (← invertPattern dDepth tDepth dPat tPat a)
        (← invertPattern dDepth (tDepth + 1) dPat tPat b)
  | .lam x A b => do
      return .lam x (← invertPattern dDepth tDepth dPat tPat A)
        (← invertPattern dDepth (tDepth + 1) dPat tPat b)
  | .plam i b => do
      return .plam i (← invertPattern (dDepth + 1) tDepth dPat tPat b)
  | .papp p r => do
      return .papp (← invertPattern dDepth tDepth dPat tPat p) (← invertDim dDepth dPat r)
  | .pathP i A a0 a1 => do
      return .pathP i (← invertPattern (dDepth + 1) tDepth dPat tPat A)
        (← invertPattern dDepth tDepth dPat tPat a0) (← invertPattern dDepth tDepth dPat tPat a1)
  | .cPathP i a a0 a1 => do
      return .cPathP i (← invertPattern (dDepth + 1) tDepth dPat tPat a)
        (← invertPattern dDepth tDepth dPat tPat a0) (← invertPattern dDepth tDepth dPat tPat a1)
  | .split φ t ψ u => do
      return .split (← invertCof dDepth dPat φ) (← invertPattern dDepth tDepth dPat tPat t)
        (← invertCof dDepth dPat ψ) (← invertPattern dDepth tDepth dPat tPat u)
  | .coe i A r r' b => do
      return .coe i (← invertPattern (dDepth + 1) tDepth dPat tPat A)
        (← invertDim dDepth dPat r) (← invertDim dDepth dPat r') (← invertPattern dDepth tDepth dPat tPat b)
  | .hcom A r r' φ j t b => do
      return .hcom (← invertPattern dDepth tDepth dPat tPat A)
        (← invertDim dDepth dPat r) (← invertDim dDepth dPat r') (← invertCof dDepth dPat φ) j
        (← invertPattern (dDepth + 1) tDepth dPat tPat t) (← invertPattern dDepth tDepth dPat tPat b)
  | .com i A r r' φ j t b => do
      return .com i (← invertPattern (dDepth + 1) tDepth dPat tPat A)
        (← invertDim dDepth dPat r) (← invertDim dDepth dPat r') (← invertCof dDepth dPat φ) j
        (← invertPattern (dDepth + 1) tDepth dPat tPat t) (← invertPattern dDepth tDepth dPat tPat b)
  | .fhcom A r r' φ j t b => do
      return .fhcom (← invertPattern dDepth tDepth dPat tPat A)
        (← invertDim dDepth dPat r) (← invertDim dDepth dPat r') (← invertCof dDepth dPat φ) j
        (← invertPattern (dDepth + 1) tDepth dPat tPat t) (← invertPattern dDepth tDepth dPat tPat b)
  | .glue φ T e B => do
      return .glue (← invertCof dDepth dPat φ) (← invertPattern dDepth tDepth dPat tPat T)
        (← invertPattern dDepth tDepth dPat tPat e) (← invertPattern dDepth tDepth dPat tPat B)
  | .cGlue φ t e b => do
      return .cGlue (← invertCof dDepth dPat φ) (← invertPattern dDepth tDepth dPat tPat t)
        (← invertPattern dDepth tDepth dPat tPat e) (← invertPattern dDepth tDepth dPat tPat b)
  | .glueTm φ T e t B a => do
      return .glueTm (← invertCof dDepth dPat φ) (← invertPattern dDepth tDepth dPat tPat T)
        (← invertPattern dDepth tDepth dPat tPat e) (← invertPattern dDepth tDepth dPat tPat t)
        (← invertPattern dDepth tDepth dPat tPat B) (← invertPattern dDepth tDepth dPat tPat a)
  | .unglue φ e B g => do
      return .unglue (← invertCof dDepth dPat φ) (← invertPattern dDepth tDepth dPat tPat e)
        (← invertPattern dDepth tDepth dPat tPat B) (← invertPattern dDepth tDepth dPat tPat g)
  | .emptyRec x C t => do
      return .emptyRec x (← invertPattern dDepth (tDepth + 1) dPat tPat C)
        (← invertPattern dDepth tDepth dPat tPat t)
  | .boolRec x C t u0 u1 => do
      return .boolRec x (← invertPattern dDepth (tDepth + 1) dPat tPat C)
        (← invertPattern dDepth tDepth dPat tPat t) (← invertPattern dDepth tDepth dPat tPat u0)
        (← invertPattern dDepth tDepth dPat tPat u1)
  | .natRec x C z k r s t => do
      return .natRec x (← invertPattern dDepth (tDepth + 1) dPat tPat C)
        (← invertPattern dDepth tDepth dPat tPat z) k r
        (← invertPattern dDepth (tDepth + 2) dPat tPat s) (← invertPattern dDepth tDepth dPat tPat t)
  | .sumRec x C a u b v t => do
      return .sumRec x (← invertPattern dDepth (tDepth + 1) dPat tPat C)
        a (← invertPattern dDepth (tDepth + 1) dPat tPat u)
        b (← invertPattern dDepth (tDepth + 1) dPat tPat v)
        (← invertPattern dDepth tDepth dPat tPat t)
  | .listRec x C z h t r c xs => do
      return .listRec x (← invertPattern dDepth (tDepth + 1) dPat tPat C)
        (← invertPattern dDepth tDepth dPat tPat z) h t r
        (← invertPattern dDepth (tDepth + 3) dPat tPat c) (← invertPattern dDepth tDepth dPat tPat xs)
  | .s1Rec x C b i l sc => do
      return .s1Rec x (← invertPattern dDepth (tDepth + 1) dPat tPat C)
        (← invertPattern dDepth tDepth dPat tPat b) i
        (← invertPattern (dDepth + 1) tDepth dPat tPat l) (← invertPattern dDepth tDepth dPat tPat sc)
  | .emeta id' ds' ts' => do
      return .emeta id' (← ds'.mapM (invertDim dDepth dPat)) (← ts'.mapM (invertPattern dDepth tDepth dPat tPat))

/-- Global elaboration environment storing declared types, binder modes, and transparent bodies. -/
structure GlobalInfo where
  mod : ModName
  name : Name
  ty : ETm
  modes : List BinderMode
  body? : Option ETm -- `some` for transparent `def`
  deriving Repr

/-- Local `V2` variable entry (supports definitional `let` values). -/
structure LocalEntry where
  name : Name
  ty : ETm
  val? : Option ETm := none
  deriving Repr

/-- Shallow cubical `whnf` on `ETm` (unfolds solved metas, `El (c*)`, `let` values, transparent defs,
    and β-redexes) for type-directed elaboration and Miller unification. -/
def eWhnf (fuel : Nat) (globals : List GlobalInfo) (st : ElabState) (lctx : List LocalEntry) (t : ETm) : ETm :=
  match fuel with
  | 0 => t
  | fuel + 1 =>
      let t' := zonk 8 st t
      match t' with
      | .ann inner _ => eWhnf fuel globals st lctx inner
      | .lvar idx =>
          match lctx[idx]? with
          | some le =>
              match le.val? with
              | some v => eWhnf fuel globals st lctx (v.tshift 0 (idx + 1))
              | none => t'
          | none => t'
      | .gvar m? nm =>
          match globals.find? (fun g => nameEq g.name nm && match m? with | none => true | some m => modNameEq g.mod m) with
          | some g =>
              match g.body? with
              | some b => eWhnf fuel globals st lctx b
              | none => t'
          | none => t'
      | .el inner =>
          match eWhnf fuel globals st lctx inner with
          | .cEmpty _ => .empty
          | .cUnit _ => .unit
          | .cBool _ => .bool
          | .cNat _ => .nat
          | .cS1 _ => .s1
          | .cU _ j => .u j
          | .cSum a b => .sum (.el a) (.el b)
          | .cList a => .list (.el a)
          | .cPi x a b => .pi .explicit x (.el a) (.el b)
          | .cSigma x a b => .sigma x (.el a) (.el b)
          | .cPathP i a a0 a1 => .pathP i (.el a) a0 a1
          | .lift a => eWhnf fuel globals st lctx (.el a)
          | other => .el other
      | .app f u =>
          match eWhnf fuel globals st lctx f with
          | .lam _ _ body => eWhnf fuel globals st lctx (body.tsubst1 0 u)
          | f' => .app f' u
      | .fst p =>
          match eWhnf fuel globals st lctx p with
          | .pair a _ => eWhnf fuel globals st lctx a
          | p' => .fst p'
      | .snd p =>
          match eWhnf fuel globals st lctx p with
          | .pair _ b => eWhnf fuel globals st lctx b
          | p' => .snd p'
      | .papp p r =>
          match eWhnf fuel globals st lctx p with
          | .plam _ body => eWhnf fuel globals st lctx (body.dsubst1 0 r)
          | p' => .papp p' r
      | other => other

/-- **Face-monotonic Miller pattern unifier:**
    - Rejects term/dim scope escapes (`invertPattern = none`).
    - Freezes metavariables whenever `Φ_cur` is strictly stronger than `?m`'s creation face
      (`faceMonotonic = false`, checked via verified `Feijoa.Kernel.entailsDec`).
    - Postpones non-pattern constraints instead of silently guessing. -/
def unify (fuel : Nat) (globals : List GlobalInfo) (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (lhs rhs : ETm) : Except ElabErr ElabState :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
      let a := zonk 8 st lhs
      let b := zonk 8 st rhs
      if a == b then .ok st
      else
        match a, b with
        | .emeta id ds ts, t | t, .emeta id ds ts =>
            if occursMeta id t then .error (.metaScopeEscape id)
            else
              match lookupMeta st id with
              | none => .error (.unsolvedMeta id)
              | some m =>
                  if !faceMonotonic d m.Φ ds Φ then
                    -- Face-strength safety: freeze `?m` and record postponement (never leak face-local equation!)
                    .ok { st with postponed := ⟨d, Φ, a, b⟩ :: st.postponed, sawFaceBlock := true }
                  else
                    match extractDimPattern ds, extractTermPattern ts with
                    | some dPat, some tPat =>
                        match invertPattern 0 0 dPat tPat t with
                        | some sol => .ok (solveMetaEntry st id sol)
                        | none =>
                            -- Term or dimension binder scope escape!
                            .ok { st with postponed := ⟨d, Φ, a, b⟩ :: st.postponed, sawScopeEscape := true }
                    | _, _ =>
                        -- Non-pattern (e.g., constant endpoint `0`/`1` or duplicate var): postpone
                        .ok { st with postponed := ⟨d, Φ, a, b⟩ :: st.postponed }
        | _, _ =>
            let a' := eWhnf 16 globals st lctx a
            let b' := eWhnf 16 globals st lctx b
            if a' == b' then .ok st
            else
              match a', b' with
              | .emeta _ _ _, _ | _, .emeta _ _ _ => unify fuel globals d Φ lctx st a' b'
              | .el x, .el y | .lift x, .lift y | .list x, .list y | .cList x, .cList y
              | .succ x, .succ y | .inl x, .inl y | .inr x, .inr y
              | .fst x, .fst y | .snd x, .snd y => unify fuel globals d Φ lctx st x y
              | .sum A1 B1, .sum A2 B2 | .cSum A1 B1, .cSum A2 B2
              | .app A1 B1, .app A2 B2 | .cons A1 B1, .cons A2 B2
              | .pair A1 B1, .pair A2 B2 => do
                  let st1 ← unify fuel globals d Φ lctx st A1 A2
                  unify fuel globals d Φ lctx st1 B1 B2
              | .pi _ x A1 B1, .pi _ _ A2 B2
              | .cPi x A1 B1, .cPi _ A2 B2
              | .sigma x A1 B1, .sigma _ A2 B2
              | .cSigma x A1 B1, .cSigma _ A2 B2
              | .lam x A1 B1, .lam _ A2 B2 => do
                  let st1 ← unify fuel globals d Φ lctx st A1 A2
                  unify fuel globals d Φ ({ name := x, ty := A1 } :: lctx) st1 B1 B2
              | .pathP _ A1 x1 y1, .pathP _ A2 x2 y2
              | .cPathP _ A1 x1 y1, .cPathP _ A2 x2 y2 => do
                  let st1 ← unify fuel globals (d + 1) (Φ.map (·.dshift 0 1)) lctx st A1 A2
                  let st2 ← unify fuel globals d Φ lctx st1 x1 x2
                  unify fuel globals d Φ lctx st2 y1 y2
              | .plam _ x, .plam _ y =>
                  unify fuel globals (d + 1) (Φ.map (·.dshift 0 1)) lctx st x y
              | .papp p1 r1, .papp p2 r2 =>
                  if r1 == r2 then unify fuel globals d Φ lctx st p1 p2
                  else .error .cannotUnify
              -- Reify/decode alignment: `El a =?= T` when `a` is an unsolved meta
              | .el (.emeta id ds ts), T | T, .el (.emeta id ds ts) =>
                  -- Reify basic Tarski code if `T` is a known `U 0` type former
                  match T with
                  | .nat => unify fuel globals d Φ lctx st (.emeta id ds ts) (.cNat 0)
                  | .bool => unify fuel globals d Φ lctx st (.emeta id ds ts) (.cBool 0)
                  | .unit => unify fuel globals d Φ lctx st (.emeta id ds ts) (.cUnit 0)
                  | .empty => unify fuel globals d Φ lctx st (.emeta id ds ts) (.cEmpty 0)
                  | .s1 => unify fuel globals d Φ lctx st (.emeta id ds ts) (.cS1 0)
                  | .sum .nat .nat =>
                      unify fuel globals d Φ lctx st (.emeta id ds ts) (.cSum (.cNat 0) (.cNat 0))
                  | _ => .ok { st with postponed := ⟨d, Φ, a', b'⟩ :: st.postponed }
              | _, _ => .ok { st with postponed := ⟨d, Φ, a', b'⟩ :: st.postponed }

/-! ## 4. Bidirectional `V2 → V1` Elaborator -/

def lookupLocalIdx (x : Name) : List LocalEntry → Option (Nat × LocalEntry)
  | [] => none
  | e :: rest =>
      if nameEq e.name x then some (0, e)
      else (lookupLocalIdx x rest).map fun (i, le) => (i + 1, le)

def lookupDimIdx (i : Name) : List Name → Option Nat
  | [] => none
  | j :: rest => if nameEq j i then some 0 else (lookupDimIdx i rest).map (· + 1)

def elabSDim (dctx : List Name) : SDim → Except ElabErr EDim
  | .zero => .ok .zero
  | .one => .ok .one
  | .var i =>
      match lookupDimIdx i dctx with
      | some idx => .ok (.var idx)
      | none => .error (.unknownDim i)

def elabSCof (dctx : List Name) : SCof → Except ElabErr ECof
  | .eq r s => do return .eq (← elabSDim dctx r) (← elabSDim dctx s)
  | .or a b => do return .or (← elabSCof dctx a) (← elabSCof dctx b)
  | .and a b => do return .and (← elabSCof dctx a) (← elabSCof dctx b)
  | .all i a => do return .all (← elabSCof (i :: dctx) a)

/-- Abstract every occurrence of local variable `vIdx` (shifted under binders) to `.lvar 0`
    in order to build an inferred eliminator motive `(x. C)`. -/
def abstractVar (depth : Nat) (targetIdx : Nat) : ETm → ETm
  | .lvar k =>
      if k == targetIdx + depth then .lvar depth
      else if k < depth then .lvar k
      else .lvar (k + 1)
  | .el a => .el (abstractVar depth targetIdx a)
  | .lift a => .lift (abstractVar depth targetIdx a)
  | .list a => .list (abstractVar depth targetIdx a)
  | .cList a => .cList (abstractVar depth targetIdx a)
  | .succ a => .succ (abstractVar depth targetIdx a)
  | .inl a => .inl (abstractVar depth targetIdx a)
  | .inr a => .inr (abstractVar depth targetIdx a)
  | .fst a => .fst (abstractVar depth targetIdx a)
  | .snd a => .snd (abstractVar depth targetIdx a)
  | .sum a b => .sum (abstractVar depth targetIdx a) (abstractVar depth targetIdx b)
  | .cSum a b => .cSum (abstractVar depth targetIdx a) (abstractVar depth targetIdx b)
  | .cons a b => .cons (abstractVar depth targetIdx a) (abstractVar depth targetIdx b)
  | .pair a b => .pair (abstractVar depth targetIdx a) (abstractVar depth targetIdx b)
  | .app a b => .app (abstractVar depth targetIdx a) (abstractVar depth targetIdx b)
  | .ann a b => .ann (abstractVar depth targetIdx a) (abstractVar depth targetIdx b)
  | .pi m x a b => .pi m x (abstractVar depth targetIdx a) (abstractVar (depth + 1) targetIdx b)
  | .cPi x a b => .cPi x (abstractVar depth targetIdx a) (abstractVar (depth + 1) targetIdx b)
  | .sigma x a b => .sigma x (abstractVar depth targetIdx a) (abstractVar (depth + 1) targetIdx b)
  | .cSigma x a b => .cSigma x (abstractVar depth targetIdx a) (abstractVar (depth + 1) targetIdx b)
  | .lam x a b => .lam x (abstractVar depth targetIdx a) (abstractVar (depth + 1) targetIdx b)
  | .plam i b => .plam i (abstractVar depth targetIdx b)
  | .papp p r => .papp (abstractVar depth targetIdx p) r
  | .pathP i A a0 a1 =>
      .pathP i (abstractVar depth targetIdx A) (abstractVar depth targetIdx a0) (abstractVar depth targetIdx a1)
  | .cPathP i a a0 a1 =>
      .cPathP i (abstractVar depth targetIdx a) (abstractVar depth targetIdx a0) (abstractVar depth targetIdx a1)
  | .emeta id ds ts => .emeta id ds (ts.map (abstractVar depth targetIdx))
  | other => other

/-- Count occurrences of `.lvar target` inside `t` (to decide sharing beta-redex vs. zeta-expansion for `let`). -/
def countVar (target : Nat) : ETm → Nat
  | .lvar k => if k == target then 1 else 0
  | .el a | .lift a | .list a | .cList a | .succ a | .inl a | .inr a
  | .fst a | .snd a | .plam _ a | .papp a _ => countVar target a
  | .sum a b | .cSum a b | .cons a b | .pair a b | .app a b | .ann a b
  | .split _ a _ b | .coe _ a _ _ b => countVar target a + countVar target b
  | .pi _ _ a b | .cPi _ a b | .sigma _ a b | .cSigma _ a b | .lam _ a b | .emptyRec _ a b =>
      countVar target a + countVar (target + 1) b
  | .pathP _ a b c | .cPathP _ a b c | .glue _ a b c | .cGlue _ a b c
  | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c | .unglue _ a b c =>
      countVar target a + countVar target b + countVar target c
  | .boolRec _ C t u0 u1 => countVar (target + 1) C + countVar target t + countVar target u0 + countVar target u1
  | .natRec _ C z _ _ s t => countVar (target + 1) C + countVar target z + countVar (target + 2) s + countVar target t
  | .sumRec _ C _ u _ v t =>
      countVar (target + 1) C + countVar (target + 1) u + countVar (target + 1) v + countVar target t
  | .listRec _ C z _ _ _ c xs =>
      countVar (target + 1) C + countVar target z + countVar (target + 3) c + countVar target xs
  | .s1Rec _ C b _ l sc => countVar (target + 1) C + countVar target b + countVar target l + countVar target sc
  | .glueTm _ a b c d e => countVar target a + countVar target b + countVar target c + countVar target d + countVar target e
  | .emeta _ _ ts => ts.foldl (fun acc x => acc + countVar target x) 0
  | _ => 0

/-- Active structural-recursion info during `V2` elaboration of a `def` body. -/
structure ElabRec where
  selfFn : Name
  recVar : Name
  ihIdx : Nat
  deriving Repr

/-- Insert fresh metavariables for leading `.implicit` `Pi` parameters of `f : ty`. -/
def insertImplicits (fuel : Nat) (globals : List GlobalInfo) (d : Nat) (Φ : List ECof)
    (lctx : List LocalEntry) (st : ElabState) (f ty : ETm) : ElabState × ETm × ETm :=
  match fuel with
  | 0 => (st, f, ty)
  | fuel + 1 =>
      match eWhnf 16 globals st lctx ty with
      | .pi .implicit _ _ B =>
          let (st1, m) := freshMeta st d Φ lctx.length
          insertImplicits fuel globals d Φ lctx st1 (.app f m) (B.tsubst1 0 m)
      | ty' => (st, f, ty')

/-- Try reifying a surface type former to a level-`l` Tarski code when expected type is `U l`. -/
def tryReifyCode (l : Nat) : ETm → Option ETm
  | .empty => some (.cEmpty l)
  | .unit => some (.cUnit l)
  | .bool => some (.cBool l)
  | .nat => some (.cNat l)
  | .s1 => some (.cS1 l)
  | .u j => if j < l then some (.cU l j) else none
  | .sum A B => do return .cSum (← tryReifyCode l A) (← tryReifyCode l B)
  | .list A => do return .cList (← tryReifyCode l A)
  | .el a => some a
  | _ => none

/-- Check whether `e` is a `V2` type-position expression (inserting `El` automatically when a
    term of type `U l` appears where a type is expected). -/
def elabAsType (elabTmFn : List Name → List ECof → List LocalEntry → Option ElabRec → ElabState → V2Expr → Option ETm → Except ElabErr (ElabState × ETm × ETm))
    (globals : List GlobalInfo) (dctx : List Name) (Φ : List ECof) (lctx : List LocalEntry)
    (rec? : Option ElabRec) (st : ElabState) (e : V2Expr) : Except ElabErr (ElabState × ETm) := do
  match e with
  | .empty => .ok (st, .empty)
  | .unit => .ok (st, .unit)
  | .bool => .ok (st, .bool)
  | .nat => .ok (st, .nat)
  | .s1 => .ok (st, .s1)
  | .u l => .ok (st, .u l)
  | .el a => do
      let (st1, a', _) ← elabTmFn dctx Φ lctx rec? st a none
      .ok (st1, .el a')
  | .sum A B => do
      let (st1, A') ← elabAsType elabTmFn globals dctx Φ lctx rec? st A
      let (st2, B') ← elabAsType elabTmFn globals dctx Φ lctx rec? st1 B
      .ok (st2, .sum A' B')
  | .list A => do
      let (st1, A') ← elabAsType elabTmFn globals dctx Φ lctx rec? st A
      .ok (st1, .list A')
  | .pi mode x A B => do
      let (st1, A') ← elabAsType elabTmFn globals dctx Φ lctx rec? st A
      let (st2, B') ← elabAsType elabTmFn globals dctx Φ ({ name := x, ty := A' } :: lctx) rec? st1 B
      .ok (st2, .pi mode x A' B')
  | .arrow A B => do
      let (st1, A') ← elabAsType elabTmFn globals dctx Φ lctx rec? st A
      let (st2, B') ← elabAsType elabTmFn globals dctx Φ ({ name := ['_'], ty := A' } :: lctx) rec? st1 B
      .ok (st2, .pi .explicit ['_'] A' B')
  | .sigma x A B => do
      let (st1, A') ← elabAsType elabTmFn globals dctx Φ lctx rec? st A
      let (st2, B') ← elabAsType elabTmFn globals dctx Φ ({ name := x, ty := A' } :: lctx) rec? st1 B
      .ok (st2, .sigma x A' B')
  | .prod A B => do
      let (st1, A') ← elabAsType elabTmFn globals dctx Φ lctx rec? st A
      let (st2, B') ← elabAsType elabTmFn globals dctx Φ ({ name := ['_'], ty := A' } :: lctx) rec? st1 B
      .ok (st2, .sigma ['_'] A' B')
  | .pathP i A a0 a1 => do
      let (st1, A') ← elabAsType elabTmFn globals (i :: dctx) (Φ.map (·.dshift 0 1))
        (lctx.map fun le => { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }) rec? st A
      let (st2, a0', _) ← elabTmFn dctx Φ lctx rec? st1 a0 (some (A'.dsubst1 0 .zero))
      let (st3, a1', _) ← elabTmFn dctx Φ lctx rec? st2 a1 (some (A'.dsubst1 0 .one))
      .ok (st3, .pathP i A' a0' a1')
  | .path A a0 a1 => do
      let (st1, A') ← elabAsType elabTmFn globals dctx Φ lctx rec? st A
      let (st2, a0', _) ← elabTmFn dctx Φ lctx rec? st1 a0 (some A')
      let (st3, a1', _) ← elabTmFn dctx Φ lctx rec? st2 a1 (some A')
      .ok (st3, .pathP ['_'] (A'.dshift 0 1) a0' a1')
  | .eqPath a0 a1 => do
      -- Synthesize carrier type `T` from `a0` (or `a1` if `a0` is checking-only)
      match elabTmFn dctx Φ lctx rec? st a0 none with
      | .ok (st1, a0', T) =>
          let (st2, a1', _) ← elabTmFn dctx Φ lctx rec? st1 a1 (some T)
          .ok (st2, .pathP ['_'] (T.dshift 0 1) a0' a1')
      | .error _ =>
          let (st1, a1', T) ← elabTmFn dctx Φ lctx rec? st a1 none
          let (st2, a0', _) ← elabTmFn dctx Φ lctx rec? st1 a0 (some T)
          .ok (st2, .pathP ['_'] (T.dshift 0 1) a0' a1')
  | .hole none =>
      let (st1, m) := freshMeta st dctx.length Φ lctx.length
      .ok (st1, m)
  | .hole (some h) => .error (.unsolvedHole h)
  | other => do
      -- Automatic Tarski `El` insertion when a `U l` code appears in type position!
      let (st1, tm, tmTy) ← elabTmFn dctx Φ lctx rec? st other none
      match eWhnf 16 globals st1 lctx tmTy with
      | .u _ => .ok (st1, .el tm)
      | _ => .error (.cannotInfer "expected type or U l code")

/-- Bidirectional `V2` term elaborator (total, fuel-bounded, zero `partial`). -/
def elabV2Term (fuel : Nat) (globals : List GlobalInfo) (selfFn? : Option Name)
    (dctx : List Name) (Φ : List ECof) (lctx : List LocalEntry) (rec? : Option ElabRec)
    (st : ElabState) (e : V2Expr) (expected? : Option ETm) : Except ElabErr (ElabState × ETm × ETm) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
      let go := elabV2Term fuel globals selfFn?
      let finish (st0 : ElabState) (tm ty : ETm) : Except ElabErr (ElabState × ETm × ETm) :=
        match expected? with
        | none => .ok (st0, tm, ty)
        | some exp =>
            match eWhnf 16 globals st0 lctx exp, eWhnf 16 globals st0 lctx ty with
            | .u l, .u j =>
                if j < l then
                  let lifted := (List.range (l - j)).foldl (fun acc _ => .lift acc) tm
                  .ok (st0, lifted, exp)
                else do
                  let st1 ← unify 32 globals dctx.length Φ lctx st0 ty exp
                  .ok (st1, tm, exp)
            | _, _ => do
                let st1 ← unify 32 globals dctx.length Φ lctx st0 ty exp
                .ok (st1, tm, exp)
      match e with
      | .hole (some h) => .error (.unsolvedHole h)
      | .hole none =>
          let (st1, m) := freshMeta st dctx.length Φ lctx.length
          match expected? with
          | some exp => .ok (st1, m, exp)
          | none =>
              let (st2, mTy) := freshMeta st1 dctx.length Φ lctx.length
              .ok (st2, m, mTy)
      | .tt => finish st .tt .unit
      | .true => finish st .true .bool
      | .false => finish st .false .bool
      | .zero => finish st .zero .nat
      | .base => finish st .base .s1
      | .loop r => do
          let r' ← elabSDim dctx r
          finish st (.loop r') .s1
      | .succ t => do
          let (st1, t', _) ← go dctx Φ lctx rec? st t (some .nat)
          finish st1 (.succ t') .nat
      | .cEmpty l => finish st (.cEmpty l) (.u l)
      | .cUnit l => finish st (.cUnit l) (.u l)
      | .cBool l => finish st (.cBool l) (.u l)
      | .cNat l => finish st (.cNat l) (.u l)
      | .cS1 l => finish st (.cS1 l) (.u l)
      | .cU l j => finish st (.cU l j) (.u l)
      | .cSum a b => do
          let (st1, a', tA) ← go dctx Φ lctx rec? st a expected?
          let (st2, b', _) ← go dctx Φ lctx rec? st1 b (some tA)
          finish st2 (.cSum a' b') tA
      | .cList a => do
          let (st1, a', tA) ← go dctx Φ lctx rec? st a expected?
          finish st1 (.cList a') tA
      | .empty | .unit | .bool | .nat | .s1 | .sum _ _ | .list _ =>
          -- Code-position reification when expecting `U l`!
          match expected? with
          | some exp =>
              match eWhnf 16 globals st lctx exp with
              | .u l => do
                  let (st1, ty') ← elabAsType (go) globals dctx Φ lctx rec? st e
                  match tryReifyCode l ty' with
                  | some code => .ok (st1, code, exp)
                  | none => .error (.cannotInfer "cannot reify type to U l code")
              | _ => .error (.cannotInfer "type former used in non-universe term position")
          | none => .error (.cannotInfer "type former used in term position without U l expectation")
      | .var x =>
          match lookupLocalIdx x lctx with
          | some (idx, le) => finish st (.lvar idx) (le.ty.tshift 0 (idx + 1))
          | none =>
              match globals.find? (fun g => nameEq g.name x) with
              | some g =>
                  let (st1, f', ty') := insertImplicits 16 globals dctx.length Φ lctx st (.gvar none x) g.ty
                  finish st1 f' ty'
              | none => .error (.unknownName x)
      | .qvar m x =>
          match globals.find? (fun g => modNameEq g.mod m && nameEq g.name x) with
          | some g =>
              let (st1, f', ty') := insertImplicits 16 globals dctx.length Φ lctx st (.gvar (some m) x) g.ty
              finish st1 f' ty'
          | none => .error (.unknownName x)
      | .noImpVar x =>
          match globals.find? (fun g => nameEq g.name x) with
          | some g => finish st (.gvar none x) g.ty
          | none => .error (.unknownName x)
      | .noImpQVar m x =>
          match globals.find? (fun g => modNameEq g.mod m && nameEq g.name x) with
          | some g => finish st (.gvar (some m) x) g.ty
          | none => .error (.unknownName x)
      | .app f u =>
          -- Check for structural recursive self-call inside `match`!
          let (hd, args) := collectV2App e
          match rec?, hd with
          | some rc, .var g =>
              if nameEq g rc.selfFn && hasRecArg rc.recVar args then
                match lctx[rc.ihIdx]? with
                | some le => finish st (.lvar rc.ihIdx) (le.ty.tshift 0 (rc.ihIdx + 1))
                | none => .error (.cannotInfer "missing induction hypothesis")
              else do
                let (st1, f', fTy) ← go dctx Φ lctx rec? st f none
                let (st2, f'', fTy') := insertImplicits 16 globals dctx.length Φ lctx st1 f' fTy
                match eWhnf 16 globals st2 lctx fTy' with
                | .pi _ _ A B => do
                    let (st3, u', _) ← go dctx Φ lctx rec? st2 u (some A)
                    finish st3 (.app f'' u') (B.tsubst1 0 u')
                | _ => .error (.cannotInfer "application head is not a Pi type")
          | _, _ => do
              let (st1, f', fTy) ← go dctx Φ lctx rec? st f none
              let (st2, f'', fTy') := insertImplicits 16 globals dctx.length Φ lctx st1 f' fTy
              match eWhnf 16 globals st2 lctx fTy' with
              | .pi _ _ A B => do
                  let (st3, u', _) ← go dctx Φ lctx rec? st2 u (some A)
                  finish st3 (.app f'' u') (B.tsubst1 0 u')
              | _ => .error (.cannotInfer "application head is not a Pi type")
      | .lam x A? body =>
          match expected? with
          | some exp =>
              match eWhnf 16 globals st lctx exp with
              | .pi _ _ expA expB => do
                  let (st1, domA) ←
                    match A? with
                    | some A => do
                        let (stA, A') ← elabAsType go globals dctx Φ lctx rec? st A
                        let stU ← unify 32 globals dctx.length Φ lctx stA A' expA
                        .ok (stU, A')
                    | none => .ok (st, expA)
                  let rec' := rec?.map fun rc => { rc with ihIdx := rc.ihIdx + 1 }
                  let (st2, b', _) ← go dctx Φ ({ name := x, ty := domA } :: lctx) rec' st1 body (some expB)
                  .ok (st2, .lam x domA b', exp)
              | _ => .error (.cannotInfer "lambda checked against non-Pi type")
          | none =>
              match A? with
              | some A => do
                  let (st1, A') ← elabAsType go globals dctx Φ lctx rec? st A
                  let rec' := rec?.map fun rc => { rc with ihIdx := rc.ihIdx + 1 }
                  let (st2, b', B') ← go dctx Φ ({ name := x, ty := A' } :: lctx) rec' st1 body none
                  .ok (st2, .lam x A' b', .pi .explicit x A' B')
              | none => .error (.cannotInfer "unannotated lambda without expected Pi type")
      | .plam i body =>
          match expected? with
          | some exp =>
              match eWhnf 16 globals st lctx exp with
              | .pathP _ A _ _ => do
                  let lctx' := lctx.map fun le => { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
                  let (st1, b', _) ← go (i :: dctx) (Φ.map (·.dshift 0 1)) lctx' rec? st body (some A)
                  .ok (st1, .plam i b', exp)
              | _ => .error (.cannotInfer "path lambda checked against non-PathP type")
          | none => .error (.cannotInfer "path lambda requires expected PathP type")
      | .papp p r => do
          let r' ← elabSDim dctx r
          let (st1, p', pTy) ← go dctx Φ lctx rec? st p none
          match eWhnf 16 globals st1 lctx pTy with
          | .pathP _ A _ _ => finish st1 (.papp p' r') (A.dsubst1 0 r')
          | _ => .error (.cannotInfer "path application on non-PathP term")
      | .inl t =>
          match expected? with
          | some exp =>
              match eWhnf 16 globals st lctx exp with
              | .sum A _ => do
                  let (st1, t', _) ← go dctx Φ lctx rec? st t (some A)
                  .ok (st1, .inl t', exp)
              | _ => .error (.cannotInfer "inl checked against non-Sum type")
          | none => .error (.cannotInfer "inl requires expected Sum type")
      | .inr u =>
          match expected? with
          | some exp =>
              match eWhnf 16 globals st lctx exp with
              | .sum _ B => do
                  let (st1, u', _) ← go dctx Φ lctx rec? st u (some B)
                  .ok (st1, .inr u', exp)
              | _ => .error (.cannotInfer "inr checked against non-Sum type")
          | none => .error (.cannotInfer "inr requires expected Sum type")
      | .nil =>
          match expected? with
          | some exp =>
              match eWhnf 16 globals st lctx exp with
              | .list _ => .ok (st, .nil, exp)
              | _ => .error (.cannotInfer "nil checked against non-List type")
          | none => .error (.cannotInfer "nil requires expected List type")
      | .cons h t =>
          match expected? with
          | some exp =>
              match eWhnf 16 globals st lctx exp with
              | .list A => do
                  let (st1, h', _) ← go dctx Φ lctx rec? st h (some A)
                  let (st2, t', _) ← go dctx Φ lctx rec? st1 t (some (.list A))
                  .ok (st2, .cons h' t', exp)
              | _ => .error (.cannotInfer "cons checked against non-List type")
          | none => do
              let (st1, h', A) ← go dctx Φ lctx rec? st h none
              let (st2, t', _) ← go dctx Φ lctx rec? st1 t (some (.list A))
              .ok (st2, .ann (.cons h' t') (.list A), .list A)
      | .pair t u =>
          match expected? with
          | some exp =>
              match eWhnf 16 globals st lctx exp with
              | .sigma _ A B => do
                  let (st1, t', _) ← go dctx Φ lctx rec? st t (some A)
                  let (st2, u', _) ← go dctx Φ lctx rec? st1 u (some (B.tsubst1 0 t'))
                  .ok (st2, .pair t' u', exp)
              | _ => .error (.cannotInfer "pair checked against non-Sigma type")
          | none => .error (.cannotInfer "pair requires expected Sigma type")
      | .fst p => do
          let (st1, p', pTy) ← go dctx Φ lctx rec? st p none
          match eWhnf 16 globals st1 lctx pTy with
          | .sigma _ A _ => finish st1 (.fst p') A
          | _ => .error (.cannotInfer "fst on non-Sigma")
      | .snd p => do
          let (st1, p', pTy) ← go dctx Φ lctx rec? st p none
          match eWhnf 16 globals st1 lctx pTy with
          | .sigma _ _ B => finish st1 (.snd p') (B.tsubst1 0 (.fst p'))
          | _ => .error (.cannotInfer "snd on non-Sigma")
      | .ann t A => do
          let (st1, A') ← elabAsType go globals dctx Φ lctx rec? st A
          let (st2, t', _) ← go dctx Φ lctx rec? st1 t (some A')
          finish st2 (.ann t' A') A'
      | .split φ t ψ u =>
          match expected? with
          | some exp => do
              let φ' ← elabSCof dctx φ
              let ψ' ← elabSCof dctx ψ
              let (st1, t', _) ← go dctx (φ' :: Φ) lctx rec? st t (some exp)
              let (st2, u', _) ← go dctx (ψ' :: Φ) lctx rec? st1 u (some exp)
              .ok (st2, .split φ' t' ψ' u', exp)
          | none => .error (.cannotInfer "split requires expected type")
      | .coe i A r r' b => do
          let r1 ← elabSDim dctx r
          let r2 ← elabSDim dctx r'
          let lctx' := lctx.map fun le => { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
          let (st1, A') ← elabAsType go globals (i :: dctx) (Φ.map (·.dshift 0 1)) lctx' rec? st A
          let (st2, b', _) ← go dctx Φ lctx rec? st1 b (some (A'.dsubst1 0 r1))
          finish st2 (.coe i A' r1 r2 b') (A'.dsubst1 0 r2)
      | .hcom A r r' φ j t b => do
          let r1 ← elabSDim dctx r
          let r2 ← elabSDim dctx r'
          let φ' ← elabSCof dctx φ
          let (st1, A') ← elabAsType go globals dctx Φ lctx rec? st A
          let lctx' := lctx.map fun le => { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
          let (st2, t', _) ← go (j :: dctx) (φ'.dshift 0 1 :: Φ.map (·.dshift 0 1)) lctx' rec? st1 t (some (A'.dshift 0 1))
          let (st3, b', _) ← go dctx Φ lctx rec? st2 b (some A')
          finish st3 (.hcom A' r1 r2 φ' j t' b') A'
      | .letIn x ty? eVal body => do
          -- Dual `let`: bind `x` with BOTH type `A` and definitional value `some eVal'` in `lctx`.
          -- Emit sharing annotated beta-redex if non-dependent and used >= 2 times, else zeta-expand!
          let (st1, eVal', A') ←
            match ty? with
            | some tyE => do
                let (stT, A0) ← elabAsType go globals dctx Φ lctx rec? st tyE
                let (stV, v0, _) ← go dctx Φ lctx rec? stT eVal (some A0)
                .ok (stV, v0, A0)
            | none => go dctx Φ lctx rec? st eVal none
          let rec' := rec?.map fun rc => { rc with ihIdx := rc.ihIdx + 1 }
          let lctx' : List LocalEntry := { name := x, ty := A', val? := some eVal' } :: lctx
          let expShift := expected?.map (·.tshift 0 1)
          let (st2, body', bodyTy) ← go dctx Φ lctx' rec' st1 body expShift
          let retTy := expected?.getD (bodyTy.tsubst1 0 eVal')
          let uses := countVar 0 body'
          -- If used >= 2 times AND non-dependent return type, preserve sharing via annotated beta-redex;
          -- otherwise zeta-expand so dependent boundary checks see `x ≡ eVal'` in unmodified V1 kernel!
          let usesInTy := countVar 0 bodyTy
          if uses >= 2 && usesInTy == 0 then
            .ok (st2, .app (.ann (.lam x A' body') (.pi .explicit x A' bodyTy)) eVal', retTy)
          else
            .ok (st2, body'.tsubst1 0 eVal', retTy)
      | .matchExpr sc m? brs => do
          let (st1, sc', scTy) ← go dctx Φ lctx rec? st sc none
          let scTyWhnf := eWhnf 16 globals st1 lctx scTy
          -- Infer motive `(mVar. C)` either from explicit `return (x. C)` or by abstracting `sc'` in `expected?`
          let (st2, mVar, C) ←
            match m? with
            | some (mx, mExpr) => do
                let (stM, C') ← elabAsType go globals dctx Φ ({ name := mx, ty := scTyWhnf } :: lctx) rec? st1 mExpr
                .ok (stM, mx, C')
            | none =>
                match expected? with
                | some exp =>
                    let mNm : Name := '_' :: 'm' :: (toString lctx.length).toList
                    match sc' with
                    | .lvar idx => .ok (st1, mNm, abstractVar 0 idx exp)
                    | _ => .ok (st1, mNm, exp.tshift 0 1)
                | none => .error (.badMatch "match without return motive requires an expected type")
          match scTyWhnf, brs with
          | .bool, [(.pTrue, u0), (.pFalse, u1)] => do
              let (st3, u0', _) ← go dctx Φ lctx rec? st2 u0 (some (C.tsubst1 0 .true))
              let (st4, u1', _) ← go dctx Φ lctx rec? st3 u1 (some (C.tsubst1 0 .false))
              finish st4 (.boolRec mVar C sc' u0' u1') (C.tsubst1 0 sc')
          | .nat, [(.pZero, z), (.pSucc k, s)] => do
              let (st3, z', _) ← go dctx Φ lctx rec? st2 z (some (C.tsubst1 0 .zero))
              let rName : Name := ['_', 'i', 'h']
              let stepCtx : List LocalEntry :=
                { name := rName, ty := C } :: { name := k, ty := .nat } :: lctx
              let stepRec := selfFn?.map fun fn => ({ selfFn := fn, recVar := k, ihIdx := 0 } : ElabRec)
              let stepExp := (C.tshift 1 1).tsubst1 0 (.succ (.lvar 1))
              let (st4, s', _) ← go dctx Φ stepCtx stepRec st3 s (some stepExp)
              finish st4 (.natRec mVar C z' k rName s' sc') (C.tsubst1 0 sc')
          | .sum A B, [(.pInl a, u), (.pInr b, v)] => do
              let lctxA := { name := a, ty := A } :: lctx
              let expA := (C.tshift 1 1).tsubst1 0 (.inl (.lvar 0))
              let (st3, u', _) ← go dctx Φ lctxA none st2 u (some expA)
              let lctxB := { name := b, ty := B } :: lctx
              let expB := (C.tshift 1 1).tsubst1 0 (.inr (.lvar 0))
              let (st4, v', _) ← go dctx Φ lctxB none st3 v (some expB)
              finish st4 (.sumRec mVar C a u' b v' sc') (C.tsubst1 0 sc')
          | .list A, [(.pNil, z), (.pCons h t, c)] => do
              let (st3, z', _) ← go dctx Φ lctx rec? st2 z (some (C.tsubst1 0 .nil))
              let rName : Name := ['_', 'i', 'h']
              let Cshifted := C.tshift 1 1
              let stepCtx : List LocalEntry :=
                { name := rName, ty := Cshifted } ::
                { name := t, ty := .list (A.tshift 0 1) } ::
                { name := h, ty := A } :: lctx
              let stepRec := selfFn?.map fun fn => ({ selfFn := fn, recVar := t, ihIdx := 0 } : ElabRec)
              let stepExp := (C.tshift 1 3).tsubst1 0 (.cons (.lvar 2) (.lvar 1))
              let (st4, c', _) ← go dctx Φ stepCtx stepRec st3 c (some stepExp)
              finish st4 (.listRec mVar C z' h t rName c' sc') (C.tsubst1 0 sc')
          | .s1, [(.pBase, b), (.pLoop i, l)] => do
              let (st3, b', _) ← go dctx Φ lctx rec? st2 b (some (C.tsubst1 0 .base))
              let lctx' := lctx.map fun le => { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
              let expL := (C.dshift 0 1).tsubst1 0 (.loop (.var 0))
              let (st4, l', _) ← go (i :: dctx) (Φ.map (·.dshift 0 1)) lctx' none st3 l (some expL)
              finish st4 (.s1Rec mVar C b' i l' sc') (C.tsubst1 0 sc')
          | _, _ => .error (.badMatch "match branches do not match scrutinee type")
      | _ => .error (.cannotInfer "unsupported V2 term form in PoC 7")

/-- Retry postponed constraints until fixed point or fuel exhaustion. -/
def drainPostponed (fuel : Nat) (globals : List GlobalInfo) (lctx : List LocalEntry)
    (st : ElabState) : Except ElabErr ElabState :=
  match fuel with
  | 0 => .ok st
  | fuel + 1 =>
      if st.postponed.isEmpty then .ok st
      else do
        let queue := st.postponed.reverse
        let st0 := { st with postponed := [] }
        let st1 ← queue.foldlM (fun acc c => unify 32 globals c.d c.Φ lctx acc c.lhs c.rhs) st0
        if st1.postponed.length < queue.length then
          drainPostponed fuel globals lctx st1
        else
          .ok st1

/-- Convert a solved (meta-free) `ETm` back to canonical `V1` `SExpr`, failing loudly on any unsolved meta. -/
def edimToSDim (dNames : List Name) : EDim → SDim
  | .zero => .zero
  | .one => .one
  | .var i => .var (dNames.getD i ['_', 'd'])

def ecofToSCof (dNames : List Name) : ECof → SCof
  | .eq r s => .eq (edimToSDim dNames r) (edimToSDim dNames s)
  | .or a b => .or (ecofToSCof dNames a) (ecofToSCof dNames b)
  | .and a b => .and (ecofToSCof dNames a) (ecofToSCof dNames b)
  | .all a => .all ['i'] (ecofToSCof (['i'] :: dNames) a)

def etmToSExpr (st : ElabState) (dNames tNames : List Name) (t : ETm) : Except ElabErr SExpr :=
  let rec go (dN tN : List Name) : ETm → Except ElabErr SExpr
    | .emeta id _ _ =>
        if st.sawFaceBlock then .error (.metaFaceEscape id)
        else if st.sawScopeEscape then .error (.metaScopeEscape id)
        else .error (.unsolvedMeta id)
    | .empty => .ok .empty | .unit => .ok .unit | .bool => .ok .bool | .nat => .ok .nat | .s1 => .ok .s1
    | .u l => .ok (.u l)
    | .el a => do return .el (← go dN tN a)
    | .lift a => do return .lift (← go dN tN a)
    | .sum A B => do return .sum (← go dN tN A) (← go dN tN B)
    | .list A => do return .list (← go dN tN A)
    | .pi _ x A B => do return .pi x (← go dN tN A) (← go dN (x :: tN) B)
    | .sigma x A B => do return .sigma x (← go dN tN A) (← go dN (x :: tN) B)
    | .pathP i A a0 a1 => do return .pathP i (← go (i :: dN) tN A) (← go dN tN a0) (← go dN tN a1)
    | .glue φ T e B => do return .glue (ecofToSCof dN φ) (← go dN tN T) (← go dN tN e) (← go dN tN B)
    | .cEmpty l => .ok (.cEmpty l) | .cUnit l => .ok (.cUnit l) | .cBool l => .ok (.cBool l)
    | .cNat l => .ok (.cNat l) | .cS1 l => .ok (.cS1 l) | .cU l j => .ok (.cU l j)
    | .cSum a b => do return .cSum (← go dN tN a) (← go dN tN b)
    | .cList a => do return .cList (← go dN tN a)
    | .cPi x a b => do return .cPi x (← go dN tN a) (← go dN (x :: tN) b)
    | .cSigma x a b => do return .cSigma x (← go dN tN a) (← go dN (x :: tN) b)
    | .cPathP i a a0 a1 => do return .cPathP i (← go (i :: dN) tN a) (← go dN tN a0) (← go dN tN a1)
    | .cGlue φ t' e b => do return .cGlue (ecofToSCof dN φ) (← go dN tN t') (← go dN tN e) (← go dN tN b)
    | .lvar idx => .ok (.var (tN.getD idx ['_', 'v']))
    | .gvar none nm => .ok (.var nm)
    | .gvar (some m) nm => .ok (.qvar m nm)
    | .tt => .ok .tt | .true => .ok .true | .false => .ok .false | .zero => .ok .zero
    | .succ a => do return .succ (← go dN tN a)
    | .inl a => do return .inl (← go dN tN a) | .inr a => do return .inr (← go dN tN a)
    | .nil => .ok .nil | .cons h t' => do return .cons (← go dN tN h) (← go dN tN t')
    | .base => .ok .base | .loop r => .ok (.loop (edimToSDim dN r))
    | .lam x A b => do return .lam x (← go dN tN A) (← go dN (x :: tN) b)
    | .app f u => do return .app (← go dN tN f) (← go dN tN u)
    | .pair a b => do return .pair (← go dN tN a) (← go dN tN b)
    | .fst p => do return .fst (← go dN tN p) | .snd p => do return .snd (← go dN tN p)
    | .plam i b => do return .plam i (← go (i :: dN) tN b)
    | .papp p r => do return .papp (← go dN tN p) (edimToSDim dN r)
    | .ann a A => do return .ann (← go dN tN a) (← go dN tN A)
    | .abort => .ok .abort
    | .split φ a ψ b => do return .split (ecofToSCof dN φ) (← go dN tN a) (ecofToSCof dN ψ) (← go dN tN b)
    | .com i A r r' φ j t' b => do
        return .com i (← go (i :: dN) tN A) (edimToSDim dN r) (edimToSDim dN r')
          (ecofToSCof dN φ) j (← go (j :: dN) tN t') (← go dN tN b)
    | .fhcom A r r' φ j t' b => do
        return .fhcom (← go dN tN A) (edimToSDim dN r) (edimToSDim dN r')
          (ecofToSCof dN φ) j (← go (j :: dN) tN t') (← go dN tN b)
    | .coe i A r r' b => do
        return .coe i (← go (i :: dN) tN A) (edimToSDim dN r) (edimToSDim dN r') (← go dN tN b)
    | .hcom A r r' φ j t' b => do
        return .hcom (← go dN tN A) (edimToSDim dN r) (edimToSDim dN r')
          (ecofToSCof dN φ) j (← go (j :: dN) tN t') (← go dN tN b)
    | .glueTm φ T e t' B a => do
        return .glueTm (ecofToSCof dN φ) (← go dN tN T) (← go dN tN e) (← go dN tN t') (← go dN tN B) (← go dN tN a)
    | .unglue φ e B g => do
        return .unglue (ecofToSCof dN φ) (← go dN tN e) (← go dN tN B) (← go dN tN g)
    | .emptyRec x C t' => do return .emptyRec x (← go dN (x :: tN) C) (← go dN tN t')
    | .boolRec x C t' u0 u1 => do
        return .boolRec x (← go dN (x :: tN) C) (← go dN tN t') (← go dN tN u0) (← go dN tN u1)
    | .natRec x C z k r s t' => do
        return .natRec x (← go dN (x :: tN) C) (← go dN tN z) k r (← go dN (r :: k :: tN) s) (← go dN tN t')
    | .sumRec x C a u b v t' => do
        return .sumRec x (← go dN (x :: tN) C) a (← go dN (a :: tN) u) b (← go dN (b :: tN) v) (← go dN tN t')
    | .listRec x C z h t' r c xs => do
        return .listRec x (← go dN (x :: tN) C) (← go dN tN z) h t' r (← go dN (r :: t' :: h :: tN) c) (← go dN tN xs)
    | .s1Rec x C b i l sc => do
        return .s1Rec x (← go dN (x :: tN) C) (← go dN tN b) i (← go (i :: dN) tN l) (← go dN tN sc)
  go dNames tNames (zonk 16 st t)

/-- Elaborate a single `V2Decl` into a canonical `V1` `SDecl` + updated `GlobalInfo` list. -/
def elabV2Decl (curMod : ModName) (globals : List GlobalInfo) (d : V2Decl) :
    Except ElabErr (SDecl × GlobalInfo) := do
  -- 1. Elaborate parameter telescope
  let rec goParams (lctx : List LocalEntry) (st : ElabState) :
      List V2Param → Except ElabErr (ElabState × List (BinderMode × Name × ETm) × List LocalEntry)
    | [] => .ok (st, [], lctx)
    | p :: ps => do
        let (st1, pTy) ← elabAsType (elabV2Term 64 globals none) globals [] [] lctx none st p.ty
        let (st2, rest, lctx') ← goParams ({ name := p.name, ty := pTy } :: lctx) st1 ps
        .ok (st2, (p.mode, p.name, pTy) :: rest, lctx')
  let (st1, eParams, paramCtx) ← goParams [] {} d.params
  let (st2, eRetTy) ← elabAsType (elabV2Term 64 globals none) globals [] [] paramCtx none st1 d.retTy
  let fullETy := eParams.foldr (fun (m, x, A) acc => .pi m x A acc) eRetTy
  let st3 ← drainPostponed 8 globals [] st2
  let v1Ty ← etmToSExpr st3 [] [] fullETy
  match d.body with
  | none =>
      let info : GlobalInfo := ⟨curMod, d.name, zonk 16 st3 fullETy, declModes d, none⟩
      .ok ({ span := d.span, kind := d.kind, name := d.name, ty := v1Ty, body := none }, info)
  | some b2 => do
      let selfFn? := if d.kind == .defDecl then some d.name else none
      let (st4, eBody, _) ← elabV2Term 64 globals selfFn? [] [] paramCtx none st3 b2 (some eRetTy)
      let st5 ← drainPostponed 8 globals paramCtx st4
      let fullEBody := eParams.foldr (fun (_, x, A) acc => .lam x A acc) eBody
      let v1Body ← etmToSExpr st5 [] [] fullEBody
      let bodyForGlob := if d.kind == .defDecl then some (zonk 16 st5 fullEBody) else none
      let info : GlobalInfo := ⟨curMod, d.name, zonk 16 st5 fullETy, declModes d, bodyForGlob⟩
      .ok ({ span := d.span, kind := d.kind, name := d.name, ty := v1Ty, body := some v1Body }, info)

/-- Untrusted total `V2` module elaborator producing a candidate canonical `V1` `SModule`. -/
def elabV2Module (globals : List GlobalInfo) (m : V2Module) :
    Except ElabErr (SModule × List GlobalInfo) := do
  let rec go (globs : List GlobalInfo) : List V2Decl → Except ElabErr (List SDecl × List GlobalInfo)
    | [] => .ok ([], globs)
    | d :: ds => do
        let (sd, gInfo) ← elabV2Decl m.name globs d
        let (rest, globs') ← go (gInfo :: globs) ds
        .ok (sd :: rest, globs')
  let (sdecls, globs') ← go globals m.decls
  .ok ({ name := m.name, imports := m.imports, decls := sdecls }, globs')

/-! ## 5. Canonical `V1` Pretty-Printer (`--emit-v1` Prototype) -/

def ppName (n : Name) : String := String.ofList n
def ppModName (m : ModName) : String := String.intercalate "." (m.map ppName)
def ppSDim : SDim → String | .zero => "0" | .one => "1" | .var x => ppName x
def ppSCof : SCof → String
  | .eq r s => s!"{ppSDim r} = {ppSDim s}"
  | .or a b => s!"({ppSCof a} \\/ {ppSCof b})"
  | .and a b => s!"({ppSCof a} /\\ {ppSCof b})"
  | .all i a => s!"(forall {ppName i}. {ppSCof a})"

def ppSExpr : SExpr → String
  | .empty => "Empty" | .unit => "Unit" | .bool => "Bool" | .nat => "Nat" | .s1 => "S1"
  | .u l => s!"(U {l})" | .el a => s!"(El {ppSExpr a})" | .lift a => s!"(lift {ppSExpr a})"
  | .sum A B => s!"(Sum {ppSExpr A} {ppSExpr B})" | .list A => s!"(List {ppSExpr A})"
  | .pi x A B => s!"(Pi ({ppName x} : {ppSExpr A}) -> {ppSExpr B})"
  | .sigma x A B => s!"(Sigma ({ppName x} : {ppSExpr A}) * {ppSExpr B})"
  | .pathP i A a0 a1 => s!"(PathP ({ppName i}. {ppSExpr A}) {ppSExpr a0} {ppSExpr a1})"
  | .glue φ T e B => s!"(Glue [{ppSCof φ} -> ({ppSExpr T}, {ppSExpr e})] {ppSExpr B})"
  | .cEmpty l => s!"(cEmpty {l})" | .cUnit l => s!"(cUnit {l})" | .cBool l => s!"(cBool {l})"
  | .cNat l => s!"(cNat {l})" | .cS1 l => s!"(cS1 {l})" | .cU l j => s!"(cU {l} {j})"
  | .cSum a b => s!"(cSum {ppSExpr a} {ppSExpr b})" | .cList a => s!"(cList {ppSExpr a})"
  | .cPi x a b => s!"(cPi ({ppName x} : {ppSExpr a}) -> {ppSExpr b})"
  | .cSigma x a b => s!"(cSigma ({ppName x} : {ppSExpr a}) * {ppSExpr b})"
  | .cPathP i a a0 a1 => s!"(cPathP ({ppName i}. {ppSExpr a}) {ppSExpr a0} {ppSExpr a1})"
  | .cGlue φ t e b => s!"(cGlue [{ppSCof φ} -> ({ppSExpr t}, {ppSExpr e})] {ppSExpr b})"
  | .var x => ppName x | .qvar m x => s!"{ppModName m}.{ppName x}"
  | .tt => "tt" | .true => "true" | .false => "false" | .zero => "zero"
  | .nil => "nil" | .base => "base" | .abort => "abort"
  | .succ t => s!"(succ {ppSExpr t})" | .inl t => s!"(inl {ppSExpr t})" | .inr t => s!"(inr {ppSExpr t})"
  | .cons h t => s!"(cons {ppSExpr h} {ppSExpr t})" | .loop r => s!"(loop {ppSDim r})"
  | .lam x A b => s!"(fun ({ppName x} : {ppSExpr A}) => {ppSExpr b})"
  | .app f u => s!"({ppSExpr f} {ppSExpr u})"
  | .pair a b => s!"({ppSExpr a}, {ppSExpr b})"
  | .fst p => s!"(fst {ppSExpr p})" | .snd p => s!"(snd {ppSExpr p})"
  | .plam i t => s!"(<{ppName i}> {ppSExpr t})" | .papp p r => s!"({ppSExpr p} @ {ppSDim r})"
  | .ann t A => s!"({ppSExpr t} : {ppSExpr A})"
  | .split φ t ψ u => s!"(split [{ppSCof φ} -> {ppSExpr t} | {ppSCof ψ} -> {ppSExpr u}])"
  | .com i A r r' φ j t b =>
      s!"(com ({ppName i}. {ppSExpr A}) {ppSDim r} {ppSDim r'} [{ppSCof φ} -> {ppName j}. {ppSExpr t}] {ppSExpr b})"
  | .fhcom A r r' φ j t b =>
      s!"(fhcom {ppSExpr A} {ppSDim r} {ppSDim r'} [{ppSCof φ} -> {ppName j}. {ppSExpr t}] {ppSExpr b})"
  | .coe i A r r' b => s!"(coe ({ppName i}. {ppSExpr A}) {ppSDim r} {ppSDim r'} {ppSExpr b})"
  | .hcom A r r' φ j t b =>
      s!"(hcom {ppSExpr A} {ppSDim r} {ppSDim r'} [{ppSCof φ} -> {ppName j}. {ppSExpr t}] {ppSExpr b})"
  | .glueTm φ T e t B a =>
      s!"(glue [{ppSCof φ} -> ({ppSExpr T}, {ppSExpr e}, {ppSExpr t})] {ppSExpr B} {ppSExpr a})"
  | .unglue φ e B g => s!"(unglue [{ppSCof φ} -> {ppSExpr e}] {ppSExpr B} {ppSExpr g})"
  | .emptyRec x C t => s!"(emptyRec ({ppName x}. {ppSExpr C}) {ppSExpr t})"
  | .boolRec x C t u0 u1 => s!"(boolRec ({ppName x}. {ppSExpr C}) {ppSExpr t} {ppSExpr u0} {ppSExpr u1})"
  | .natRec x C z k r s t =>
      s!"(natRec ({ppName x}. {ppSExpr C}) {ppSExpr z} ({ppName k} {ppName r}. {ppSExpr s}) {ppSExpr t})"
  | .sumRec x C a u b v t =>
      s!"(sumRec ({ppName x}. {ppSExpr C}) ({ppName a}. {ppSExpr u}) ({ppName b}. {ppSExpr v}) {ppSExpr t})"
  | .listRec x C z h t r c xs =>
      s!"(listRec ({ppName x}. {ppSExpr C}) {ppSExpr z} ({ppName h} {ppName t} {ppName r}. {ppSExpr c}) {ppSExpr xs})"
  | .s1Rec x C b i l sc =>
      s!"(s1Rec ({ppName x}. {ppSExpr C}) {ppSExpr b} ({ppName i}. {ppSExpr l}) {ppSExpr sc})"

def ppSDecl (d : SDecl) : String :=
  let kw := match d.kind with
    | .defDecl => "def" | .opaqueDecl => "opaque" | .theoremDecl => "theorem" | .axiomDecl => "axiom"
  match d.body with
  | none => s!"{kw} {ppName d.name} : {ppSExpr d.ty}"
  | some b => s!"{kw} {ppName d.name} : {ppSExpr d.ty} :=\n  {ppSExpr b}"

def ppSModule (m : SModule) : String :=
  let hdr := s!"module {ppModName m.name}\n\n"
  let imps := String.join (m.imports.map fun (_, imp) => s!"import {ppModName imp}\n")
  let ds := String.intercalate "\n\n" (m.decls.map ppSDecl)
  hdr ++ imps ++ (if imps.isEmpty then "" else "\n") ++ ds ++ "\n"

/-! ## 6. Compact `V2` Benchmark Excerpts (`NatPaths`, `List`, `Circle`) & Live Tests -/

private abbrev nm (s : String) : Name := s.toList
private abbrev sp0 : Span := ⟨1, 1⟩

/-- **Benchmark 1 (`NatPaths` excerpt in `V2`):**
    `add`, `refl`, `sym`, `trans`, `cong` (with implicit `{x y z : Nat}`!),
    `add_zero_right`, `add_succ_right`, `add_comm` — compare against `examples/NatPaths.fj` + `examples/Path.fj`! -/
def benchNatPathsV2 : V2Module :=
  { name := [nm "V2Bench", nm "NatPaths"]
    imports := []
    decls := [
      -- def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end
      { span := sp0, kind := .defDecl, name := nm "add"
        params := [⟨.explicit, nm "m", .nat⟩, ⟨.explicit, nm "n", .nat⟩]
        retTy := .nat
        body := some (.matchExpr (.var (nm "m")) none
          [(.pZero, .var (nm "n")),
           (.pSucc (nm "k"), .succ (.app (.app (.var (nm "add")) (.var (nm "k"))) (.var (nm "n"))))]) },
      -- def refl {x : Nat} : x = x := <i> x
      { span := sp0, kind := .defDecl, name := nm "refl"
        params := [⟨.implicit, nm "x", .nat⟩]
        retTy := .eqPath (.var (nm "x")) (.var (nm "x"))
        body := some (.plam (nm "i") (.var (nm "x"))) },
      -- def sym {x y : Nat} (p : x = y) : y = x := <i> hcom Nat 0 1 [i = 0 \/ i = 1 -> j. split [i = 0 -> p @ j | i = 1 -> x]] x
      { span := sp0, kind := .defDecl, name := nm "sym"
        params := [⟨.implicit, nm "x", .nat⟩, ⟨.implicit, nm "y", .nat⟩,
                   ⟨.explicit, nm "p", .eqPath (.var (nm "x")) (.var (nm "y"))⟩]
        retTy := .eqPath (.var (nm "y")) (.var (nm "x"))
        body := some (.plam (nm "i")
          (.hcom .nat .zero .one (.or (.eq (.var (nm "i")) .zero) (.eq (.var (nm "i")) .one)) (nm "j")
            (.split (.eq (.var (nm "i")) .zero) (.papp (.var (nm "p")) (.var (nm "j")))
                    (.eq (.var (nm "i")) .one) (.var (nm "x")))
            (.var (nm "x")))) },
      -- def trans {x y z : Nat} (p : x = y) (q : y = z) : x = z
      { span := sp0, kind := .defDecl, name := nm "trans"
        params := [⟨.implicit, nm "x", .nat⟩, ⟨.implicit, nm "y", .nat⟩, ⟨.implicit, nm "z", .nat⟩,
                   ⟨.explicit, nm "p", .eqPath (.var (nm "x")) (.var (nm "y"))⟩,
                   ⟨.explicit, nm "q", .eqPath (.var (nm "y")) (.var (nm "z"))⟩]
        retTy := .eqPath (.var (nm "x")) (.var (nm "z"))
        body := some (.plam (nm "i")
          (.hcom .nat .zero .one (.or (.eq (.var (nm "i")) .zero) (.eq (.var (nm "i")) .one)) (nm "j")
            (.split (.eq (.var (nm "i")) .zero) (.var (nm "x"))
                    (.eq (.var (nm "i")) .one) (.papp (.var (nm "q")) (.var (nm "j"))))
            (.papp (.var (nm "p")) (.var (nm "i"))))) },
      -- def cong (f : Nat -> Nat) {x y : Nat} (p : x = y) : f x = f y := <i> f (p @ i)
      { span := sp0, kind := .defDecl, name := nm "cong"
        params := [⟨.explicit, nm "f", .arrow .nat .nat⟩,
                   ⟨.implicit, nm "x", .nat⟩, ⟨.implicit, nm "y", .nat⟩,
                   ⟨.explicit, nm "p", .eqPath (.var (nm "x")) (.var (nm "y"))⟩]
        retTy := .eqPath (.app (.var (nm "f")) (.var (nm "x"))) (.app (.var (nm "f")) (.var (nm "y")))
        body := some (.plam (nm "i") (.app (.var (nm "f")) (.papp (.var (nm "p")) (.var (nm "i"))))) },
      -- theorem add_zero_right (n : Nat) : add n zero = n :=
      --   match n with | zero => refl | succ k => cong (fun z => succ z) (add_zero_right k) end
      { span := sp0, kind := .theoremDecl, name := nm "add_zero_right"
        params := [⟨.explicit, nm "n", .nat⟩]
        retTy := .eqPath (.app (.app (.var (nm "add")) (.var (nm "n"))) .zero) (.var (nm "n"))
        body := some (.matchExpr (.var (nm "n")) none
          [(.pZero, .var (nm "refl")),
           (.pSucc (nm "k"),
            .app (.app (.var (nm "cong")) (.lam (nm "z") none (.succ (.var (nm "z")))))
                 (.var (nm "_ih")))]) },
      -- theorem add_succ_right (m n : Nat) : add m (succ n) = succ (add m n)
      { span := sp0, kind := .theoremDecl, name := nm "add_succ_right"
        params := [⟨.explicit, nm "m", .nat⟩, ⟨.explicit, nm "n", .nat⟩]
        retTy := .eqPath (.app (.app (.var (nm "add")) (.var (nm "m"))) (.succ (.var (nm "n"))))
                         (.succ (.app (.app (.var (nm "add")) (.var (nm "m"))) (.var (nm "n"))))
        body := some (.matchExpr (.var (nm "m")) none
          [(.pZero, .var (nm "refl")),
           (.pSucc (nm "k"),
            .app (.app (.var (nm "cong")) (.lam (nm "z") none (.succ (.var (nm "z")))))
                 (.var (nm "_ih")))]) },
      -- theorem add_comm (m n : Nat) : add m n = add n m :=
      --   match m with
      --   | zero => sym (add_zero_right n)
      --   | succ k => trans (cong (fun z => succ z) _ih) (sym (add_succ_right n k))
      --   end
      { span := sp0, kind := .theoremDecl, name := nm "add_comm"
        params := [⟨.explicit, nm "m", .nat⟩, ⟨.explicit, nm "n", .nat⟩]
        retTy := .eqPath (.app (.app (.var (nm "add")) (.var (nm "m"))) (.var (nm "n")))
                         (.app (.app (.var (nm "add")) (.var (nm "n"))) (.var (nm "m")))
        body := some (.matchExpr (.var (nm "m")) none
          [(.pZero, .app (.var (nm "sym")) (.app (.var (nm "add_zero_right")) (.var (nm "n")))),
           (.pSucc (nm "k"),
            .app (.app (.var (nm "trans"))
                       (.app (.app (.var (nm "cong")) (.lam (nm "z") none (.succ (.var (nm "z"))))) (.var (nm "_ih"))))
                 (.app (.var (nm "sym")) (.app (.app (.var (nm "add_succ_right")) (.var (nm "n"))) (.var (nm "k")))))]) }
    ] }

/-- **Benchmark 2 (`List` excerpt in `V2`):**
    Implicit `{A : U 0}`, automatic `El A` insertion in `List A`, structural `match` on `List`,
    inferred motives, and `=` path notation! -/
def benchListV2 : V2Module :=
  { name := [nm "V2Bench", nm "ListOps"]
    imports := []
    decls := [
      -- def add (m n : Nat) : Nat
      { span := sp0, kind := .defDecl, name := nm "add"
        params := [⟨.explicit, nm "m", .nat⟩, ⟨.explicit, nm "n", .nat⟩]
        retTy := .nat
        body := some (.matchExpr (.var (nm "m")) none
          [(.pZero, .var (nm "n")),
           (.pSucc (nm "k"), .succ (.app (.app (.var (nm "add")) (.var (nm "k"))) (.var (nm "n"))))]) },
      -- def length {A : U 0} (xs : List A) : Nat := match xs with | nil => zero | cons h t => succ (length t) end
      { span := sp0, kind := .defDecl, name := nm "length"
        params := [⟨.implicit, nm "A", .u 0⟩, ⟨.explicit, nm "xs", .list (.var (nm "A"))⟩]
        retTy := .nat
        body := some (.matchExpr (.var (nm "xs")) none
          [(.pNil, .zero),
           (.pCons (nm "h") (nm "t"), .succ (.app (.var (nm "length")) (.var (nm "t"))))]) },
      -- def append {A : U 0} (xs ys : List A) : List A := match xs with | nil => ys | cons h t => cons h (append t ys) end
      { span := sp0, kind := .defDecl, name := nm "append"
        params := [⟨.implicit, nm "A", .u 0⟩,
                   ⟨.explicit, nm "xs", .list (.var (nm "A"))⟩,
                   ⟨.explicit, nm "ys", .list (.var (nm "A"))⟩]
        retTy := .list (.var (nm "A"))
        body := some (.matchExpr (.var (nm "xs")) none
          [(.pNil, .var (nm "ys")),
           (.pCons (nm "h") (nm "t"),
            .cons (.var (nm "h")) (.app (.app (.var (nm "append")) (.var (nm "t"))) (.var (nm "ys"))))]) },
      -- theorem append_nil_right {A : U 0} (xs : List A) : append xs nil = xs
      { span := sp0, kind := .theoremDecl, name := nm "append_nil_right"
        params := [⟨.implicit, nm "A", .u 0⟩, ⟨.explicit, nm "xs", .list (.var (nm "A"))⟩]
        retTy := .eqPath (.app (.app (.var (nm "append")) (.var (nm "xs"))) .nil) (.var (nm "xs"))
        body := some (.matchExpr (.var (nm "xs")) none
          [(.pNil, .plam (nm "i") .nil),
           (.pCons (nm "h") (nm "t"), .plam (nm "i") (.cons (.var (nm "h")) (.papp (.var (nm "_ih")) (.var (nm "i")))))]) },
      -- theorem append_assoc {A : U 0} (xs ys zs : List A) : append (append xs ys) zs = append xs (append ys zs)
      { span := sp0, kind := .theoremDecl, name := nm "append_assoc"
        params := [⟨.implicit, nm "A", .u 0⟩,
                   ⟨.explicit, nm "xs", .list (.var (nm "A"))⟩,
                   ⟨.explicit, nm "ys", .list (.var (nm "A"))⟩,
                   ⟨.explicit, nm "zs", .list (.var (nm "A"))⟩]
        retTy := .eqPath
          (.app (.app (.var (nm "append")) (.app (.app (.var (nm "append")) (.var (nm "xs"))) (.var (nm "ys")))) (.var (nm "zs")))
          (.app (.app (.var (nm "append")) (.var (nm "xs"))) (.app (.app (.var (nm "append")) (.var (nm "ys"))) (.var (nm "zs"))))
        body := some (.matchExpr (.var (nm "xs")) none
          [(.pNil, .plam (nm "i") (.app (.app (.var (nm "append")) (.var (nm "ys"))) (.var (nm "zs")))),
           (.pCons (nm "h") (nm "t"), .plam (nm "i") (.cons (.var (nm "h")) (.papp (.var (nm "_ih")) (.var (nm "i")))))]) },
      -- theorem length_append {A : U 0} (xs ys : List A) : length (append xs ys) = add (length xs) (length ys)
      { span := sp0, kind := .theoremDecl, name := nm "length_append"
        params := [⟨.implicit, nm "A", .u 0⟩,
                   ⟨.explicit, nm "xs", .list (.var (nm "A"))⟩,
                   ⟨.explicit, nm "ys", .list (.var (nm "A"))⟩]
        retTy := .eqPath
          (.app (.var (nm "length")) (.app (.app (.var (nm "append")) (.var (nm "xs"))) (.var (nm "ys"))))
          (.app (.app (.var (nm "add")) (.app (.var (nm "length")) (.var (nm "xs")))) (.app (.var (nm "length")) (.var (nm "ys"))))
        body := some (.matchExpr (.var (nm "xs")) none
          [(.pNil, .plam (nm "i") (.app (.var (nm "length")) (.var (nm "ys")))),
           (.pCons (nm "h") (nm "t"), .plam (nm "i") (.succ (.papp (.var (nm "_ih")) (.var (nm "i")))))]) },
      -- def lengthNat (xs : List Nat) : Nat := length xs  (tests El + code reification `Nat -> cNat 0`!)
      { span := sp0, kind := .defDecl, name := nm "lengthNat"
        params := [⟨.explicit, nm "xs", .list .nat⟩]
        retTy := .nat
        body := some (.app (.var (nm "length")) (.var (nm "xs"))) }
    ] }

/-- **Benchmark 3 (`Circle` integer/coherence + `let` sharing + `S¹` `match` excerpt in `V2`):**
    Tests code reification `def cInt : U 0 := Sum Nat Nat`, `match` on `Sum`/`Nat`/`S1`,
    inferred nested motives in `secInt`/`retInt`/`cohInt` (replacing 3 repeated motives!),
    and dual `let` lowering! -/
def benchCircleV2 : V2Module :=
  { name := [nm "V2Bench", nm "CirclePart"]
    imports := []
    decls := [
      -- def cInt : U 0 := Sum Nat Nat   (automatic code reification -> cSum (cNat 0) (cNat 0)!)
      { span := sp0, kind := .defDecl, name := nm "cInt"
        params := [], retTy := .u 0, body := some (.sum .nat .nat) },
      -- def succInt (z : cInt) : cInt := match z with | inl n => inl (succ n) | inr m => match m with | zero => inl zero | succ k => inr k end end
      { span := sp0, kind := .defDecl, name := nm "succInt"
        params := [⟨.explicit, nm "z", .var (nm "cInt")⟩]
        retTy := .var (nm "cInt")
        body := some (.matchExpr (.var (nm "z")) none
          [(.pInl (nm "n"), .inl (.succ (.var (nm "n")))),
           (.pInr (nm "m"), .matchExpr (.var (nm "m")) none
             [(.pZero, .inl .zero), (.pSucc (nm "k"), .inr (.var (nm "k")))])]) },
      -- def predInt (z : cInt) : cInt
      { span := sp0, kind := .defDecl, name := nm "predInt"
        params := [⟨.explicit, nm "z", .var (nm "cInt")⟩]
        retTy := .var (nm "cInt")
        body := some (.matchExpr (.var (nm "z")) none
          [(.pInl (nm "n"), .matchExpr (.var (nm "n")) none
             [(.pZero, .inr .zero), (.pSucc (nm "k"), .inl (.var (nm "k")))]),
           (.pInr (nm "m"), .inr (.succ (.var (nm "m"))))]) },
      -- def secInt (y : cInt) : succInt (predInt y) = y
      { span := sp0, kind := .defDecl, name := nm "secInt"
        params := [⟨.explicit, nm "y", .var (nm "cInt")⟩]
        retTy := .eqPath (.app (.var (nm "succInt")) (.app (.var (nm "predInt")) (.var (nm "y")))) (.var (nm "y"))
        body := some (.matchExpr (.var (nm "y")) none
          [(.pInl (nm "n"), .matchExpr (.var (nm "n")) none
             [(.pZero, .plam (nm "i") (.inl .zero)),
              (.pSucc (nm "k"), .plam (nm "i") (.inl (.succ (.var (nm "k")))))]),
           (.pInr (nm "m"), .plam (nm "i") (.inr (.var (nm "m"))))]) },
      -- def retInt (x : cInt) : predInt (succInt x) = x
      { span := sp0, kind := .defDecl, name := nm "retInt"
        params := [⟨.explicit, nm "x", .var (nm "cInt")⟩]
        retTy := .eqPath (.app (.var (nm "predInt")) (.app (.var (nm "succInt")) (.var (nm "x")))) (.var (nm "x"))
        body := some (.matchExpr (.var (nm "x")) none
          [(.pInl (nm "n"), .plam (nm "i") (.inl (.var (nm "n")))),
           (.pInr (nm "m"), .matchExpr (.var (nm "m")) none
             [(.pZero, .plam (nm "i") (.inr .zero)),
              (.pSucc (nm "k"), .plam (nm "i") (.inr (.succ (.var (nm "k")))))])]) },
      -- def cohInt (x : cInt) : (<i> succInt ((retInt x) @ i)) = secInt (succInt x)
      { span := sp0, kind := .defDecl, name := nm "cohInt"
        params := [⟨.explicit, nm "x", .var (nm "cInt")⟩]
        retTy := .path (.path (.var (nm "cInt"))
                          (.app (.var (nm "succInt")) (.app (.var (nm "predInt")) (.app (.var (nm "succInt")) (.var (nm "x")))))
                          (.app (.var (nm "succInt")) (.var (nm "x"))))
                       (.plam (nm "i") (.app (.var (nm "succInt")) (.papp (.app (.var (nm "retInt")) (.var (nm "x"))) (.var (nm "i")))))
                       (.app (.var (nm "secInt")) (.app (.var (nm "succInt")) (.var (nm "x"))))
        body := some (.matchExpr (.var (nm "x")) none
          [(.pInl (nm "n"), .plam (nm "j") (.plam (nm "i") (.inl (.succ (.var (nm "n")))))),
           (.pInr (nm "m"), .matchExpr (.var (nm "m")) none
             [(.pZero, .plam (nm "j") (.plam (nm "i") (.inl .zero))),
              (.pSucc (nm "k"), .plam (nm "j") (.plam (nm "i") (.inr (.var (nm "k")))))])]) },
      -- def dupSucc (z : cInt) : cInt := let y := succInt z in succInt y  (tests `let` zeta + sharing)
      { span := sp0, kind := .defDecl, name := nm "dupSucc"
        params := [⟨.explicit, nm "z", .var (nm "cInt")⟩]
        retTy := .var (nm "cInt")
        body := some (.letIn (nm "y") none (.app (.var (nm "succInt")) (.var (nm "z")))
          (.app (.var (nm "succInt")) (.var (nm "y")))) },
      -- def s1Const (x : S1) : U 0 := match x with | base => cInt | loop i => cInt end
      { span := sp0, kind := .defDecl, name := nm "s1Const"
        params := [⟨.explicit, nm "x", .s1⟩]
        retTy := .u 0
        body := some (.matchExpr (.var (nm "x")) none
          [(.pBase, .var (nm "cInt")),
           (.pLoop (nm "i"), .var (nm "cInt"))]) }
    ] }

/-! ## 7. End-to-End Pipeline Runner & 5 Mandatory Negative Tests -/

/-- Run untrusted `elabV2Module` → verified `checkV2ModCore` (validator + mainline `V1` kernel)
    AND verify `--emit-v1` pretty-printed text passes unmodified mainline `Feijoa.CLI.checkFiles`! -/
def runFullV2Pipeline (m2 : V2Module) : Except String (SModule × String × Nat) := do
  let (m1, _) ← (elabV2Module [] m2).mapError (fun e => s!"elab error: {repr e}")
  let (_, S', _, _) ← (checkV2ModCore 512 [] .nil [] m2 m1).mapError (fun e => s!"cert error: {repr e}")
  let v1Src := ppSModule m1
  let modPath := modNameToPath m1.name
  let files : ModulePath → Option String := fun p => if p == modPath then some v1Src else none
  match checkFiles files modPath 512 with
  | .error ferr => .error s!"--emit-v1 V1-strict round-trip failed: {repr ferr}"
  | .ok rep =>
      if rep.decls.all (fun cd => cd.assumptions.isEmpty) then
        .ok (m1, v1Src, S'.len)
      else
        .error "unexpected non-empty assumptions"

/-- **Negative Test 1 (Statement tampering):** Planted buggy elaborator alters `add_comm`'s type to `Unit`
    and proves `tt : Unit` — `checkV2ModCore` MUST reject with `.valErr (.stmtMismatch "add_comm")`! -/
def testNeg1_stmtTamper : Bool :=
  match elabV2Module [] benchNatPathsV2 with
  | .error _ => false
  | .ok (m1, _) =>
      let tamperedDecls := m1.decls.map fun d =>
        if nameEq d.name (nm "add_comm") then { d with ty := .unit, body := some .tt } else d
      let tamperedM1 := { m1 with decls := tamperedDecls }
      match checkV2ModCore 512 [] .nil [] benchNatPathsV2 tamperedM1 with
      | .error (.valErr (.stmtMismatch dname)) => nameEq dname (nm "add_comm")
      | _ => false

/-- **Negative Test 2 (Transparent-`def` tampering):** Planted buggy elaborator replaces `add`'s body
    with `fun m n => zero` (making `add_comm` trivially true!) — `checkV2ModCore` MUST reject with
    `.valErr (.bodyMismatch "add")`! -/
def testNeg2_defTamper : Bool :=
  match elabV2Module [] benchNatPathsV2 with
  | .error _ => false
  | .ok (m1, _) =>
      let tamperedDecls := m1.decls.map fun d =>
        if nameEq d.name (nm "add") then
          { d with body := some (.lam (nm "m") .nat (.lam (nm "n") .nat .zero)) }
        else d
      let tamperedM1 := { m1 with decls := tamperedDecls }
      match checkV2ModCore 512 [] .nil [] benchNatPathsV2 tamperedM1 with
      | .error (.valErr (.bodyMismatch dname)) => nameEq dname (nm "add")
      | _ => false

/-- **Negative Test 3 (Term & dim scope escape):**
    Metavariable `?m` created at `(d = 0, Φ = [], n = 0)` cannot be solved inside a deeper
    `fun (x : Nat) => ...` or `<i> ...` with `.lvar 0` or `.loop (.var 0)`. -/
def testNeg3_scopeEscape : Bool :=
  let (st0, mTerm) := freshMeta {} 0 [] 0
  let (st1, mDim) := freshMeta st0 0 [] 0
  -- Under 1 term binder (`n = 1`), `?m` (created at `n = 0`) has empty spine `[]`; unifying with `.lvar 0` must NOT solve `?m`!
  let termOk :=
    match unify 16 [] 0 [] [{ name := nm "x", ty := .nat }] st1 mTerm (.lvar 0) with
    | .ok st' =>
        st'.sawScopeEscape &&
        match lookupMeta st' 0 with
        | some e => e.sol.isNone
        | none => false
    | .error _ => true
  -- Under 1 dim binder (`d = 1`), `?mDim` (created at `d = 0`) has empty dim spine `[]`; unifying with `.loop (.var 0)` must NOT solve `?mDim`!
  let dimOk :=
    match unify 16 [] 1 [] [] st1 mDim (.loop (.var 0)) with
    | .ok st' =>
        st'.sawScopeEscape &&
        match lookupMeta st' 1 with
        | some e => e.sol.isNone
        | none => false
    | .error _ => true
  termOk && dimOk

/-- **Negative Test 4 (Cubical face-strength escape):**
    Metavariable `?m` created at `(d = 1, Φ = [], n = 0)` is constrained under stronger face
    `Φ_cur = [i = 0]` (`split [i = 0 -> ...]`): `faceMonotonic` (`Feijoa.Kernel.entailsDec`)
    MUST freeze `?m` and leave it unsolved (`sawFaceBlock = true`)! -/
def testNeg4_faceEscape : Bool :=
  let (st0, m) := freshMeta {} 1 [] 0
  let strongerFace : List ECof := [.eq (.var 0) .zero]
  let blocked :=
    match unify 16 [] 1 strongerFace [] st0 m .true with
    | .ok st' =>
        st'.sawFaceBlock &&
        match lookupMeta st' 0 with
        | some e => e.sol.isNone
        | none => false
    | .error _ => false
  -- Positive control: under the SAME face `Φ = [i = 0]`, solving IS permitted!
  let (st1, mSame) := freshMeta {} 1 strongerFace 0
  let allowedSame :=
    match unify 16 [] 1 strongerFace [] st1 mSame .true with
    | .ok st' =>
        !st'.sawFaceBlock &&
        match lookupMeta st' 0 with
        | some e => e.sol == some .true
        | none => false
    | .error _ => false
  blocked && allowedSame

/-- **Negative Test 5 (Unresolved hole `?h`):**
    Rejected BOTH by `elabV2Module` (`unsolvedHole`) AND independently by `checkV2ModCore`
    even if an untrusted elaborator silently fills `?h` with a valid term `zero`! -/
def testNeg5_holeRejected : Bool :=
  let holeMod : V2Module :=
    { name := [nm "V2Bench", nm "Hole"]
      imports := []
      decls := [{ span := sp0, kind := .defDecl, name := nm "h",
                  params := [], retTy := .nat, body := some (.hole (some (nm "todo"))) }] }
  let elabRej :=
    match elabV2Module [] holeMod with
    | .error (.unsolvedHole h) => nameEq h (nm "todo")
    | _ => false
  -- Even if a sneaky elaborator replaces `?todo` with `zero : Nat`, `checkV2ModCore` STILL rejects it!
  let sneakyM1 : SModule :=
    { name := [nm "V2Bench", nm "Hole"]
      imports := []
      decls := [{ span := sp0, kind := .defDecl, name := nm "h", ty := .nat, body := some .zero }] }
  let valRej :=
    match checkV2ModCore 128 [] .nil [] holeMod sneakyM1 with
    | .error (.valErr (.bodyMismatch _)) => true
    | _ => false
  elabRej && valRej

-- Execute all 3 real benchmark suites + all 5 mandatory negative tests at elaboration time!
#eval do
  let mut failed := false
  for (label, m) in [("NatPaths", benchNatPathsV2), ("ListOps", benchListV2), ("CirclePart", benchCircleV2)] do
    match runFullV2Pipeline m with
    | .ok (_, v1Src, nDecls) =>
        IO.println s!"OK [{label}]: {nDecls} decls validated by checkV2ModCore + V1-strict --emit-v1 round-trip ({v1Src.length} chars V1)"
    | .error msg =>
        IO.println s!"FAIL [{label}]: {msg}"
        failed := true
  let negs := [
    ("Neg1_stmtTamper", testNeg1_stmtTamper),
    ("Neg2_defTamper", testNeg2_defTamper),
    ("Neg3_scopeEscape", testNeg3_scopeEscape),
    ("Neg4_faceEscape", testNeg4_faceEscape),
    ("Neg5_holeRejected", testNeg5_holeRejected)
  ]
  for (label, ok) in negs do
    if ok then IO.println s!"OK [{label}]: rejected as required"
    else
      IO.println s!"FAIL [{label}]: negative test did NOT reject!"
      failed := true
  if failed then
    throw (IO.userError "PoC 7 had failures (see above)")

end Feijoa.Experiments.V2Elab

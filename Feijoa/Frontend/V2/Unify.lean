import Feijoa.Frontend.V2.ElabIR

/-!
# `V2` Face-Monotonic Miller Pattern Unification (`Feijoa.Frontend.V2.Unify`)

Implements scoped cubical metavariable unification for `Feijoa.Frontend.V2` (ADR-15, `M5.2`):
1. `eWhnf`: shallow weak-head reduction unfolding solved metas, `El (c*)`, `let` values,
   transparent `def` bodies, and β-redexes (`app`, `fst`, `snd`, `papp`, and constructor
   reductions of `boolRec`/`natRec`/`sumRec`/`listRec`/`s1Rec`).
2. `reifyCode`: general recursive Tarski code reification (`Nat ↦ cNat l`, `List A ↦ cList a`,
   `Pi`/`Sigma`/`PathP`/`Sum`/`Glue`/`U j`/`El a` with automatic `lift^k`!).
3. `invertPattern`: strict Miller pattern inversion rejecting both term-binder AND
   dimension-binder scope escapes.
4. `unify` + `drainPostponed`: **face-monotonic Miller pattern unification** freezing
   any metavariable whose creation face `Φ_m` does not entail the current face `Φ_cur`
   (via verified `Feijoa.Kernel.entailsDec`), postponing non-pattern or deep cubical
   constraints without silent guessing, and deferring meta-free cubical conversion to
   the verified `V1` kernel.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-! ## 1. Global Resolution & Shallow Cubical `eWhnf` -/

/-- Resolve an unqualified global name following exact `V1` module-visibility rules:
    current module first, then unambiguous imported modules. -/
def lookupGlobalUnqual (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (x : Name) : Option (Bool × GlobalInfo) :=
  -- `Bool = true` means unambiguous hit; `false` means ambiguous across multiple imports!
  match globals.find? (fun g => modNameEq g.mod curMod && nameEq g.name x) with
  | some g => some (true, g)
  | none =>
      let hits := globals.filter (fun g => memMod g.mod impMods && nameEq g.name x)
      match hits with
      | [g] => some (true, g)
      | g :: _ :: _ => some (false, g)
      | [] => none

/-- Resolve a qualified global `m.x` visible from `(curMod, impMods)`. -/
def lookupGlobalQual (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (m : ModName) (x : Name) : Option GlobalInfo :=
  if modNameEq m curMod || memMod m impMods then
    globals.find? (fun g => modNameEq g.mod m && nameEq g.name x)
  else none

/-- Lookup a global body for shallow `eWhnf` unfolding (prefers exact module when qualified). -/
def lookupGlobalBody (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (m? : Option ModName) (x : Name) : Option ETm :=
  match m? with
  | some m => (lookupGlobalQual globals curMod impMods m x).bind (·.body?)
  | none =>
      match lookupGlobalUnqual globals curMod impMods x with
      | some (true, g) => g.body?
      | _ => none

/-- Shallow weak-head reduction on `ETm` for bidirectional elaboration and Miller unification. -/
def eWhnf (fuel : Nat) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) (lctx : List LocalEntry) (t : ETm) : ETm :=
  match fuel with
  | 0 => t
  | fuel + 1 =>
      let go := eWhnf fuel globals curMod impMods st lctx
      let t' := zonk 8 st t
      match t' with
      | .binOp .ann inner _ => go inner
      | .lvar idx =>
          match lctx[idx]? with
          | some le =>
              match le.val? with
              | some v => go (v.tshift 0 (idx + 1))
              | none => t'
          | none => t'
      | .leaf (.gvar m? nm) =>
          match lookupGlobalBody globals curMod impMods m? nm with
          | some b => go b
          | none => t'
      | .unOp .el inner =>
          match go inner with
          | .leaf (.cEmpty _) => .leaf .empty
          | .leaf (.cUnit _) => .leaf .unit
          | .leaf (.cBool _) => .leaf .bool
          | .leaf (.cNat _) => .leaf .nat
          | .leaf (.cS1 _) => .leaf .s1
          | .leaf (.cU _ j) => .leaf (.u j)
          | .binOp .cSum a b => .binOp .sum (.unOp .el a) (.unOp .el b)
          | .unOp .cList a => .unOp .list (.unOp .el a)
          | .unOp .cSusp a => .unOp .susp (.unOp .el a)
          | .unOp .cTrunc a => .unOp .trunc (.unOp .el a)
          | .cPi x a b => .pi .explicit x (.unOp .el a) (.unOp .el b)
          | .cSigma x a b => .sigma x (.unOp .el a) (.unOp .el b)
          | .cPathP i a a0 a1 => .pathP i (.unOp .el a) a0 a1
          | .cGlue φ a e b => .glue φ (.unOp .el a) e (.unOp .el b)
          | .unOp .lift a => go (.unOp .el a)
          | other => .unOp .el other
      | .binOp .app f u =>
          match go f with
          | .lam _ _ body => go (body.tsubst1 0 u)
          | f' => .binOp .app f' u
      | .unOp .fst p =>
          match go p with
          | .binOp .pair a _ => go a
          | p' => .unOp .fst p'
      | .unOp .snd p =>
          match go p with
          | .binOp .pair _ b => go b
          | p' => .unOp .snd p'
      | .papp p r =>
          match go p with
          | .plam _ body => go (body.dsubst1 0 r)
          | p' => .papp p' r
      | .boolRec x C sc u0 u1 =>
          match go sc with
          | .leaf .true => go u0
          | .leaf .false => go u1
          | sc' => .boolRec x C sc' u0 u1
      | .natRec x C z k r s sc =>
          match go sc with
          | .leaf .zero => go z
          | .unOp .succ n =>
              let ih := .natRec x C z k r s n
              go ((s.tsubst1 0 ih).tsubst1 0 n)
          | sc' => .natRec x C z k r s sc'
      | .sumRec x C a u0 b v sc =>
          match go sc with
          | .unOp .inl w => go (u0.tsubst1 0 w)
          | .unOp .inr w => go (v.tsubst1 0 w)
          | sc' => .sumRec x C a u0 b v sc'
      | .listRec x C z h t' r col sc =>
          match go sc with
          | .leaf .nil => go z
          | .binOp .cons hd tl =>
              let ih := .listRec x C z h t' r col tl
              go (((col.tsubst1 0 ih).tsubst1 0 tl).tsubst1 0 hd)
          | sc' => .listRec x C z h t' r col sc'
      | .s1Rec x C b i l sc =>
          match go sc with
          | .leaf .base => go b
          | .loop r => go (l.dsubst1 0 r)
          | sc' => .s1Rec x C b i l sc'
      | .merid a r =>
          match r with
          | .zero => .leaf .north
          | .one => .leaf .south
          | _ => .merid a r
      | .suspRec x C nT sT a i m sc =>
          match go sc with
          | .leaf .north => go nT
          | .leaf .south => go sT
          | .merid u r => go ((m.dsubst1 0 r).tsubst1 0 u)
          | sc' => .suspRec x C nT sT a i m sc'
      | .coeSusp i A r r' b =>
          if r == r' then go b
          else
            match go b with
            | .leaf .north => .leaf .north
            | .leaf .south => .leaf .south
            | .merid a s => go (.merid (.coe i A r r' a) s)
            | b' => .coeSusp i A r r' b'
      | .squash x y r =>
          match r with
          | .zero => go x
          | .one => go y
          | _ => .squash x y r
      | .truncRec x C a f sq sc =>
          match go sc with
          | .unOp .inTrunc u => go (f.tsubst1 0 u)
          | .squash x0 y0 r =>
              let rx := ETm.truncRec x C a f sq x0
              let ry := ETm.truncRec x C a f sq y0
              go (.papp (.binOp .app (.binOp .app (.binOp .app (.binOp .app sq x0) y0) rx) ry) r)
          | sc' => .truncRec x C a f sq sc'
      | .coeTrunc i A r r' b =>
          if r == r' then go b
          else
            match go b with
            | .unOp .inTrunc a => go (.unOp .inTrunc (.coe i A r r' a))
            | .squash x y s => go (.squash (.coeTrunc i A r r' x) (.coeTrunc i A r r' y) s)
            | b' => .coeTrunc i A r r' b'
      | other => other

/-! ## 2. General Recursive Tarski Code Reification (`reifyCode`) -/

/-- Apply `k` copies of `lift` to a universe code. -/
def applyLifts : Nat → ETm → ETm
  | 0, a => a
  | k + 1, a => .unOp .lift (applyLifts k a)

/-- Reify an `ETm` type expression into a level-`l` Tarski code (`U l`) when structurally possible.
    Handles all `F1`–`F4` type formers (`Empty`, `Unit`, `Bool`, `Nat`, `S1`, `U j` for `j < l`,
    `Sum`, `List`, `Pi`, `Sigma`, `PathP`, `Glue`, and `El a`). -/
def reifyCode (l : Nat) : ETm → Option ETm
  | .leaf .empty => some (.leaf (.cEmpty l))
  | .leaf .unit => some (.leaf (.cUnit l))
  | .leaf .bool => some (.leaf (.cBool l))
  | .leaf .nat => some (.leaf (.cNat l))
  | .leaf .s1 => some (.leaf (.cS1 l))
  | .leaf (.u j) => if j < l then some (.leaf (.cU l j)) else none
  | .unOp .el a => some a
  | .unOp .list A => do return .unOp .cList (← reifyCode l A)
  | .unOp .susp A => do return .unOp .cSusp (← reifyCode l A)
  | .unOp .trunc A => do return .unOp .cTrunc (← reifyCode l A)
  | .binOp .sum A B => do return .binOp .cSum (← reifyCode l A) (← reifyCode l B)
  | .pi _ x A B => do return .cPi x (← reifyCode l A) (← reifyCode l B)
  | .sigma x A B => do return .cSigma x (← reifyCode l A) (← reifyCode l B)
  | .pathP i A a0 a1 => do return .cPathP i (← reifyCode l A) a0 a1
  | .glue φ T e B => do return .cGlue φ (← reifyCode l T) e (← reifyCode l B)
  | _ => none

/-! ## 3. Miller Pattern Extraction & Scope-Safe Inversion -/

def findIdxNat (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if x == y then some 0 else (findIdxNat x ys).map (· + 1)

def allDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && allDistinctNat xs

/-- Strict Miller dimension-variable spine (rejects endpoints `0`/`1` and duplicates). -/
def extractDimPattern (ds : List EDim) : Option (List Nat) :=
  let rec go : List EDim → Option (List Nat)
    | [] => some []
    | .var i :: rest => (go rest).map (i :: ·)
    | _ => none
  match go ds with
  | some is => if allDistinctNat is then some is else none
  | none => none

/-- Strict Miller term-variable spine (rejects non-vars and duplicates). -/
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
  | .leaf l => some (.leaf l)
  | .lvar x =>
      if x < tDepth then some (.lvar x)
      else (findIdxNat (x - tDepth) tPat).map fun pos => .lvar (pos + tDepth)
  | .loop r => do return .loop (← invertDim dDepth dPat r)
  | .merid a r => do
      return .merid (← invertPattern dDepth tDepth dPat tPat a) (← invertDim dDepth dPat r)
  | .squash x y r => do
      return .squash (← invertPattern dDepth tDepth dPat tPat x)
        (← invertPattern dDepth tDepth dPat tPat y) (← invertDim dDepth dPat r)
  | .unOp op a => do return .unOp op (← invertPattern dDepth tDepth dPat tPat a)
  | .binOp op a b => do
      return .binOp op (← invertPattern dDepth tDepth dPat tPat a) (← invertPattern dDepth tDepth dPat tPat b)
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
  | .coeSusp i A r r' b => do
      return .coeSusp i (← invertPattern (dDepth + 1) tDepth dPat tPat A)
        (← invertDim dDepth dPat r) (← invertDim dDepth dPat r') (← invertPattern dDepth tDepth dPat tPat b)
  | .coeTrunc i A r r' b => do
      return .coeTrunc i (← invertPattern (dDepth + 1) tDepth dPat tPat A)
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
  | .suspRec x C nT sT a i m sc => do
      return .suspRec x (← invertPattern dDepth (tDepth + 1) dPat tPat C)
        (← invertPattern dDepth tDepth dPat tPat nT) (← invertPattern dDepth tDepth dPat tPat sT)
        a i (← invertPattern (dDepth + 1) (tDepth + 1) dPat tPat m) (← invertPattern dDepth tDepth dPat tPat sc)
  | .truncRec x C a f sq sc => do
      return .truncRec x (← invertPattern dDepth (tDepth + 1) dPat tPat C)
        a (← invertPattern dDepth (tDepth + 1) dPat tPat f)
        (← invertPattern dDepth tDepth dPat tPat sq) (← invertPattern dDepth tDepth dPat tPat sc)
  | .emeta id' ds' ts' => do
      return .emeta id' (← ds'.mapM (invertDim dDepth dPat))
        (← ts'.mapM (invertPattern dDepth tDepth dPat tPat))

/-! ## 4. Face-Monotonic Miller Pattern Unifier & Constraint Draining -/

/-- **Face-monotonic Miller pattern unifier:**
    - Rejects occurs-check violations (`metaScopeEscape`).
    - Freezes metavariables under strictly stronger faces (`faceMonotonic = false` via `entailsDec`).
    - Rejects term/dim scope escapes (`invertPattern = none`), recording `sawScopeEscape`.
    - Postpones non-pattern constraints and meta-free deep cubical mismatches (the verified
      `V1` kernel decides meta-free cubical conversion, preserving exact `KernelError` diagnostics). -/
def unify (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (lhs rhs : ETm) : Except V2ElabErr ElabState :=
  match fuel with
  | 0 => .ok { st with postponed := ⟨d, Φ, lctx, lhs, rhs⟩ :: st.postponed }
  | fuel + 1 =>
      let go := unify fuel mod decl sp globals curMod impMods
      let a := zonk 8 st lhs
      let b := zonk 8 st rhs
      if a == b then .ok st
      else
        match a, b with
        | .emeta id ds ts, t | t, .emeta id ds ts =>
            if t.occursMeta id then .error (.metaScopeEscape mod decl sp id)
            else
              match lookupMeta st id with
              | none => .error (.unsolvedMeta mod decl sp id)
              | some m =>
                  if !faceMonotonic d m.Φ ds Φ then
                    -- Face-strength safety: freeze `?m` and postpone (never leak face-local equation!)
                    .ok { st with postponed := ⟨d, Φ, lctx, a, b⟩ :: st.postponed, sawFaceBlock := true }
                  else
                    match extractDimPattern ds, extractTermPattern ts with
                    | some dPat, some tPat =>
                        match invertPattern 0 0 dPat tPat t with
                        | some sol => .ok (solveMetaEntry st id sol)
                        | none =>
                            -- Term or dimension binder scope escape!
                            .ok { st with postponed := ⟨d, Φ, lctx, a, b⟩ :: st.postponed, sawScopeEscape := true }
                    | _, _ =>
                        -- Non-pattern spine (endpoint `0`/`1` or duplicate var): postpone
                        .ok { st with postponed := ⟨d, Φ, lctx, a, b⟩ :: st.postponed }
        | _, _ =>
            let a' := eWhnf 16 globals curMod impMods st lctx a
            let b' := eWhnf 16 globals curMod impMods st lctx b
            if a' == b' then .ok st
            else
              match a', b' with
              | .emeta _ _ _, _ | _, .emeta _ _ _ => go d Φ lctx st a' b'
              | .unOp op1 x, .unOp op2 y =>
                  if op1 == op2 then go d Φ lctx st x y
                  else
                    match a', b' with
                    | .unOp .el (.emeta id ds ts), T | T, .unOp .el (.emeta id ds ts) =>
                        let lvl := match (lookupMeta st id).bind (·.ty?) with
                          | some (.leaf (.u l)) => l | _ => 0
                        match reifyCode lvl T with
                        | some code => go d Φ lctx st (.emeta id ds ts) code
                        | none => .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                    | _, _ => .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
              | .unOp .el (.emeta id ds ts), T | T, .unOp .el (.emeta id ds ts) =>
                  let lvl := match (lookupMeta st id).bind (·.ty?) with
                    | some (.leaf (.u l)) => l | _ => 0
                  match reifyCode lvl T with
                  | some code => go d Φ lctx st (.emeta id ds ts) code
                  | none => .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
              | .binOp op1 x1 y1, .binOp op2 x2 y2 =>
                  if op1 == op2 then do
                    let st1 ← go d Φ lctx st x1 x2
                    go d Φ lctx st1 y1 y2
                  else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
              | .pi _ x A1 B1, .pi _ _ A2 B2
              | .cPi x A1 B1, .cPi _ A2 B2
              | .sigma x A1 B1, .sigma _ A2 B2
              | .cSigma x A1 B1, .cSigma _ A2 B2
              | .lam x A1 B1, .lam _ A2 B2 => do
                  let st1 ← go d Φ lctx st A1 A2
                  go d Φ ({ name := x, ty := A1 } :: lctx) st1 B1 B2
              | .pathP _ A1 x1 y1, .pathP _ A2 x2 y2
              | .cPathP _ A1 x1 y1, .cPathP _ A2 x2 y2 => do
                  let lctxD := lctx.map fun le =>
                    { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
                  let st1 ← go (d + 1) (Φ.map (·.dshift 0 1)) lctxD st A1 A2
                  let st2 ← go d Φ lctx st1 x1 x2
                  go d Φ lctx st2 y1 y2
              | .plam _ x, .plam _ y =>
                  let lctxD := lctx.map fun le =>
                    { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
                  go (d + 1) (Φ.map (·.dshift 0 1)) lctxD st x y
              | .papp p1 r1, .papp p2 r2 =>
                  if r1 == r2 then go d Φ lctx st p1 p2
                  else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
              | .merid a1 r1, .merid a2 r2 =>
                  if r1 == r2 then go d Φ lctx st a1 a2
                  else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
              | .squash x1 y1 r1, .squash x2 y2 r2 =>
                  if r1 == r2 then do
                    let st1 ← go d Φ lctx st x1 x2
                    go d Φ lctx st1 y1 y2
                  else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
              | .coeSusp _ A1 r1 r1' b1, .coeSusp _ A2 r2 r2' b2 =>
                  if r1 == r2 && r1' == r2' then do
                    let lctxD := lctx.map fun le =>
                      { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
                    let st1 ← go (d + 1) (Φ.map (·.dshift 0 1)) lctxD st A1 A2
                    go d Φ lctx st1 b1 b2
                  else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
              | .coeTrunc _ A1 r1 r1' b1, .coeTrunc _ A2 r2 r2' b2 =>
                  if r1 == r2 && r1' == r2' then do
                    let lctxD := lctx.map fun le =>
                      { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
                    let st1 ← go (d + 1) (Φ.map (·.dshift 0 1)) lctxD st A1 A2
                    go d Φ lctx st1 b1 b2
                  else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
              | .glue φ1 T1 e1 B1, .glue φ2 T2 e2 B2
              | .cGlue φ1 T1 e1 B1, .cGlue φ2 T2 e2 B2 =>
                  if φ1 == φ2 then do
                    let st1 ← go d (φ1 :: Φ) lctx st T1 T2
                    let st2 ← go d (φ1 :: Φ) lctx st1 e1 e2
                    go d Φ lctx st2 B1 B2
                  else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
              | _, _ =>
                  -- Postpone deep cubical mismatches (if meta-free, verified V1 kernel checks conversion)
                  .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }

/-- Retry postponed unification constraints until a fixed point or fuel exhaustion. -/
def drainPostponed (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) : Except V2ElabErr ElabState :=
  match fuel with
  | 0 => .ok st
  | fuel + 1 =>
      if st.postponed.isEmpty then .ok st
      else do
        let queue := st.postponed.reverse
        let st0 := { st with postponed := [] }
        let st1 ← queue.foldlM
          (fun acc c => unify 32 mod decl sp globals curMod impMods c.d c.Φ c.lctx acc c.lhs c.rhs)
          st0
        if st1.postponed.length < queue.length then
          drainPostponed fuel mod decl sp globals curMod impMods st1
        else
          .ok st1

end Feijoa.Frontend.V2

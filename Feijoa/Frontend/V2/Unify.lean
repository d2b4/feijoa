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
5. The same-head rule (`M10.0u`, defect `D12`): when comparing two unfoldings gets stuck and
   both sides apply one transparent global, the arguments are unified pairwise instead, so
   `IsU ?op` against `IsU add` solves `?op := add` although `add zero x` reduces away.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Syntax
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

/-- Lookup full `GlobalInfo` (prefers exact module when qualified). -/
def lookupGlobalInfo (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (m? : Option ModName) (x : Name) : Option GlobalInfo :=
  match m? with
  | some m => lookupGlobalQual globals curMod impMods m x
  | none =>
      match lookupGlobalUnqual globals curMod impMods x with
      | some (true, g) => some g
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
      | .leaf (.gvar m? nm ls) =>
          match lookupGlobalInfo globals curMod impMods m? nm with
          | some g =>
              match g.body? with
              | some b =>
                  if ls.length == g.levelParams.length then
                    go (b.lsubst (g.levelParams.zip ls))
                  else t'
              | none => t'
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
          | .cId a a0 a1 => .id (.unOp .el a) a0 a1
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
          | .leaf (.natLit 0) => go z
          | .leaf (.natLit (m + 1)) =>
              let n : ETm := .leaf (.natLit m)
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
      | .idRec y p C A a0 d e =>
          match go e with
          | .idIn (.eq r s) _ =>
              if r == s then go d else .idRec y p C A a0 d (go e)
          | e' => .idRec y p C A a0 d e'
      | .coeId i A a0 a1 r r' b =>
          if r == r' then go b
          else .coeId i A a0 a1 r r' b
      | other => other

/-! ## 2. Universe-Level Unification, Lightweight Type Synthesis & Tarski Code Reification -/

/-- Check strict universe inequality `j < l` using constant-offset matching and verified `Lvl.ltDec`. -/
def elvlLt (lparams : List Name) (j l : ELvl) : Bool :=
  if (ELvl.strictDiff? j l).isSome then true
  else
    match j.toCoreLvl? lparams, l.toCoreLvl? lparams with
    | some cj, some cl => Lvl.ltDec cj cl
    | _, _ => false

/-- Check semantic level equivalence on meta-free `ELvl`s via verified `Lvl.eqDec`. -/
def elvlEqv (lparams : List Name) (a b : ELvl) : Bool :=
  if a.norm == b.norm then true
  else
    match a.toCoreLvl? lparams, b.toCoreLvl? lparams with
    | some ca, some cb => Lvl.eqDec ca cb
    | _, _ => false

/-- Unify two universe level expressions, delegating meta-free checks to verified `Lvl.eqDec`
    and postponing ambiguous `max` constraints without silent guessing. -/
def unifyLvl (fuel : Nat) (lparams : List Name) (st : ElabState) (lhs rhs : ELvl) : ElabState :=
  match fuel with
  | 0 => { st with postponedLvls := (lhs, rhs) :: st.postponedLvls }
  | fuel + 1 =>
      let a := zonkLvl 8 st lhs
      let b := zonkLvl 8 st rhs
      if a == b then st
      else if !a.hasAnyMeta && !b.hasAnyMeta then
        if elvlEqv lparams a b then st
        else { st with postponedLvls := (a, b) :: st.postponedLvls }
      else
        match a, b with
        | .lmeta id, l | l, .lmeta id =>
            if !l.occursMeta id then
              solveLvlMeta st id l
            else if st.reifiedBaseLvls.contains id then
              match l with
              | .lmax (.lmeta id') other =>
                  if id' == id && !other.occursMeta id then solveLvlMeta st id other
                  else { st with postponedLvls := (a, b) :: st.postponedLvls }
              | .lmax other (.lmeta id') =>
                  if id' == id && !other.occursMeta id then solveLvlMeta st id other
                  else { st with postponedLvls := (a, b) :: st.postponedLvls }
              | _ => { st with postponedLvls := (a, b) :: st.postponedLvls }
            else
              { st with postponedLvls := (a, b) :: st.postponedLvls }
        | .succ a1, .succ b1 => unifyLvl fuel lparams st a1 b1
        | .lmax x y, .zero | .zero, .lmax x y =>
            let st1 := unifyLvl fuel lparams st x .zero
            unifyLvl fuel lparams st1 y .zero
        | _, _ => { st with postponedLvls := (a, b) :: st.postponedLvls }

/-- Default any still-unsolved level metavariables that were lower-bounded ONLY by reifying
    a ground base type (`Empty`/`Unit`/`Bool`/`Nat`/`S1`) to level `0`. Unconstrained phantom
    level metas are NEVER defaulted and fail strictly with `UNSOLVED_LEVEL_META`. -/
def defaultReifiedBaseLvls (st : ElabState) : ElabState :=
  st.reifiedBaseLvls.foldl (fun acc id =>
    match lookupLvlMeta acc id with
    | some none => solveLvlMeta acc id .zero
    | _ => acc) st

/-- Lightweight fuel-bounded type synthesis for `ETm` used to propagate universe levels
    when solving code metavariables (`?A : U ?u := t`) and reifying compound types. -/
def inferETmType? (fuel : Nat) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) (lctx : List LocalEntry) (t : ETm) : Option ETm :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let go := inferETmType? fuel globals curMod impMods st
      let whnf := eWhnf 16 globals curMod impMods st
      match zonk 8 st t with
      | .lvar idx => (lctx[idx]?).map fun le => le.ty.tshift 0 (idx + 1)
      | .leaf (.gvar m? nm ls) =>
          (lookupGlobalInfo globals curMod impMods m? nm).map fun g =>
            g.ty.lsubst (g.levelParams.zip ls)
      | .leaf (.cEmpty l) | .leaf (.cUnit l) | .leaf (.cBool l)
      | .leaf (.cNat l) | .leaf (.cS1 l) | .leaf (.cU l _) => some (.leaf (.u l))
      | .binOp .ann _ A => some A
      | .unOp .lift a =>
          match (go lctx a).map (whnf lctx) with
          | some (.leaf (.u l)) => some (.leaf (.u (.succ l)))
          | _ => none
      | .unOp .cList a | .unOp .cSusp a | .unOp .cTrunc a => go lctx a
      | .binOp .cSum a b =>
          match (go lctx a).map (whnf lctx), (go lctx b).map (whnf lctx) with
          | some (.leaf (.u la)), some (.leaf (.u lb)) => some (.leaf (.u (ELvl.mkLMax la lb)))
          | _, _ => none
      | .cPi x a b | .cSigma x a b =>
          match (go lctx a).map (whnf lctx) with
          | some (.leaf (.u la)) =>
              let lctx' := { name := x, ty := .unOp .el a } :: lctx
              match (go lctx' b).map (whnf lctx') with
              | some (.leaf (.u lb)) => some (.leaf (.u (ELvl.mkLMax la lb)))
              | _ => none
          | _ => none
      | .cPathP _ a _ _ =>
          let lctxD := lctx.map fun le =>
            { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
          go lctxD a
      | .cId a _ _ => go lctx a
      | .cGlue _ _ _ b => go lctx b
      | .binOp .app f u =>
          match (go lctx f).map (whnf lctx) with
          | some (.pi _ _ _ B) => some (B.tsubst1 0 u)
          | _ => none
      | .unOp .fst p =>
          match (go lctx p).map (whnf lctx) with
          | some (.sigma _ A _) => some A
          | _ => none
      | .unOp .snd p =>
          match (go lctx p).map (whnf lctx) with
          | some (.sigma _ _ B) => some (B.tsubst1 0 (.unOp .fst p))
          | _ => none
      | .papp p r =>
          match (go lctx p).map (whnf lctx) with
          | some (.pathP _ A _ _) => some (A.dsubst1 0 r)
          | _ => none
      | .emptyRec _ C sc | .boolRec _ C sc _ _ | .natRec _ C _ _ _ _ sc
      | .sumRec _ C _ _ _ _ sc | .listRec _ C _ _ _ _ _ sc | .s1Rec _ C _ _ _ sc
      | .suspRec _ C _ _ _ _ _ sc | .truncRec _ C _ _ _ sc =>
          some (C.tsubst1 0 sc)
      | .idRec _ _ C _ _ _ e =>
          match (go lctx e).map (whnf lctx) with
          | some (.id _ _ a1) => some ((C.tsubst1 0 e).tsubst1 0 a1)
          | _ => none
      | .coe _ A _ r' _ | .com _ A _ r' _ _ _ _ => some (A.dsubst1 0 r')
      | .coeSusp _ A _ r' _ => some (.unOp .susp (A.dsubst1 0 r'))
      | .coeTrunc _ A _ r' _ => some (.unOp .trunc (A.dsubst1 0 r'))
      | .coeId _ A a0 a1 _ r' _ =>
          some (.id (A.dsubst1 0 r') (a0.dsubst1 0 r') (a1.dsubst1 0 r'))
      | .hcom A _ _ _ _ _ _ | .fhcom A _ _ _ _ _ _ => some A
      | .unglue _ _ B _ => some B
      | .glueTm φ T e _ B _ => some (.glue φ T e B)
      | .lam x A b => (go ({ name := x, ty := A } :: lctx) b).map (.pi .explicit x A)
      | .plam i b =>
          let lctxD := lctx.map fun le =>
            { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
          (go lctxD b).map fun B => .pathP i B (b.dsubst1 0 .zero) (b.dsubst1 0 .one)
      | .leaf .tt => some (.leaf .unit)
      | .leaf .true | .leaf .false => some (.leaf .bool)
      | .leaf .zero | .leaf (.natLit _) | .unOp .succ _ => some (.leaf .nat)
      | .leaf .base | .loop _ => some (.leaf .s1)
      | .emeta id ds ts => ((lookupMeta st id).bind (·.ty?)).map (·.instSpine ds ts)
      | _ => none

/-- Pick a fresh `_w<k>` binder name for a wildcard lambda `fun _ => ...` that avoids every
    name in `lctx`, `globals`, and `extraAvoid` (guaranteeing capture-free elaboration
    passing `Validate.lamWild` and `V1` `Resolve.lookupLocal`). -/
def pickFreshWildName (lctx : List LocalEntry) (globals : List GlobalInfo)
    (extraAvoid : List Name := []) : Name :=
  pickFreshAvoiding freshWildName
    (lctx.map (·.name) ++ globals.map (·.name) ++ extraAvoid) lctx.length

/-- Pick the first name `mk k`, starting at the local context depth, that no local, global or
    `extraAvoid` name uses. Generated binders (`_ih<k>`, `_m<k>`) are `V1`-only, so a collision
    with an author's name would capture it (defect `D4`, 2026-11-26 review; Issues #21, #29). -/
def pickFreshGenName (mk : Nat → Name) (lctx : List LocalEntry) (globals : List GlobalInfo)
    (extraAvoid : List Name := []) : Name :=
  pickFreshAvoiding mk
    (lctx.map (·.name) ++ globals.map (·.name) ++ extraAvoid) lctx.length

/-- `pickFreshGenName` never collides with any local, global, or extra-avoided name for any
    injective generator `mk` (strictly `[propext, Quot.sound]`, Issues #21 & #29 item 4). -/
theorem pickFreshGenName_fresh (mk : Nat → Name) (hInj : ∀ a b, mk a = mk b → a = b)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (extraAvoid : List Name) :
    let nm := pickFreshGenName mk lctx globals extraAvoid
    (∀ le ∈ lctx, le.name ≠ nm) ∧
    (∀ g ∈ globals, g.name ≠ nm) ∧
    nm ∉ extraAvoid := by
  have hNot := pickFreshAvoiding_not_mem mk hInj
    (lctx.map (·.name) ++ globals.map (·.name) ++ extraAvoid) lctx.length
  refine ⟨?_, ?_, ?_⟩
  · intro le hle heq
    apply hNot
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨le, hle, heq⟩))
  · intro g hg heq
    apply hNot
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, heq⟩))
  · intro hmem
    apply hNot
    exact List.mem_append_right _ hmem

/-- `pickFreshWildName` never collides with any local, global, or extra-avoided name, and is
    never `wildcardName` (strictly `[propext, Quot.sound]`, Issues #21 & #29 item 4). -/
theorem pickFreshWildName_fresh (lctx : List LocalEntry) (globals : List GlobalInfo)
    (extraAvoid : List Name) :
    let nm := pickFreshWildName lctx globals extraAvoid
    (∀ le ∈ lctx, le.name ≠ nm) ∧
    (∀ g ∈ globals, g.name ≠ nm) ∧
    nm ∉ extraAvoid ∧
    nm ≠ wildcardName := by
  have hG := pickFreshGenName_fresh freshWildName (fun _ _ => freshWildName_injective) lctx globals extraAvoid
  refine ⟨hG.1, hG.2.1, hG.2.2, ?_⟩
  exact pickFreshAvoiding_ne_wildcard freshWildName freshWildName_ne_wildcard _ _

/-- Apply `k` copies of `lift` to a universe code. -/
def applyLifts : Nat → ETm → ETm
  | 0, a => a
  | k + 1, a => .unOp .lift (applyLifts k a)

/-- Reify an `ETm` type expression into a level-`l` Tarski code (`U l`) when structurally possible.
    Handles all `F1`–`F5b` type formers (`Empty`, `Unit`, `Bool`, `Nat`, `S1`, `U j` for `j < l`,
    `Sum`, `List`, `Susp`, `Trunc`, `Pi`, `Sigma`, `PathP`, `Glue`, and `El a`). When `l` is an
    unsolved level meta and `T = U j`, solves `l := succ j`; when reifying a ground base type at
    an unsolved level meta `id`, records `id` in `reifiedBaseLvls`. -/
def reifyCode (lparams : List Name) (st : ElabState) (l : ELvl) : ETm → Option (ElabState × ETm)
  | .leaf .empty =>
      let l' := zonkLvl 8 st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      some (st1, .leaf (.cEmpty l'))
  | .leaf .unit =>
      let l' := zonkLvl 8 st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      some (st1, .leaf (.cUnit l'))
  | .leaf .bool =>
      let l' := zonkLvl 8 st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      some (st1, .leaf (.cBool l'))
  | .leaf .nat =>
      let l' := zonkLvl 8 st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      some (st1, .leaf (.cNat l'))
  | .leaf .s1 =>
      let l' := zonkLvl 8 st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      some (st1, .leaf (.cS1 l'))
  | .leaf (.u j) =>
      let l' := zonkLvl 8 st l
      let j' := zonkLvl 8 st j
      if elvlLt lparams j' l' then some (st, .leaf (.cU l' j'))
      else
        match l' with
        | .lmeta id =>
            if !j'.occursMeta id then
              let lSol := ELvl.succ j'
              some (solveLvlMeta st id lSol, .leaf (.cU lSol j'))
            else none
        | _ => none
  | .unOp .el a => some (st, a)
  | .unOp .list A => do
      let (st1, a) ← reifyCode lparams st l A
      some (st1, .unOp .cList a)
  | .unOp .susp A => do
      let (st1, a) ← reifyCode lparams st l A
      some (st1, .unOp .cSusp a)
  | .unOp .trunc A => do
      let (st1, a) ← reifyCode lparams st l A
      some (st1, .unOp .cTrunc a)
  | .binOp .sum A B => do
      let (st1, a) ← reifyCode lparams st l A
      let (st2, b) ← reifyCode lparams st1 l B
      some (st2, .binOp .cSum a b)
  | .pi _ x A B => do
      let (st1, a) ← reifyCode lparams st l A
      let (st2, b) ← reifyCode lparams st1 l B
      some (st2, .cPi x a b)
  | .sigma x A B => do
      let (st1, a) ← reifyCode lparams st l A
      let (st2, b) ← reifyCode lparams st1 l B
      some (st2, .cSigma x a b)
  | .pathP i A a0 a1 => do
      let (st1, a) ← reifyCode lparams st l A
      some (st1, .cPathP i a a0 a1)
  | .id A a0 a1 => do
      let (st1, a) ← reifyCode lparams st l A
      some (st1, .cId a a0 a1)
  | .glue φ T e B => do
      let (st1, t) ← reifyCode lparams st l T
      let (st2, b) ← reifyCode lparams st1 l B
      some (st2, .cGlue φ t e b)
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
  | .id A a0 a1 => do
      return .id (← invertPattern dDepth tDepth dPat tPat A)
        (← invertPattern dDepth tDepth dPat tPat a0) (← invertPattern dDepth tDepth dPat tPat a1)
  | .cId a a0 a1 => do
      return .cId (← invertPattern dDepth tDepth dPat tPat a)
        (← invertPattern dDepth tDepth dPat tPat a0) (← invertPattern dDepth tDepth dPat tPat a1)
  | .idIn φ p => do
      return .idIn (← invertCof dDepth dPat φ) (← invertPattern dDepth tDepth dPat tPat p)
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
  | .coeId i A a0 a1 r r' b => do
      return .coeId i (← invertPattern (dDepth + 1) tDepth dPat tPat A)
        (← invertPattern (dDepth + 1) tDepth dPat tPat a0)
        (← invertPattern (dDepth + 1) tDepth dPat tPat a1)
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
  | .idRec y p C A a0 d e => do
      return .idRec y p (← invertPattern dDepth (tDepth + 2) dPat tPat C)
        (← invertPattern dDepth tDepth dPat tPat A) (← invertPattern dDepth tDepth dPat tPat a0)
        (← invertPattern dDepth tDepth dPat tPat d) (← invertPattern dDepth tDepth dPat tPat e)
  | .emeta id' ds' ts' => do
      return .emeta id' (← ds'.mapM (invertDim dDepth dPat))
        (← ts'.mapM (invertPattern dDepth tDepth dPat tPat))

/-! ## 3b. Same-Head Argument Rule (`M10.0u`, defect `D12`) -/

/-- Split an application spine `f u₁ … uₙ` into its head and its arguments. -/
def eAppSpine : ETm → List ETm → ETm × List ETm
  | .binOp .app f u, acc => eAppSpine f (u :: acc)
  | t, acc => (t, acc)

/-- Whether two written global references name the same declaration. Both are resolved under the
    module-visibility rules first, so `M.f` and `f` agree when `f` resolves to `M.f`; references
    that do not resolve are compared as written, as before. -/
def sameGlobalRef (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (m1 : Option ModName) (n1 : Name) (m2 : Option ModName) (n2 : Name) : Bool :=
  (m1 == m2 && nameEq n1 n2) ||
    match lookupGlobalInfo globals curMod impMods m1 n1,
          lookupGlobalInfo globals curMod impMods m2 n2 with
    | some g1, some g2 => modNameEq g1.mod g2.mod && nameEq g1.name g2.name
    | _, _ => false

/-- The transparent global (one with a body `eWhnf` would unfold) that a head names, with the
    level arguments written at it. -/
def transparentHead? (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName) :
    ETm → Option (GlobalInfo × List ELvl)
  | .leaf (.gvar m? nm ls) =>
      match lookupGlobalInfo globals curMod impMods m? nm with
      | some g => if g.body?.isSome then some (g, ls) else none
      | none => none
  | _ => none

/-- **Same-head rule.** When `a` and `b`, looking through a shared `El`, apply the same
    transparent global to the same non-zero number of arguments, unify the level arguments and
    then the arguments pairwise with `go`. The resulting state is returned only when it postpones
    no new term or level constraint; otherwise `none`. `unify` calls this only after comparing the
    unfoldings postponed a new constraint or failed, and keeps that result when this returns `none`. -/
def unifySameHeadArgs? (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName)
    (impMods : List ModName) (go : ElabState → ETm → ETm → Except V2ElabErr ElabState)
    (st : ElabState) (a b : ETm) : Option ElabState :=
  let (a0, b0) := match a, b with
    | .unOp .el x, .unOp .el y => (x, y)
    | _, _ => (a, b)
  let (h1, as1) := eAppSpine a0 []
  let (h2, as2) := eAppSpine b0 []
  match transparentHead? globals curMod impMods h1, transparentHead? globals curMod impMods h2 with
  | some (g1, ls1), some (g2, ls2) =>
      if modNameEq g1.mod g2.mod && nameEq g1.name g2.name && ls1.length == ls2.length
          && as1.length == as2.length && !as1.isEmpty then
        let st0 := (ls1.zip ls2).foldl (fun acc (x, y) => unifyLvl 16 lparams acc x y) st
        -- Stops at the first pair that fails, with that error (as the manual accumulator did).
        let r := (as1.zip as2).foldlM (fun s (xy : ETm × ETm) => go s xy.1 xy.2) st0
        match r with
        | .ok s =>
            if s.postponed.length == st.postponed.length
                && s.postponedLvls.length == st.postponedLvls.length then some s else none
        | .error _ => none
      else none
  | _, _ => none

/-! ## 4. Face-Monotonic Miller Pattern Unifier & Constraint Draining -/

/-- **Face-monotonic Miller pattern unifier:**
    - Rejects occurs-check violations (`metaScopeEscape`).
    - Freezes metavariables under strictly stronger faces (`faceMonotonic = false` via `entailsDec`).
    - Rejects term/dim scope escapes (`invertPattern = none`), recording `sawScopeEscape`.
    - Postpones non-pattern constraints and meta-free deep cubical mismatches (the verified
      `V1` kernel decides meta-free cubical conversion, preserving exact `KernelError` diagnostics).
    - Same-head rule (`unifySameHeadArgs?`): if comparing the unfoldings postpones a new constraint
      or fails, at least one side contains a term or level metavariable, and both apply the same
      transparent global (resolved, so `M.f` and `f` agree), the arguments are unified pairwise
      and that result is kept when it postpones nothing new. Like any first-order rule it picks
      one solution when the global is not injective; the kernel checks whatever is chosen.
      `retries` bounds how deeply a retry may itself retry (`sameHeadRetries`). -/
def unifyWith (fuel retries : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (lhs rhs : ETm) : Except V2ElabErr ElabState :=
  match fuel with
  | 0 => .ok { st with postponed := ⟨d, Φ, lctx, lhs, rhs⟩ :: st.postponed }
  | fuel + 1 =>
      let go := unifyWith fuel retries mod decl sp lparams globals curMod impMods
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
                        | some sol =>
                            let st1 := solveMetaEntry st id sol
                            match m.ty? with
                            | some mTy =>
                                let mTyInst := zonk 8 st1 (mTy.instSpine ds ts)
                                if mTyInst.hasAnyLvlMeta then
                                  match inferETmType? 16 globals curMod impMods st1 lctx t with
                                  | some tTy =>
                                      match eWhnf 16 globals curMod impMods st1 lctx mTyInst,
                                            eWhnf 16 globals curMod impMods st1 lctx tTy with
                                      | .leaf (.u l1), .leaf (.u l2) =>
                                          .ok (unifyLvl 16 lparams st1 l1 l2)
                                      | _, _ => .ok st1
                                  | none => .ok st1
                                else .ok st1
                            | none => .ok st1
                        | none =>
                            -- Term or dimension binder scope escape!
                            .ok { st with postponed := ⟨d, Φ, lctx, a, b⟩ :: st.postponed, sawScopeEscape := true }
                    | _, _ =>
                        -- Non-pattern spine (endpoint `0`/`1` or duplicate var): postpone
                        .ok { st with postponed := ⟨d, Φ, lctx, a, b⟩ :: st.postponed }
        | _, _ =>
            -- Compare the unfoldings first, exactly as before `M10.0u`.
            let unfolded : Except V2ElabErr ElabState :=
              let a' := eWhnf 16 globals curMod impMods st lctx a
              let b' := eWhnf 16 globals curMod impMods st lctx b
              if a' == b' then .ok st
              else
                match a', b' with
                | .emeta _ _ _, _ | _, .emeta _ _ _ => go d Φ lctx st a' b'
                -- A literal against `succ` (`M10.0n`): peel one `succ` only when the other side has
                -- a metavariable to solve; a meta-free problem is left to the kernel.
                | .leaf (.natLit (m + 1)), .unOp .succ y | .unOp .succ y, .leaf (.natLit (m + 1)) =>
                    if y.hasAnyMeta || y.hasAnyLvlMeta then go d Φ lctx st (.leaf (.natLit m)) y
                    else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                | .leaf l1, .leaf l2 =>
                    match l1, l2 with
                    | .zero, .natLit 0 | .natLit 0, .zero => .ok st
                    | .u u1, .u u2
                    | .cEmpty u1, .cEmpty u2 | .cUnit u1, .cUnit u2 | .cBool u1, .cBool u2
                    | .cNat u1, .cNat u2 | .cS1 u1, .cS1 u2 =>
                        .ok (unifyLvl 16 lparams st u1 u2)
                    | .cU u1 j1, .cU u2 j2 =>
                        let st1 := unifyLvl 16 lparams st u1 u2
                        .ok (unifyLvl 16 lparams st1 j1 j2)
                    | .gvar m1 n1 ls1, .gvar m2 n2 ls2 =>
                        if sameGlobalRef globals curMod impMods m1 n1 m2 n2 && ls1.length == ls2.length then
                          .ok ((ls1.zip ls2).foldl (fun acc (x, y) => unifyLvl 16 lparams acc x y) st)
                        else
                          .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                    | _, _ =>
                        .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                | .unOp op1 x, .unOp op2 y =>
                    if op1 == op2 then go d Φ lctx st x y
                    else
                      match a', b' with
                      | .unOp .el (.emeta id ds ts), T | T, .unOp .el (.emeta id ds ts) =>
                          let lvl := match (lookupMeta st id).bind (·.ty?) with
                            | some mTy =>
                                match eWhnf 16 globals curMod impMods st lctx (mTy.instSpine ds ts) with
                                | .leaf (.u l) => l | _ => .zero
                            | none => .zero
                          match reifyCode lparams st lvl T with
                          | some (st1, code) => go d Φ lctx st1 (.emeta id ds ts) code
                          | none => .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                      | _, _ => .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                | .unOp .el (.emeta id ds ts), T | T, .unOp .el (.emeta id ds ts) =>
                    let lvl := match (lookupMeta st id).bind (·.ty?) with
                      | some mTy =>
                          match eWhnf 16 globals curMod impMods st lctx (mTy.instSpine ds ts) with
                          | .leaf (.u l) => l | _ => .zero
                      | none => .zero
                    match reifyCode lparams st lvl T with
                    | some (st1, code) => go d Φ lctx st1 (.emeta id ds ts) code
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
                | .id A1 x1 y1, .id A2 x2 y2
                | .cId A1 x1 y1, .cId A2 x2 y2 => do
                    let st1 ← go d Φ lctx st A1 A2
                    let st2 ← go d Φ lctx st1 x1 x2
                    go d Φ lctx st2 y1 y2
                | .idIn φ1 p1, .idIn φ2 p2 =>
                    if φ1 == φ2 then go d Φ lctx st p1 p2
                    else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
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
                | .coeId _ A1 x1 y1 r1 r1' b1, .coeId _ A2 x2 y2 r2 r2' b2 =>
                    if r1 == r2 && r1' == r2' then do
                      let lctxD := lctx.map fun le =>
                        { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
                      let st1 ← go (d + 1) (Φ.map (·.dshift 0 1)) lctxD st A1 A2
                      let st2 ← go (d + 1) (Φ.map (·.dshift 0 1)) lctxD st1 x1 x2
                      let st3 ← go (d + 1) (Φ.map (·.dshift 0 1)) lctxD st2 y1 y2
                      go d Φ lctx st3 b1 b2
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
            -- Same-head rule (`M10.0u`, defect `D12`): when comparing the unfoldings postponed a new
            -- constraint or failed, and both sides apply one transparent global, try the arguments.
            -- Unfolding first keeps every comparison that already succeeded unchanged; trying the
            -- arguments first was measured to reject programs the unfoldings accept (research log).
            -- A retry compares again what the unfolding compared, so it is skipped when there is
            -- nothing to solve (no metavariable on either side: the kernel decides meta-free
            -- conversion), and a retry may itself retry only `retries` deep. Without these, `k`
            -- nested transparent wrappers cost `2^k` calls (PR #1 review, `FeijoaTests/V2.lean` §47i).
            -- The cheap tests come first and the metavariable scans last, inside one `&&` chain:
            -- compiled Lean evaluates a `let` eagerly, so a `let`-bound scan ran on every
            -- comparison, including every one that succeeded (PR #1 review).
            let gotStuck : Bool :=
              match unfolded with
              | .ok s => s.postponed.length != st.postponed.length
                  || s.postponedLvls.length != st.postponedLvls.length
              | .error _ => true
            if retries > 0 && gotStuck
                && (a.hasAnyMeta || b.hasAnyMeta || a.hasAnyLvlMeta || b.hasAnyLvlMeta) then
              let retry := unifyWith fuel (retries - 1) mod decl sp lparams globals curMod impMods d Φ lctx
              match unifySameHeadArgs? lparams globals curMod impMods retry st a b with
              | some s => .ok s
              | none => unfolded
            else unfolded

/-- How deeply a same-head retry may itself retry. A retry re-unifies arguments that comparing the
    unfoldings already compared, so `k` nested transparent wrappers cost `O(k ^ (sameHeadRetries + 1))`
    calls instead of `2 ^ k`. The `M10.0u` tests need one level; two leave room for a structure
    passed to a wrapper. -/
def sameHeadRetries : Nat := 2

/-- The unifier with the default bound on same-head retries (`unifyWith`). -/
def unify (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (lhs rhs : ETm) : Except V2ElabErr ElabState :=
  unifyWith fuel sameHeadRetries mod decl sp lparams globals curMod impMods d Φ lctx st lhs rhs

/-- Retry postponed term and universe-level unification constraints until a fixed point or fuel exhaustion. -/
def drainPostponed (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) : Except V2ElabErr ElabState :=
  match fuel with
  | 0 => .ok st
  | fuel + 1 =>
      if st.postponed.isEmpty && st.postponedLvls.isEmpty then .ok st
      else do
        let solvedBefore := countSolvedMetas st
        let lvlSolvedBefore := countSolvedLvlMetas st
        let queue := st.postponed.reverse
        let lvlQueue := st.postponedLvls.reverse
        let st0 := { st with postponed := [], postponedLvls := [] }
        let stL := lvlQueue.foldl (fun acc (a, b) => unifyLvl 16 lparams acc a b) st0
        let st1 ← queue.foldlM
          (fun acc c => unify 32 mod decl sp lparams globals curMod impMods c.d c.Φ c.lctx acc c.lhs c.rhs)
          stL
        let madeProgress :=
          countSolvedMetas st1 > solvedBefore ||
          countSolvedLvlMetas st1 > lvlSolvedBefore ||
          st1.postponed.length < queue.length ||
          st1.postponedLvls.length < lvlQueue.length
        if madeProgress then
          drainPostponed fuel mod decl sp lparams globals curMod impMods st1
        else
          .ok st1

end Feijoa.Frontend.V2

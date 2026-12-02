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
  match globals.find? (fun g => nameEq g.name x && modNameEq g.mod curMod) with
  | some g => some (true, g)
  | none =>
      let hits := globals.filter (fun g => nameEq g.name x && memMod g.mod impMods)
      match hits with
      | [g] => some (true, g)
      | g :: _ :: _ => some (false, g)
      | [] => none

/-- Resolve an unqualified global name under `V2` import controls (`Phase 11.4`):
    current module first, then imported modules that expose `x` via `impSpecs`.
    Returns `(true, g)` on a unique hit (deduplicated by defining module),
    `(false, g)` when 2+ distinct modules expose `x`, or `none` when hidden/absent. -/
def lookupGlobalUnqualSpecs (globals : List GlobalInfo) (curMod : ModName)
    (impSpecs : List V2ImportSpec) (x : Name) : Option (Bool × GlobalInfo) :=
  match globals.find? (fun g => nameEq g.name x && modNameEq g.mod curMod) with
  | some g => some (true, g)
  | none =>
      let rec go (found? : Option GlobalInfo) : List GlobalInfo → Option (Bool × GlobalInfo)
        | [] => found?.map (fun g => (true, g))
        | g :: rest =>
            if nameEq g.name x && allowsImportName impSpecs g.mod x then
              match found? with
              | none => go (some g) rest
              | some g0 =>
                  if modNameEq g.mod g0.mod then go (some g0) rest
                  else some (false, g0)
            else go found? rest
      go none globals

/-- Resolve a qualified global `m.x` visible from `(curMod, impMods)` (source-name visibility). -/
def lookupGlobalQual (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (m : ModName) (x : Name) : Option GlobalInfo :=
  if modNameEq m curMod || memMod m impMods then
    globals.find? (fun g => nameEq g.name x && modNameEq g.mod m)
  else none

/-- Look up an already-resolved global `m.x` among all loaded modules, regardless of whether `m`
    is directly imported by the current module (`Issue #50`). Visibility is enforced when
    resolving source names (`lookupGlobalUnqual` / `lookupGlobalQual`), not when unfolding
    signatures imported from transitive dependencies. -/
def lookupGlobalLoaded (globals : List GlobalInfo) (m : ModName) (x : Name) : Option GlobalInfo :=
  globals.find? (fun g => nameEq g.name x && modNameEq g.mod m)

/-- Lookup full `GlobalInfo` for an `ETm` global reference: an already-qualified `some m` resolves
    against all loaded globals; an unqualified `none` resolves under `(curMod, impMods)`. -/
def lookupGlobalInfo (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (m? : Option ModName) (x : Name) : Option GlobalInfo :=
  match m? with
  | some m => lookupGlobalLoaded globals m x
  | none =>
      match lookupGlobalUnqual globals curMod impMods x with
      | some (true, g) => some g
      | _ => none

mutual
  /-- Qualify every unqualified `.gvar none nm ls` inside an `ETm` using `(curMod, impMods)` so
      stored `GlobalInfo` signatures/bodies remain context-independent in downstream modules
      (`Issue #50`). -/
  def qualifyGlobalRefsList (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName) :
      List ETm → List ETm
    | [] => []
    | t :: ts =>
        qualifyGlobalRefs globals curMod impMods t ::
          qualifyGlobalRefsList globals curMod impMods ts

  def qualifyGlobalRefs (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName) :
      ETm → ETm
    | .leaf (.gvar none nm ls) =>
        match lookupGlobalUnqual globals curMod impMods nm with
        | some (true, g) => .leaf (.gvar (some g.mod) g.name ls)
        | _ => .leaf (.gvar none nm ls)
    | .leaf k => .leaf k
    | .unOp op a => .unOp op (qualifyGlobalRefs globals curMod impMods a)
    | .binOp op a b =>
        .binOp op (qualifyGlobalRefs globals curMod impMods a)
          (qualifyGlobalRefs globals curMod impMods b)
    | .lvar idx => .lvar idx
    | .loop r => .loop r
    | .merid a r => .merid (qualifyGlobalRefs globals curMod impMods a) r
    | .squash x y r =>
        .squash (qualifyGlobalRefs globals curMod impMods x)
          (qualifyGlobalRefs globals curMod impMods y) r
    | .pi mode x A B =>
        .pi mode x (qualifyGlobalRefs globals curMod impMods A)
          (qualifyGlobalRefs globals curMod impMods B)
    | .sigma x A B =>
        .sigma x (qualifyGlobalRefs globals curMod impMods A)
          (qualifyGlobalRefs globals curMod impMods B)
    | .pathP i A a0 a1 =>
        .pathP i (qualifyGlobalRefs globals curMod impMods A)
          (qualifyGlobalRefs globals curMod impMods a0)
          (qualifyGlobalRefs globals curMod impMods a1)
    | .cPi x a b =>
        .cPi x (qualifyGlobalRefs globals curMod impMods a)
          (qualifyGlobalRefs globals curMod impMods b)
    | .cSigma x a b =>
        .cSigma x (qualifyGlobalRefs globals curMod impMods a)
          (qualifyGlobalRefs globals curMod impMods b)
    | .cPathP i a a0 a1 =>
        .cPathP i (qualifyGlobalRefs globals curMod impMods a)
          (qualifyGlobalRefs globals curMod impMods a0)
          (qualifyGlobalRefs globals curMod impMods a1)
    | .id A a0 a1 =>
        .id (qualifyGlobalRefs globals curMod impMods A)
          (qualifyGlobalRefs globals curMod impMods a0)
          (qualifyGlobalRefs globals curMod impMods a1)
    | .cId a a0 a1 =>
        .cId (qualifyGlobalRefs globals curMod impMods a)
          (qualifyGlobalRefs globals curMod impMods a0)
          (qualifyGlobalRefs globals curMod impMods a1)
    | .idIn φ p => .idIn φ (qualifyGlobalRefs globals curMod impMods p)
    | .quot A x y R =>
        .quot (qualifyGlobalRefs globals curMod impMods A) x y
          (qualifyGlobalRefs globals curMod impMods R)
    | .cQuot a x y r =>
        .cQuot (qualifyGlobalRefs globals curMod impMods a) x y
          (qualifyGlobalRefs globals curMod impMods r)
    | .quotEq a0 a1 rel r =>
        .quotEq (qualifyGlobalRefs globals curMod impMods a0)
          (qualifyGlobalRefs globals curMod impMods a1)
          (qualifyGlobalRefs globals curMod impMods rel) r
    | .quotTrunc x y p q r s =>
        .quotTrunc (qualifyGlobalRefs globals curMod impMods x)
          (qualifyGlobalRefs globals curMod impMods y)
          (qualifyGlobalRefs globals curMod impMods p)
          (qualifyGlobalRefs globals curMod impMods q) r s
    | .pushout A B C f g =>
        .pushout (qualifyGlobalRefs globals curMod impMods A)
          (qualifyGlobalRefs globals curMod impMods B)
          (qualifyGlobalRefs globals curMod impMods C)
          (qualifyGlobalRefs globals curMod impMods f)
          (qualifyGlobalRefs globals curMod impMods g)
    | .cPushout a b c f g =>
        .cPushout (qualifyGlobalRefs globals curMod impMods a)
          (qualifyGlobalRefs globals curMod impMods b)
          (qualifyGlobalRefs globals curMod impMods c)
          (qualifyGlobalRefs globals curMod impMods f)
          (qualifyGlobalRefs globals curMod impMods g)
    | .glueP f g c r =>
        .glueP (qualifyGlobalRefs globals curMod impMods f)
          (qualifyGlobalRefs globals curMod impMods g)
          (qualifyGlobalRefs globals curMod impMods c) r
    | .lam x A body =>
        .lam x (qualifyGlobalRefs globals curMod impMods A)
          (qualifyGlobalRefs globals curMod impMods body)
    | .plam i body => .plam i (qualifyGlobalRefs globals curMod impMods body)
    | .papp p r => .papp (qualifyGlobalRefs globals curMod impMods p) r
    | .split φ t ψ u =>
        .split φ (qualifyGlobalRefs globals curMod impMods t)
          ψ (qualifyGlobalRefs globals curMod impMods u)
    | .glue φ T e B =>
        .glue φ (qualifyGlobalRefs globals curMod impMods T)
          (qualifyGlobalRefs globals curMod impMods e)
          (qualifyGlobalRefs globals curMod impMods B)
    | .cGlue φ t e b =>
        .cGlue φ (qualifyGlobalRefs globals curMod impMods t)
          (qualifyGlobalRefs globals curMod impMods e)
          (qualifyGlobalRefs globals curMod impMods b)
    | .glueTm φ T e t B a =>
        .glueTm φ (qualifyGlobalRefs globals curMod impMods T)
          (qualifyGlobalRefs globals curMod impMods e)
          (qualifyGlobalRefs globals curMod impMods t)
          (qualifyGlobalRefs globals curMod impMods B)
          (qualifyGlobalRefs globals curMod impMods a)
    | .unglue φ e B g =>
        .unglue φ (qualifyGlobalRefs globals curMod impMods e)
          (qualifyGlobalRefs globals curMod impMods B)
          (qualifyGlobalRefs globals curMod impMods g)
    | .com i A r r' φ j t b =>
        .com i (qualifyGlobalRefs globals curMod impMods A) r r' φ j
          (qualifyGlobalRefs globals curMod impMods t)
          (qualifyGlobalRefs globals curMod impMods b)
    | .fhcom A r r' φ j t b =>
        .fhcom (qualifyGlobalRefs globals curMod impMods A) r r' φ j
          (qualifyGlobalRefs globals curMod impMods t)
          (qualifyGlobalRefs globals curMod impMods b)
    | .coe i A r r' b =>
        .coe i (qualifyGlobalRefs globals curMod impMods A) r r'
          (qualifyGlobalRefs globals curMod impMods b)
    | .coeSusp i A r r' b =>
        .coeSusp i (qualifyGlobalRefs globals curMod impMods A) r r'
          (qualifyGlobalRefs globals curMod impMods b)
    | .coeTrunc i A r r' b =>
        .coeTrunc i (qualifyGlobalRefs globals curMod impMods A) r r'
          (qualifyGlobalRefs globals curMod impMods b)
    | .coeId i A a0 a1 r r' b =>
        .coeId i (qualifyGlobalRefs globals curMod impMods A)
          (qualifyGlobalRefs globals curMod impMods a0)
          (qualifyGlobalRefs globals curMod impMods a1) r r'
          (qualifyGlobalRefs globals curMod impMods b)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (qualifyGlobalRefs globals curMod impMods A) x y
          (qualifyGlobalRefs globals curMod impMods R) r r'
          (qualifyGlobalRefs globals curMod impMods b)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (qualifyGlobalRefs globals curMod impMods A)
          (qualifyGlobalRefs globals curMod impMods B)
          (qualifyGlobalRefs globals curMod impMods C)
          (qualifyGlobalRefs globals curMod impMods f)
          (qualifyGlobalRefs globals curMod impMods g) r r'
          (qualifyGlobalRefs globals curMod impMods b)
    | .hcom A r r' φ j t b =>
        .hcom (qualifyGlobalRefs globals curMod impMods A) r r' φ j
          (qualifyGlobalRefs globals curMod impMods t)
          (qualifyGlobalRefs globals curMod impMods b)
    | .emptyRec x C t =>
        .emptyRec x (qualifyGlobalRefs globals curMod impMods C)
          (qualifyGlobalRefs globals curMod impMods t)
    | .boolRec x C t u0 u1 =>
        .boolRec x (qualifyGlobalRefs globals curMod impMods C)
          (qualifyGlobalRefs globals curMod impMods t)
          (qualifyGlobalRefs globals curMod impMods u0)
          (qualifyGlobalRefs globals curMod impMods u1)
    | .natRec x C z k r s t =>
        .natRec x (qualifyGlobalRefs globals curMod impMods C)
          (qualifyGlobalRefs globals curMod impMods z) k r
          (qualifyGlobalRefs globals curMod impMods s)
          (qualifyGlobalRefs globals curMod impMods t)
    | .sumRec x C a u b v t =>
        .sumRec x (qualifyGlobalRefs globals curMod impMods C)
          a (qualifyGlobalRefs globals curMod impMods u)
          b (qualifyGlobalRefs globals curMod impMods v)
          (qualifyGlobalRefs globals curMod impMods t)
    | .listRec x C z h t r c xs =>
        .listRec x (qualifyGlobalRefs globals curMod impMods C)
          (qualifyGlobalRefs globals curMod impMods z) h t r
          (qualifyGlobalRefs globals curMod impMods c)
          (qualifyGlobalRefs globals curMod impMods xs)
    | .s1Rec x C b i l sc =>
        .s1Rec x (qualifyGlobalRefs globals curMod impMods C)
          (qualifyGlobalRefs globals curMod impMods b) i
          (qualifyGlobalRefs globals curMod impMods l)
          (qualifyGlobalRefs globals curMod impMods sc)
    | .suspRec x C nT sT a i m sc =>
        .suspRec x (qualifyGlobalRefs globals curMod impMods C)
          (qualifyGlobalRefs globals curMod impMods nT)
          (qualifyGlobalRefs globals curMod impMods sT) a i
          (qualifyGlobalRefs globals curMod impMods m)
          (qualifyGlobalRefs globals curMod impMods sc)
    | .truncRec x C a f sq sc =>
        .truncRec x (qualifyGlobalRefs globals curMod impMods C)
          a (qualifyGlobalRefs globals curMod impMods f)
          (qualifyGlobalRefs globals curMod impMods sq)
          (qualifyGlobalRefs globals curMod impMods sc)
    | .idRec y p C A a0 d e =>
        .idRec y p (qualifyGlobalRefs globals curMod impMods C)
          (qualifyGlobalRefs globals curMod impMods A)
          (qualifyGlobalRefs globals curMod impMods a0)
          (qualifyGlobalRefs globals curMod impMods d)
          (qualifyGlobalRefs globals curMod impMods e)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (qualifyGlobalRefs globals curMod impMods C)
          a (qualifyGlobalRefs globals curMod impMods f)
          (qualifyGlobalRefs globals curMod impMods eq)
          (qualifyGlobalRefs globals curMod impMods tr)
          (qualifyGlobalRefs globals curMod impMods sc)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x (qualifyGlobalRefs globals curMod impMods M)
          a (qualifyGlobalRefs globals curMod impMods fl)
          b (qualifyGlobalRefs globals curMod impMods fr)
          cp i (qualifyGlobalRefs globals curMod impMods fg)
          (qualifyGlobalRefs globals curMod impMods sc)
    | .emeta id ds ts =>
        .emeta id ds (qualifyGlobalRefsList globals curMod impMods ts)
end

mutual
  /-- Structural pass for `unfoldHiddenGlobals`: invokes `unfoldOne` only when a qualified
      global reference points to a module not directly visible from `(curMod, impMods)`, so
      fuel is spent only on unfolding hidden aliases, never on AST depth (`AGENTS.md` #8). -/
  def unfoldHiddenGlobalsList (unfoldOne : ModName → Name → List ELvl → BudgetRes ETm) :
      List ETm → BudgetRes (List ETm)
    | [] => .ok []
    | t :: ts =>
        (unfoldHiddenGlobalsStep unfoldOne t).bind fun t' =>
        (unfoldHiddenGlobalsList unfoldOne ts).map fun ts' => t' :: ts'

  def unfoldHiddenGlobalsStep (unfoldOne : ModName → Name → List ELvl → BudgetRes ETm) :
      ETm → BudgetRes ETm
    | .leaf (.gvar (some m) nm ls) => unfoldOne m nm ls
    | .leaf k => .ok (.leaf k)
    | .unOp op a => (unfoldHiddenGlobalsStep unfoldOne a).map (.unOp op)
    | .binOp op a b =>
        (unfoldHiddenGlobalsStep unfoldOne a).bind fun a' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.binOp op a')
    | .lvar idx => .ok (.lvar idx)
    | .loop r => .ok (.loop r)
    | .merid a r => (unfoldHiddenGlobalsStep unfoldOne a).map (fun a' => .merid a' r)
    | .squash x y r =>
        (unfoldHiddenGlobalsStep unfoldOne x).bind fun x' =>
        (unfoldHiddenGlobalsStep unfoldOne y).map (fun y' => .squash x' y' r)
    | .pi mode x A B =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne B).map (.pi mode x A')
    | .sigma x A B =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne B).map (.sigma x A')
    | .pathP i A a0 a1 =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne a0).bind fun a0' =>
        (unfoldHiddenGlobalsStep unfoldOne a1).map (.pathP i A' a0')
    | .cPi x a b =>
        (unfoldHiddenGlobalsStep unfoldOne a).bind fun a' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.cPi x a')
    | .cSigma x a b =>
        (unfoldHiddenGlobalsStep unfoldOne a).bind fun a' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.cSigma x a')
    | .cPathP i a a0 a1 =>
        (unfoldHiddenGlobalsStep unfoldOne a).bind fun a' =>
        (unfoldHiddenGlobalsStep unfoldOne a0).bind fun a0' =>
        (unfoldHiddenGlobalsStep unfoldOne a1).map (.cPathP i a' a0')
    | .id A a0 a1 =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne a0).bind fun a0' =>
        (unfoldHiddenGlobalsStep unfoldOne a1).map (.id A' a0')
    | .cId a a0 a1 =>
        (unfoldHiddenGlobalsStep unfoldOne a).bind fun a' =>
        (unfoldHiddenGlobalsStep unfoldOne a0).bind fun a0' =>
        (unfoldHiddenGlobalsStep unfoldOne a1).map (.cId a' a0')
    | .idIn φ p => (unfoldHiddenGlobalsStep unfoldOne p).map (.idIn φ)
    | .quot A x y R =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne R).map (.quot A' x y)
    | .cQuot a x y r =>
        (unfoldHiddenGlobalsStep unfoldOne a).bind fun a' =>
        (unfoldHiddenGlobalsStep unfoldOne r).map (.cQuot a' x y)
    | .quotEq a0 a1 rel r =>
        (unfoldHiddenGlobalsStep unfoldOne a0).bind fun a0' =>
        (unfoldHiddenGlobalsStep unfoldOne a1).bind fun a1' =>
        (unfoldHiddenGlobalsStep unfoldOne rel).map (fun rel' => .quotEq a0' a1' rel' r)
    | .quotTrunc x y p q r s =>
        (unfoldHiddenGlobalsStep unfoldOne x).bind fun x' =>
        (unfoldHiddenGlobalsStep unfoldOne y).bind fun y' =>
        (unfoldHiddenGlobalsStep unfoldOne p).bind fun p' =>
        (unfoldHiddenGlobalsStep unfoldOne q).map (fun q' => .quotTrunc x' y' p' q' r s)
    | .pushout A B C f g =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne B).bind fun B' =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne f).bind fun f' =>
        (unfoldHiddenGlobalsStep unfoldOne g).map (.pushout A' B' C' f')
    | .cPushout a b c f g =>
        (unfoldHiddenGlobalsStep unfoldOne a).bind fun a' =>
        (unfoldHiddenGlobalsStep unfoldOne b).bind fun b' =>
        (unfoldHiddenGlobalsStep unfoldOne c).bind fun c' =>
        (unfoldHiddenGlobalsStep unfoldOne f).bind fun f' =>
        (unfoldHiddenGlobalsStep unfoldOne g).map (.cPushout a' b' c' f')
    | .glueP f g c r =>
        (unfoldHiddenGlobalsStep unfoldOne f).bind fun f' =>
        (unfoldHiddenGlobalsStep unfoldOne g).bind fun g' =>
        (unfoldHiddenGlobalsStep unfoldOne c).map (fun c' => .glueP f' g' c' r)
    | .lam x A body =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne body).map (.lam x A')
    | .plam i body => (unfoldHiddenGlobalsStep unfoldOne body).map (.plam i)
    | .papp p r => (unfoldHiddenGlobalsStep unfoldOne p).map (fun p' => .papp p' r)
    | .split φ t ψ u =>
        (unfoldHiddenGlobalsStep unfoldOne t).bind fun t' =>
        (unfoldHiddenGlobalsStep unfoldOne u).map (.split φ t' ψ)
    | .glue φ T e B =>
        (unfoldHiddenGlobalsStep unfoldOne T).bind fun T' =>
        (unfoldHiddenGlobalsStep unfoldOne e).bind fun e' =>
        (unfoldHiddenGlobalsStep unfoldOne B).map (.glue φ T' e')
    | .cGlue φ t e b =>
        (unfoldHiddenGlobalsStep unfoldOne t).bind fun t' =>
        (unfoldHiddenGlobalsStep unfoldOne e).bind fun e' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.cGlue φ t' e')
    | .glueTm φ T e t B a =>
        (unfoldHiddenGlobalsStep unfoldOne T).bind fun T' =>
        (unfoldHiddenGlobalsStep unfoldOne e).bind fun e' =>
        (unfoldHiddenGlobalsStep unfoldOne t).bind fun t' =>
        (unfoldHiddenGlobalsStep unfoldOne B).bind fun B' =>
        (unfoldHiddenGlobalsStep unfoldOne a).map (.glueTm φ T' e' t' B')
    | .unglue φ e B g =>
        (unfoldHiddenGlobalsStep unfoldOne e).bind fun e' =>
        (unfoldHiddenGlobalsStep unfoldOne B).bind fun B' =>
        (unfoldHiddenGlobalsStep unfoldOne g).map (.unglue φ e' B')
    | .com i A r r' φ j t b =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne t).bind fun t' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.com i A' r r' φ j t')
    | .fhcom A r r' φ j t b =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne t).bind fun t' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.fhcom A' r r' φ j t')
    | .coe i A r r' b =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.coe i A' r r')
    | .coeSusp i A r r' b =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.coeSusp i A' r r')
    | .coeTrunc i A r r' b =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.coeTrunc i A' r r')
    | .coeId i A a0 a1 r r' b =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne a0).bind fun a0' =>
        (unfoldHiddenGlobalsStep unfoldOne a1).bind fun a1' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.coeId i A' a0' a1' r r')
    | .coeQuot i A x y R r r' b =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne R).bind fun R' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.coeQuot i A' x y R' r r')
    | .coePushout i A B C f g r r' b =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne B).bind fun B' =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne f).bind fun f' =>
        (unfoldHiddenGlobalsStep unfoldOne g).bind fun g' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.coePushout i A' B' C' f' g' r r')
    | .hcom A r r' φ j t b =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne t).bind fun t' =>
        (unfoldHiddenGlobalsStep unfoldOne b).map (.hcom A' r r' φ j t')
    | .emptyRec x C t =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne t).map (.emptyRec x C')
    | .boolRec x C t u0 u1 =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne t).bind fun t' =>
        (unfoldHiddenGlobalsStep unfoldOne u0).bind fun u0' =>
        (unfoldHiddenGlobalsStep unfoldOne u1).map (.boolRec x C' t' u0')
    | .natRec x C z k r s t =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne z).bind fun z' =>
        (unfoldHiddenGlobalsStep unfoldOne s).bind fun s' =>
        (unfoldHiddenGlobalsStep unfoldOne t).map (.natRec x C' z' k r s')
    | .sumRec x C a u b v t =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne u).bind fun u' =>
        (unfoldHiddenGlobalsStep unfoldOne v).bind fun v' =>
        (unfoldHiddenGlobalsStep unfoldOne t).map (.sumRec x C' a u' b v')
    | .listRec x C z h t r c xs =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne z).bind fun z' =>
        (unfoldHiddenGlobalsStep unfoldOne c).bind fun c' =>
        (unfoldHiddenGlobalsStep unfoldOne xs).map (.listRec x C' z' h t r c')
    | .s1Rec x C b i l sc =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne b).bind fun b' =>
        (unfoldHiddenGlobalsStep unfoldOne l).bind fun l' =>
        (unfoldHiddenGlobalsStep unfoldOne sc).map (.s1Rec x C' b' i l')
    | .suspRec x C nT sT a i m sc =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne nT).bind fun nT' =>
        (unfoldHiddenGlobalsStep unfoldOne sT).bind fun sT' =>
        (unfoldHiddenGlobalsStep unfoldOne m).bind fun m' =>
        (unfoldHiddenGlobalsStep unfoldOne sc).map (.suspRec x C' nT' sT' a i m')
    | .truncRec x C a f sq sc =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne f).bind fun f' =>
        (unfoldHiddenGlobalsStep unfoldOne sq).bind fun sq' =>
        (unfoldHiddenGlobalsStep unfoldOne sc).map (.truncRec x C' a f' sq')
    | .idRec y p C A a0 d e =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne A).bind fun A' =>
        (unfoldHiddenGlobalsStep unfoldOne a0).bind fun a0' =>
        (unfoldHiddenGlobalsStep unfoldOne d).bind fun d' =>
        (unfoldHiddenGlobalsStep unfoldOne e).map (.idRec y p C' A' a0' d')
    | .quotRec x C a f eq tr sc =>
        (unfoldHiddenGlobalsStep unfoldOne C).bind fun C' =>
        (unfoldHiddenGlobalsStep unfoldOne f).bind fun f' =>
        (unfoldHiddenGlobalsStep unfoldOne eq).bind fun eq' =>
        (unfoldHiddenGlobalsStep unfoldOne tr).bind fun tr' =>
        (unfoldHiddenGlobalsStep unfoldOne sc).map (.quotRec x C' a f' eq' tr')
    | .pushoutRec x M a fl b fr cp i fg sc =>
        (unfoldHiddenGlobalsStep unfoldOne M).bind fun M' =>
        (unfoldHiddenGlobalsStep unfoldOne fl).bind fun fl' =>
        (unfoldHiddenGlobalsStep unfoldOne fr).bind fun fr' =>
        (unfoldHiddenGlobalsStep unfoldOne fg).bind fun fg' =>
        (unfoldHiddenGlobalsStep unfoldOne sc).map (.pushoutRec x M' a fl' b fr' cp i fg')
    | .emeta id ds ts =>
        (unfoldHiddenGlobalsList unfoldOne ts).map (.emeta id ds)
end

/-- Unfold any elaborator-synthesized transparent global reference whose owning module is not
    directly imported by `curMod`, so emitted canonical `V1` only references visible modules
    (`Issue #50`). Visible references and non-transparent globals are left untouched. -/
def unfoldHiddenGlobals (fuel : Nat) (globals : List GlobalInfo) (curMod : ModName)
    (impMods : List ModName) (t : ETm) : BudgetRes ETm :=
  unfoldHiddenGlobalsStep
    (fun m nm ls =>
      if modNameEq m curMod || memMod m impMods then
        .ok (.leaf (.gvar (some m) nm ls))
      else
        match lookupGlobalLoaded globals m nm with
        | some g =>
            match g.body? with
            | some b =>
                if ls.length == g.levelParams.length then
                  match fuel with
                  | 0 => .outOfFuel
                  | fuel' + 1 =>
                      unfoldHiddenGlobals fuel' globals curMod impMods
                        (b.lsubst (g.levelParams.zip ls))
                else .ok (.leaf (.gvar (some m) nm ls))
            | none => .ok (.leaf (.gvar (some m) nm ls))
        | none => .ok (.leaf (.gvar (some m) nm ls)))
    t

/-- Shallow weak-head reduction on `ETm` for bidirectional elaboration and Miller unification.
    Returns `.outOfFuel` when the reduction budget `fuel` runs out instead of returning an
    unreduced term (`Issue #21`). -/
def eWhnf (fuel : Nat) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) (lctx : List LocalEntry) (t : ETm) : BudgetRes ETm :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
      let go := eWhnf fuel globals curMod impMods st lctx
      (zonk (fuel + 1) st t).bind fun t' =>
      match t' with
      | .binOp .ann inner _ => go inner
      | .lvar idx =>
          match lctx[idx]? with
          | some le =>
              match le.val? with
              | some v => go (v.tshift 0 (idx + 1))
              | none => .ok t'
          | none => .ok t'
      | .leaf (.gvar m? nm ls) =>
          match lookupGlobalInfo globals curMod impMods m? nm with
          | some g =>
              match g.body? with
              | some b =>
                  if ls.length == g.levelParams.length then
                    go (b.lsubst (g.levelParams.zip ls))
                  else .ok t'
              | none => .ok t'
          | none => .ok t'
      | .unOp .el inner =>
          (go inner).bind fun
            | .leaf (.cEmpty _) => .ok (.leaf .empty)
            | .leaf (.cUnit _) => .ok (.leaf .unit)
            | .leaf (.cBool _) => .ok (.leaf .bool)
            | .leaf (.cNat _) => .ok (.leaf .nat)
            | .leaf (.cS1 _) => .ok (.leaf .s1)
            | .leaf (.cU _ j) => .ok (.leaf (.u j))
            | .binOp .cSum a b => .ok (.binOp .sum (.unOp .el a) (.unOp .el b))
            | .unOp .cList a => .ok (.unOp .list (.unOp .el a))
            | .unOp .cSusp a => .ok (.unOp .susp (.unOp .el a))
            | .unOp .cTrunc a => .ok (.unOp .trunc (.unOp .el a))
            | .cPi x a b => .ok (.pi .explicit x (.unOp .el a) (.unOp .el b))
            | .cSigma x a b => .ok (.sigma x (.unOp .el a) (.unOp .el b))
            | .cPathP i a a0 a1 => .ok (.pathP i (.unOp .el a) a0 a1)
            | .cId a a0 a1 => .ok (.id (.unOp .el a) a0 a1)
            | .cQuot a x y r => .ok (.quot (.unOp .el a) x y (.unOp .el r))
            | .cPushout a b c f g => .ok (.pushout (.unOp .el a) (.unOp .el b) (.unOp .el c) f g)
            | .cGlue φ a e b => .ok (.glue φ (.unOp .el a) e (.unOp .el b))
            | .unOp .lift a => go (.unOp .el a)
            | other => .ok (.unOp .el other)
      | .binOp .app f u =>
          (go f).bind fun
            | .lam _ _ body => go (body.tsubst1 0 u)
            | f' => .ok (.binOp .app f' u)
      | .unOp .fst p =>
          (go p).bind fun
            | .binOp .pair a _ => go a
            | p' => .ok (.unOp .fst p')
      | .unOp .snd p =>
          (go p).bind fun
            | .binOp .pair _ b => go b
            | p' => .ok (.unOp .snd p')
      | .papp p r =>
          (go p).bind fun
            | .plam _ body => go (body.dsubst1 0 r)
            | p' => .ok (.papp p' r)
      | .boolRec x C sc u0 u1 =>
          (go sc).bind fun
            | .leaf .true => go u0
            | .leaf .false => go u1
            | sc' => .ok (.boolRec x C sc' u0 u1)
      | .natRec x C z k r s sc =>
          (go sc).bind fun
            | .leaf .zero => go z
            | .unOp .succ n =>
                let ih : ETm := .natRec x C z k r s n
                go (s.tsubst2 n ih)
            | .leaf (.natLit 0) => go z
            | .leaf (.natLit (m + 1)) =>
                let n : ETm := .leaf (.natLit m)
                let ih : ETm := .natRec x C z k r s n
                go (s.tsubst2 n ih)
            | sc' => .ok (.natRec x C z k r s sc')
      | .sumRec x C a u0 b v sc =>
          (go sc).bind fun
            | .unOp .inl w => go (u0.tsubst1 0 w)
            | .unOp .inr w => go (v.tsubst1 0 w)
            | sc' => .ok (.sumRec x C a u0 b v sc')
      | .listRec x C z h t' r col sc =>
          (go sc).bind fun
            | .leaf .nil => go z
            | .binOp .cons hd tl =>
                let ih : ETm := .listRec x C z h t' r col tl
                go (((col.tsubst1 0 (ih.tshift 0 2)).tsubst1 0 (tl.tshift 0 1)).tsubst1 0 hd)
            | sc' => .ok (.listRec x C z h t' r col sc')
      | .s1Rec x C b i l sc =>
          (go sc).bind fun
            | .leaf .base => go b
            | .loop r => go (l.dsubst1 0 r)
            | sc' => .ok (.s1Rec x C b i l sc')
      | .merid a r =>
          match r with
          | .zero => .ok (.leaf .north)
          | .one => .ok (.leaf .south)
          | _ => .ok (.merid a r)
      | .suspRec x C nT sT a i m sc =>
          (go sc).bind fun
            | .leaf .north => go nT
            | .leaf .south => go sT
            | .merid u r => go ((m.dsubst1 0 r).tsubst1 0 u)
            | sc' => .ok (.suspRec x C nT sT a i m sc')
      | .coeSusp i A r r' b =>
          if r == r' then go b
          else
            (go b).bind fun
              | .leaf .north => .ok (.leaf .north)
              | .leaf .south => .ok (.leaf .south)
              | .merid a s => go (.merid (.coe i A r r' a) s)
              | b' => .ok (.coeSusp i A r r' b')
      | .squash x y r =>
          match r with
          | .zero => go x
          | .one => go y
          | _ => .ok (.squash x y r)
      | .truncRec x C a f sq sc =>
          (go sc).bind fun
            | .unOp .inTrunc u => go (f.tsubst1 0 u)
            | .squash x0 y0 r =>
                let rx := ETm.truncRec x C a f sq x0
                let ry := ETm.truncRec x C a f sq y0
                go (.papp (.binOp .app (.binOp .app (.binOp .app (.binOp .app sq x0) y0) rx) ry) r)
            | sc' => .ok (.truncRec x C a f sq sc')
      | .coeTrunc i A r r' b =>
          if r == r' then go b
          else
            (go b).bind fun
              | .unOp .inTrunc a => go (.unOp .inTrunc (.coe i A r r' a))
              | .squash x y s => go (.squash (.coeTrunc i A r r' x) (.coeTrunc i A r r' y) s)
              | b' => .ok (.coeTrunc i A r r' b')
      | .idRec y p C A a0 d e =>
          (go e).bind fun e' =>
            match e' with
            | .idIn (.eq r s) _ =>
                if r == s then go d else .ok (.idRec y p C A a0 d e')
            | _ => .ok (.idRec y p C A a0 d e')
      | .coeId i A a0 a1 r r' b =>
          if r == r' then go b
          else .ok (.coeId i A a0 a1 r r' b)
      | .quotEq a0 a1 rel r =>
          match r with
          | .zero => go (.unOp .quotIn a0)
          | .one => go (.unOp .quotIn a1)
          | _ => .ok (.quotEq a0 a1 rel r)
      | .quotTrunc x y p q r s =>
          match r with
          | .zero => go (.papp p s)
          | .one => go (.papp q s)
          | _ =>
              match s with
              | .zero => go x
              | .one => go y
              | _ => .ok (.quotTrunc x y p q r s)
      | .quotRec x C a f eq tr sc =>
          (go sc).bind fun
            | .unOp .quotIn u => go (f.tsubst1 0 u)
            | .quotEq a0 a1 rel r =>
                go (.papp (.binOp .app (.binOp .app (.binOp .app eq a0) a1) rel) r)
            | .quotTrunc x0 y0 p0 q0 r s =>
                let rx := ETm.quotRec x C a f eq tr x0
                let ry := ETm.quotRec x C a f eq tr y0
                let rp := ETm.plam ['_', 'j']
                  (.quotRec x (C.dshift 0 1) a (f.dshift 0 1) (eq.dshift 0 1) (tr.dshift 0 1)
                    (.papp (p0.dshift 0 1) (.var 0)))
                let rq := ETm.plam ['_', 'j']
                  (.quotRec x (C.dshift 0 1) a (f.dshift 0 1) (eq.dshift 0 1) (tr.dshift 0 1)
                    (.papp (q0.dshift 0 1) (.var 0)))
                go (.papp (.papp
                  (.binOp .app (.binOp .app (.binOp .app (.binOp .app
                    (.binOp .app (.binOp .app (.binOp .app (.binOp .app tr x0) y0) p0) q0)
                    rx) ry) rp) rq) r) s)
            | sc' => .ok (.quotRec x C a f eq tr sc')
      | .coeQuot i A x y R r r' b =>
          if r == r' then go b
          else
            (go b).bind fun
              | .unOp .quotIn a => go (.unOp .quotIn (.coe i A r r' a))
              | .quotEq a0 a1 rel s =>
                  let a0L := ETm.coe i (A.dshift 1 1) (r.shift 0 1) (.var 0) (a0.dshift 0 1)
                  let a1L := ETm.coe i (A.dshift 1 1) (r.shift 0 1) (.var 0) (a1.dshift 0 1)
                  let rLine := R.tsubst2 a0L a1L
                  go (.quotEq (.coe i A r r' a0) (.coe i A r r' a1) (.coe i rLine r r' rel) s)
              | .quotTrunc x0 y0 p0 q0 s1 s2 =>
                  let x' := ETm.coeQuot i A x y R r r' x0
                  let y' := ETm.coeQuot i A x y R r r' y0
                  let p' := ETm.plam ['_', 'j']
                    (.coeQuot i (A.dshift 1 1) x y (R.dshift 1 1) (r.shift 0 1) (r'.shift 0 1)
                      (.papp (p0.dshift 0 1) (.var 0)))
                  let q' := ETm.plam ['_', 'j']
                    (.coeQuot i (A.dshift 1 1) x y (R.dshift 1 1) (r.shift 0 1) (r'.shift 0 1)
                      (.papp (q0.dshift 0 1) (.var 0)))
                  go (.quotTrunc x' y' p' q' s1 s2)
              | b' => .ok (.coeQuot i A x y R r r' b')
      | .glueP f g c r =>
          match r with
          | .zero => go (.unOp .inlP (.binOp .app f c))
          | .one => go (.unOp .inrP (.binOp .app g c))
          | _ => .ok (.glueP f g c r)
      | .pushoutRec x M a fl b fr cp i fg sc =>
          (go sc).bind fun
            | .unOp .inlP u => go (fl.tsubst1 0 u)
            | .unOp .inrP v => go (fr.tsubst1 0 v)
            | .glueP _ _ w r => go ((fg.dsubst1 0 r).tsubst1 0 w)
            | sc' => .ok (.pushoutRec x M a fl b fr cp i fg sc')
      | .coePushout i A B C f g r r' b =>
          if r == r' then go b
          else
            (go b).bind fun
              | .unOp .inlP a => go (.unOp .inlP (.coe i A r r' a))
              | .unOp .inrP b' => go (.unOp .inrP (.coe i B r r' b'))
              | b' => .ok (.coePushout i A B C f g r r' b')
      | other => .ok other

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
    and postponing ambiguous `max` constraints without silent guessing. Reports `.outOfFuel`
    if `fuel` is exhausted (`Issue #21`). -/
def unifyLvl (fuel : Nat) (lparams : List Name) (st : ElabState) (lhs rhs : ELvl) :
    BudgetRes ElabState :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 => do
      let a ← zonkLvl (fuel + 1) st lhs
      let b ← zonkLvl (fuel + 1) st rhs
      if a == b then .ok st
      else if !a.hasAnyMeta && !b.hasAnyMeta then
        if elvlEqv lparams a b then .ok st
        else .ok { st with postponedLvls := (a, b) :: st.postponedLvls }
      else
        match a, b with
        | .lmeta id, l | l, .lmeta id =>
            if !l.occursMeta id then
              .ok (solveLvlMeta st id l)
            else if st.reifiedBaseLvls.contains id then
              match l with
              | .lmax (.lmeta id') other =>
                  if id' == id && !other.occursMeta id then .ok (solveLvlMeta st id other)
                  else .ok { st with postponedLvls := (a, b) :: st.postponedLvls }
              | .lmax other (.lmeta id') =>
                  if id' == id && !other.occursMeta id then .ok (solveLvlMeta st id other)
                  else .ok { st with postponedLvls := (a, b) :: st.postponedLvls }
              | _ => .ok { st with postponedLvls := (a, b) :: st.postponedLvls }
            else
              .ok { st with postponedLvls := (a, b) :: st.postponedLvls }
        | .succ a1, .succ b1 => unifyLvl fuel lparams st a1 b1
        | .lmax x y, .zero | .zero, .lmax x y => do
            let st1 ← unifyLvl fuel lparams st x .zero
            unifyLvl fuel lparams st1 y .zero
        | _, _ => .ok { st with postponedLvls := (a, b) :: st.postponedLvls }

/-- Default any still-unsolved level metavariables that were lower-bounded ONLY by reifying
    a ground base type (`Empty`/`Unit`/`Bool`/`Nat`/`S1`) to level `0`. Unconstrained phantom
    level metas are NEVER defaulted and fail strictly with `UNSOLVED_LEVEL_META`. -/
def defaultReifiedBaseLvls (st : ElabState) : ElabState :=
  st.reifiedBaseLvls.foldl (fun acc id =>
    match lookupLvlMeta acc id with
    | some none => solveLvlMeta acc id .zero
    | _ => acc) st

/-- Lightweight fuel-bounded type synthesis for `ETm` used to propagate universe levels
    when solving code metavariables (`?A : U ?u := t`) and reifying compound types.
    Distinguishes `.outOfFuel` from `.ok none` (cannot synthesize) (`Issue #21`). -/
def inferETmType? (fuel : Nat) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) (lctx : List LocalEntry) (t : ETm) : BudgetRes (Option ETm) :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 => do
      let go := inferETmType? fuel globals curMod impMods st
      let whnf := eWhnf (fuel + 1) globals curMod impMods st
      let goWhnf (lc : List LocalEntry) (e : ETm) : BudgetRes (Option ETm) := do
        match ← go lc e with
        | some ty => .ok (some (← whnf lc ty))
        | none => .ok none
      match ← zonk (fuel + 1) st t with
      | .lvar idx => .ok ((lctx[idx]?).map fun le => le.ty.tshift 0 (idx + 1))
      | .leaf (.gvar m? nm ls) =>
          .ok ((lookupGlobalInfo globals curMod impMods m? nm).map fun g =>
            g.ty.lsubst (g.levelParams.zip ls))
      | .leaf (.cEmpty l) | .leaf (.cUnit l) | .leaf (.cBool l)
      | .leaf (.cNat l) | .leaf (.cS1 l) | .leaf (.cU l _) => .ok (some (.leaf (.u l)))
      | .binOp .ann _ A => .ok (some A)
      | .unOp .lift a => do
          match ← goWhnf lctx a with
          | some (.leaf (.u l)) => .ok (some (.leaf (.u (.succ l))))
          | _ => .ok none
      | .unOp .cList a | .unOp .cSusp a | .unOp .cTrunc a => go lctx a
      | .binOp .cSum a b => do
          match ← goWhnf lctx a, ← goWhnf lctx b with
          | some (.leaf (.u la)), some (.leaf (.u lb)) => .ok (some (.leaf (.u (ELvl.mkLMax la lb))))
          | _, _ => .ok none
      | .cPi x a b | .cSigma x a b => do
          match ← goWhnf lctx a with
          | some (.leaf (.u la)) =>
              let lctx' := { name := x, ty := .unOp .el a } :: lctx
              match ← goWhnf lctx' b with
              | some (.leaf (.u lb)) => .ok (some (.leaf (.u (ELvl.mkLMax la lb))))
              | _ => .ok none
          | _ => .ok none
      | .cPathP _ a _ _ =>
          let lctxD := lctx.map fun le =>
            { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
          go lctxD a
      | .cId a _ _ => go lctx a
      | .cQuot a x y r => do
          match ← goWhnf lctx a with
          | some (.leaf (.u la)) =>
              let elA := ETm.unOp .el a
              let lctx' := { name := y, ty := elA.tshift 0 1 } :: { name := x, ty := elA } :: lctx
              match ← goWhnf lctx' r with
              | some (.leaf (.u lr)) => .ok (some (.leaf (.u (ELvl.mkLMax la lr))))
              | _ => .ok none
          | _ => .ok none
      | .cPushout a b c _ _ => do
          match ← goWhnf lctx a, ← goWhnf lctx b, ← goWhnf lctx c with
          | some (.leaf (.u la)), some (.leaf (.u lb)), some (.leaf (.u lc)) =>
              .ok (some (.leaf (.u (ELvl.mkLMax la (ELvl.mkLMax lb lc)))))
          | _, _, _ => .ok none
      | .cGlue _ _ _ b => go lctx b
      | .binOp .app f u => do
          match ← goWhnf lctx f with
          | some (.pi _ _ _ B) => .ok (some (B.tsubst1 0 u))
          | _ => .ok none
      | .unOp .fst p => do
          match ← goWhnf lctx p with
          | some (.sigma _ A _) => .ok (some A)
          | _ => .ok none
      | .unOp .snd p => do
          match ← goWhnf lctx p with
          | some (.sigma _ _ B) => .ok (some (B.tsubst1 0 (.unOp .fst p)))
          | _ => .ok none
      | .papp p r => do
          match ← goWhnf lctx p with
          | some (.pathP _ A _ _) => .ok (some (A.dsubst1 0 r))
          | _ => .ok none
      | .emptyRec _ C sc | .boolRec _ C sc _ _ | .natRec _ C _ _ _ _ sc
      | .sumRec _ C _ _ _ _ sc | .listRec _ C _ _ _ _ _ sc | .s1Rec _ C _ _ _ sc
      | .suspRec _ C _ _ _ _ _ sc | .truncRec _ C _ _ _ sc | .quotRec _ C _ _ _ _ sc
      | .pushoutRec _ C _ _ _ _ _ _ _ sc =>
          .ok (some (C.tsubst1 0 sc))
      | .idRec _ _ C _ _ _ e => do
          match ← goWhnf lctx e with
          | some (.id _ _ a1) => .ok (some (C.tsubst2 a1 e))
          | _ => .ok none
      | .coe _ A _ r' _ | .com _ A _ r' _ _ _ _ => .ok (some (A.dsubst1 0 r'))
      | .coeSusp _ A _ r' _ => .ok (some (.unOp .susp (A.dsubst1 0 r')))
      | .coeTrunc _ A _ r' _ => .ok (some (.unOp .trunc (A.dsubst1 0 r')))
      | .coeId _ A a0 a1 _ r' _ =>
          .ok (some (.id (A.dsubst1 0 r') (a0.dsubst1 0 r') (a1.dsubst1 0 r')))
      | .coeQuot _ A x y R _ r' _ =>
          .ok (some (.quot (A.dsubst1 0 r') x y (R.dsubst1 0 r')))
      | .coePushout _ A B C f g _ r' _ =>
          .ok (some (.pushout (A.dsubst1 0 r') (B.dsubst1 0 r') (C.dsubst1 0 r')
            (f.dsubst1 0 r') (g.dsubst1 0 r')))
      | .hcom A _ _ _ _ _ _ | .fhcom A _ _ _ _ _ _ => .ok (some A)
      | .unglue _ _ B _ => .ok (some B)
      | .glueTm φ T e _ B _ => .ok (some (.glue φ T e B))
      | .lam x A b => (go ({ name := x, ty := A } :: lctx) b).map (Option.map (.pi .explicit x A))
      | .plam i b =>
          let lctxD := lctx.map fun le =>
            { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
          (go lctxD b).map (Option.map fun B => .pathP i B (b.dsubst1 0 .zero) (b.dsubst1 0 .one))
      | .leaf .tt => .ok (some (.leaf .unit))
      | .leaf .true | .leaf .false => .ok (some (.leaf .bool))
      | .leaf .zero | .leaf (.natLit _) | .unOp .succ _ => .ok (some (.leaf .nat))
      | .leaf .base | .loop _ => .ok (some (.leaf .s1))
      | .emeta id ds ts => .ok (((lookupMeta st id).bind (·.ty?)).map (·.instSpine ds ts))
      | _ => .ok none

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
    Handles all `F1`–`F6b` type formers (`Empty`, `Unit`, `Bool`, `Nat`, `S1`, `U j` for `j < l`,
    `Sum`, `List`, `Susp`, `Trunc`, `Quot`, `Pushout`, `Pi`, `Sigma`, `PathP`, `Id`, `Glue`, and `El a`). When `l` is an
    unsolved level meta and `T = U j`, solves `l := succ j`; when reifying a ground base type at
    an unsolved level meta `id`, records `id` in `reifiedBaseLvls`. -/
def reifyCode (fuel : Nat) (lparams : List Name) (st : ElabState) (l : ELvl) :
    ETm → BudgetRes (Option (ElabState × ETm))
  | .leaf .empty => do
      let l' ← zonkLvl fuel st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      .ok (some (st1, .leaf (.cEmpty l')))
  | .leaf .unit => do
      let l' ← zonkLvl fuel st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      .ok (some (st1, .leaf (.cUnit l')))
  | .leaf .bool => do
      let l' ← zonkLvl fuel st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      .ok (some (st1, .leaf (.cBool l')))
  | .leaf .nat => do
      let l' ← zonkLvl fuel st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      .ok (some (st1, .leaf (.cNat l')))
  | .leaf .s1 => do
      let l' ← zonkLvl fuel st l
      let st1 := match l' with | .lmeta id => { st with reifiedBaseLvls := id :: st.reifiedBaseLvls } | _ => st
      .ok (some (st1, .leaf (.cS1 l')))
  | .leaf (.u j) => do
      let l' ← zonkLvl fuel st l
      let j' ← zonkLvl fuel st j
      if elvlLt lparams j' l' then .ok (some (st, .leaf (.cU l' j')))
      else
        match l' with
        | .lmeta id =>
            if !j'.occursMeta id then
              let lSol := ELvl.succ j'
              .ok (some (solveLvlMeta st id lSol, .leaf (.cU lSol j')))
            else .ok none
        | _ => .ok none
  | .unOp .el a => .ok (some (st, a))
  | .unOp .list A => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) => .ok (some (st1, .unOp .cList a))
      | none => .ok none
  | .unOp .susp A => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) => .ok (some (st1, .unOp .cSusp a))
      | none => .ok none
  | .unOp .trunc A => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) => .ok (some (st1, .unOp .cTrunc a))
      | none => .ok none
  | .binOp .sum A B => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) =>
          match ← reifyCode fuel lparams st1 l B with
          | some (st2, b) => .ok (some (st2, .binOp .cSum a b))
          | none => .ok none
      | none => .ok none
  | .pi _ x A B => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) =>
          match ← reifyCode fuel lparams st1 l B with
          | some (st2, b) => .ok (some (st2, .cPi x a b))
          | none => .ok none
      | none => .ok none
  | .sigma x A B => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) =>
          match ← reifyCode fuel lparams st1 l B with
          | some (st2, b) => .ok (some (st2, .cSigma x a b))
          | none => .ok none
      | none => .ok none
  | .pathP i A a0 a1 => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) => .ok (some (st1, .cPathP i a a0 a1))
      | none => .ok none
  | .id A a0 a1 => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) => .ok (some (st1, .cId a a0 a1))
      | none => .ok none
  | .quot A x y R => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) =>
          match ← reifyCode fuel lparams st1 l R with
          | some (st2, r) => .ok (some (st2, .cQuot a x y r))
          | none => .ok none
      | none => .ok none
  | .pushout A B C f g => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) =>
          match ← reifyCode fuel lparams st1 l B with
          | some (st2, b) =>
              match ← reifyCode fuel lparams st2 l C with
              | some (st3, c) => .ok (some (st3, .cPushout a b c f g))
              | none => .ok none
          | none => .ok none
      | none => .ok none
  | .glue φ T e B => do
      match ← reifyCode fuel lparams st l T with
      | some (st1, t) =>
          match ← reifyCode fuel lparams st1 l B with
          | some (st2, b) => .ok (some (st2, .cGlue φ t e b))
          | none => .ok none
      | none => .ok none
  | _ => .ok none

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
  | .quot A x y R => do
      return .quot (← invertPattern dDepth tDepth dPat tPat A) x y
        (← invertPattern dDepth (tDepth + 2) dPat tPat R)
  | .cQuot a x y r => do
      return .cQuot (← invertPattern dDepth tDepth dPat tPat a) x y
        (← invertPattern dDepth (tDepth + 2) dPat tPat r)
  | .quotEq a0 a1 rel r => do
      return .quotEq (← invertPattern dDepth tDepth dPat tPat a0)
        (← invertPattern dDepth tDepth dPat tPat a1)
        (← invertPattern dDepth tDepth dPat tPat rel) (← invertDim dDepth dPat r)
  | .quotTrunc x y p q r s => do
      return .quotTrunc (← invertPattern dDepth tDepth dPat tPat x)
        (← invertPattern dDepth tDepth dPat tPat y)
        (← invertPattern dDepth tDepth dPat tPat p)
        (← invertPattern dDepth tDepth dPat tPat q)
        (← invertDim dDepth dPat r) (← invertDim dDepth dPat s)
  | .pushout A B C f g => do
      return .pushout (← invertPattern dDepth tDepth dPat tPat A)
        (← invertPattern dDepth tDepth dPat tPat B)
        (← invertPattern dDepth tDepth dPat tPat C)
        (← invertPattern dDepth tDepth dPat tPat f)
        (← invertPattern dDepth tDepth dPat tPat g)
  | .cPushout a b c f g => do
      return .cPushout (← invertPattern dDepth tDepth dPat tPat a)
        (← invertPattern dDepth tDepth dPat tPat b)
        (← invertPattern dDepth tDepth dPat tPat c)
        (← invertPattern dDepth tDepth dPat tPat f)
        (← invertPattern dDepth tDepth dPat tPat g)
  | .glueP f g c r => do
      return .glueP (← invertPattern dDepth tDepth dPat tPat f)
        (← invertPattern dDepth tDepth dPat tPat g)
        (← invertPattern dDepth tDepth dPat tPat c) (← invertDim dDepth dPat r)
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
  | .coeQuot i A x y R r r' b => do
      return .coeQuot i (← invertPattern (dDepth + 1) tDepth dPat tPat A) x y
        (← invertPattern (dDepth + 1) (tDepth + 2) dPat tPat R)
        (← invertDim dDepth dPat r) (← invertDim dDepth dPat r') (← invertPattern dDepth tDepth dPat tPat b)
  | .coePushout i A B C f g r r' b => do
      return .coePushout i (← invertPattern (dDepth + 1) tDepth dPat tPat A)
        (← invertPattern (dDepth + 1) tDepth dPat tPat B)
        (← invertPattern (dDepth + 1) tDepth dPat tPat C)
        (← invertPattern (dDepth + 1) tDepth dPat tPat f)
        (← invertPattern (dDepth + 1) tDepth dPat tPat g)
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
  | .quotRec x C a f eq tr sc => do
      return .quotRec x (← invertPattern dDepth (tDepth + 1) dPat tPat C)
        a (← invertPattern dDepth (tDepth + 1) dPat tPat f)
        (← invertPattern dDepth tDepth dPat tPat eq)
        (← invertPattern dDepth tDepth dPat tPat tr)
        (← invertPattern dDepth tDepth dPat tPat sc)
  | .pushoutRec x M a fl b fr cp i fg sc => do
      return .pushoutRec x (← invertPattern dDepth (tDepth + 1) dPat tPat M)
        a (← invertPattern dDepth (tDepth + 1) dPat tPat fl)
        b (← invertPattern dDepth (tDepth + 1) dPat tPat fr)
        cp i (← invertPattern (dDepth + 1) (tDepth + 1) dPat tPat fg)
        (← invertPattern dDepth tDepth dPat tPat sc)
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
def unifySameHeadArgs? (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName)
    (impMods : List ModName) (go : ElabState → ETm → ETm → Except V2ElabErr ElabState)
    (st : ElabState) (a b : ETm) : Except V2ElabErr (Option ElabState) :=
  let (a0, b0) := match a, b with
    | .unOp .el x, .unOp .el y => (x, y)
    | _, _ => (a, b)
  let (h1, as1) := eAppSpine a0 []
  let (h2, as2) := eAppSpine b0 []
  match transparentHead? globals curMod impMods h1, transparentHead? globals curMod impMods h2 with
  | some (g1, ls1), some (g2, ls2) =>
      if modNameEq g1.mod g2.mod && nameEq g1.name g2.name && ls1.length == ls2.length
          && as1.length == as2.length && (!as1.isEmpty || !ls1.isEmpty) then do
        let st0 ← (ls1.zip ls2).foldlM
          (fun acc (x, y) => (unifyLvl fuel lparams acc x y).toExcept mod decl sp) st
        -- Stops at the first pair that fails; always propagates `.outOfFuel`.
        match (as1.zip as2).foldlM (fun s (xy : ETm × ETm) => go s xy.1 xy.2) st0 with
        | .ok s =>
            if s.postponed.length == st.postponed.length
                && s.postponedLvls.length == st.postponedLvls.length then .ok (some s)
            else .ok none
        | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
        | .error _ => .ok none
      else .ok none
  | _, _ => .ok none

/-- True iff `a` and `b` (peeling outer `El`) apply the exact same resolved declared `structure`
    head (`structMeta?.isSome`) with matching level and term arities (`M10.3` Criterion 1). -/
def hasSameStructHead (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (a b : ETm) : Bool :=
  let (a0, b0) := match a, b with
    | .unOp .el x, .unOp .el y => (x, y)
    | _, _ => (a, b)
  let (h1, as1) := eAppSpine a0 []
  let (h2, as2) := eAppSpine b0 []
  match transparentHead? globals curMod impMods h1, transparentHead? globals curMod impMods h2 with
  | some (g1, ls1), some (g2, ls2) =>
      g1.structMeta?.isSome && modNameEq g1.mod g2.mod && nameEq g1.name g2.name &&
        ls1.length == ls2.length && as1.length == as2.length && (!as1.isEmpty || !ls1.isEmpty)
  | _, _ => false

/-! ## 4. Face-Monotonic Miller Pattern Unifier & Constraint Draining -/

private def lctxHasMeta (lctx : List LocalEntry) : Bool :=
  lctx.any fun le =>
    match le.val? with
    | some v => v.hasAnyMeta || v.hasAnyLvlMeta
    | none => false

/-- **Face-monotonic Miller pattern unifier:**
    - Reports `.error (.outOfFuel ...)` when `fuel` is exhausted (`Issue #21`).
    - Rejects occurs-check violations (`metaScopeEscape`).
    - Freezes metavariables under strictly stronger faces (`faceMonotonic = false` via `entailsDec`).
    - Rejects term/dim scope escapes (`invertPattern = none`), recording `sawScopeEscape`.
    - Delegates meta-free conversion to the verified `V1` kernel when `checkMetaFree = false`
      (preserving exact `KernelError` diagnostics and avoiding redundant elaboration-time unfolding
      of large cubical/recursive proofs like `examples/BinNat.fj`).
    - Same-head rule (`unifySameHeadArgs?`): if comparing the unfoldings postponed a new constraint
      or failed (other than `outOfFuel`), at least one side contains a term or level metavariable,
      and both apply the same transparent global (resolved, so `M.f` and `f` agree), the arguments
      are unified pairwise (with `checkMetaFree = true` so mismatched meta-free sibling arguments
      reject the guess) and that result is kept when it postpones nothing new. -/
def unifyWith (fuel retries : Nat) (checkMetaFree : Bool) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (lhs rhs : ETm) : Except V2ElabErr ElabState :=
  match fuel with
  | 0 => .error (.outOfFuel mod decl sp)
  | fuel + 1 => do
      let lift {α : Type} (r : BudgetRes α) : Except V2ElabErr α := r.toExcept mod decl sp
      let go := unifyWith fuel retries checkMetaFree mod decl sp lparams globals curMod impMods
      let a ← lift (zonk (fuel + 1) st lhs)
      let b ← lift (zonk (fuel + 1) st rhs)
      if a == b then .ok st
      else if !checkMetaFree && !a.hasAnyMeta && !b.hasAnyMeta && !a.hasAnyLvlMeta && !b.hasAnyLvlMeta
          && !lctxHasMeta lctx then
        -- No metavariables to solve on either side; verified `V1` kernel decides conversion.
        .ok st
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
                            | some mTy => do
                                let mTyInst ← lift (zonk (fuel + 1) st1 (mTy.instSpine ds ts))
                                if mTyInst.hasAnyLvlMeta then
                                  match ← lift (inferETmType? (fuel + 1) globals curMod impMods st1 lctx t) with
                                  | some tTy =>
                                      let mTyW ← lift (eWhnf (fuel + 1) globals curMod impMods st1 lctx mTyInst)
                                      let tTyW ← lift (eWhnf (fuel + 1) globals curMod impMods st1 lctx tTy)
                                      match mTyW, tTyW with
                                      | .leaf (.u l1), .leaf (.u l2) =>
                                          lift (unifyLvl (fuel + 1) lparams st1 l1 l2)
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
            -- M10.3 Criterion 1: keep declared structures folded during inference by trying
            -- same-head level/argument unification first (falling back to unfolding if needed).
            let foldedStruct? : Except V2ElabErr (Option ElabState) :=
              if retries > 0
                  && (a.hasAnyMeta || b.hasAnyMeta || a.hasAnyLvlMeta || b.hasAnyLvlMeta)
                  && hasSameStructHead globals curMod impMods a b then
                let retry := unifyWith fuel (retries - 1) true mod decl sp lparams globals curMod impMods d Φ lctx
                unifySameHeadArgs? (fuel + 1) mod decl sp lparams globals curMod impMods retry st a b
              else .ok none
            match ← foldedStruct? with
            | some s => .ok s
            | none =>
            -- Compare the unfoldings first, exactly as before `M10.0u`.
            let unfolded : Except V2ElabErr ElabState := do
              let a' ← lift (eWhnf (fuel + 1) globals curMod impMods st lctx a)
              let b' ← lift (eWhnf (fuel + 1) globals curMod impMods st lctx b)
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
                        lift (unifyLvl (fuel + 1) lparams st u1 u2)
                    | .cU u1 j1, .cU u2 j2 => do
                        let st1 ← lift (unifyLvl (fuel + 1) lparams st u1 u2)
                        lift (unifyLvl (fuel + 1) lparams st1 j1 j2)
                    | .gvar m1 n1 ls1, .gvar m2 n2 ls2 =>
                        if sameGlobalRef globals curMod impMods m1 n1 m2 n2 && ls1.length == ls2.length then
                          (ls1.zip ls2).foldlM
                            (fun acc (x, y) => lift (unifyLvl (fuel + 1) lparams acc x y)) st
                        else
                          .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                    | _, _ =>
                        .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                | .unOp op1 x, .unOp op2 y =>
                    if op1 == op2 then go d Φ lctx st x y
                    else
                      match a', b' with
                      | .unOp .el (.emeta id ds ts), T | T, .unOp .el (.emeta id ds ts) => do
                          let lvl ← match (lookupMeta st id).bind (·.ty?) with
                            | some mTy => do
                                match ← lift (eWhnf (fuel + 1) globals curMod impMods st lctx (mTy.instSpine ds ts)) with
                                | .leaf (.u l) => .ok l | _ => .ok .zero
                            | none => .ok .zero
                          match ← lift (reifyCode (fuel + 1) lparams st lvl T) with
                          | some (st1, code) => go d Φ lctx st1 (.emeta id ds ts) code
                          | none => .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                      | _, _ => .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                | .unOp .el (.emeta id ds ts), T | T, .unOp .el (.emeta id ds ts) => do
                    let lvl ← match (lookupMeta st id).bind (·.ty?) with
                      | some mTy => do
                          match ← lift (eWhnf (fuel + 1) globals curMod impMods st lctx (mTy.instSpine ds ts)) with
                          | .leaf (.u l) => .ok l | _ => .ok .zero
                      | none => .ok .zero
                    match ← lift (reifyCode (fuel + 1) lparams st lvl T) with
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
                | .quot A1 x y R1, .quot A2 _ _ R2 => do
                    let st1 ← go d Φ lctx st A1 A2
                    let lctx' := { name := y, ty := A1.tshift 0 1 } :: { name := x, ty := A1 } :: lctx
                    go d Φ lctx' st1 R1 R2
                | .cQuot A1 x y R1, .cQuot A2 _ _ R2 => do
                    let st1 ← go d Φ lctx st A1 A2
                    let elA := ETm.unOp .el A1
                    let lctx' := { name := y, ty := elA.tshift 0 1 } :: { name := x, ty := elA } :: lctx
                    go d Φ lctx' st1 R1 R2
                | .quotEq a01 a11 rel1 r1, .quotEq a02 a12 rel2 r2 =>
                    if r1 == r2 then do
                      let st1 ← go d Φ lctx st a01 a02
                      let st2 ← go d Φ lctx st1 a11 a12
                      go d Φ lctx st2 rel1 rel2
                    else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                | .quotTrunc x1 y1 p1 q1 r1 s1, .quotTrunc x2 y2 p2 q2 r2 s2 =>
                    if r1 == r2 && s1 == s2 then do
                      let st1 ← go d Φ lctx st x1 x2
                      let st2 ← go d Φ lctx st1 y1 y2
                      let st3 ← go d Φ lctx st2 p1 p2
                      go d Φ lctx st3 q1 q2
                    else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                | .pushout A1 B1 C1 f1 g1, .pushout A2 B2 C2 f2 g2
                | .cPushout A1 B1 C1 f1 g1, .cPushout A2 B2 C2 f2 g2 => do
                    let st1 ← go d Φ lctx st A1 A2
                    let st2 ← go d Φ lctx st1 B1 B2
                    let st3 ← go d Φ lctx st2 C1 C2
                    let st4 ← go d Φ lctx st3 f1 f2
                    go d Φ lctx st4 g1 g2
                | .glueP f1 g1 c1 r1, .glueP f2 g2 c2 r2 =>
                    if r1 == r2 then do
                      let st1 ← go d Φ lctx st f1 f2
                      let st2 ← go d Φ lctx st1 g1 g2
                      go d Φ lctx st2 c1 c2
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
                | .coeQuot _ A1 x y R1 r1 r1' b1, .coeQuot _ A2 _ _ R2 r2 r2' b2 =>
                    if r1 == r2 && r1' == r2' then do
                      let lctxD := lctx.map fun le =>
                        { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
                      let st1 ← go (d + 1) (Φ.map (·.dshift 0 1)) lctxD st A1 A2
                      let lctxDR := { name := y, ty := A1.tshift 0 1 } :: { name := x, ty := A1 } :: lctxD
                      let st2 ← go (d + 1) (Φ.map (·.dshift 0 1)) lctxDR st1 R1 R2
                      go d Φ lctx st2 b1 b2
                    else .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                | .coePushout _ A1 B1 C1 f1 g1 r1 r1' b1, .coePushout _ A2 B2 C2 f2 g2 r2 r2' b2 =>
                    if r1 == r2 && r1' == r2' then do
                      let lctxD := lctx.map fun le =>
                        { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }
                      let ΦD := Φ.map (·.dshift 0 1)
                      let st1 ← go (d + 1) ΦD lctxD st A1 A2
                      let st2 ← go (d + 1) ΦD lctxD st1 B1 B2
                      let st3 ← go (d + 1) ΦD lctxD st2 C1 C2
                      let st4 ← go (d + 1) ΦD lctxD st3 f1 f2
                      let st5 ← go (d + 1) ΦD lctxD st4 g1 g2
                      go d Φ lctx st5 b1 b2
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
            -- Same-head rule (`M10.0u`, defect `D12`): never mask an `.outOfFuel` error.
            let gotStuck : Bool :=
              match unfolded with
              | .ok s => s.postponed.length != st.postponed.length
                  || s.postponedLvls.length != st.postponedLvls.length
              | .error (.outOfFuel _ _ _) => false
              | .error _ => true
            if retries > 0 && gotStuck
                && (a.hasAnyMeta || b.hasAnyMeta || a.hasAnyLvlMeta || b.hasAnyLvlMeta) then
              let retry := unifyWith fuel (retries - 1) true mod decl sp lparams globals curMod impMods d Φ lctx
              match ← unifySameHeadArgs? (fuel + 1) mod decl sp lparams globals curMod impMods retry st a b with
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
  unifyWith fuel sameHeadRetries false mod decl sp lparams globals curMod impMods d Φ lctx st lhs rhs

/-- Retry postponed term and universe-level unification constraints until a fixed point.
    Reports `.error (.outOfFuel ...)` if constraints remain and `fuel` runs out while still
    making progress (`Issue #21`). -/
def drainPostponed (fuel unifyFuel : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) : Except V2ElabErr ElabState :=
  match fuel with
  | 0 =>
      if st.postponed.isEmpty && st.postponedLvls.isEmpty then .ok st
      else .error (.outOfFuel mod decl sp)
  | fuel + 1 =>
      if st.postponed.isEmpty && st.postponedLvls.isEmpty then .ok st
      else do
        let solvedBefore := countSolvedMetas st
        let lvlSolvedBefore := countSolvedLvlMetas st
        let queue := st.postponed.reverse
        let lvlQueue := st.postponedLvls.reverse
        let st0 := { st with postponed := [], postponedLvls := [] }
        let stL ← lvlQueue.foldlM
          (fun acc (a, b) => (unifyLvl unifyFuel lparams acc a b).toExcept mod decl sp) st0
        let st1 ← queue.foldlM
          (fun acc c => unify unifyFuel mod decl sp lparams globals curMod impMods c.d c.Φ c.lctx acc c.lhs c.rhs)
          stL
        let madeProgress :=
          countSolvedMetas st1 > solvedBefore ||
          countSolvedLvlMetas st1 > lvlSolvedBefore ||
          st1.postponed.length < queue.length ||
          st1.postponedLvls.length < lvlQueue.length
        if madeProgress then
          drainPostponed fuel unifyFuel mod decl sp lparams globals curMod impMods st1
        else
          .ok st1

/-! ## 5. Fuel Monotonicity Proofs (`Issue #21` — Exhaustion Cannot Return a Fallback Value) -/

private theorem BudgetRes.bind_ok {α β : Type} {r : BudgetRes α} {f : α → BudgetRes β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | outOfFuel => cases h

private theorem BudgetRes.map_ok {α β : Type} {r : BudgetRes α} {f : α → β} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => cases h; exact ⟨a, rfl, rfl⟩
  | outOfFuel => cases h

private theorem BudgetRes.seqList_mono {α : Type} {f₁ f₂ : α → BudgetRes α}
    (hf : ∀ x v, f₁ x = .ok v → f₂ x = .ok v) :
    ∀ (xs ys : List α),
      BudgetRes.seqList (xs.map f₁) = .ok ys →
      BudgetRes.seqList (xs.map f₂) = .ok ys
  | [], ys, h => h
  | x :: xs, ys, h => by
      simp only [List.map, BudgetRes.seqList] at h ⊢
      obtain ⟨y, hy, hrest⟩ := BudgetRes.bind_ok h
      obtain ⟨yt, hyt, rfl⟩ := BudgetRes.map_ok hrest
      rw [hf x y hy, BudgetRes.seqList_mono hf xs yt hyt]
      rfl

private theorem zonkLvlStep_mono {e₁ e₂ : ELvl → BudgetRes ELvl}
    (he : ∀ x v, e₁ x = .ok v → e₂ x = .ok v) (st : ElabState) :
    ∀ (l v : ELvl), zonkLvlStep e₁ st l = .ok v → zonkLvlStep e₂ st l = .ok v
  | .zero, _, h => h
  | .lparam _, _, h => h
  | .succ a, v, h => by
      simp only [zonkLvlStep] at h ⊢
      obtain ⟨a', ha, rfl⟩ := BudgetRes.map_ok h
      rw [zonkLvlStep_mono he st a a' ha]; rfl
  | .lmax a b, v, h => by
      simp only [zonkLvlStep] at h ⊢
      obtain ⟨a', ha, hrest⟩ := BudgetRes.bind_ok h
      obtain ⟨b', hb, rfl⟩ := BudgetRes.map_ok hrest
      rw [zonkLvlStep_mono he st a a' ha, zonkLvlStep_mono he st b b' hb]; rfl
  | .lmeta id, v, h => by
      simp only [zonkLvlStep] at h ⊢
      cases hlook : lookupLvlMeta st id with
      | none => rw [hlook] at h; exact h
      | some m =>
          cases m with
          | none => rw [hlook] at h; exact h
          | some sol => rw [hlook] at h; exact he sol v h

/-- Fuel monotonicity of `zonkLvl`: once `zonkLvl` succeeds with `v`, any larger budget
    returns the exact same `v` (proving fuel exhaustion never returns an unzonked fallback). -/
theorem zonkLvl_mono :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → ∀ (st : ElabState) (l v : ELvl),
      zonkLvl f₁ st l = .ok v → zonkLvl f₂ st l = .ok v
  | 0, 0, _, _, _, _, h => h
  | 0, f₂ + 1, _, st, l, v, h => by
      simp only [zonkLvl] at h ⊢
      obtain ⟨w, hw, rfl⟩ := BudgetRes.map_ok h
      rw [zonkLvlStep_mono (fun _ _ hc => by cases hc) st l w hw]; rfl
  | f₁ + 1, f₂ + 1, hle, st, l, v, h => by
      simp only [zonkLvl] at h ⊢
      obtain ⟨w, hw, rfl⟩ := BudgetRes.map_ok h
      rw [zonkLvlStep_mono (zonkLvl_mono (Nat.le_of_succ_le_succ hle) st) st l w hw]; rfl

private theorem eleaf_zonk_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (st : ElabState) :
    ∀ (l v : ELeaf), l.zonk f₁ st = .ok v → l.zonk f₂ st = .ok v := by
  intro l v h
  cases l with
  | u a | cEmpty a | cUnit a | cBool a | cNat a | cS1 a =>
      simp only [ELeaf.zonk] at h ⊢
      obtain ⟨a', ha, rfl⟩ := BudgetRes.map_ok h
      rw [zonkLvl_mono hle st a a' ha]; rfl
  | cU a b =>
      simp only [ELeaf.zonk] at h ⊢
      obtain ⟨a', ha, hrest⟩ := BudgetRes.bind_ok h
      obtain ⟨b', hb, rfl⟩ := BudgetRes.map_ok hrest
      rw [zonkLvl_mono hle st a a' ha, zonkLvl_mono hle st b b' hb]; rfl
  | gvar m? nm ls =>
      simp only [ELeaf.zonk] at h ⊢
      obtain ⟨ls', hls, rfl⟩ := BudgetRes.map_ok h
      rw [BudgetRes.seqList_mono (zonkLvl_mono hle st) ls ls' hls]; rfl
  | empty | unit | bool | nat | s1 | tt | true | false | zero | natLit _ | nil | base | north | south | abort =>
      exact h

private theorem stepBind_mono {α β : Type} {r₁ r₂ : BudgetRes α} {g₁ g₂ : α → BudgetRes β} {b : β}
    (hr : ∀ a, r₁ = .ok a → r₂ = .ok a) (hg : ∀ a, g₁ a = .ok b → g₂ a = .ok b)
    (h : r₁.bind g₁ = .ok b) : r₂.bind g₂ = .ok b := by
  obtain ⟨a, ha, hgb⟩ := BudgetRes.bind_ok h
  rw [hr a ha]; exact hg a hgb

mutual
private theorem zonkStep_mono {e₁ e₂ : ETm → BudgetRes ETm} {lf₁ lf₂ : Nat}
    (he : ∀ x v, e₁ x = .ok v → e₂ x = .ok v) (hlf : lf₁ ≤ lf₂) (st : ElabState) :
    ∀ (t v : ETm), zonkStep e₁ lf₁ st t = .ok v → zonkStep e₂ lf₂ st t = .ok v
  | .leaf l, _, h => by
      simp only [zonkStep] at h ⊢
      obtain ⟨l', hl, rfl⟩ := BudgetRes.map_ok h
      rw [eleaf_zonk_mono hlf st l l' hl]; rfl
  | .lvar _, _, h | .loop _, _, h => by simp only [zonkStep] at h ⊢; exact h
  | .merid a _, _, h | .unOp _ a, _, h | .idIn _ a, _, h | .plam _ a, _, h | .papp a _, _, h => by
      simp only [zonkStep] at h ⊢
      obtain ⟨a', ha, rfl⟩ := BudgetRes.map_ok h
      rw [zonkStep_mono he hlf st a a' ha]; rfl
  | .squash x y _, _, h | .binOp _ x y, _, h | .pi _ _ x y, _, h | .sigma _ x y, _, h
  | .cPi _ x y, _, h | .cSigma _ x y, _, h | .lam _ x y, _, h | .split _ x _ y, _, h
  | .coe _ x _ _ y, _, h | .coeSusp _ x _ _ y, _, h | .coeTrunc _ x _ _ y, _, h
  | .quot x _ _ y, _, h | .cQuot x _ _ y, _, h
  | .emptyRec _ x y, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st x) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st y) (fun _ h3 => h3) h2) h
  | .pathP _ x y z, _, h | .cPathP _ x y z, _, h | .id x y z, _, h
  | .cId x y z, _, h | .quotEq x y z _, _, h | .glueP x y z _, _, h | .coeQuot _ x _ _ y _ _ z, _, h
  | .glue _ x y z, _, h | .cGlue _ x y z, _, h
  | .unglue _ x y z, _, h | .com _ x _ _ _ _ y z, _, h
  | .fhcom x _ _ _ _ y z, _, h | .hcom x _ _ _ _ y z, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st x) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st y) (fun _ h3 =>
          stepBind_mono (zonkStep_mono he hlf st z) (fun _ h4 => h4) h3) h2) h
  | .coeId _ w x y _ _ z, _, h | .boolRec _ w x y z, _, h | .quotTrunc w x y z _ _, _, h
  | .natRec _ w x _ _ y z, _, h | .sumRec _ w _ x _ y z, _, h
  | .listRec _ w x _ _ _ y z, _, h | .s1Rec _ w x _ y z, _, h
  | .truncRec _ w _ x y z, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st w) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st x) (fun _ h3 =>
          stepBind_mono (zonkStep_mono he hlf st y) (fun _ h4 =>
            stepBind_mono (zonkStep_mono he hlf st z) (fun _ h5 => h5) h4) h3) h2) h
  | .glueTm _ u w x y z, _, h
  | .pushout u w x y z, _, h
  | .cPushout u w x y z, _, h
  | .suspRec _ u w x _ _ y z, _, h
  | .idRec _ _ u w x y z, _, h
  | .quotRec _ u _ w x y z, _, h
  | .pushoutRec _ u _ w _ x _ _ y z, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st u) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st w) (fun _ h3 =>
          stepBind_mono (zonkStep_mono he hlf st x) (fun _ h4 =>
            stepBind_mono (zonkStep_mono he hlf st y) (fun _ h5 =>
              stepBind_mono (zonkStep_mono he hlf st z) (fun _ h6 => h6) h5) h4) h3) h2) h
  | .coePushout _ t1 t2 t3 t4 t5 _ _ t6, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st t1) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st t2) (fun _ h3 =>
          stepBind_mono (zonkStep_mono he hlf st t3) (fun _ h4 =>
            stepBind_mono (zonkStep_mono he hlf st t4) (fun _ h5 =>
              stepBind_mono (zonkStep_mono he hlf st t5) (fun _ h6 =>
                stepBind_mono (zonkStep_mono he hlf st t6) (fun _ h7 => h7) h6) h5) h4) h3) h2) h
  | .emeta id ds ts, v, h => by
      simp only [zonkStep, bind] at h ⊢
      obtain ⟨ts', hts, hrest⟩ := BudgetRes.bind_ok h
      rw [zonkStepList_mono he hlf st ts ts' hts]; dsimp only [BudgetRes.bind]
      cases hlook : lookupMeta st id with
      | none => rw [hlook] at hrest; exact hrest
      | some m =>
          rw [hlook] at hrest; dsimp only at hrest ⊢
          cases hsol : m.sol with
          | none => rw [hsol] at hrest; exact hrest
          | some sol => rw [hsol] at hrest; exact he _ v hrest

private theorem zonkStepList_mono {e₁ e₂ : ETm → BudgetRes ETm} {lf₁ lf₂ : Nat}
    (he : ∀ x v, e₁ x = .ok v → e₂ x = .ok v) (hlf : lf₁ ≤ lf₂) (st : ElabState) :
    ∀ (ts ts' : List ETm),
      BudgetRes.seqList (ts.map (zonkStep e₁ lf₁ st)) = .ok ts' →
      BudgetRes.seqList (ts.map (zonkStep e₂ lf₂ st)) = .ok ts'
  | [], _, h => h
  | x :: xs, _, h => by
      simp only [List.map, BudgetRes.seqList] at h ⊢
      obtain ⟨y, hy, htail⟩ := BudgetRes.bind_ok h
      obtain ⟨ys, hys, rfl⟩ := BudgetRes.map_ok htail
      rw [zonkStep_mono he hlf st x y hy, zonkStepList_mono he hlf st xs ys hys]; rfl
end

/-- Fuel monotonicity of `zonk`: once `zonk` returns `.ok v`, any larger budget returns
    the exact same `.ok v` (proving exhaustion never returns an unzonked fallback, Issue #21). -/
theorem zonk_mono :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → ∀ (st : ElabState) (t v : ETm),
      zonk f₁ st t = .ok v → zonk f₂ st t = .ok v
  | 0, 0, _, _, _, _, h => h
  | 0, f₂ + 1, _, st, t, v, h => by
      simp only [zonk] at h ⊢
      exact zonkStep_mono (fun _ _ hc => by cases hc) (Nat.zero_le _) st t v h
  | f₁ + 1, f₂ + 1, hle, st, t, v, h => by
      simp only [zonk] at h ⊢
      exact zonkStep_mono (zonk_mono (Nat.le_of_succ_le_succ hle) st) hle st t v h

/-- Fuel monotonicity of `eWhnf`: once `eWhnf` returns `.ok v`, any larger budget returns
    the exact same `.ok v` (proving `eWhnf` can never return an unreduced fallback on budget
    exhaustion, statically preventing Issue #21). -/
theorem eWhnf_mono :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
        (st : ElabState) (lctx : List LocalEntry) (t v : ETm),
        eWhnf f₁ globals curMod impMods st lctx t = .ok v →
        eWhnf f₂ globals curMod impMods st lctx t = .ok v
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | f₁ + 1, 0, hle, _, _, _, _, _, _, _, _ => by cases hle
  | f₁ + 1, f₂ + 1, hle, globals, curMod, impMods, st, lctx, t, v, h => by
      have ih := eWhnf_mono (Nat.le_of_succ_le_succ hle) globals curMod impMods st lctx
      simp only [eWhnf] at h ⊢
      obtain ⟨t', ht', h⟩ := BudgetRes.bind_ok h
      rw [zonk_mono hle st t t' ht']; dsimp only [BudgetRes.bind]
      cases t' with
      | binOp op a b =>
          cases op with
          | ann => exact ih a v h
          | app =>
              dsimp only at h ⊢
              obtain ⟨f', hf', h2⟩ := BudgetRes.bind_ok h
              rw [ih a f' hf']; dsimp only [BudgetRes.bind]
              cases f' with
              | lam _ _ body => exact ih _ v h2
              | _ => exact h2
          | _ => exact h
      | lvar idx =>
          dsimp only at h ⊢
          cases hlk : lctx[idx]? with
          | none => rw [hlk] at h; exact h
          | some le =>
              rw [hlk] at h; dsimp only at h ⊢
              cases hval : le.val? with
              | none => rw [hval] at h; exact h
              | some u => rw [hval] at h; exact ih _ v h
      | leaf lf =>
          cases lf with
          | gvar m? nm ls =>
              dsimp only at h ⊢
              cases hlk : lookupGlobalInfo globals curMod impMods m? nm with
              | none => rw [hlk] at h; exact h
              | some g =>
                  rw [hlk] at h; dsimp only at h ⊢
                  cases hb : g.body? with
                  | none => rw [hb] at h; exact h
                  | some b =>
                      rw [hb] at h; dsimp only at h ⊢
                      cases hlen : (ls.length == g.levelParams.length)
                      · rw [hlen] at h; exact h
                      · rw [hlen] at h; exact ih _ v h
          | _ => exact h
      | unOp op a =>
          cases op with
          | el =>
              dsimp only at h ⊢
              obtain ⟨a', ha', h2⟩ := BudgetRes.bind_ok h
              rw [ih a a' ha']; dsimp only [BudgetRes.bind]
              cases a' with
              | unOp op' inner =>
                  cases op' with
                  | lift => exact ih _ v h2
                  | _ => exact h2
              | leaf lf => cases lf <;> exact h2
              | binOp op' _ _ => cases op' <;> exact h2
              | _ => exact h2
          | fst =>
              dsimp only at h ⊢
              obtain ⟨p', hp', h2⟩ := BudgetRes.bind_ok h
              rw [ih a p' hp']; dsimp only [BudgetRes.bind]
              cases p' with
              | binOp op' x y =>
                  cases op' with
                  | pair => exact ih x v h2
                  | _ => exact h2
              | _ => exact h2
          | snd =>
              dsimp only at h ⊢
              obtain ⟨p', hp', h2⟩ := BudgetRes.bind_ok h
              rw [ih a p' hp']; dsimp only [BudgetRes.bind]
              cases p' with
              | binOp op' x y =>
                  cases op' with
                  | pair => exact ih y v h2
                  | _ => exact h2
              | _ => exact h2
          | _ => exact h
      | papp p r =>
          dsimp only at h ⊢
          obtain ⟨p', hp', h2⟩ := BudgetRes.bind_ok h
          rw [ih p p' hp']; dsimp only [BudgetRes.bind]
          cases p' with
          | plam _ body => exact ih _ v h2
          | _ => exact h2
      | boolRec x C sc u0 u1 =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | true => exact ih u0 v h2
              | false => exact ih u1 v h2
              | _ => exact h2
          | _ => exact h2
      | natRec x C z k r s sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | zero => exact ih z v h2
              | natLit m =>
                  cases m with
                  | zero => exact ih z v h2
                  | succ m' => exact ih _ v h2
              | _ => exact h2
          | unOp op' n =>
              cases op' with
              | succ => exact ih _ v h2
              | _ => exact h2
          | _ => exact h2
      | sumRec x C a u0 b v' sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | unOp op' w =>
              cases op' with
              | inl => exact ih _ v h2
              | inr => exact ih _ v h2
              | _ => exact h2
          | _ => exact h2
      | listRec x C z h' t'' r col sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | nil => exact ih z v h2
              | _ => exact h2
          | binOp op' hd tl =>
              cases op' with
              | cons => exact ih _ v h2
              | _ => exact h2
          | _ => exact h2
      | s1Rec x C b i l sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | base => exact ih b v h2
              | _ => exact h2
          | loop r => exact ih _ v h2
          | _ => exact h2
      | merid a r => exact h
      | suspRec x C nT sT a i m sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | north => exact ih nT v h2
              | south => exact ih sT v h2
              | _ => exact h2
          | merid u r => exact ih _ v h2
          | _ => exact h2
      | coeSusp i A r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨b', hb', h2⟩ := BudgetRes.bind_ok h
            rw [ih b b' hb']; dsimp only [BudgetRes.bind]
            cases b' with
            | merid a s => exact ih _ v h2
            | leaf lf => cases lf <;> exact h2
            | _ => exact h2
          · rw [heq] at h; simp only [↓reduceIte] at h ⊢; exact ih b v h
      | squash x y r =>
          dsimp only at h ⊢
          cases r with
          | zero => exact ih x v h
          | one => exact ih y v h
          | var _ => exact h
      | truncRec x C a f sq sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | unOp op' u =>
              cases op' with
              | inTrunc => exact ih _ v h2
              | _ => exact h2
          | squash x0 y0 r => exact ih _ v h2
          | _ => exact h2
      | coeTrunc i A r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨b', hb', h2⟩ := BudgetRes.bind_ok h
            rw [ih b b' hb']; dsimp only [BudgetRes.bind]
            cases b' with
            | unOp op' a =>
                cases op' with
                | inTrunc => exact ih _ v h2
                | _ => exact h2
            | squash x y s => exact ih _ v h2
            | _ => exact h2
          · rw [heq] at h; simp only [↓reduceIte] at h ⊢; exact ih b v h
      | idRec y p C A a0 d e =>
          dsimp only at h ⊢
          obtain ⟨e', he', h2⟩ := BudgetRes.bind_ok h
          rw [ih e e' he']; dsimp only [BudgetRes.bind]
          cases e' with
          | idIn φ _ =>
              cases φ with
              | eq r s =>
                  dsimp only at h2 ⊢
                  cases heq : (r == s)
                  · rw [heq] at h2; exact h2
                  · rw [heq] at h2; exact ih d v h2
              | _ => exact h2
          | _ => exact h2
      | coeId i A a0 a1 r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; exact h
          · rw [heq] at h; exact ih b v h
      | quotEq a0 a1 rel r =>
          dsimp only at h ⊢
          cases r with
          | zero => exact ih _ v h
          | one => exact ih _ v h
          | var _ => exact h
      | quotTrunc x y p q r s =>
          dsimp only at h ⊢
          cases r with
          | zero => exact ih _ v h
          | one => exact ih _ v h
          | var _ =>
              cases s with
              | zero => exact ih x v h
              | one => exact ih y v h
              | var _ => exact h
      | quotRec x C a f eq tr sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | unOp op' u =>
              cases op' with
              | quotIn => exact ih _ v h2
              | _ => exact h2
          | quotEq a0 a1 rel r => exact ih _ v h2
          | quotTrunc x0 y0 p0 q0 r s => exact ih _ v h2
          | _ => exact h2
      | coeQuot i A x y R r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨b', hb', h2⟩ := BudgetRes.bind_ok h
            rw [ih b b' hb']; dsimp only [BudgetRes.bind]
            cases b' with
            | unOp op' a =>
                cases op' with
                | quotIn => exact ih _ v h2
                | _ => exact h2
            | quotEq a0 a1 rel s => exact ih _ v h2
            | quotTrunc x0 y0 p0 q0 s1 s2 => exact ih _ v h2
            | _ => exact h2
          · rw [heq] at h; simp only [↓reduceIte] at h ⊢; exact ih b v h
      | glueP f g c r =>
          dsimp only at h ⊢
          cases r with
          | zero => exact ih _ v h
          | one => exact ih _ v h
          | var _ => exact h
      | pushoutRec x M a fl b fr cp i fg sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | unOp op' u =>
              cases op' with
              | inlP => exact ih _ v h2
              | inrP => exact ih _ v h2
              | _ => exact h2
          | glueP _ _ w r => exact ih _ v h2
          | _ => exact h2
      | coePushout i A B C f g r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨b', hb', h2⟩ := BudgetRes.bind_ok h
            rw [ih b b' hb']; dsimp only [BudgetRes.bind]
            cases b' with
            | unOp op' a =>
                cases op' with
                | inlP => exact ih _ v h2
                | inrP => exact ih _ v h2
                | _ => exact h2
            | _ => exact h2
          · rw [heq] at h; simp only [↓reduceIte] at h ⊢; exact ih b v h
      | _ => exact h

end Feijoa.Frontend.V2

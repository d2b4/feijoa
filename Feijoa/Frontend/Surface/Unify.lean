import Feijoa.Frontend.Surface.Infer

/-!
# Surface Face-Monotonic Miller Pattern Unification (`Feijoa.Frontend.Surface.Unify`)

Implements scoped cubical metavariable unification for `Feijoa.Frontend.Surface` (ADR-15, `M5.2`):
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
   the verified core kernel.
5. First-order approximation (`M10.0u`, defect `D12`): when comparing two unfoldings gets stuck and
   both sides apply one transparent global, the arguments are unified pairwise instead, so
   `IsU ?op` against `IsU add` solves `?op := add` although `add zero x` reduces away.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Frontend

/-! ## 1. Global Resolution & Shallow Cubical `eWhnf` -/

/-- Resolve an unqualified global name following exact core module-visibility rules:
    current module first, then unambiguous imported modules (deduplicated by defining module, `#148`). -/
def lookupGlobalUnqual (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (x : Name) : LookupOutcome GlobalInfo :=
  resolveImportedUnqual (·.mod) (·.name) globals curMod impMods x

/-- Resolve an unqualified global name under surface import controls (`Phase 11.4` & `#148`):
    current module first, then imported modules that expose `x` via `impSpecs`. -/
def lookupGlobalUnqualSpecs (globals : List GlobalInfo) (curMod : ModName)
    (impSpecs : List SurfaceImportSpec) (x : Name) : LookupOutcome GlobalInfo :=
  resolveVisibleUnqual (·.mod) (·.name) globals curMod impSpecs x

/-- Resolve a qualified global `m.x` visible from `(curMod, impMods)` (source-name visibility, `#148`). -/
def lookupGlobalQual (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (m : ModName) (x : Name) : Option GlobalInfo :=
  resolveVisibleQual (·.mod) (·.name) globals curMod impMods m x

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
  | none => (lookupGlobalUnqual globals curMod impMods x).hit?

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
        match (lookupGlobalUnqual globals curMod impMods nm).hit? with
        | some g => .leaf (.gvar (some g.mod) g.name ls)
        | none => .leaf (.gvar none nm ls)
    | .leaf k => .leaf k
    | .unOp op a => .unOp op (qualifyGlobalRefs globals curMod impMods a)
    | .binOp op a b =>
        .binOp op (qualifyGlobalRefs globals curMod impMods a)
          (qualifyGlobalRefs globals curMod impMods b)
    | .lvar idx => .lvar idx
    | .loop r => .loop r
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
    directly imported by `curMod`, so emitted canonical core only references visible modules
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

/-- `u`, a term of type `A`, as reduction substitutes it: annotated when `ElabState.annotate` is set
    and the kernel could not infer its type. -/
def ElabState.annotateArg (st : ElabState) (u A : ETm) : ETm :=
  if st.annotate then annotateAt u A else u

/-- The motive `C` over a variable of type `T`, as the branches of an eliminator use it: with `T` written on
    the variable when `ElabState.annotate` is set. A branch puts its constructor form there, whose type the
    kernel can't always infer: `inl h`, or `squash x y i`. An omitted argument that is solved from the
    branch's type then keeps the type of that form (#647). -/
def ElabState.motiveAt (st : ElabState) (C T : ETm) : ETm :=
  if st.annotate then (C.tshift 1 1).tsubst1 0 (.binOp .ann (.lvar 0) (T.tshift 0 1)) else C

/-- Shallow weak-head reduction on `ETm` for bidirectional elaboration and Miller unification.
    Returns `.outOfFuel` when the reduction budget `fuel` runs out instead of returning an
    unreduced term (`Issue #21`).

    When `ElabState.annotate` is set, a constructor form keeps its type as it is substituted: from
    the domain of a β-redex, the type of a global, a `let` or a solved metavariable, or an annotation
    on the whole form (`annotateParts`). So `Has (cons k nil)`, for a recursive family `Has`,
    reduces to a type with `Has` at `(nil : List Nat)` and not at `nil`, which the kernel could not
    infer. -/
def eWhnf (fuel : Nat) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) (lctx : List LocalEntry) (t : ETm) : BudgetRes ETm :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
      let go := eWhnf fuel globals curMod impMods st lctx
      (zonk (fuel + 1) st t).bind fun t' =>
      match t' with
      | .binOp .ann inner T =>
          if st.annotate then
            (go inner).bind fun v =>
              if isUninferable v then (go T).map (annotateParts v) else .ok v
          else go inner
      | .lvar idx =>
          match lctx[idx]? with
          | some le =>
              match le.val? with
              | some v => go ((st.annotateArg v le.ty).tshift 0 (idx + 1))
              | none => .ok t'
          | none => .ok t'
      | .leaf (.gvar m? nm ls) =>
          match lookupGlobalInfo globals curMod impMods m? nm with
          | some g =>
              match g.body? with
              | some b =>
                  if ls.length == g.levelParams.length then
                    go ((st.annotateArg b g.ty).lsubst (g.levelParams.zip ls))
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
            | .lam _ A body => go (body.tsubst1 0 (st.annotateArg u A))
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
              let least := l.withoutMeta id
              if !least.occursMeta id then .ok (solveLvlMeta st id least)
              else .ok { st with postponedLvls := (a, b) :: st.postponedLvls }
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
      | .unOp .cList a | .unOp .cTrunc a => go lctx a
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
      | .truncRec _ C _ _ _ sc | .quotRec _ C _ _ _ _ sc
      | .pushoutRec _ C _ _ _ _ _ _ _ sc =>
          .ok (some (C.tsubst1 0 sc))
      | .idRec _ _ C _ _ _ e => do
          match ← goWhnf lctx e with
          | some (.id _ _ a1) => .ok (some (C.tsubst2 a1 e))
          | _ => .ok none
      | .coe _ A _ r' _ | .com _ A _ r' _ _ _ _ => .ok (some (A.dsubst1 0 r'))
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
    passing `Validate.lamWild` and core `Resolve.lookupLocal`). -/
def pickFreshWildName (lctx : List LocalEntry) (globals : List GlobalInfo)
    (extraAvoid : List Name := []) : Name :=
  pickFreshAvoiding freshWildName
    (lctx.map (·.name) ++ globals.map (·.name) ++ extraAvoid) lctx.length

/-- Pick the first name `mk k`, starting at the local context depth, that no local, global or
    `extraAvoid` name uses. Generated binders (`_ih<k>`, `_m<k>`) are core-only, so a collision
    with an author's name would capture it (defect `D4`, 2026-11-26 review; Issues #21, #29). -/
def pickFreshGenName (mk : Nat → Name) (lctx : List LocalEntry) (globals : List GlobalInfo)
    (extraAvoid : List Name := []) : Name :=
  pickFreshAvoiding mk
    (lctx.map (·.name) ++ globals.map (·.name) ++ extraAvoid) lctx.length


/-- Apply `k` copies of `lift` to a universe code. -/
def applyLifts : Nat → ETm → ETm
  | 0, a => a
  | k + 1, a => .unOp .lift (applyLifts k a)

/-- A level that every code of the type `T` is above: the maximum of `succ j` over the universes `U j` that `reifyCode`
    makes codes of. It is `0` if there is none. -/
def universesIn : ETm → ELvl
  | .leaf (.u j) => .succ j
  | .unOp .list A | .unOp .trunc A | .pathP _ A _ _ | .id A _ _ => universesIn A
  | .binOp .sum A B | .pi _ _ A B | .sigma _ A B | .quot A _ _ B | .glue _ A _ B => (universesIn A).join (universesIn B)
  | .pushout A B C _ _ => ((universesIn A).join (universesIn B)).join (universesIn C)
  | _ => .zero

/-- Reify an `ETm` type expression into a level-`l` Tarski code (`U l`) when structurally possible.
    Handles all `F1`–`F6b` type formers (`Empty`, `Unit`, `Bool`, `Nat`, `S1`, `U j` for `j < l`,
    `Sum`, `List`, `Trunc`, `Quot`, `Pushout`, `Pi`, `Sigma`, `PathP`, `Id`, `Glue`, and `El a`). When `l` is
    positive, a universe whose level defaults to `0` has a code there. When reifying a
    ground base type at an unsolved level meta `id`, records `id` in `reifiedBaseLvls`. If `l` is an unsolved level
    meta and the type has a universe in it, the caller has to solve `l`, as `reifyType` does. -/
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
            if !j'.occursMeta id then .ok (some (st, .leaf (.cU l' j')))
            else .ok none
        -- `j'` will be `0` unless something else fixes it, and then the kernel compares the levels. It is
        -- the level of `Nat = Nat` in `(Nat = Nat) = (Nat = Nat)` (#656).
        | .succ _ =>
            match j' with
            | .lmeta id => .ok (if st.reifiedBaseLvls.contains id then some (st, .leaf (.cU l' j')) else none)
            | _ => .ok none
        | _ => .ok none
  | .unOp .el a => .ok (some (st, a))
  | .unOp .list A => do
      match ← reifyCode fuel lparams st l A with
      | some (st1, a) => .ok (some (st1, .unOp .cList a))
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

/-- `reifyCode`, for a type `T` in the context `lctx`. If `l` is an unsolved level meta and `T` has universes in it, it
    is solved by the least level above all of them at which every part of `T` has a code. The first universe alone
    does not say it: `Pi (A : U u) (B : U v) -> B` is in `U (succ (max u v))`. -/
def reifyType (fuel : Nat) (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) (lctx : List LocalEntry) (l : ELvl) (T : ETm) : BudgetRes (Option (ElabState × ETm)) := do
  match ← reifyCode fuel lparams st l T with
  | none => .ok none
  | some (st1, code) =>
      match universesIn T, ← zonkLvl fuel st1 l with
      | .zero, _ => .ok (some (st1, code))
      | above, .lmeta id => do
          let parts := match ← inferETmType? fuel globals curMod impMods st1 lctx code with
            | some (.leaf (.u l')) => l'
            | _ => .zero
          let least := (← zonkLvl fuel st1 (above.join parts)).withoutMeta id
          if least.occursMeta id then .ok none else .ok (some (solveLvlMeta st1 id least, code))
      | _, _ => .ok (some (st1, code))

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

/-! ## 3b. First-Order Approximation (`M10.0u`, defect `D12`) -/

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

/-- `f` applied to `args`, with a `fun` at its head applied for each argument. With `annotate`, an argument whose type the
    kernel can't infer gets it from the `fun`, as in `ElabState.annotateArg`: `snd (a, b)` alone would be refused. -/
def betaSpine (annotate : Bool) : ETm → List ETm → ETm
  | .lam _ A b, u :: us => betaSpine annotate (b.tsubst1 0 (if annotate then annotateAt u A else u)) us
  | f, us => us.foldl (.binOp .app) f

/-- `t` with the definition at its head replaced by its body, once, and `none` if no definition stands
    there. Unlike `eWhnf`, which goes on until nothing is left to unfold, this keeps the names inside. -/
def unfoldHead? (annotate : Bool) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName) (t : ETm) : Option ETm :=
  let (h, args) := eAppSpine t []
  match transparentHead? globals curMod impMods h with
  | some (g, ls) =>
      if ls.length == g.levelParams.length then
        g.body?.map fun b => betaSpine annotate (b.lsubst (g.levelParams.zip ls)) args
      else none
  | none => none

/-- Whether `g1` is declared after `g2`. The newest declaration comes first in `globals`. -/
def declaredAfter (g1 g2 : GlobalInfo) : List GlobalInfo → Bool
  | [] => false
  | g :: gs =>
      if nameEq g.name g1.name && modNameEq g.mod g1.mod then !(nameEq g1.name g2.name && modNameEq g1.mod g2.mod)
      else if nameEq g.name g2.name && modNameEq g.mod g2.mod then false
      else declaredAfter g1 g2 gs

/-- `a` and `b`, with the definitions at their heads unfolded until both apply the same one. Of two
    different ones, the one declared later is unfolded, since it can be defined by the other but not the
    other way round. So a name `T` for `IsGroup plus zero neg` meets `IsGroup ?p ?z ?n` at `IsGroup`
    (#670). Where no common definition is met, the pair is returned as it was.
    Lean's kernel also chooses which side to unfold, by the height of the two definitions (lazy delta reduction). -/
def alignHeads (annotate : Bool) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName) :
    Nat → ETm → ETm → Option (ETm × ETm)
  | 0, _, _ => none
  | n + 1, a, b =>
      match transparentHead? globals curMod impMods (eAppSpine a []).1,
            transparentHead? globals curMod impMods (eAppSpine b []).1 with
      | some (g1, _), some (g2, _) =>
          if modNameEq g1.mod g2.mod && nameEq g1.name g2.name then some (a, b)
          else if declaredAfter g1 g2 globals then
            (unfoldHead? annotate globals curMod impMods a).bind fun a' => alignHeads annotate globals curMod impMods n a' b
          else (unfoldHead? annotate globals curMod impMods b).bind fun b' => alignHeads annotate globals curMod impMods n a b'
      | _, _ => none

/-- The precondition of the first-order approximation, in one place. When `a` and `b`, looking through a
    shared `El`, apply the same transparent global to the same number of arguments, with at least
    one level or term argument, returns that global and both sides' level and term arguments. -/
def sameHeadSpines? (annotate : Bool) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (a b : ETm) : Option (GlobalInfo × (List ELvl × List ETm) × (List ELvl × List ETm)) :=
  let (a0, b0) := match a, b with
    | .unOp .el x, .unOp .el y => (x, y)
    | _, _ => (a, b)
  let (a0, b0) := (alignHeads annotate globals curMod impMods globals.length a0 b0).getD (a0, b0)
  let (h1, as1) := eAppSpine a0 []
  let (h2, as2) := eAppSpine b0 []
  match transparentHead? globals curMod impMods h1, transparentHead? globals curMod impMods h2 with
  | some (g1, ls1), some (g2, ls2) =>
      if modNameEq g1.mod g2.mod && nameEq g1.name g2.name && ls1.length == ls2.length
          && as1.length == as2.length && (!as1.isEmpty || !ls1.isEmpty) then
        some (g1, (ls1, as1), (ls2, as2))
      else none
  | _, _ => none

/-- Whether the first-order approximation applies to `a` and `b` (`sameHeadSpines?`). -/
def isSameHeadPair (annotate : Bool) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (a b : ETm) : Bool :=
  (sameHeadSpines? annotate globals curMod impMods a b).isSome

/-- **First-order approximation.** When `a` and `b`, looking through a shared `El`, apply the same
    transparent global to the same non-zero number of arguments, unify the level arguments and
    then the arguments pairwise with `go`. The resulting state is returned only when it postpones
    no new term or level constraint; otherwise `none`. `unify` calls this only after comparing the
    unfoldings postponed a new constraint or failed, and keeps that result when this returns `none`. -/
def unifySameHeadArgs? (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName)
    (impMods : List ModName) (go : ElabState → ETm → ETm → Except SurfaceElabErr ElabState)
    (st : ElabState) (a b : ETm) : Except SurfaceElabErr (Option ElabState) :=
  match sameHeadSpines? st.annotate globals curMod impMods a b with
  | some (_, (ls1, as1), (ls2, as2)) => do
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
  | none => .ok none

/-- `t` with each `let`-bound local of `lctx` that occurs in it replaced by its value, and whether
    any was (issue #427). `ring` and `linarith` compare atoms syntactically, so without this a
    name `a` bound by `let a := a0` is an atom apart from `a0`. The value of the local at index
    `k` lives below it, so it is shifted by `k + 1`; it may name later locals, which the
    ascending fold then replaces as well. Both sides are definitionally equal by zeta. The
    tactics unfold only after a first attempt on the terms as written fails. The locals in `keep` stay. -/
def zetaLetLocals (lctx : List LocalEntry) (t : ETm) (keep : List Nat := []) : ETm × Bool :=
  (List.range lctx.length).foldl (fun (acc : ETm × Bool) k =>
    match (lctx[k]?).bind (·.val?) with
    | some v =>
        if keep.contains k || acc.1.countVar k == 0 then acc
        else ((acc.1.tshift (k + 1) 1).tsubst1 k (v.tshift 0 (k + 1)), true)
    | none => acc) (t, false)

/-- `invertPattern`, and if `t` mentions a local that `?m` can't, once more with the `let`-bound ones among
    those replaced by their values. A `let` that names a part of an expression then leaves the omitted
    arguments around it as solvable as before (#670). Not while a metavariable is open in `t` or in a value: with
    the value in its spine it may no longer be a pattern (`?A n n`), and nothing could solve it. The equation is
    then postponed, and tried again when more is solved. -/
def solveThroughLets (fuel : Nat) (st : ElabState) (lctx : List LocalEntry) (dPat tPat : List Nat)
    (t : ETm) : BudgetRes (Option ETm) :=
  match invertPattern 0 0 dPat tPat t with
  | some sol => .ok (some sol)
  | none =>
      let (t', changed) := zetaLetLocals lctx t tPat
      if changed then
        (zonk fuel st t').map fun t' => if t'.hasAnyMeta then none else invertPattern 0 0 dPat tPat t'
      else .ok none

/-- True iff `a` and `b` (peeling outer `El`) apply the exact same resolved declared `structure`
    head (`structMeta?.isSome`) with matching level and term arities (`M10.3` Criterion 1). -/
def hasSameStructHead (annotate : Bool) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (a b : ETm) : Bool :=
  match sameHeadSpines? annotate globals curMod impMods a b with
  | some (g, _, _) => g.structMeta?.isSome
  | none => false

/-! ## 4. Face-Monotonic Miller Pattern Unifier & Constraint Draining -/

private def lctxHasMeta (lctx : List LocalEntry) : Bool :=
  lctx.any fun le =>
    match le.val? with
    | some v => v.hasAnyMeta || v.hasAnyLvlMeta
    | none => false

/-- Whether `t` is `El ?m …`. Unifying it against a type reads the universe of `?m`'s type
    (`reifyCode` below), which a later solution can change although `t` zonks to itself. It is the
    one postponement in `unifyWith` that depends on more than the zonked sides and `lctx`, and it
    always postpones the pair with `El ?m …` on top. -/
private def isElMeta : ETm → Bool
  | .unOp .el (.emeta ..) => true
  | _ => false

/-- `El ?m …` and `El c`, on either side, where `c` applies a transparent global: the metavariable, its
    spine and `c`. Not if `c` names a declaration of a module that this one doesn't import, because the
    solution is written into this module. -/
private def elMetaAgainstName? (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName) :
    ETm → ETm → Option (Nat × List EDim × List ETm × ETm)
  | .unOp .el (.emeta id ds ts), .unOp .el c | .unOp .el c, .unOp .el (.emeta id ds ts) =>
      match (eAppSpine c []).1 with
      | .leaf (.gvar m? n _) =>
          let hidden : ELeaf → Bool
            | .gvar (some m) _ _ => !(modNameEq m curMod || impMods.any (modNameEq m))
            | _ => false
          if ((lookupGlobalInfo globals curMod impMods m? n).bind (·.body?)).isSome && !c.occursMeta id
              && !c.anyLeaf hidden
          then some (id, ds, ts, c) else none
      | _ => none
  | _, _ => none

/-- **Face-monotonic Miller pattern unifier:**
    - Reports `.error (.outOfFuel ...)` when `fuel` is exhausted (`Issue #21`).
    - Rejects occurs-check violations (`metaScopeEscape`).
    - Freezes metavariables under strictly stronger faces (`faceMonotonic = false` via `entailsDec`).
    - Rejects term/dim scope escapes (`invertPattern = none`), recording `sawScopeEscape`.
    - Delegates meta-free conversion to the verified core kernel when `checkMetaFree = false`
      (preserving exact `KernelError` diagnostics and avoiding redundant elaboration-time unfolding
      of large cubical/recursive proofs like `examples/BinNat.fj`).
    - First-order approximation (`unifySameHeadArgs?`): if comparing the unfoldings postponed a new constraint
      or failed (other than `outOfFuel`), at least one side contains a term or level metavariable,
      and both apply the same transparent global (resolved, so `M.f` and `f` agree), the arguments
      are unified pairwise (with `checkMetaFree = true` so mismatched meta-free sibling arguments
      reject the guess) and that result is kept when it postpones nothing new. Outside a guess
      and the eager fallback this happens only later, in `trySameHeadCands` (Issue #12, #282);
      the structure-head path of `M10.3` still tries the arguments first. -/
def unifyWith (fuel retries : Nat) (checkMetaFree : Bool) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (lhs rhs : ETm) : Except SurfaceElabErr ElabState :=
  match fuel with
  | 0 => .error (.outOfFuel mod decl sp)
  | fuel + 1 => do
      let lift {α : Type} (r : BudgetRes α) : Except SurfaceElabErr α := r.toExcept mod decl sp
      let go := unifyWith fuel retries checkMetaFree mod decl sp lparams globals curMod impMods
      let a ← lift (zonk (fuel + 1) st lhs)
      let b ← lift (zonk (fuel + 1) st rhs)
      if a == b then .ok st
      -- Two spellings of one global, `M.f` and `f`, are the same term: stored bodies are qualified
      -- (Issue #50) and source terms are not. Without this, a meta-free pair that differs only in
      -- spelling inside a stuck term stays postponed, and a deferred first-order approximation is refused
      -- (Issue #12, `wlrnat_V` in `lib/Foundations/Syllepsis.fj`). Only an argument attempt
      -- (`checkMetaFree`) needs it: elsewhere the next branch leaves a pair with no term or level
      -- metavariable, and no metavariable in a local definition's value, to the kernel, which
      -- resolves both spellings. Qualifying both sides costs a copy of each, so it is tried only
      -- there (PR #277 review: 11 % of the corpus time when tried on every mismatch).
      else if checkMetaFree && !a.hasAnyMeta && !b.hasAnyMeta
          && qualifyGlobalRefs globals curMod impMods a == qualifyGlobalRefs globals curMod impMods b then .ok st
      else if !checkMetaFree && !a.hasAnyMeta && !b.hasAnyMeta && !a.hasAnyLvlMeta && !b.hasAnyLvlMeta
          && !lctxHasMeta lctx then
        -- No metavariables to solve on either side; verified core kernel decides conversion.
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
                        match ← lift (solveThroughLets (fuel + 1) st lctx dPat tPat t) with
                        | some sol =>
                            -- The type of `?m` is written on a constructor form when
                            -- `annotate` is set, as for an argument of a β-redex (issue #473).
                            let st1 := solveMetaEntry st id (m.ty?.elim sol (st.annotateArg sol))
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
                            -- `t` may be an unknown of its own, made under a binder that `?m` is outside of. Then `t` is
                            -- the one to solve (#670).
                            if (match t with | .emeta _ _ ts' => Nat.blt ts.length ts'.length | _ => false) then
                              go d Φ lctx st t (.emeta id ds ts)
                            else
                              -- Term or dimension binder scope escape!
                              .ok { st with postponed := ⟨d, Φ, lctx, a, b⟩ :: st.postponed, sawScopeEscape := true }
                    | _, _ =>
                        -- Non-pattern spine (endpoint `0`/`1` or duplicate var): postpone
                        .ok { st with postponed := ⟨d, Φ, lctx, a, b⟩ :: st.postponed }
        | _, _ =>
            -- M10.3 Criterion 1: keep declared structures folded during inference by trying
            -- first-order approximation first (falling back to unfolding if needed).
            -- This is the one first-order approximation made outside `trySameHeadCands`, a guess, and the
            -- eager fallback. Deferring it like the others (Issue #282, measured 2026-12-16)
            -- accepts the same 69 corpus files and 21 probes, but solves implicits from the
            -- unfoldings, so core changes in 6 library files (`fst X` where the statement of
            -- `dcpo_partial_order_rel` says `DCPO_dcpo_carrier X`), and the corpus takes 28.0 s
            -- against 17.8 s (`docs/design/same-head-unification.md` §6).
            let foldedStruct? : Except SurfaceElabErr (Option ElabState) :=
              -- In a guess also without metavariables: `IsMonoid add 0` and `IsMonoid plus_nat zero_nat` agree
              -- argument by argument, but not after unfolding the structure (#670).
              if retries > 0
                  && (checkMetaFree || a.hasAnyMeta || b.hasAnyMeta || a.hasAnyLvlMeta || b.hasAnyLvlMeta)
                  && hasSameStructHead st.annotate globals curMod impMods a b then
                let retry := unifyWith fuel (retries - 1) true mod decl sp lparams globals curMod impMods d Φ lctx
                unifySameHeadArgs? (fuel + 1) mod decl sp lparams globals curMod impMods retry st a b
              else .ok none
            -- Solve an omitted type by the name that the other side has, `Two` or `Fin 3`, and not by what
            -- the name unfolds to (#566). Fields and instances are found by the name, and the unfolding can
            -- mention declarations of modules that this one doesn't import. If the name's universe isn't
            -- the metavariable's, or the name is out of its scope, the unfolding is tried as before.
            let named? : Except SurfaceElabErr (Option ElabState) :=
              match elMetaAgainstName? globals curMod impMods a b with
              | none => .ok none
              | some (id, ds, ts, c) => do
                  let some mTy := (lookupMeta st id).bind (·.ty?) | .ok none
                  let some cTy ← lift (inferETmType? (fuel + 1) globals curMod impMods st lctx c) | .ok none
                  let mTyW ← lift (eWhnf (fuel + 1) globals curMod impMods st lctx (mTy.instSpine ds ts))
                  let cTyW ← lift (eWhnf (fuel + 1) globals curMod impMods st lctx cTy)
                  let solved : Except SurfaceElabErr ElabState := do
                    -- Two universes without a metavariable are compared here too, not left to the kernel.
                    let st1 ← unifyWith fuel retries true mod decl sp lparams globals curMod impMods d Φ lctx st mTyW cTyW
                    go d Φ lctx st1 (.emeta id ds ts) c
                  match solved with
                  | .ok s =>
                      .ok (if s.postponed.length == st.postponed.length
                        && s.postponedLvls.length == st.postponedLvls.length then some s else none)
                  | .error (.outOfFuel m n sp) => .error (.outOfFuel m n sp)
                  | .error _ => .ok none
            match ← foldedStruct? with
            | some s => .ok s
            | none =>
            match ← named? with
            | some s => .ok s
            | none =>
            -- Compare the unfoldings first, exactly as before `M10.0u`.
            let unfolded : Except SurfaceElabErr ElabState := do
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
                          match ← lift (reifyType (fuel + 1) lparams globals curMod impMods st lctx lvl T) with
                          | some (st1, code) => go d Φ lctx st1 (.emeta id ds ts) code
                          | none => .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                      | _, _ => .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
                | .unOp .el (.emeta id ds ts), T | T, .unOp .el (.emeta id ds ts) => do
                    let lvl ← match (lookupMeta st id).bind (·.ty?) with
                      | some mTy => do
                          match ← lift (eWhnf (fuel + 1) globals curMod impMods st lctx (mTy.instSpine ds ts)) with
                          | .leaf (.u l) => .ok l | _ => .ok .zero
                      | none => .ok .zero
                    match ← lift (reifyType (fuel + 1) lparams globals curMod impMods st lctx lvl T) with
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
                | .squash x1 y1 r1, .squash x2 y2 r2 =>
                    if r1 == r2 then do
                      let st1 ← go d Φ lctx st x1 x2
                      go d Φ lctx st1 y1 y2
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
                    -- Postpone deep cubical mismatches (if meta-free, verified core kernel checks conversion)
                    .ok { st with postponed := ⟨d, Φ, lctx, a', b'⟩ :: st.postponed }
            -- First-order approximation (`M10.0u`, defect `D12`): never mask an `.outOfFuel` error. The guess
            -- is deferred (Issue #12): the pair is recorded and `drainPostponed` tries it once nothing
            -- else makes progress (`trySameHeadCands`), so a later argument can decide the implicit
            -- first. When the unfoldings fail outright (only an occurs check, `metaScopeEscape`, or
            -- a missing metavariable fails here), the pair is also postponed, so it is checked
            -- again once the guess or another constraint has solved its metavariables, and the
            -- guess is still made only in `trySameHeadCands` (Issue #282). The arguments are
            -- tried at once only inside a guess (`checkMetaFree`), so the nested pair `neg ?b`
            -- against `neg true` within `neg (neg ?b)` is not dropped with the outer guess, and in
            -- the eager fallback (`eagerSameHead`, `elabSurfaceDecl`). The structure-head path above is
            -- the one guess outside these that stays eager (see there).
            let gotStuck : Bool :=
              match unfolded with
              | .ok s => s.postponed.length != st.postponed.length
                  || s.postponedLvls.length != st.postponedLvls.length
              | .error (.outOfFuel _ _ _) => false
              | .error _ => true
            if retries > 0 && gotStuck
                && (a.hasAnyMeta || b.hasAnyMeta || a.hasAnyLvlMeta || b.hasAnyLvlMeta) then
              let retry := unifyWith fuel (retries - 1) true mod decl sp lparams globals curMod impMods d Φ lctx
              -- A function, so the guess is computed only where it is used: a strict `let` made
              -- it on every deferred pair and doubled the corpus time.
              let guessNow (_ : Unit) : Except SurfaceElabErr ElabState := do
                match ← unifySameHeadArgs? (fuel + 1) mod decl sp lparams globals curMod impMods retry st a b with
                | some s => .ok s
                | none => unfolded
              let deferrable := !checkMetaFree && !st.eagerSameHead && isSameHeadPair st.annotate globals curMod impMods a b
              match unfolded with
              | .ok s =>
                  if deferrable then
                    .ok { s with sameHeadCands := ⟨d, Φ, lctx, a, b⟩ :: s.sameHeadCands }
                  else guessNow ()
              | .error _ =>
                  if deferrable then
                    .ok { st with postponed := ⟨d, Φ, lctx, a, b⟩ :: st.postponed,
                                  sameHeadCands := ⟨d, Φ, lctx, a, b⟩ :: st.sameHeadCands }
                  else guessNow ()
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
    (st : ElabState) (lhs rhs : ETm) : Except SurfaceElabErr ElabState :=
  unifyWith fuel sameHeadRetries false mod decl sp lparams globals curMod impMods d Φ lctx st lhs rhs

/-- Which deferred same-head pairs a drain may guess at its fixed point (Issue #12). -/
inductive GuessMode where
  /-- None: the caller may still supply the deciding argument (a tactic step with goals open). -/
  | none
  /-- Every pair: the end of a declaration or tactic block, or a step that needs every solution. -/
  | all
  /-- Only pairs that mention one of these metavariables: elaboration needs a type that is stuck
      on them, and an unrelated pair may still be decided by a later argument. -/
  | touching (ids : List Nat)

/-- Whether solving metavariables cannot change the shape of `w`, a type in weak head normal
    form: it shows its former, or it is headed by a local variable or a global that does not
    unfold. Otherwise it is stuck, for instance on a `match` over a metavariable. -/
def isRigidTypeHead (w : ETm) : Bool :=
  match w with
  | .pi .. | .sigma .. | .pathP .. | .id .. | .quot .. | .pushout .. | .glue .. | .leaf _ => true
  | .binOp .sum _ _ | .unOp .list _ | .unOp .trunc _ => true
  | _ =>
      let w0 := match w with | .unOp .el x => x | _ => w
      match (eAppSpine w0 []).1 with
      | .lvar _ | .leaf (.gvar ..) => true
      | _ => false

/-- A type that is itself an unsolved metavariable, `?A` or `El ?A`. -/
def isBareTypeMeta : ETm → Bool
  | .emeta .. | .unOp .el (.emeta ..) => true
  | _ => false

/-- Whether a step that needs the shape of `w` (a type in weak head normal form) should drain on
    demand first: same-head pairs are deferred and `w` is stuck on a metavariable. An unsolved type
    metavariable (`?T`, `El ?T`) is not stuck in this sense: the shape checks unify it with the
    shape they need, and retry on failure (`ElabEnv.shapeRetry`, `TacticCtx.whnfShape`). -/
def needsOnDemand (st : ElabState) (w : ETm) : Bool :=
  !st.sameHeadCands.isEmpty && w.hasAnyMeta && !isRigidTypeHead w && !isBareTypeMeta w

/-- The unsolved term metavariables that occur in `t`, for `GuessMode.touching`. -/
def unsolvedMetasIn (st : ElabState) (t : ETm) : List Nat :=
  if t.hasAnyMeta then
    st.metas.filterMap fun m => if m.sol.isNone && t.occursMeta m.id then some m.id else none
  else []

/-- Try the deferred same-head pairs (`ElabState.sameHeadCands`) that `mode` allows, oldest first.
    The first whose argument unification succeeds and postpones nothing new is removed from the
    list, and `(true, state)` is returned. Pairs with no metavariable left are dropped from the
    list either way. `.outOfFuel` propagates. -/
def trySameHeadCands (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (mode : GuessMode) (st : ElabState) : Except SurfaceElabErr (Bool × ElabState) :=
  let allowed (a b : ETm) : Bool :=
    match mode with
    | .none => false
    | .all => true
    | .touching ids => ids.any fun i => a.occursMeta i || b.occursMeta i
  -- `kept` holds the pairs already passed over, newest first, like `sameHeadCands`.
  let rec go : List PostponedConstraint → List PostponedConstraint →
      Except SurfaceElabErr (Bool × ElabState)
    | kept, [] => .ok (false, { st with sameHeadCands := kept })
    | kept, c :: rest => do
        let a ← (zonk fuel st c.lhs).toExcept mod decl sp
        let b ← (zonk fuel st c.rhs).toExcept mod decl sp
        if !(a.hasAnyMeta || b.hasAnyMeta || a.hasAnyLvlMeta || b.hasAnyLvlMeta) then go kept rest
        else if !allowed a b then go (c :: kept) rest
        else
          let st0 := { st with sameHeadCands := (kept.reverse ++ rest).reverse }
          let retry := unifyWith fuel (sameHeadRetries - 1) true mod decl sp lparams globals curMod
            impMods c.d c.Φ c.lctx
          match ← unifySameHeadArgs? fuel mod decl sp lparams globals curMod impMods retry st0 a b with
          | some s => .ok (true, s)
          | none => go (c :: kept) rest
  go [] st.sameHeadCands.reverse

/-- Retry postponed term and universe-level unification constraints until a fixed point.
    Reports `.error (.outOfFuel ...)` if constraints remain and `fuel` runs out while still
    making progress (`Issue #21`). At a fixed point it tries the deferred same-head pairs that
    `mode` allows (`trySameHeadCands`) and continues if one applies. -/
def drainPostponed (fuel unifyFuel : Nat) (mod : ModName) (decl : Name) (sp : Span)
    (lparams : List Name) (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
    (st : ElabState) (mode : GuessMode := .all) : Except SurfaceElabErr ElabState :=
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
        -- A constraint whose sides zonk to what was stored has seen no new solution since it was
        -- postponed, so unifying it again would postpone it again. Without this skip, each
        -- deferred first-order approximation re-unified every postponed constraint (Issue #12).
        let st1 ← queue.foldlM
          (fun acc c => do
            let za ← (zonk unifyFuel acc c.lhs).toExcept mod decl sp
            let zb ← (zonk unifyFuel acc c.rhs).toExcept mod decl sp
            if za == c.lhs && zb == c.rhs && !lctxHasMeta c.lctx
                && !isElMeta za && !isElMeta zb then
              .ok { acc with postponed := c :: acc.postponed }
            else
              unify unifyFuel mod decl sp lparams globals curMod impMods c.d c.Φ c.lctx acc c.lhs c.rhs)
          stL
        let madeProgress :=
          countSolvedMetas st1 > solvedBefore ||
          countSolvedLvlMetas st1 > lvlSolvedBefore ||
          st1.postponed.length < queue.length ||
          st1.postponedLvls.length < lvlQueue.length
        if madeProgress then
          drainPostponed fuel unifyFuel mod decl sp lparams globals curMod impMods st1 mode
        else
          -- At the fixed point, try a deferred same-head pair (Issue #12).
          match ← trySameHeadCands unifyFuel mod decl sp lparams globals curMod impMods mode st1 with
          | (true, st2) => drainPostponed fuel unifyFuel mod decl sp lparams globals curMod impMods st2 mode
          | (false, st2) => .ok st2


end Feijoa.Frontend.Surface

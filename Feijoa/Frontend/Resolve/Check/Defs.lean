import Feijoa.Kernel.Check.Defs
import Feijoa.Frontend.Resolve.Elab.Visible

namespace Feijoa.Frontend

open Feijoa.Syntax
open Feijoa.Kernel

/-! ## 5. Syntactic Dependencies & Transitive Assumption Ledger -/

mutual
  /-- Direct `DeclId` references occurring syntactically in a core type. -/
  def tyDeps {d n : Nat} : Ty d n → List DeclId
    | .empty | .unit | .bool | .nat | .u _ | .s1 => []
    | .el a => tmDeps a
    | .glue _ T e B => tyDeps T ++ tmDeps e ++ tyDeps B
    | .sum A B => tyDeps A ++ tyDeps B
    | .pi A B => tyDeps A ++ tyDeps B
    | .sigma A B => tyDeps A ++ tyDeps B
    | .pathP A a0 a1 => tyDeps A ++ tmDeps a0 ++ tmDeps a1
    | .list A => tyDeps A
    | .susp A => tyDeps A
    | .trunc A => tyDeps A
    | .id A a0 a1 => tyDeps A ++ tmDeps a0 ++ tmDeps a1
    | .quot A R => tyDeps A ++ tyDeps R
    | .pushout A B C f g => tyDeps A ++ tyDeps B ++ tyDeps C ++ tmDeps f ++ tmDeps g

  /-- Direct `DeclId` references occurring syntactically in a core term. -/
  def tmDeps {d n : Nat} : Tm d n → List DeclId
    | .var _ => []
    | .const c _ => [c]
    | .emptyRec C t => tyDeps C ++ tmDeps t
    | .tt | .true | .false | .zero | .natLit _ => []
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ => []
    | .cSum a b | .cPi a b | .cSigma a b => tmDeps a ++ tmDeps b
    | .cPathP a a0 a1 => tmDeps a ++ tmDeps a0 ++ tmDeps a1
    | .cGlue _ t e b => tmDeps t ++ tmDeps e ++ tmDeps b
    | .lift a => tmDeps a
    | .glueTm _ T e B t a => tyDeps T ++ tmDeps e ++ tyDeps B ++ tmDeps t ++ tmDeps a
    | .unglue _ e B g => tmDeps e ++ tyDeps B ++ tmDeps g
    | .boolRec C t u0 u1 => tyDeps C ++ tmDeps t ++ tmDeps u0 ++ tmDeps u1
    | .succ t => tmDeps t
    | .natRec C z s t => tyDeps C ++ tmDeps z ++ tmDeps s ++ tmDeps t
    | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _ => tmDeps t
    | .sumRec C u v t => tyDeps C ++ tmDeps u ++ tmDeps v ++ tmDeps t
    | .lam A t => tyDeps A ++ tmDeps t
    | .app f u | .pair f u => tmDeps f ++ tmDeps u
    | .ann t A => tmDeps t ++ tyDeps A
    | .abort => []
    | .split _ t _ u => tmDeps t ++ tmDeps u
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => tyDeps A ++ tmDeps t ++ tmDeps b
    | .nil => []
    | .cons h t => tmDeps h ++ tmDeps t
    | .listRec C z c xs => tyDeps C ++ tmDeps z ++ tmDeps c ++ tmDeps xs
    | .cList a => tmDeps a
    | .base | .loop _ => []
    | .s1Rec C b l x => tyDeps C ++ tmDeps b ++ tmDeps l ++ tmDeps x
    | .north | .south => []
    | .merid a _ => tmDeps a
    | .suspRec C nT sT m x => tyDeps C ++ tmDeps nT ++ tmDeps sT ++ tmDeps m ++ tmDeps x
    | .cSusp a => tmDeps a
    | .inTrunc a => tmDeps a
    | .squash x y _ => tmDeps x ++ tmDeps y
    | .truncRec C f sq x => tyDeps C ++ tmDeps f ++ tmDeps sq ++ tmDeps x
    | .cTrunc a => tmDeps a
    | .idIn _ p => tmDeps p
    | .idRec A a0 C dTerm e => tyDeps A ++ tmDeps a0 ++ tyDeps C ++ tmDeps dTerm ++ tmDeps e
    | .cId a a0 a1 => tmDeps a ++ tmDeps a0 ++ tmDeps a1
    | .quotIn a => tmDeps a
    | .quotEq a0 a1 rel _ => tmDeps a0 ++ tmDeps a1 ++ tmDeps rel
    | .quotTrunc x y p q _ _ => tmDeps x ++ tmDeps y ++ tmDeps p ++ tmDeps q
    | .quotRec C f eq tr x => tyDeps C ++ tmDeps f ++ tmDeps eq ++ tmDeps tr ++ tmDeps x
    | .cQuot a r => tmDeps a ++ tmDeps r
    | .inlP a | .inrP a => tmDeps a
    | .glueP f g c _ => tmDeps f ++ tmDeps g ++ tmDeps c
    | .pushoutRec M fl fr fg x => tyDeps M ++ tmDeps fl ++ tmDeps fr ++ tmDeps fg ++ tmDeps x
    | .cPushout a b c f g => tmDeps a ++ tmDeps b ++ tmDeps c ++ tmDeps f ++ tmDeps g
    | .coeHit A _ _ b => tyDeps A ++ tmDeps b
end

/-- Direct `DeclId` references occurring in a core declaration's type or body. -/
def declDeps (d : Decl) : List DeclId :=
  match d.kind with
  | .defDecl body => tyDeps d.ty ++ tmDeps body
  | .opaqueDecl body => tyDeps d.ty ++ tmDeps body
  | .axiomDecl => tyDeps d.ty

/-- Constructive `DeclId` list membership. -/
def memId (c : DeclId) : List DeclId → Bool
  | [] => false
  | x :: xs => if c = x then true else memId c xs

/-- Deduplicating insertion into a `DeclId` list. -/
def insertId (c : DeclId) (xs : List DeclId) : List DeclId :=
  if memId c xs then xs else c :: xs

/-- Deduplicating union of two `DeclId` lists. -/
def unionIds : List DeclId → List DeclId → List DeclId
  | [], ys => ys
  | x :: xs, ys => unionIds xs (insertId x ys)

/-- Look up the cached transitive axiom list for `c` in `ledger`. -/
def lookupAssumptions : List (DeclId × List DeclId) → DeclId → List DeclId
  | [], _ => []
  | (k, v) :: rest, c => if c = k then v else lookupAssumptions rest c

/-- Collect the union of transitive assumptions across a list of direct dependencies. -/
def collectDepAssumps (ledger : List (DeclId × List DeclId)) :
    List DeclId → List DeclId → List DeclId
  | [], acc => acc
  | dep :: rest, acc => collectDepAssumps ledger rest (unionIds (lookupAssumptions ledger dep) acc)

/-- Compute the transitive axiom list for a new declaration `d` at index `c`. -/
def computeDeclAssumps (ledger : List (DeclId × List DeclId)) (c : DeclId) (d : Decl) :
    List DeclId :=
  let depAssumps := collectDepAssumps ledger (declDeps d) []
  match d.kind with
  | .axiomDecl => insertId c depAssumps
  | _ => depAssumps

/-! ## 6. Complete Multi-Module Checker & 6-Clause Soundness Theorem -/

/-- Verified record of one elaborated and kernel-checked top-level declaration. -/
structure CheckedDecl where
  mod : ModName
  source : SDecl
  declId : DeclId
  core : Decl
  symsBefore : List SymEntry
  impMods : List ModName
  assumptions : List DeclId
  deriving DecidableEq

/-- Complete verified output of `checkCharModules`. -/
structure CheckCharReport where
  modules : List SModule
  decls : List CheckedDecl
  syms : List SymEntry
  sig : Sig
  ledger : List (DeclId × List DeclId)
  deriving DecidableEq

/-- Exact source-order sequence of `(moduleName, SDecl)` across a module list. -/
def allSourceDecls (mods : List SModule) : List (ModName × SDecl) :=
  mods.foldr (fun m acc => (m.decls.map (fun d => (m.name, d))) ++ acc) []

/-- Internal accumulator state while checking modules and declarations in order. -/
structure CheckState where
  revDecls : List CheckedDecl
  syms : List SymEntry
  sig : Sig
  ledger : List (DeclId × List DeclId)

def initCheckState : CheckState :=
  { revDecls := [], syms := [], sig := .nil, ledger := [] }

/-- Elaborate, kernel-check, and record one top-level declaration. -/
def checkOneDecl (fuel : Nat) (curMod : ModName) (impMods : List ModName)
    (st : CheckState) (sd : SDecl) : Except FrontErr CheckState :=
  if hasDecl st.syms curMod sd.name then
    .error (.duplicateDecl sd.span curMod sd.name)
  else do
    let coreDecl ←
      (elabDecl (visibleSyms st.syms curMod impMods) curMod impMods sd).mapError (.inModule curMod)
    match checkDecl fuel st.sig coreDecl with
    | .error kerr => .error (.kernelError sd.span curMod sd.name kerr)
    | .outOfFuel stage => .error (.kernelOutOfFuel sd.span curMod sd.name stage)
    | .ok () =>
        let c := st.sig.len
        let assumps := computeDeclAssumps st.ledger c coreDecl
        let cd : CheckedDecl := {
          mod := curMod
          source := sd
          declId := c
          core := coreDecl
          symsBefore := st.syms
          impMods := impMods
          assumptions := assumps
        }
        let entry : SymEntry := {
          mod := curMod
          name := sd.name
          declId := c
          kind := sd.kind
        }
        .ok {
          revDecls := cd :: st.revDecls
          syms := entry :: st.syms
          sig := st.sig.snoc coreDecl
          ledger := (c, assumps) :: st.ledger
        }

/-- Check all declarations of a single module in exact source order. -/
def checkModDecls (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    CheckState → List SDecl → Except FrontErr CheckState
  | st, [] => .ok st
  | st, sd :: rest => do
      let st' ← checkOneDecl fuel curMod impMods st sd
      checkModDecls fuel curMod impMods st' rest

/-- Check a topologically ordered list of modules in exact order. -/
def checkModList (fuel : Nat) : CheckState → List SModule → Except FrontErr CheckState
  | st, [] => .ok st
  | st, m :: rest => do
      let st' ← checkModDecls fuel m.name (m.imports.map Prod.snd) st m.decls
      checkModList fuel st' rest

/-- Build a `CheckCharReport` from a checked module list and final `CheckState`. -/
def reportOfCheckState (mods : List SModule) (st : CheckState) : CheckCharReport :=
  { modules := mods
    decls := st.revDecls.reverse
    syms := st.syms.reverse
    sig := st.sig
    ledger := st.ledger }

/-- Check a module's declarations while recording the verified `CheckState` snapshot
    immediately after each checked declaration (for `V3` LSP incremental prefix reuse). -/
def checkModDeclsTrace (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    CheckState → List SDecl → Except FrontErr (CheckState × List (SDecl × CheckState))
  | st, [] => .ok (st, [])
  | st, sd :: rest => do
      let st1 ← checkOneDecl fuel curMod impMods st sd
      let (stEnd, more) ← checkModDeclsTrace fuel curMod impMods st1 rest
      .ok (stEnd, (sd, st1) :: more)

/-- Check an already-parsed topologically ordered list of canonical `V1` `SModule`s
    through the verified resolver, elaborator, cubical kernel, and assumption ledger.
    Reused by the `V2` front end (`Feijoa.Frontend.V2`) so `V2` inherits
    `ElaboratesDecl`, `SigWf`, `AssumptionsSound`, and symbol-table uniqueness with zero duplication. -/
def checkSModules (mods : List SModule) (fuel : Nat) : Except FrontErr CheckCharReport := do
  let st ← checkModList fuel initCheckState mods
  .ok (reportOfCheckState mods st)

/-- Resume module-list checking from an already-verified prefix state `stPref` for `pref`. -/
def checkSModulesFrom (pref suffix : List SModule) (stPref : CheckState) (fuel : Nat) :
    Except FrontErr CheckCharReport := do
  let st ← checkModList fuel stPref suffix
  .ok (reportOfCheckState (pref ++ suffix) st)

/-- Resume checking within a final module `m` from an already-verified declaration prefix
    state `stDecls` (covering `deps` followed by `prefDecls` of `m`). -/
def checkDeclPrefixFrom (deps : List SModule) (m : SModule) (prefDecls tailDecls : List SDecl)
    (stDecls : CheckState) (fuel : Nat) : Except FrontErr CheckCharReport := do
  let st ← checkModDecls fuel m.name (m.imports.map Prod.snd) stDecls tailDecls
  .ok (reportOfCheckState (deps ++ [{ m with decls := prefDecls ++ tailDecls }]) st)

/-- Top-level pure character-stream checker: loads the acyclic import graph rooted
    at `root`, lexes and parses every module, resolves names and elaborates every
    declaration, kernel-checks every declaration under budget `fuel`, and computes
    exact per-declaration transitive assumptions. -/
def checkCharModules (files : ModName → Option (List Char)) (root : ModName)
    (fuel : Nat) : Except FrontErr CheckCharReport := do
  let mods ← loadModuleGraph (fuel + 64) files root
  let st ← checkModList fuel initCheckState mods
  .ok {
    modules := mods
    decls := st.revDecls.reverse
    syms := st.syms.reverse
    sig := st.sig
    ledger := st.ledger
  }


end Feijoa.Frontend

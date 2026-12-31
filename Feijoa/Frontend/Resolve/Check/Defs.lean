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

/-- `collectDepAssumps`, with the ledger's entries read from the tables. -/
def Tables.collectDepAssumps {syms : List SymEntry} {ledger : List (DeclId × List DeclId)}
    (t : Tables syms ledger) : List DeclId → List DeclId → List DeclId
  | [], acc => acc
  | dep :: rest, acc =>
      t.collectDepAssumps rest
        (unionIds (lookupAssumptions (t.1.assumptions.get Trie.depth dep) dep) acc)

private theorem Tables.collectDepAssumps_eq {syms : List SymEntry}
    {ledger : List (DeclId × List DeclId)} (t : Tables syms ledger) :
    ∀ deps acc, t.collectDepAssumps deps acc = Feijoa.Frontend.collectDepAssumps ledger deps acc
  | [], _ => rfl
  | dep :: rest, acc => by
      have h : ∀ l : List (DeclId × List DeclId),
          lookupAssumptions l dep = lookupAssumptions (l.filter fun e => decide (e.1 = dep)) dep := by
        intro l
        induction l with
        | nil => rfl
        | cons e l ih =>
            by_cases he : dep = e.1
            · rw [List.filter_cons_of_pos (p := fun e : DeclId × List DeclId => decide (e.1 = dep)) (decide_eq_true he.symm)]; simp only [lookupAssumptions, he, ↓reduceIte]
            · rw [List.filter_cons_of_neg (fun h => he (of_decide_eq_true h).symm), lookupAssumptions, ite_eq_right he, ih]
      rw [Tables.collectDepAssumps, t.collectDepAssumps_eq rest, Feijoa.Frontend.collectDepAssumps, h,
        h ledger, t.2]
      exact congrArg (fun l => Feijoa.Frontend.collectDepAssumps ledger rest
          (unionIds (lookupAssumptions l dep) acc))
        (Trie.filter_get_ofList Prod.fst id dep _ (fun _ h => of_decide_eq_true h) ledger)

/-- Compute the transitive axiom list for a new declaration `d` at index `c`. -/
def computeDeclAssumps (ledger : List (DeclId × List DeclId)) (c : DeclId) (d : Decl) :
    List DeclId :=
  let depAssumps := collectDepAssumps ledger (declDeps d) []
  match d.kind with
  | .axiomDecl => insertId c depAssumps
  | _ => depAssumps

/-- `computeDeclAssumps`, with the ledger's entries read from the tables. -/
def Tables.computeDeclAssumps {syms : List SymEntry} {ledger : List (DeclId × List DeclId)}
    (t : Tables syms ledger) (c : DeclId) (d : Decl) : List DeclId :=
  let depAssumps := t.collectDepAssumps (declDeps d) []
  match d.kind with
  | .axiomDecl => insertId c depAssumps
  | _ => depAssumps

theorem Tables.computeDeclAssumps_eq {syms : List SymEntry} {ledger : List (DeclId × List DeclId)}
    (t : Tables syms ledger) (c : DeclId) (d : Decl) :
    t.computeDeclAssumps c d = Feijoa.Frontend.computeDeclAssumps ledger c d := by
  rw [Tables.computeDeclAssumps, t.collectDepAssumps_eq, Feijoa.Frontend.computeDeclAssumps]

/-! ## 6. Complete Multi-Module Checker & 6-Clause Soundness Theorem -/

/-- Verified record of one elaborated and kernel-checked top-level declaration. -/
structure CheckedDecl where
  mod : ModName
  source : CoreDecl
  declId : DeclId
  core : Decl
  symsBefore : List SymEntry
  impMods : List ModName
  assumptions : List DeclId
  deriving DecidableEq

/-- Complete verified output of `checkCoreModules`. -/
structure CheckCharReport where
  modules : List CoreModule
  decls : List CheckedDecl
  syms : List SymEntry
  sig : Sig
  ledger : List (DeclId × List DeclId)
  deriving DecidableEq

/-- Exact source-order sequence of `(moduleName, CoreDecl)` across a module list. -/
def allSourceDecls (mods : List CoreModule) : List (ModName × CoreDecl) :=
  mods.foldr (fun m acc => (m.decls.map (fun d => (m.name, d))) ++ acc) []

/-- Internal accumulator state while checking modules and declarations in order. -/
structure CheckState where
  revDecls : List CheckedDecl
  syms : List SymEntry
  sig : Sig
  ledger : List (DeclId × List DeclId)
  /-- `syms` by name and `ledger` by number, for looking things up. The lists determine it. -/
  tables : Tables syms ledger := ⟨_, rfl⟩

def initCheckState : CheckState :=
  { revDecls := [], syms := [], sig := .nil, ledger := [] }

/-- Elaborate, kernel-check, and record one top-level declaration. -/
def checkOneDecl (fuel : Nat) (curMod : ModName) (impMods : List ModName)
    (st : CheckState) (sd : CoreDecl) : Except FrontErr CheckState :=
  if hasDecl (st.tables.named sd.name) curMod sd.name then
    .error (.duplicateDecl sd.span curMod sd.name)
  else do
    let coreDecl ←
      (elabDecl (namedSyms st.tables sd) curMod impMods sd).mapError (.inModule curMod)
    match checkDecl fuel st.sig coreDecl with
    | .error kerr => .error (.kernelError sd.span curMod sd.name kerr)
    | .outOfFuel stage => .error (.kernelOutOfFuel sd.span curMod sd.name stage)
    | .ok () =>
        let c := st.sig.len
        let assumps := st.tables.computeDeclAssumps c coreDecl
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
          tables := st.tables.push entry (c, assumps)
        }

/-- `checkOneDecl` in terms of the lists: the tables change what it costs, and nothing else. -/
theorem checkOneDecl_eq (fuel : Nat) (curMod : ModName) (impMods : List ModName) (st : CheckState)
    (sd : CoreDecl) :
    checkOneDecl fuel curMod impMods st sd =
      if hasDecl st.syms curMod sd.name then .error (.duplicateDecl sd.span curMod sd.name)
      else (do
        let coreDecl ← (elabDecl st.syms curMod impMods sd).mapError (.inModule curMod)
        match checkDecl fuel st.sig coreDecl with
        | .error kerr => .error (.kernelError sd.span curMod sd.name kerr)
        | .outOfFuel stage => .error (.kernelOutOfFuel sd.span curMod sd.name stage)
        | .ok () =>
            let c := st.sig.len
            let assumps := computeDeclAssumps st.ledger c coreDecl
            let cd : CheckedDecl := ⟨curMod, sd, c, coreDecl, st.syms, impMods, assumps⟩
            let entry : SymEntry := ⟨curMod, sd.name, c, sd.kind⟩
            .ok ⟨cd :: st.revDecls, entry :: st.syms, st.sig.snoc coreDecl, (c, assumps) :: st.ledger,
              st.tables.push entry (c, assumps)⟩) := by
  unfold checkOneDecl
  rw [st.tables.hasDecl_named, elabDecl_namedSyms]
  rw [show st.tables.computeDeclAssumps = computeDeclAssumps st.ledger from
    funext fun c => funext (st.tables.computeDeclAssumps_eq c)]

/-- Check all declarations of a single module in exact source order. -/
def checkModDecls (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    CheckState → List CoreDecl → Except FrontErr CheckState
  | st, [] => .ok st
  | st, sd :: rest => do
      let st' ← checkOneDecl fuel curMod impMods st sd
      checkModDecls fuel curMod impMods st' rest

/-- Check a topologically ordered list of modules in exact order. -/
def checkModList (fuel : Nat) : CheckState → List CoreModule → Except FrontErr CheckState
  | st, [] => .ok st
  | st, m :: rest => do
      let st' ← checkModDecls fuel m.name (m.imports.map Prod.snd) st m.decls
      checkModList fuel st' rest

/-- Build a `CheckCharReport` from a checked module list and final `CheckState`. -/
def reportOfCheckState (mods : List CoreModule) (st : CheckState) : CheckCharReport :=
  { modules := mods
    decls := st.revDecls.reverse
    syms := st.syms.reverse
    sig := st.sig
    ledger := st.ledger }

/-- Check a module's declarations while recording the verified `CheckState` snapshot
    immediately after each checked declaration (for the agent server's incremental prefix reuse). -/
def checkModDeclsTrace (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    CheckState → List CoreDecl → Except FrontErr (CheckState × List (CoreDecl × CheckState))
  | st, [] => .ok (st, [])
  | st, sd :: rest => do
      let st1 ← checkOneDecl fuel curMod impMods st sd
      let (stEnd, more) ← checkModDeclsTrace fuel curMod impMods st1 rest
      .ok (stEnd, (sd, st1) :: more)

/-- Check an already-parsed topologically ordered list of canonical core `CoreModule`s
    through the verified resolver, elaborator, cubical kernel, and assumption ledger.
    Reused by the surface front end (`Feijoa.Frontend.Surface`) so surface inherits
    `ElaboratesDecl`, `SigWf`, `AssumptionsSound`, and symbol-table uniqueness with zero duplication. -/
def checkCoreModules (mods : List CoreModule) (fuel : Nat) : Except FrontErr CheckCharReport := do
  let st ← checkModList fuel initCheckState mods
  .ok (reportOfCheckState mods st)

/-- Resume module-list checking from an already-verified prefix state `stPref` for `pref`. -/
def checkCoreModulesFrom (pref suffix : List CoreModule) (stPref : CheckState) (fuel : Nat) :
    Except FrontErr CheckCharReport := do
  let st ← checkModList fuel stPref suffix
  .ok (reportOfCheckState (pref ++ suffix) st)

/-- Resume checking within a final module `m` from an already-verified declaration prefix
    state `stDecls` (covering `deps` followed by `prefDecls` of `m`). -/
def checkDeclPrefixFrom (deps : List CoreModule) (m : CoreModule) (prefDecls tailDecls : List CoreDecl)
    (stDecls : CheckState) (fuel : Nat) : Except FrontErr CheckCharReport := do
  let st ← checkModDecls fuel m.name (m.imports.map Prod.snd) stDecls tailDecls
  .ok (reportOfCheckState (deps ++ [{ m with decls := prefDecls ++ tailDecls }]) st)

end Feijoa.Frontend

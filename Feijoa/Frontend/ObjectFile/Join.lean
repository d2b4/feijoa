import Feijoa.Frontend.ObjectFile.CheckModule
import Feijoa.Frontend.Resolve.Link.Separate

/-!
# Joining the separate checks of modules

`checkOver` checks one module and takes its imports as given. `joinChecks` takes what such checks
wrote and tests that they were about the same modules: each check read exactly the checked interfaces
that are being joined, and each core file was made against the interface files that belong to the
others. It checks no proof again. It lists the declarations of all the modules, with their axioms.

This file compares digests and says what the tests establish. What follows for the source is
`Feijoa.CLI.joinFiles_sound`, which relates the digests to files.
-/

namespace Feijoa.Frontend.ObjectFile

open Feijoa.Syntax
open Feijoa.Frontend.Surface

/-- One module's files, as the join reads them. -/
structure JoinInput where
  file : CheckedFile
  /-- The digest of the checked interface that is given. -/
  digest : ByteArray
  record : CheckRecord

def JoinInput.name (i : JoinInput) : ModName := i.file.checked.name

inductive JoinErr where
  /-- There is no file of the module that the report is about. -/
  | noRoot (root : ModName)
  | imports (err : ImportErr)
  /-- The record of `mod` is about another checked interface than the one that is given. -/
  | otherResult (mod : ModName)
  /-- The check of `mod` read another version of the checked interface of `imp`. -/
  | otherChecked (mod imp : ModName)
  /-- The core file of `mod` was made against another version of the interface file of `imp`. -/
  | otherInterface (mod imp : ModName)
  /-- The check of `mod` ran with another `--fuel` than that of the root. -/
  | otherFuel (mod : ModName)
  /-- The checked interfaces of `root` and of what it imports do not fit together. -/
  | misfit (root : ModName)
  deriving DecidableEq

/-- Test that the files of each module agree with those of the modules after it in the list, which
    are to include everything that it reaches. -/
def testAgree (fuel : Nat) : List JoinInput → Except JoinErr Unit
  | [] => .ok ()
  | i :: rest =>
      if rest.any (·.name = i.name) then .error (.imports (.twice i.name))
      else if i.record.fuel ≠ fuel then .error (.otherFuel i.name)
      else if i.record.written ≠ i.digest then .error (.otherResult i.name)
      else match i.record.read.find? fun r => !rest.any fun j => j.name = r.1 ∧ j.digest = r.2 with
        | some r => .error (.otherChecked i.name r.1)
        | none =>
            match i.record.imports.find? fun r =>
                !rest.any fun j => j.name = r.1 ∧ j.record.interface = r.2 with
            | some r => .error (.otherInterface i.name r.1)
            | none => testAgree fuel rest

/-- A declaration as a report gives it. -/
structure ReportedDecl where
  mod : ModName
  name : Name
  kind : SDeclKind
  /-- The axioms that it rests on, itself included if it is one. -/
  axioms : List (ModName × Name)
  deriving DecidableEq

structure JoinReport where
  /-- The root and everything that it reaches, each module after its imports. -/
  modules : List ModName
  /-- Every declaration of these modules, in that order. -/
  decls : List ReportedDecl
  deriving DecidableEq

/-- The declarations that `view` holds, the first one first. -/
def reportedDecls (view : CheckState) : List ReportedDecl :=
  let entries := view.syms.reverse
  let labels := (entries.map fun e => (e.mod, e.name)).toArray
  entries.map fun e => {
    mod := e.mod, name := e.name, kind := e.kind
    axioms := (lookupAssumptions view.ledger e.declId).filterMap (labels[·]?) }

/-- The files of `root` and of everything that it reaches, the root first and each module before its
    imports. -/
def joinOrder (root : ModName) (inputs : List JoinInput) : Except JoinErr (List JoinInput) :=
  match inputs.find? (·.name = root) with
  | none => .error (.noRoot root)
  | some r => do
      return r :: (← (importsAmong JoinInput.name (·.file.imports) inputs root r.file.imports).mapError
        .imports)

/-- Join the checks of `root` and of everything that it reaches. The files may come in any order, and
    those of other modules are ignored. -/
def joinChecks (root : ModName) (inputs : List JoinInput) : Except JoinErr JoinReport := do
  let joined ← joinOrder root inputs
  testAgree ((joined.head?.map (·.record.fuel)).getD 0) joined
  match fastViewOf (joined.reverse.map (·.file.checked)) with
  | none => .error (.misfit root)
  | some view =>
      .ok { modules := joined.reverse.map (·.name), decls := reportedDecls view }

/-! ## What the tests establish -/

/-- Each module's files agree with those of the modules after it. -/
inductive Agree (fuel : Nat) : List JoinInput → Prop where
  | nil : Agree fuel []
  | cons {i : JoinInput} {rest : List JoinInput} :
      (∀ j ∈ rest, j.name ≠ i.name) → i.record.fuel = fuel → i.record.written = i.digest →
      (∀ r ∈ i.record.read, ∃ j ∈ rest, j.name = r.1 ∧ j.digest = r.2) →
      (∀ r ∈ i.record.imports, ∃ j ∈ rest, j.name = r.1 ∧ j.record.interface = r.2) →
      Agree fuel rest → Agree fuel (i :: rest)

theorem Agree.written {fuel : Nat} : ∀ {l : List JoinInput}, Agree fuel l →
    ∀ i ∈ l, i.record.written = i.digest
  | _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, .cons _ _ hw _ _ h => fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hw
      · exact h.written i hi

private theorem any_of_find_none {α β : Type} {p : α → β → Prop} [∀ r j, Decidable (p r j)]
    {l : List α} {rest : List β} (h : l.find? (fun r => !rest.any fun j => decide (p r j)) = none) :
    ∀ r ∈ l, ∃ j ∈ rest, p r j := by
  intro r hr
  have hn := List.find?_eq_none.mp h r hr
  cases ha : rest.any fun j => decide (p r j) with
  | false => rw [ha] at hn; exact absurd rfl hn
  | true =>
      obtain ⟨j, hj, hd⟩ := List.any_eq_true.mp ha
      exact ⟨j, hj, of_decide_eq_true hd⟩

theorem testAgree_sound {fuel : Nat} :
    ∀ {l : List JoinInput}, testAgree fuel l = .ok () → Agree fuel l
  | [], _ => .nil
  | i :: rest, h => by
      unfold testAgree at h
      split at h
      · cases h
      rename_i hname
      split at h
      · cases h
      rename_i hfuel
      split at h
      · cases h
      rename_i hwritten
      split at h
      · cases h
      rename_i hread
      split at h
      · cases h
      rename_i himports
      refine .cons ?_ (Decidable.not_not.mp hfuel) (Decidable.not_not.mp hwritten) ?_ ?_
        (testAgree_sound h)
      · intro j hj heq
        exact hname (List.any_eq_true.mpr ⟨j, hj, decide_eq_true heq⟩)
      · exact any_of_find_none hread
      · exact any_of_find_none himports

theorem joinOrder_sound {root : ModName} {inputs joined : List JoinInput}
    (h : joinOrder root inputs = .ok joined) :
    (∀ i ∈ joined, i ∈ inputs) ∧ ∃ r ∈ joined, r.name = root := by
  unfold joinOrder at h
  split at h
  · cases h
  rename_i r hr
  obtain ⟨used, hused, h⟩ := except_bind_ok h
  cases h
  refine ⟨fun i hi => ?_, r, List.mem_cons_self .., by simpa using List.find?_some hr⟩
  rcases List.mem_cons.mp hi with rfl | hi
  · exact List.mem_of_find?_eq_some hr
  · exact importsAmong_mem (except_mapError_ok hused) i hi

theorem joinChecks_agree {root : ModName} {inputs : List JoinInput} {report : JoinReport}
    (h : joinChecks root inputs = .ok report) :
    ∃ (fuel : Nat) (joined : List JoinInput) (view : CheckState),
      (∀ i ∈ joined, i ∈ inputs) ∧ (∃ r ∈ joined, r.name = root) ∧ Agree fuel joined ∧
      viewOf (joined.reverse.map (·.file.checked)) = some view ∧
      report = { modules := joined.reverse.map (·.name), decls := reportedDecls view } := by
  unfold joinChecks at h
  obtain ⟨joined, hjoined, h⟩ := except_bind_ok h
  obtain ⟨⟨⟩, htest, h⟩ := except_bind_ok h
  split at h
  · cases h
  rename_i view hview
  cases h
  rw [fastViewOf_eq] at hview
  exact ⟨_, joined, view, (joinOrder_sound hjoined).1, (joinOrder_sound hjoined).2,
    testAgree_sound htest, hview, rfl⟩

/-! ## The report describes the library -/

/-- `d` is what a report says about the declaration `cd` of the library with declarations `decls`: its
    module, name and kind, and the names of the axioms that it rests on. -/
def ReportedDecl.Describes (decls : List CheckedDecl) (d : ReportedDecl) (cd : CheckedDecl) : Prop :=
  d.mod = cd.mod ∧ d.name = cd.source.name ∧ d.kind = cd.source.kind ∧
  ∀ a, a ∈ d.axioms ↔ ∃ b ∈ decls, b.declId ∈ cd.assumptions ∧ (b.mod, b.source.name) = a

def entryOfDecl (cd : CheckedDecl) : SymEntry := ⟨cd.mod, cd.source.name, cd.declId, cd.source.kind⟩

theorem linkDecls_syms {f : DeclId → DeclId} :
    ∀ (cds : List CheckedDecl) {lib : CheckState}, lib.syms = lib.revDecls.map entryOfDecl →
      (linkDecls f lib cds).syms = (linkDecls f lib cds).revDecls.map entryOfDecl
  | [], _, h => h
  | cd :: cds, lib, h => linkDecls_syms (f := f) cds (lib := linkDecl f lib cd) (by
      simp [linkDecl, entryOfDecl, h])

theorem _root_.Feijoa.Frontend.Joins.syms {fuel : Nat} {modsAll ms : List CoreModule}
    {lib lib' : CheckState} (h : Joins fuel modsAll lib ms lib') :
    lib.syms = lib.revDecls.map entryOfDecl → lib'.syms = lib'.revDecls.map entryOfDecl := by
  induction h with
  | nil => exact id
  | cons _ _ _ _ _ _ ih => exact fun h => ih (linkDecls_syms _ h)

theorem mem_reportedDecls {view : CheckState} {d : ReportedDecl} :
    d ∈ reportedDecls view ↔ ∃ e ∈ view.syms, d.mod = e.mod ∧ d.name = e.name ∧ d.kind = e.kind ∧
      d.axioms = (lookupAssumptions view.ledger e.declId).filterMap fun a =>
        (view.syms.reverse[a]?).map fun e => (e.mod, e.name) := by
  simp only [reportedDecls, List.mem_map, List.mem_reverse, List.getElem?_toArray, List.getElem?_map]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl, rfl, rfl, rfl⟩
  · rintro ⟨e, he, h1, h2, h3, h4⟩
    exact ⟨e, he, by cases d; simp_all⟩

/-- A report made from a faithful view describes the declarations of the library, and leaves none out
    if the view does not. -/
theorem reportedDecls_describe {f : DeclId → DeclId} {view lib : CheckState} (hV : Exact view)
    (hL : Exact lib) (hf : Faithful f view lib) (hsyms : lib.syms = lib.revDecls.map entryOfDecl)
    (hass : ∀ cd ∈ lib.revDecls, cd.assumptions = lookupAssumptions lib.ledger cd.declId)
    (hall : ∀ e ∈ lib.syms, ∃ e' ∈ view.syms, e'.mod = e.mod ∧ e'.name = e.name) :
    (∀ cd ∈ lib.revDecls, ∃ d ∈ reportedDecls view, d.Describes lib.revDecls cd) ∧
    ∀ d ∈ reportedDecls view, ∃ cd ∈ lib.revDecls, d.Describes lib.revDecls cd := by
  have key : ∀ e ∈ view.syms, ∀ cd ∈ lib.revDecls, e.cmap f = entryOfDecl cd →
      ∀ d : ReportedDecl, d.mod = e.mod → d.name = e.name → d.kind = e.kind →
      d.axioms = ((lookupAssumptions view.ledger e.declId).filterMap fun a =>
        (view.syms.reverse[a]?).map fun e => (e.mod, e.name)) → d.Describes lib.revDecls cd := by
    intro e he cd hcd heq d h1 h2 h3 h4
    have hid : f e.declId = cd.declId := congrArg SymEntry.declId heq
    refine ⟨h1.trans (congrArg SymEntry.mod heq), h2.trans (congrArg SymEntry.name heq),
      h3.trans (congrArg SymEntry.kind heq), fun a => ?_⟩
    have hled := hf.ledger e.declId (hV.lt he)
    rw [hid, ← hass cd hcd] at hled
    rw [h4, List.mem_filterMap]
    constructor
    · rintro ⟨x, hx, hlab⟩
      obtain ⟨e2, he2, rfl⟩ := Option.map_eq_some_iff.mp hlab
      have hmem := List.mem_reverse.mp (List.mem_of_getElem? he2)
      have hlib := hf.syms e2 hmem
      rw [hsyms] at hlib
      obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hlib
      refine ⟨b, hb, ?_, ?_⟩
      · rw [show b.declId = f e2.declId from congrArg SymEntry.declId hbe, hV.at he2]
        exact (hled _).mpr ⟨x, hx, rfl⟩
      · exact Prod.ext (congrArg SymEntry.mod hbe) (congrArg SymEntry.name hbe)
    · rintro ⟨b, hb, hbid, rfl⟩
      obtain ⟨x, hx, hfx⟩ := (hled _).mp hbid
      have hlt := Nat.lt_of_le_of_lt (hV.axiomsLe _ (hV.lt he) x hx) (hV.lt he)
      obtain ⟨e2, he2, rfl⟩ := hV.entry hlt
      have heq2 : e2.cmap f = entryOfDecl b := by
        refine hL.eq_of_declId (hf.syms e2 he2) ?_ hfx
        rw [hsyms]; exact List.mem_map_of_mem hb
      refine ⟨_, hx, ?_⟩
      rw [hV.get he2]
      exact congrArg some (Prod.ext (congrArg SymEntry.mod heq2) (congrArg SymEntry.name heq2))
  constructor
  · intro cd hcd
    have hcd' : entryOfDecl cd ∈ lib.syms := by rw [hsyms]; exact List.mem_map_of_mem hcd
    obtain ⟨e, he, hm, hn⟩ := hall _ hcd'
    have heq := hL.uniq _ (hf.syms e he) _ hcd' hm hn
    let d : ReportedDecl := ⟨e.mod, e.name, e.kind,
      (lookupAssumptions view.ledger e.declId).filterMap fun a =>
        (view.syms.reverse[a]?).map fun e => (e.mod, e.name)⟩
    exact ⟨d, mem_reportedDecls.mpr ⟨e, he, rfl, rfl, rfl, rfl⟩,
      key e he cd hcd heq d rfl rfl rfl rfl⟩
  · intro d hd
    obtain ⟨e, he, h1, h2, h3, h4⟩ := mem_reportedDecls.mp hd
    have hlib := hf.syms e he
    rw [hsyms] at hlib
    obtain ⟨cd, hcd, hcde⟩ := List.mem_map.mp hlib
    exact ⟨cd, hcd, key e he cd hcd hcde.symm d h1 h2 h3 h4⟩

end Feijoa.Frontend.ObjectFile

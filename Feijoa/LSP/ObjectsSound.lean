import Feijoa.CLI.Join
import Feijoa.LSP.ElabMemoSound
import Feijoa.LSP.Objects

/-!
# Files That This Feijoa Wrote Change No Answer (`Feijoa.LSP.ObjectsSound`)

`feijoa lsp` takes elaborations from object files (`elabOfObject`). If `feijoa elaborate` wrote those
files, and no two different files or sources have the same SHA-256 digest, each of these elaborations is what the
elaborator gives (`ObjectsWritten.faithful`). So a verdict can differ from that of a server without
files only if a file does not hold what the step wrote.

The interface files may come from other runs than the core file. They need not be up to date either: an
elaboration counts only for the source and the entries with which it was made.
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile
open Feijoa.CLI

/-- Each interface was read from one of `files`, and comes with the digest of that file. -/
def ReadFrom (files : List ByteArray) (interfaces : List (Interface × ByteArray)) : Prop :=
  ∀ x ∈ interfaces, ∃ b ∈ files, decodeInterface b = .ok x.1 ∧ x.2 = sha256 b

/-- `c` was read from a core file that a run of `feijoa elaborate` wrote. Its source is among `sources`,
    and the interface files that it read and wrote are among `files`. -/
def CoreWritten (files : List ByteArray) (sources : List (List Char)) (c : CoreFile) : Prop :=
  ∃ fuel interfaces cs same program interface core,
    ReadFrom files interfaces ∧ cs ∈ sources ∧ interface ∈ files ∧
    objectFiles fuel interfaces cs same program = .ok (interface, core) ∧ decodeCore core = .ok c

/-- The server read `objects` from files that `feijoa elaborate` wrote. `files` and `sources` list the
    interface files and the sources that the server and those runs saw. No two different files have the
    same digest, and no two different sources. -/
def ObjectsWritten (objects : List ElabMemo) : Prop :=
  ∃ files sources, NoCollision files ∧
    (∀ a ∈ sources, ∀ b ∈ sources, sourceDigest a = sourceDigest b → a = b) ∧
    ∀ e ∈ objects, ∃ interfaces c cs,
    ReadFrom files interfaces ∧ CoreWritten files sources c ∧ cs ∈ sources ∧
    elabOfObject interfaces c cs = some e

private theorem encodeInterface_globals {i : Interface} {b : ByteArray} (h : encodeInterface i = some b) :
    ∃ i', decodeInterface b = .ok i' ∧ i'.globals = i.globals := by
  obtain ⟨b', _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i i' hi'
    split at h
    · rename_i hsame
      cases h
      refine ⟨i', hi', ?_⟩
      simp only [Interface.same, Bool.and_eq_true] at hsame
      have hzip : ∀ {as bs : List GlobalInfo}, (as.length == bs.length) = true →
          ((as.zip bs).all fun (x, y) => sameGlobal x y) = true → as = bs := by
        intro as
        induction as with
        | nil =>
            intro bs hl _
            cases bs with
            | nil => rfl
            | cons => cases hl
        | cons a as ih =>
            intro bs hl hall
            cases bs with
            | nil => cases hl
            | cons b bs =>
                simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
                rw [sameGlobal_eq hall.1, ih hl hall.2]
      exact hzip hsame.1.2 hsame.2
    · cases h
  · cases h

/-- What a run of `feijoa elaborate` that wrote these two files consists of. -/
private theorem objectFiles_ok {fuel : Nat} {given : List (Interface × ByteArray)} {cs : List Char}
    {same : Option Interface} {program ib cb : ByteArray}
    (h : objectFiles fuel given cs same program = .ok (ib, cb)) :
    ∃ made imports, elaborate fuel (given.map Prod.fst) cs = .ok made ∧
      encodeInterface made.interface = some ib ∧
      (made.imports.mapM fun name => do return (name, (← given.find? (·.1.name == name)).2)) = some imports ∧
      decodeCore cb = .ok { module := made.core, source := sourceDigest cs, interface := sha256 ib,
                            imports, program, fuel } := by
  obtain ⟨made, hel, h⟩ := except_bind_ok h
  cases same <;> dsimp only at h
  case' some => split at h; case' isFalse => cases h
  all_goals
    split at h
    case h_2 => cases h
    rename_i interface hi
    split at h
    case h_2 => cases h
    rename_i imports himports
    split at h
    case h_2 => cases h
    rename_i core hc
    cases h
    obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨made, imports, except_mapError_ok hel, hi, himports, readsBack_ok hc⟩

/-- An interface that the server finds by its digest. -/
private theorem fileOf_spec {files : List ByteArray} {interfaces : List (Interface × ByteArray)}
    (hread : ReadFrom files interfaces) {m : ModName} {digest : ByteArray} {i : Interface}
    (h : ((interfaces.find? fun (i, d) => i.name == m && decide (d = digest)).map Prod.fst) = some i) :
    ∃ b ∈ files, decodeInterface b = .ok i ∧ digest = sha256 b := by
  obtain ⟨⟨i', d⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨b, hb, hd, hs⟩ := hread _ (List.mem_of_find?_eq_some hf)
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨b, hb, hd, hp.2 ▸ hs⟩

/-- The server finds the interfaces that the run used, in the same order. -/
private theorem used_eq {files : List ByteArray} (hcol : NoCollision files)
    {given interfaces : List (Interface × ByteArray)} (hgiven : ReadFrom files given)
    (hread : ReadFrom files interfaces) :
    ∀ {used used' : List Interface} {imports : List (ModName × ByteArray)},
      (∀ u ∈ used, (given.map Prod.fst).find? (·.name == u.name) = some u) →
      ((used.map (·.name)).mapM fun name => do return (name, (← given.find? (·.1.name == name)).2)) =
        some imports →
      (imports.mapM fun (m, digest) =>
        (interfaces.find? fun (i, d) => i.name == m && decide (d = digest)).map Prod.fst) = some used' →
      used' = used
  | [], _, _, _, h, h' => by
      cases h; cases h'; rfl
  | u :: used, used', imports, hfind, h, h' => by
      simp only [List.map_cons, List.mapM_cons] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨⟨g, d⟩, hg, hx⟩ := Option.bind_eq_some_iff.mp hx
      cases hx
      simp only [List.mapM_cons] at h'
      obtain ⟨i, hi, h'⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨rest', hrest', h'⟩ := Option.bind_eq_some_iff.mp h'
      cases h'
      rw [used_eq hcol hgiven hread (fun v hv => hfind v (List.mem_cons_of_mem _ hv)) hrest hrest']
      obtain ⟨b, hb, hdec, hdig⟩ := fileOf_spec hread hi
      obtain ⟨b', hb', hdec', hdig'⟩ := hgiven _ (List.mem_of_find?_eq_some hg)
      cases hcol b' hb' b hb (hdig'.symm.trans hdig)
      have hgi : g = i := Except.ok.inj (hdec'.symm.trans hdec)
      have hu := hfind u List.mem_cons_self
      rw [List.find?_map] at hu
      have hu' : (given.find? (·.1.name == u.name)).map Prod.fst = some u := hu
      rw [hg] at hu'
      cases hu'
      rw [hgi]

/-- **An entry from a core file that `feijoa elaborate` wrote is what the elaborator gives.** -/
theorem elabOfObject_faithful {files : List ByteArray} {sources : List (List Char)}
    (hcol : NoCollision files)
    (hsources : ∀ a ∈ sources, ∀ b ∈ sources, sourceDigest a = sourceDigest b → a = b)
    {interfaces : List (Interface × ByteArray)} {c : CoreFile} {cs : List Char} {e : ElabMemo}
    (hread : ReadFrom files interfaces) (hwritten : CoreWritten files sources c)
    (hcs : cs ∈ sources) (he : elabOfObject interfaces c cs = some e) :
    ElabMemoInv [] e := by
  obtain ⟨fuel, given, cs', same, program, ib, cb, hgiven, hcs', hib, hmade, hdecode⟩ := hwritten
  obtain ⟨made, imports, hel, hinterface, himports, hcore⟩ := objectFiles_ok hmade
  cases hdecode.symm.trans hcore
  obtain ⟨m, used, block, hparse, hused, hblock, hglobals, hnames⟩ := elaborate_ok hel
  obtain ⟨_, hsource, he⟩ := Option.bind_eq_some_iff.mp he
  have hsource : sourceDigest cs' = sourceDigest cs := by
    unfold guard at hsource
    split at hsource
    · assumption
    · cases hsource
  cases hsources cs' hcs' cs hcs hsource
  obtain ⟨own, hown, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨used', hused', he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨surface, hsurface, he⟩ := Option.bind_eq_some_iff.mp he
  cases he
  rw [hparse] at hsurface
  cases hsurface
  rw [hnames] at himports
  cases used_eq hcol hgiven hread (importsAmong_find hused) himports hused'
  obtain ⟨b, hb, hdec, hdig⟩ := fileOf_spec hread hown
  cases hcol ib hib b hb hdig
  obtain ⟨i', hi', hglobals'⟩ := encodeInterface_globals hinterface
  cases hdec.symm.trans hi'
  obtain ⟨⟨core, globals'⟩, hmod, hblock⟩ := except_bind_ok hblock
  cases hblock
  show (elabSurfaceModule _ _ _).map _ = _
  rw [hmod, hglobals', hglobals]
  rfl

/-- **Files that `feijoa elaborate` wrote change no answer.** -/
theorem ObjectsWritten.faithful {objects : List ElabMemo} (h : ObjectsWritten objects) :
    ObjectsFaithful objects := by
  obtain ⟨files, sources, hcol, hsources, h⟩ := h
  intro e he
  obtain ⟨interfaces, c, cs, hread, hwritten, hcs, he⟩ := h e he
  exact elabOfObject_faithful hcol hsources hread hwritten hcs he

/-- A server that was given no files. -/
theorem ObjectsWritten.nil : ObjectsWritten [] :=
  ⟨[], [], (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

end Feijoa.LSP


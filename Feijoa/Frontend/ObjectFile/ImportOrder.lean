import Feijoa.Frontend.Resolve.Graph

/-!
# Finding a module's imports among the files that a command was given

A command is given files, one for each module, in any order. `importsAmong` picks those that the
module reaches and puts them in the order in which a run from source loads the modules.
-/

namespace Feijoa.Frontend.ObjectFile

inductive ImportErr where
  /-- `importer` needs the file of `imp`, and it was not given. -/
  | missing (importer imp : ModName)
  /-- Two files of one module were given. -/
  | twice (mod : ModName)
  /-- The module imports itself, directly or through others. -/
  | cycle (mod : ModName)
  deriving DecidableEq

variable {α : Type} (name : α → ModName) (imports : α → List ModName)

private def noDuplicates : List α → Except ImportErr Unit
  | [] => .ok ()
  | f :: fs => if fs.any (name · == name f) then .error (.twice (name f)) else noDuplicates fs

/-- Add the files of the modules in `needed`, which `importer` imports, to the front of `found`, so
    that each comes before those of its own imports in the list. The first argument bounds the length
    of a chain of imports. -/
private def addImports (files : List α) :
    Nat → ModName → List ModName → List α → Except ImportErr (List α)
  | 0, importer, _, _ => .error (.cycle importer)
  | k + 1, importer, needed, found =>
      needed.foldlM (init := found) fun found m =>
        if found.any (name · == m) then .ok found
        else match files.find? (name · == m) with
          | none => .error (.missing importer m)
          | some f => do return f :: (← addImports files k m (imports f) found)

/-- The files of everything that a module `m` with the imports `direct` reaches, each before those of
    its own imports. Other files are ignored. The result does not depend on the order of `files`. -/
def importsAmong (files : List α) (m : ModName) (direct : List ModName) :
    Except ImportErr (List α) := do
  noDuplicates name files
  if direct.contains m then .error (.cycle m)
  let found ← addImports name imports files (files.length + 1) m direct []
  if found.any (name · == m) then .error (.cycle m)
  .ok found

/-! ## What it finds are the files that the names stand for -/

variable {name imports}

private theorem foldlM_keeps {β γ : Type} {P : β → Prop} {step : β → γ → Except ImportErr β}
    (hstep : ∀ b c b', P b → step b c = .ok b' → P b') :
    ∀ (l : List γ) {b b' : β}, P b → l.foldlM step b = .ok b' → P b'
  | [], _, _, hb, h => by cases h; exact hb
  | c :: l, _, _, hb, h => by
      obtain ⟨b1, h1, h2⟩ := except_bind_ok h
      exact foldlM_keeps hstep l (hstep _ c b1 hb h1) h2

private theorem addImports_find {files : List α} :
    ∀ {k : Nat} {importer : ModName} {needed : List ModName} {found found' : List α},
      (∀ f ∈ found, files.find? (name · == name f) = some f) →
      addImports name imports files k importer needed found = .ok found' →
      ∀ f ∈ found', files.find? (name · == name f) = some f
  | 0, _, _, _, _, _, h => by cases h
  | k + 1, importer, needed, _, _, hfound, h => by
      refine foldlM_keeps (P := fun l => ∀ f ∈ l, files.find? (name · == name f) = some f) ?_ needed hfound h
      intro l m l' hl hstep
      split at hstep
      · cases hstep; exact hl
      split at hstep
      · cases hstep
      rename_i f hf
      obtain ⟨l1, h1, h2⟩ := except_bind_ok hstep
      cases h2
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · have hname := List.find?_some hf
        rwa [eq_of_beq hname]
      · exact addImports_find hl h1 g hg

theorem importsAmong_find {files used : List α} {m : ModName} {direct : List ModName}
    (h : importsAmong name imports files m direct = .ok used) :
    ∀ f ∈ used, files.find? (name · == name f) = some f := by
  unfold importsAmong at h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  split at h
  · cases h
  obtain ⟨found, hfound, h⟩ := except_bind_ok h
  split at h
  · cases h
  cases h
  exact addImports_find (fun _ h => absurd h List.not_mem_nil) hfound

theorem importsAmong_mem {files used : List α} {m : ModName} {direct : List ModName}
    (h : importsAmong name imports files m direct = .ok used) : ∀ f ∈ used, f ∈ files :=
  fun f hf => List.mem_of_find?_eq_some (importsAmong_find h f hf)

end Feijoa.Frontend.ObjectFile

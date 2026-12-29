import Feijoa.CLI.CheckModule
import Feijoa.Frontend.ObjectFile.Join

/-!
# `feijoa join` (`Feijoa.CLI.Join`)

Reads the checked interface and the check record of a module and of everything that it imports, tests
that the checks which wrote them were about the same modules, and reports the declarations with their
axioms. It reads no source and no core, and checks no proof.

`joinFiles_sound` says what an accepted join establishes when the records come from accepted runs of
`feijoa check-module`: what `feijoa check --core` does (`checkFilesFromCore_sound`), except that the
matcher saw only the facts about the modules that each module reaches.
-/

namespace Feijoa.CLI

open Feijoa.Rules
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile

/-- What the join reads from the files of one module. An error says whether it is about the check
    record. -/
def joinInput (g : ModuleFiles) : Except (Bool × ReadErr) JoinInput := do
  let file ← (decodeChecked g.checked).mapError (false, ·)
  let record ← (decodeRecord g.record).mapError (true, ·)
  .ok { file, digest := sha256 g.checked, record }

inductive JoinFilesErr where
  /-- The checked interface of the pair in this place, counted from 0, cannot be read, or with
      `record` its check record. -/
  | read (place : Nat) (record : Bool) (err : ReadErr)
  | join (err : JoinErr)
  deriving DecidableEq

/-- Join the checks of `root` and of everything that it imports, given the files of each. They may
    come in any order, and those of other modules are ignored. -/
def joinFiles (root : ModName) (pairs : List ModuleFiles) : Except JoinFilesErr JoinReport := do
  let inputs ← pairs.zipIdx.mapM fun (g, i) => (joinInput g).mapError fun (r, e) => .read i r e
  (joinChecks root inputs).mapError .join

def diagnosticOfJoinErr : JoinErr → Diagnostic
  | .noRoot m => importError "MISSING_INTERFACE" m
      "there is no checked interface for this module; pass --module with its files"
  | .imports e => diagnosticOfImportErr "checked interface" e
  | .otherResult m => importError "STALE_CHECKED_INTERFACE" m
      "its check record belongs to another checked interface; run feijoa check-module on this module again"
  | .otherChecked m i => importError "STALE_CHECKED_INTERFACE" m
      s!"it was checked over another version of the checked interface of '{modNameToString i}'; run feijoa check-module on this module again"
  | .otherInterface m i => diagnosticOfCoreCheckErr (.outOfDate m (some i))
  | .otherFuel m => importError "FUEL_MISMATCH" m
      "it was checked with another --fuel than the module that is reported on"
  | .misfit m => importError "STALE_CHECKED_INTERFACE" m
      "the checked interfaces of this module and its imports do not fit together; run feijoa check-module again on each of them, imports first"

structure JoinArgs where
  json : Bool := false
  root : Option ModName := none
  /-- The checked interface and the check record of each module. -/
  modules : List (System.FilePath × System.FilePath) := []

def parseJoinArgs (acc : JoinArgs) : List String → Except String JoinArgs
  | [] => .ok { acc with modules := acc.modules.reverse }
  | "--json" :: rest => parseJoinArgs { acc with json := true } rest
  | "--module" :: checked :: record :: rest =>
      parseJoinArgs { acc with modules := (⟨checked⟩, ⟨record⟩) :: acc.modules } rest
  | arg :: rest =>
      if arg = "--module" then
        .error "--module takes two files, a checked interface and a check record"
      else if arg.startsWith "-" then .error s!"unknown option '{arg}' for 'feijoa join'"
      else if acc.root.isSome then .error s!"unexpected extra positional argument '{arg}'"
      else parseJoinArgs { acc with root := some (pathToModName arg) } rest

def readJoinFiles (cfg : JoinArgs) : ExceptT Diagnostic IO (List ModuleFiles) :=
  cfg.modules.mapM fun (checked, record) =>
    return { checked := ← readObjectBytes checked, record := ← readObjectBytes record }

def diagnosticOfJoinFilesErr (cfg : JoinArgs) : JoinFilesErr → Diagnostic
  | .read i isRecord e =>
      let path := (cfg.modules[i]?).elim "" fun (checked, record) =>
        (if isRecord then record else checked).toString
      badObjectFile path e
  | .join e => diagnosticOfJoinErr e

private def qualified (x : ModName × Name) : String := s!"{modNameToString x.1}.{nameToString x.2}"

def renderJoinReportHuman (r : JoinReport) : String :=
  let lines := r.decls.map fun d =>
    s!"  {declKindToString d.kind} {qualified (d.mod, d.name)} (assumptions: [{", ".intercalate (d.axioms.map qualified)}])"
  "\n".intercalate
    (s!"ok: joined the checks of {r.modules.length} module(s), {r.decls.length} declaration(s)" :: lines)

/-- The fields that this report shares with that of `feijoa check --json` have the same names. -/
def renderJoinReportJson (r : JoinReport) : String :=
  let list (l : List String) := "[" ++ ",".intercalate l ++ "]"
  let decls := r.decls.map fun d =>
    s!"\{\"name\":{jsonStr (qualified (d.mod, d.name))},\"kind\":{jsonStr (declKindToString d.kind)},\"assumptions\":{list (d.axioms.map (jsonStr ∘ qualified))}}"
  s!"\{\"status\":\"ok\",\"modules\":{list (r.modules.map (jsonStr ∘ modNameToString))},\"declarations\":{list decls}}"

/-! ## Soundness -/

theorem except_mapM_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → ∀ y ∈ l', ∃ x ∈ l, f x = .ok y
  | [], _, h => by cases h; exact fun _ h => absurd h List.not_mem_nil
  | a :: l, _, h => by
      rw [List.mapM_cons] at h
      obtain ⟨b, hb, h⟩ := except_bind_ok h
      obtain ⟨bs, hbs, h⟩ := except_bind_ok h
      cases h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨x, hx, hxy⟩ := except_mapM_mem hbs y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

/-- A run of `feijoa check-module`. -/
structure CheckRun where
  fuel : Nat
  source : List Char
  core : CoreFile
  /-- The checked interfaces that it was given, as bytes. -/
  read : List ByteArray
  files : ModuleFiles

/-- The run accepted its module, on the source and the core file that `files` and `core` give. -/
structure CheckRun.Accepted (files : ModName → Option (List Char)) (core : ModName → Option CoreFile)
    (r : CheckRun) : Prop where
  source : ∀ m, parseSurfaceChars r.source = .ok m → files m.name = some r.source
  core : core r.core.module.name = some r.core
  accepted : ∃ supplied, (∀ u ∈ supplied, ∃ b ∈ r.read, checkedInput b = .ok u) ∧
    checkModule r.fuel r.source r.core supplied = .ok r.files

/-- No two different files among `bs` have the same SHA-256 digest. -/
def NoCollision (bs : List ByteArray) : Prop :=
  ∀ a ∈ bs, ∀ b ∈ bs, sha256 a = sha256 b → a = b

/-- What is known of the files `i`, one of `joined`. -/
private def Known (files : ModName → Option (List Char)) (core : ModName → Option CoreFile)
    (joined : List JoinInput) (i : JoinInput) : Prop :=
  ∃ (cs : List Char) (m : SurfaceModule) (c : CoreFile) (used : List (CheckedFile × ByteArray)),
    files m.name = some cs ∧ ParsesSurfaceCharSource cs m ∧ c.source = sourceDigest cs ∧
    core c.module.name = some c ∧ ModuleChecked i.record.fuel m c.module (used.map Prod.fst) i.file ∧
    i.record.interface = c.interface ∧ i.record.imports = c.imports ∧
    i.record.read = used.map (fun u => (u.1.checked.name, u.2)) ∧
    ∀ u ∈ used, ∀ j ∈ joined, j.digest = u.2 → j.file = u.1

private theorem Known.name {files : ModName → Option (List Char)} {core : ModName → Option CoreFile}
    {joined : List JoinInput} {i : JoinInput} (h : Known files core joined i) :
    ∃ c, core i.name = some c ∧ c.interface = i.record.interface := by
  obtain ⟨_, _, c, _, _, _, _, hc, hM, hi, _⟩ := h
  obtain ⟨_, _, _, _, hf⟩ := hM.kernel
  refine ⟨c, ?_, hi.symm⟩
  rw [JoinInput.name, hf]; exact hc

private theorem joinInput_ok {g : ModuleFiles} {i : JoinInput} (h : joinInput g = .ok i) :
    decodeChecked g.checked = .ok i.file ∧ decodeRecord g.record = .ok i.record ∧
      i.digest = sha256 g.checked := by
  unfold joinInput at h
  obtain ⟨f, hf, h⟩ := except_bind_ok h
  obtain ⟨r, hr, h⟩ := except_bind_ok h
  cases h
  exact ⟨except_mapError_ok hf, except_mapError_ok hr, rfl⟩

private theorem known {files : ModName → Option (List Char)} {core : ModName → Option CoreFile}
    {pairs : List ModuleFiles} {runs : List CheckRun} {joined : List JoinInput}
    (hin : ∀ i ∈ joined, ∃ g ∈ pairs, joinInput g = .ok i)
    (hruns : ∀ g ∈ pairs, ∃ r ∈ runs, r.files.record = g.record ∧ r.Accepted files core)
    (hcol : NoCollision (pairs.map (·.checked) ++ runs.flatMap fun r => r.files.checked :: r.read))
    {i : JoinInput} (hi : i ∈ joined) (hw : i.record.written = i.digest) :
    Known files core joined i := by
  obtain ⟨g, hg, hgi⟩ := hin i hi
  obtain ⟨hf, hrec, hdig⟩ := joinInput_ok hgi
  obtain ⟨r, hr, hrg, hacc⟩ := hruns g hg
  obtain ⟨supplied, hsup, hrun⟩ := hacc.accepted
  obtain ⟨m, used, f, hm, hsrc, husedmem, hM, hfd, hrd⟩ := checkModule_sound hrun
  rw [hrg, hrec] at hrd
  have hrd := Except.ok.inj hrd
  have hbytes : r.files.checked = g.checked := by
    refine hcol _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_self ..⟩)) _
      (List.mem_append_left _ (List.mem_map_of_mem hg)) ?_
    rw [← hdig, ← hw, hrd]
  rw [hbytes, hf] at hfd
  obtain rfl := Except.ok.inj hfd
  refine ⟨r.source, m, r.core, used, hacc.source m hm, hm, hsrc, hacc.core, by rw [hrd]; exact hM,
    by rw [hrd], by rw [hrd], by rw [hrd], ?_⟩
  intro u hu j hj hju
  obtain ⟨b, hb, hbu⟩ := hsup u (husedmem u hu)
  obtain ⟨gj, hgj, hgji⟩ := hin j hj
  obtain ⟨hjf, _, hjd⟩ := joinInput_ok hgji
  unfold checkedInput at hbu
  cases hbd : decodeChecked b with
  | error _ => rw [hbd] at hbu; cases hbu
  | ok fb =>
      rw [hbd] at hbu
      cases hbu
      have : gj.checked = b := hcol _ (List.mem_append_left _ (List.mem_map_of_mem hgj)) _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_of_mem _ hb⟩))
        (hjd.symm.trans hju)
      rw [this, hbd] at hjf
      exact (Except.ok.inj hjf).symm

/-- The separate checks of the modules in `l`, the last one first. -/
private theorem separate {files : ModName → Option (List Char)} {core : ModName → Option CoreFile}
    {fuel : Nat} {joined l : List JoinInput} (h : Agree fuel l) :
    (∀ i ∈ l, i ∈ joined) → (∀ i ∈ l, Known files core joined i) →
    ∃ (sources : List SurfaceModule) (cores : List CoreModule),
      sources.map (·.name) = l.map (·.name) ∧
      (∀ modsAll, (∀ c ∈ cores, c ∈ modsAll) →
        SeparateChecks fuel modsAll [] cores.reverse (l.map (·.file.checked))) ∧
      SeparateMatches (fuel + 512) sources cores (l.map (·.file.matcher)) ∧
      SurfaceRevTopoOk files sources ∧
      ∀ c ∈ cores, ∃ f, core c.name = some f ∧ f.module = c ∧ CoreCurrent files core c.name f := by
  induction h with
  | nil => exact fun _ _ => ⟨[], [], rfl, fun _ _ => .nil, .nil, .nil, fun _ h => (nomatch h)⟩
  | @cons i rest hne hfuel _ hread himports _ ih =>
      intro hsub hknown
      obtain ⟨sources, cores, hnames, hS, hMs, hT, hC⟩ :=
        ih (fun j hj => hsub j (List.mem_cons_of_mem _ hj))
          fun j hj => hknown j (List.mem_cons_of_mem _ hj)
      obtain ⟨cs, m, c, used, hfile, hparse, hsrc, hcore, hM, hint, himp, hrd, hdig⟩ :=
        hknown i (List.mem_cons_self ..)
      rw [hfuel] at hM
      obtain ⟨env, henv, hmatcher⟩ := hM.matcher
      obtain ⟨view, state, hview, hstate, hchecked⟩ := hM.kernel
      have hin : i.name = c.module.name := by rw [JoinInput.name, hchecked]; rfl
      -- Each interface that the check read is one of those joined before it.
      have hused : ∀ u ∈ used, ∃ j ∈ rest, j.file = u.1 := by
        intro u hu
        obtain ⟨j, hj, _, hjd⟩ := hread (u.1.checked.name, u.2)
          (by rw [hrd]; exact List.mem_map_of_mem hu)
        exact ⟨j, hj, hdig u hu j (hsub j (List.mem_cons_of_mem _ hj)) hjd⟩
      have hdirect : ∀ n ∈ m.imports.map Prod.snd, ∃ u ∈ used, u.1.checked.name = n := by
        intro n hn
        obtain ⟨F, hF, hFn⟩ := (coversImports_mem hM.covers).1 n hn
        rw [List.map_map] at hF
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hF
        exact ⟨u, hu, hFn⟩
      have hsrcname : ∀ r ∈ sources, ∃ j ∈ rest, j.name = r.name := by
        intro r hr
        have : r.name ∈ rest.map (·.name) := hnames ▸ List.mem_map_of_mem hr
        obtain ⟨j, hj, hjn⟩ := List.mem_map.mp this
        exact ⟨j, hj, hjn⟩
      refine ⟨m :: sources, c.module :: cores, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, hnames, hin, hM.name]
      · intro modsAll hall
        have hprev := hS modsAll fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')
        rw [List.reverse_cons, List.map_cons, hchecked]
        refine hprev.snoc (hall _ (List.mem_cons_self ..)) ?_ ?_ ?_ hview hstate
        · intro F hF
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hF
          exact hin ▸ hne j hj
        · intro F hF
          obtain ⟨_, hG, rfl⟩ := List.mem_map.mp hF
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hG)
          obtain ⟨j, hj, hju⟩ := hused u hu
          exact List.mem_map.mpr ⟨j, hj, congrArg _ hju⟩
        · intro n hn
          rw [hM.imports] at hn
          obtain ⟨u, hu, hun⟩ := hdirect n hn
          exact ⟨_, List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_map_of_mem hu)), hun⟩
      · rw [List.map_cons, hmatcher]
        refine .cons hMs ?_ hM.covers henv
        intro F hF
        rw [List.map_map] at hF
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hF
        obtain ⟨j, hj, hju⟩ := hused u hu
        exact List.mem_map.mpr ⟨j, hj, congrArg _ hju⟩
      · refine .cons ⟨cs, hfile, hparse⟩ ?_ ?_ hT
        · intro r hr hrn
          obtain ⟨j, hj, hjn⟩ := hsrcname r hr
          exact hne j hj (hjn.trans (hrn.trans (hM.name.symm.trans hin.symm)))
        · intro sp n hn
          obtain ⟨u, hu, hun⟩ := hdirect n (List.mem_map_of_mem hn)
          obtain ⟨j, hj, hju⟩ := hused u hu
          have : j.name ∈ sources.map (·.name) := hnames ▸ List.mem_map_of_mem hj
          obtain ⟨r, hr, hrn⟩ := List.mem_map.mp this
          exact ⟨r, hr, hrn.trans (by rw [JoinInput.name, hju]; exact hun)⟩
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · refine ⟨c, hcore, rfl, ?_, ?_⟩
          · rw [hM.name, hfile, hsrc]; rfl
          · intro r hr
            rw [← himp] at hr
            obtain ⟨j, hj, hjn, hji⟩ := himports r hr
            obtain ⟨cj, hcj, hcji⟩ := (hknown j (List.mem_cons_of_mem _ hj)).name
            rw [← hjn, hcj, ← hji, ← hcji]; rfl
        · exact hC c' hc'

private theorem reaches_mono {mods mods' : List SurfaceModule} (h : ∀ m ∈ mods, m ∈ mods')
    {m : SurfaceModule} {n : ModName} (hr : Reaches mods m n) : Reaches mods' m n := by
  induction hr with
  | direct hi => exact .direct hi
  | through hm _ hi ih => exact .through (h _ hm) ih hi

/-- **What an accepted join establishes.** Suppose that every check record given to the join comes
    from an accepted run of `feijoa check-module`, on the sources in `files` and the core files in
    `core`, and that no two of the checked interfaces that these commands read or wrote are different
    files with the same digest. Then the root and everything that it imports have these guarantees of a
    full check, though each module was checked only once, over its imports' interfaces:

    1. The modules form a finite, acyclic graph with the root in it, and are parsed from `files`.
    2. The matcher accepted the core of each, against the entries that the joined modules have for
       the modules that it reaches.
    3. Each declaration of the source is there once, and no two in a module share a name.
    4. Each has the core that the resolver gives it.
    5. All of them together are derivable.
    6. The axioms recorded for each include every axiom that it rests on.
    7. Every core file is up to date.
    8. The report lists exactly these modules and declarations, with the names of those axioms. -/
theorem joinFiles_sound {files : ModName → Option (List Char)} {core : ModName → Option CoreFile}
    {root : ModName} {pairs : List ModuleFiles} {report : JoinReport} {runs : List CheckRun}
    (h : joinFiles root pairs = .ok report)
    (hruns : ∀ g ∈ pairs, ∃ r ∈ runs, r.files.record = g.record ∧ r.Accepted files core)
    (hcol : NoCollision (pairs.map (·.checked) ++ runs.flatMap fun r => r.files.checked :: r.read)) :
    ∃ (sources : List SurfaceModule) (entries : SurfaceMetaEnv) (rep : CheckCharReport),
      SurfaceModuleGraphValid files root sources ∧
      (sources.length = rep.modules.length ∧
        ∀ p ∈ sources.zip rep.modules, ∃ view own,
          EntriesAgree sources p.1 view entries ∧ SurfaceModMatches view p.1 p.2 (own ++ view) ∧
          ∀ e, e ∈ own ↔ e ∈ entries ∧ e.mod = p.1.name) ∧
      (rep.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls rep.modules ∧
        rep.sig.len = rep.decls.length ∧
        ∀ a ∈ rep.decls, ∀ b ∈ rep.decls, a.mod = b.mod → a.source.name = b.source.name →
          a.declId = b.declId) ∧
      (∀ cd ∈ rep.decls,
        rep.sig.lookup cd.declId = some cd.core ∧
        ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ rep.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      SigWf rep.sig ∧
      (AssumptionsSound rep.sig rep.ledger ∧
        ∀ cd ∈ rep.decls, cd.assumptions = lookupAssumptions rep.ledger cd.declId) ∧
      (∀ c ∈ rep.modules, ∃ f, core c.name = some f ∧ f.module = c ∧
        CoreCurrent files core c.name f) ∧
      (report.modules = sources.map (·.name) ∧
        (∀ cd ∈ rep.decls, ∃ d ∈ report.decls, d.Describes rep.decls cd) ∧
        ∀ d ∈ report.decls, ∃ cd ∈ rep.decls, d.Describes rep.decls cd) := by
  obtain ⟨inputs, hinputs, h⟩ := except_bind_ok h
  have h := except_mapError_ok h
  have hin : ∀ i ∈ inputs, ∃ g ∈ pairs, joinInput g = .ok i := by
    intro i hi
    obtain ⟨g, hg, hgi⟩ := except_mapM_mem hinputs i hi
    exact ⟨g.1, List.fst_mem_of_mem_zipIdx hg, except_mapError_ok hgi⟩
  obtain ⟨fuel, joined, view, hsub, ⟨r, hr, hroot⟩, hagree, hview, rfl⟩ := joinChecks_agree h
  obtain ⟨sources, cores, hnames, hS, hMs, hT, hC⟩ := separate (joined := joined) hagree
    (fun _ h => h) fun i hi =>
      known (fun i hi => hin i (hsub i hi)) hruns hcol hi (hagree.written i hi)
  obtain ⟨lib, hJ, hH⟩ := (hS cores.reverse fun c hc => List.mem_reverse.mpr hc).joins
    (holds_init cores.reverse)
  obtain ⟨f, hV, hf, _, hall⟩ := hH.view (used := joined.reverse.map (·.file.checked))
    (fun F hF => by rwa [List.map_reverse, List.mem_reverse] at hF) hview
  have hsyms := hJ.syms rfl
  obtain ⟨⟨hcov, hlen⟩, helab, hwf, hassump, hass⟩ := hJ.report_sound
  have horder := hT.importsFirst
  obtain ⟨hlenM, _, hmatch⟩ := (hMs.joins horder).sound horder
  have hdesc := reportedDecls_describe hV hH.exact hf hsyms
    (fun cd hcd => hass cd (List.mem_reverse.mpr hcd)) (by
      intro e he
      obtain ⟨F, hF, hn⟩ := hH.only e he
      refine hall F ?_ e he hn.symm
      rw [List.map_reverse, List.mem_reverse]; exact hF)
  refine ⟨sources.reverse, entriesOf (joined.map (·.file.matcher)),
    reportOfCheckState cores.reverse lib, ⟨by rw [List.reverse_reverse]; exact hT, ?_⟩,
    ⟨by simpa [reportOfCheckState] using hlenM, ?_⟩, ⟨hcov, hlen, ?_⟩, helab, hwf, ⟨hassump, hass⟩,
    fun c hc => hC c (List.mem_reverse.mp hc), ?_, ?_, ?_⟩
  · have : root ∈ sources.map (·.name) := by
      rw [hnames, ← hroot]; exact List.mem_map_of_mem hr
    obtain ⟨m, hm, hn⟩ := List.mem_map.mp this
    exact ⟨m, List.mem_reverse.mpr hm, hn⟩
  · intro p hp
    have hp' : p ∈ sources.zip cores := by
      simp only [reportOfCheckState] at hp
      rw [List.zip, ← List.reverse_zipWith hlenM] at hp
      exact List.mem_reverse.mp hp
    obtain ⟨v, own, h1, h2, h3, _⟩ := hmatch p hp'
    refine ⟨v, own, fun e => (h1 e).trans ⟨fun ⟨a, b⟩ => ⟨a, reaches_mono ?_ b⟩, fun ⟨a, b⟩ => ⟨a, reaches_mono ?_ b⟩⟩,
      h2, h3⟩ <;> intro m hm <;> simpa using hm
  · intro a ha b hb hm hn
    have hmem : ∀ cd ∈ (reportOfCheckState cores.reverse lib).decls, entryOfDecl cd ∈ lib.syms :=
      fun cd hcd => by rw [hsyms]; exact List.mem_map_of_mem (List.mem_reverse.mp hcd)
    exact congrArg SymEntry.declId (hH.exact.uniq _ (hmem a ha) _ (hmem b hb) hm hn)
  · rw [List.map_reverse, List.map_reverse, hnames]
  · intro cd hcd
    obtain ⟨d, hd, hdd⟩ := hdesc.1 cd (List.mem_reverse.mp hcd)
    exact ⟨d, hd, hdd.1, hdd.2.1, hdd.2.2.1, by simpa [reportOfCheckState] using hdd.2.2.2⟩
  · intro d hd
    obtain ⟨cd, hcd, hdd⟩ := hdesc.2 d hd
    exact ⟨cd, List.mem_reverse.mpr hcd, hdd.1, hdd.2.1, hdd.2.2.1,
      by simpa [reportOfCheckState] using hdd.2.2.2⟩

end Feijoa.CLI

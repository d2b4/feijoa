import Feijoa.Frontend.Resolve.Link.Elab
import Feijoa.Frontend.Resolve.Link.Assumptions

/-!
# Adding a separately checked module to a library

`checkModDecls` is what the checker runs on the declarations of one module: it resolves names,
runs the kernel and records axioms. `checkModDecls_link` shows that its result on a module, checked
over the module's own view of its imports, can be added to a library that agrees with that view,
without running the checker again. Everything that a check of the whole library guarantees
(`StateInv`) then holds for the larger library.

The matcher, which compares core with the source, is covered in `Link/Matcher.lean`.
-/

namespace Feijoa.Frontend

open Feijoa.Syntax Feijoa.Rules Feijoa.Kernel

/-- The library `lib` agrees with what the check of a module has seen so far, `view`. Up to the
    renumbering `f`, the library has every declaration of the view, with the same axioms, and both
    have the same names that the module can refer to. The library may have more declarations, and a
    view may hold a theorem without its proof. The module's next declarations get the next free
    numbers of the library. -/
structure Agrees (f : DeclId → DeclId) (curMod : ModName) (impMods : List ModName)
    (view lib : CheckState) : Prop where
  sig : SigMaps f view.sig lib.sig
  syms : SymsAgree f curMod impMods view.syms lib.syms
  ledger : LedgersAgree f view.sig view.ledger lib.ledger
  next : ∀ i, f (view.sig.len + i) = lib.sig.len + i

/-- What the check of a module needs to know of its own view: the declarations are well-formed, and
    the names stand for some of them. -/
structure ViewOk (view : CheckState) : Prop where
  sigWf : SigWf view.sig
  symsLt : ∀ e ∈ view.syms, e.declId < view.sig.len

/-- Add a declaration that a module's check accepted to a library, renumbered by `f`. -/
def linkDecl (f : DeclId → DeclId) (lib : CheckState) (cd : CheckedDecl) : CheckState :=
  { revDecls :=
      { cd with
        declId := lib.sig.len
        core := cd.core.cmap f
        symsBefore := lib.syms
        assumptions := cd.assumptions.map f } :: lib.revDecls
    syms := ⟨cd.mod, cd.source.name, lib.sig.len, cd.source.kind⟩ :: lib.syms
    sig := lib.sig.snoc (cd.core.cmap f)
    ledger := (lib.sig.len, cd.assumptions.map f) :: lib.ledger
    tables := lib.tables.push _ _ }

/-- Add declarations in order, the first one first. -/
def linkDecls (f : DeclId → DeclId) (lib : CheckState) (cds : List CheckedDecl) : CheckState :=
  cds.foldl (linkDecl f) lib

theorem _root_.Feijoa.Syntax.Sig.lookup_some_of_lt {S : Sig} {c : DeclId} (h : c < S.len) : ∃ d, S.lookup c = some d :=
  ⟨S.decls[c], by simp [Sig.lookup, Sig.len] at h ⊢⟩

theorem _root_.Feijoa.Rules.SigMaps.lt {f : DeclId → DeclId} {S T : Sig} (h : SigMaps f S T) {c : DeclId}
    (hc : c < S.len) : f c < T.len := by
  obtain ⟨d, hd⟩ := Sig.lookup_some_of_lt hc
  obtain ⟨_, h1, _⟩ := h c d hd
  exact Sig.lookup_lt h1

/-- One step of a module's check, added to the library. -/
theorem checkOneDecl_link {f : DeclId → DeclId} {modsAll : List CoreModule} {fuel : Nat} {m : CoreModule}
    (hm : m ∈ modsAll) {view view' lib : CheckState} {sd : CoreDecl} (hView : ViewOk view)
    (hLib : StateInv modsAll lib) (hA : Agrees f m.name (m.imports.map Prod.snd) view lib)
    (h : checkOneDecl fuel m.name (m.imports.map Prod.snd) view sd = .ok view') :
    ∃ cd, view'.revDecls = cd :: view.revDecls ∧ cd.mod = m.name ∧ cd.source = sd ∧ ViewOk view' ∧
      StateInv modsAll (linkDecl f lib cd) ∧
      Agrees f m.name (m.imports.map Prod.snd) view' (linkDecl f lib cd) := by
  rw [checkOneDecl_eq] at h
  split at h
  · cases h
  rename_i hdup
  obtain ⟨d, hElabMap, h1⟩ := except_bind_ok h
  have hElab : elabDecl view.syms m.name (m.imports.map Prod.snd) sd = .ok d := by
    cases h0 : elabDecl view.syms m.name (m.imports.map Prod.snd) sd with
    | error e => simp [h0, Except.mapError] at hElabMap
    | ok c => simp [h0, Except.mapError] at hElabMap; exact congrArg Except.ok hElabMap
  cases hchk : checkDecl fuel view.sig d with
  | error _ | outOfFuel _ => rw [hchk] at h1; cases h1
  | ok u =>
      cases u
      rw [hchk] at h1
      injection h1 with hst; subst hst
      have hRel := elabDecl_sound hElab
      have hDeps := elabDecl_deps_lt hView.symsLt hRel
      have hWf := checkDecl_sound hView.sigWf fuel d hchk
      have hLen : f view.sig.len = lib.sig.len := hA.next 0
      have hFresh := hasDecl_false_iff.mp (Bool.eq_false_iff.mpr hdup)
      have hFresh' : ∀ e ∈ lib.syms, e.mod = m.name → e.name ≠ sd.name := by
        intro e he hmod hname
        obtain ⟨e0, h0, hm0, hn0, _⟩ := hA.syms.of_mem he (.inl hmod)
        exact hFresh e0 h0 (hm0.trans hmod) (hn0.trans hname)
      refine ⟨_, rfl, rfl, rfl, ⟨hWf, ?_⟩, ?_, ?_⟩
      · intro e he
        rw [Sig.len_snoc]
        rcases List.mem_cons.mp he with rfl | he
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hView.symsLt e he)
      · exact {
          sigWf := hWf.link hLib.sigWf hA.sig
          lenEq := by simp [linkDecl, Sig.len_snoc, hLib.lenEq]
          symsLt := by
            intro e he
            simp only [linkDecl, Sig.len_snoc]
            rcases List.mem_cons.mp he with rfl | he
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (hLib.symsLt e he)
          symsUnique := by
            intro e1 he1 e2 he2 hmod hname
            rcases List.mem_cons.mp he1 with rfl | he1 <;> rcases List.mem_cons.mp he2 with rfl | he2
            · rfl
            · exact absurd hname.symm (hFresh' e2 he2 hmod.symm)
            · exact absurd hname (hFresh' e1 he1 hmod)
            · exact hLib.symsUnique e1 he1 e2 he2 hmod hname
          symsMatch := by
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl, rfl⟩
            · obtain ⟨cd, hcd, hrest⟩ := hLib.symsMatch e he
              exact ⟨cd, List.mem_cons_of_mem _ hcd, hrest⟩
          sigDepsLt := by
            intro c d' hLook dep hDep
            simp only [linkDecl] at hLook ⊢
            rw [Sig.len_snoc]
            by_cases hc : c = lib.sig.len
            · subst hc
              rw [Sig.lookup_snoc_eq] at hLook
              cases hLook
              rw [Decl.deps_cmap] at hDep
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hDep
              exact Nat.lt_succ_of_lt (hA.sig.lt (hDeps b hb))
            · rw [Sig.lookup_snoc_of_ne hc] at hLook
              exact Nat.lt_succ_of_lt (hLib.sigDepsLt c d' hLook dep hDep)
          assumps := hLib.assumps.link hA.ledger hLen hLib.sigDepsLt hDeps
            fun dep hdep => hA.sig.lt (hDeps dep hdep)
          declsOk := by
            intro cd hcd
            rcases List.mem_cons.mp hcd with rfl | hcd
            · exact ⟨Sig.lookup_snoc_eq _ _, (lookupAssumptions_cons_eq _ _ _).symm,
                hRel.cmap hA.syms, m, hm, rfl, rfl⟩
            · obtain ⟨hLook, hAss, hEl, hMod⟩ := hLib.declsOk cd hcd
              refine ⟨Sig.lookup_snoc_of_some hLook, ?_, hEl, hMod⟩
              simp only [linkDecl]
              rw [lookupAssumptions_cons_ne (Nat.ne_of_lt (Sig.lookup_lt hLook))]
              exact hAss }
      · exact {
          sig := hA.sig.snoc hLen d
          syms := by
            intro e'
            constructor
            · rintro ⟨he, hv⟩
              rcases List.mem_cons.mp he with rfl | he
              · exact ⟨_, List.mem_cons_self .., hv, by simp [SymEntry.cmap, hLen]⟩
              · obtain ⟨e, he, hv, heq⟩ := (hA.syms e').mp ⟨he, hv⟩
                exact ⟨e, List.mem_cons_of_mem _ he, hv, heq⟩
            · rintro ⟨e, he, hv, rfl⟩
              rcases List.mem_cons.mp he with rfl | he
              · exact ⟨by simp [linkDecl, SymEntry.cmap, hLen], hv⟩
              · exact ⟨List.mem_cons_of_mem _ (hA.syms.mem he hv), hv⟩
          ledger := hA.ledger.snoc hLen (fun _ hc => hA.sig.lt hc) d _
          next := by
            intro i
            simp only [linkDecl, Sig.len_snoc]
            rw [Nat.add_right_comm, Nat.add_right_comm lib.sig.len]
            exact hA.next (i + 1) }

/-- **Adding a separately checked module.** If the checker accepted the declarations of `m` over the
    module's own view of its imports, and the library agrees with that view, then the library with
    those declarations added, renumbered, has every property that a check of all of it would show. -/
theorem checkModDecls_link {f : DeclId → DeclId} {modsAll : List CoreModule} {fuel : Nat} {m : CoreModule}
    (hm : m ∈ modsAll) :
    ∀ {ds : List CoreDecl} {view view' lib : CheckState}, ViewOk view → StateInv modsAll lib →
      Agrees f m.name (m.imports.map Prod.snd) view lib →
      checkModDecls fuel m.name (m.imports.map Prod.snd) view ds = .ok view' →
      ∃ cds : List CheckedDecl, view'.revDecls = cds.reverse ++ view.revDecls ∧
        cds.map (fun cd => (cd.mod, cd.source)) = ds.map (fun d => (m.name, d)) ∧ ViewOk view' ∧
        StateInv modsAll (linkDecls f lib cds) ∧
        Agrees f m.name (m.imports.map Prod.snd) view' (linkDecls f lib cds)
  | [], view, view', lib, hView, hLib, hA, h => by
      simp only [checkModDecls, Except.ok.injEq] at h
      subst h
      exact ⟨[], rfl, rfl, hView, hLib, hA⟩
  | sd :: ds, view, view', lib, hView, hLib, hA, h => by
      simp only [checkModDecls] at h
      obtain ⟨view1, h1, h2⟩ := except_bind_ok h
      obtain ⟨cd, hrev, hmod, hsrc, hView1, hLib1, hA1⟩ := checkOneDecl_link hm hView hLib hA h1
      obtain ⟨cds, hrevs, hmap, hView', hLib', hA'⟩ := checkModDecls_link hm hView1 hLib1 hA1 h2
      refine ⟨cd :: cds, ?_, ?_, hView', hLib', hA'⟩
      · rw [hrevs, hrev, List.reverse_cons, List.append_assoc]; rfl
      · rw [List.map_cons, List.map_cons, hmap, hmod, hsrc]

/-! ## Joining any number of modules -/

/-- `Joins fuel modsAll lib ms lib'`: the modules `ms`, each accepted by a check over its own view of
    its imports, join onto the library `lib` one after the other and give `lib'`. -/
inductive Joins (fuel : Nat) (modsAll : List CoreModule) :
    CheckState → List CoreModule → CheckState → Prop where
  | nil {lib} : Joins fuel modsAll lib [] lib
  | cons {lib lib' : CheckState} {m : CoreModule} {ms : List CoreModule} {f : DeclId → DeclId}
      {view view' : CheckState} {cds : List CheckedDecl} :
      m ∈ modsAll → ViewOk view →
      checkModDecls fuel m.name (m.imports.map Prod.snd) view m.decls = .ok view' →
      view'.revDecls = cds.reverse ++ view.revDecls →
      Agrees f m.name (m.imports.map Prod.snd) view lib →
      Joins fuel modsAll (linkDecls f lib cds) ms lib' →
      Joins fuel modsAll lib (m :: ms) lib'

theorem linkDecls_sources (f : DeclId → DeclId) :
    ∀ (cds : List CheckedDecl) (lib : CheckState),
      (linkDecls f lib cds).revDecls.reverse.map (fun cd => (cd.mod, cd.source)) =
        lib.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) ++
          cds.map (fun cd => (cd.mod, cd.source))
  | [], lib => by simp [linkDecls]
  | cd :: cds, lib => by
      rw [linkDecls, List.foldl_cons, ← linkDecls, linkDecls_sources f cds]
      simp [linkDecl]

theorem Joins.sound {fuel : Nat} {modsAll ms : List CoreModule} {lib lib' : CheckState}
    (h : Joins fuel modsAll lib ms lib') (hLib : StateInv modsAll lib) :
    StateInv modsAll lib' ∧
      lib'.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) =
        lib.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) ++ allSourceDecls ms := by
  induction h with
  | nil => exact ⟨hLib, by simp [allSourceDecls]⟩
  | cons hm hView hchk hrev hA _ ih =>
      obtain ⟨cds', hrev', hmap, _, hLib1, _⟩ := checkModDecls_link hm hView hLib hA hchk
      obtain rfl := List.reverse_inj.mp (List.append_cancel_right (hrev.symm.trans hrev'))
      obtain ⟨hLib', hsrc⟩ := ih hLib1
      refine ⟨hLib', ?_⟩
      rw [hsrc, linkDecls_sources, hmap, List.append_assoc]
      rfl

/-- **Joining separately checked modules.** If every module of `mods` was accepted by a check over
    its own view of its imports, and those views agree with the library that the modules join into,
    then the joined library has the properties that `checkCoreModules_sound` states for a check of all
    of `mods` in one run. -/
theorem Joins.report_sound {fuel : Nat} {mods : List CoreModule} {lib : CheckState}
    (h : Joins fuel mods initCheckState mods lib) :
    let report := reportOfCheckState mods lib
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls mods ∧
      report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ mods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
      ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  obtain ⟨hInv, hsrc⟩ := h.sound (stateInv_init mods)
  refine ⟨⟨by simpa [reportOfCheckState, initCheckState] using hsrc,
    by simp [reportOfCheckState, hInv.lenEq]⟩, ?_, hInv.sigWf, hInv.assumps, ?_⟩ <;>
    intro cd hcd <;>
    obtain ⟨hLook, hAss, hElab, hMod⟩ := hInv.declsOk cd (List.mem_reverse.mp hcd)
  · exact ⟨hLook, hElab, hMod⟩
  · exact hAss

/-- The joined library's names have the properties that `checkCoreModules_syms_sound` states for a
    check of all of `mods` in one run: no two entries of one module share a name, and each entry names its
    declaration. -/
theorem Joins.report_syms_sound {fuel : Nat} {mods : List CoreModule} {lib : CheckState}
    (h : Joins fuel mods initCheckState mods lib) :
    let report := reportOfCheckState mods lib
    (∀ e1 ∈ report.syms, ∀ e2 ∈ report.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2) ∧
    (∀ e ∈ report.syms, ∃ cd ∈ report.decls,
      cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧
      cd.source.kind = e.kind ∧ report.sig.lookup e.declId = some cd.core) := by
  obtain ⟨hInv, _⟩ := h.sound (stateInv_init mods)
  refine ⟨fun e1 he1 e2 he2 =>
    hInv.symsUnique e1 (List.mem_reverse.mp he1) e2 (List.mem_reverse.mp he2), fun e he => ?_⟩
  obtain ⟨cd, hcd, h1, h2, h3, h4⟩ := hInv.symsMatch e (List.mem_reverse.mp he)
  exact ⟨cd, List.mem_reverse.mpr hcd, h1, h2, h3, h4, by rw [← h3]; exact (hInv.declsOk cd hcd).1⟩

end Feijoa.Frontend

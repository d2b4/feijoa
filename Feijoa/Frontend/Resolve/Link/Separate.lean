import Feijoa.Frontend.Resolve.Link.View

/-!
# Separate checks that read each other's interfaces

`Joins` assumes that every check started from a well-formed view that agrees with the library.
`SeparateChecks` describes how the checks get their views: each puts its view together from
interfaces that earlier checks wrote. `SeparateChecks.sound` shows that this is enough, so a build
only has to make sure that each check read the interfaces that the other checks wrote.
-/

namespace Feijoa.Frontend

open Feijoa.Syntax Feijoa.Rules Feijoa.Kernel

/-! ## What a check adds -/

theorem computeDeclAssumps_le {st : CheckState} (h : Exact st) {d : Decl}
    (hd : ∀ a ∈ declDeps d, a < st.sig.len) :
    ∀ a ∈ computeDeclAssumps st.ledger st.sig.len d, a ≤ st.sig.len := by
  intro a ha
  rcases mem_computeDeclAssumps_iff.mp ha with ⟨_, rfl⟩ | ⟨dep, hdep, ha⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (h.axiomsLe dep (hd dep hdep) a ha) (hd dep hdep))

/-- A view stays faithful when the library grows. -/
theorem Faithful.linkDecl {p f : DeclId → DeclId} {K lib : CheckState} (h : Faithful p K lib)
    (cd : CheckedDecl) : Faithful p K (linkDecl f lib cd) where
  syms := fun e he => List.mem_cons_of_mem _ (h.syms e he)
  sig := fun c d hd =>
    let ⟨d', h1, h2⟩ := h.sig c d hd
    ⟨d', Sig.lookup_snoc_of_some h1, h2⟩
  ledger := by
    intro c hc a
    simp only [Frontend.linkDecl]
    rw [lookupAssumptions_cons_ne (Nat.ne_of_lt (h.lt hc))]
    exact h.ledger c hc a

theorem Faithful.linkDecls {p f : DeclId → DeclId} {K : CheckState} :
    ∀ (cds : List CheckedDecl) {lib : CheckState}, Faithful p K lib →
      Faithful p K (linkDecls f lib cds)
  | [], _, h => h
  | cd :: cds, _, h => Faithful.linkDecls cds (h.linkDecl cd)

/-- One step of a module's check leaves its view faithful to the library that has the new
    declaration too. -/
theorem checkOneDecl_faithful {f : DeclId → DeclId} {modsAll : List CoreModule} {fuel : Nat}
    {m : CoreModule} {view view' lib : CheckState} {sd : CoreDecl} {cd : CheckedDecl}
    (hV : Exact view) (hL : Exact lib) (hf : Faithful f view lib)
    (hA : Agrees f m.name (m.imports.map Prod.snd) view lib)
    (h : checkOneDecl fuel m.name (m.imports.map Prod.snd) view sd = .ok view')
    (hrev : view'.revDecls = cd :: view.revDecls)
    (hLib' : StateInv modsAll (linkDecl f lib cd)) :
    Exact view' ∧ Exact (linkDecl f lib cd) ∧ Faithful f view' (linkDecl f lib cd) ∧
      (∃ e, view'.syms = e :: view.syms ∧ e.mod = m.name) ∧ cd.mod = m.name := by
  unfold checkOneDecl at h
  rw [elabDecl_visibleSyms] at h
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
      obtain rfl := (List.cons.inj hrev).1
      have hDeps := elabDecl_deps_lt (fun e he => hV.lt he) (elabDecl_sound hElab)
      have hLen : f view.sig.len = lib.sig.len := hA.next 0
      have hFresh := hasDecl_false_iff.mp (Bool.eq_false_iff.mpr hdup)
      have hle := computeDeclAssumps_le hV hDeps
      refine ⟨hV.snoc rfl hFresh hDeps hle (checkDecl_sound hV.wf fuel d hchk), ?_, ?_,
        ⟨_, rfl, rfl⟩, rfl⟩
      · refine hL.snoc rfl ?_ ?_ ?_ hLib'.sigWf
        · intro e he hmod hname
          obtain ⟨e0, h0, hm0, hn0, _⟩ := hA.syms.of_mem he (.inl hmod)
          exact hFresh e0 h0 (hm0.trans hmod) (hn0.trans hname)
        · intro a ha
          rw [Decl.deps_cmap] at ha
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact hf.lt (hDeps b hb)
        · intro a ha
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          rcases Nat.lt_or_eq_of_le (hle b hb) with hlt | rfl
          · exact Nat.le_of_lt (hf.lt hlt)
          · exact Nat.le_of_eq hLen
      · refine (hf.linkDecl _).snoc rfl ?_ (d' := d.cmap f) ?_ (Decl.iface_cmap f d) ?_
        · simp only [SymEntry.cmap, hLen]
          exact List.mem_cons_self ..
        · rw [hLen]; exact Sig.lookup_snoc_eq _ _
        · intro a
          simp only [linkDecl]
          rw [hLen, lookupAssumptions_cons_eq, List.mem_map]

theorem checkModDecls_faithful {f : DeclId → DeclId} {modsAll : List CoreModule} {fuel : Nat}
    {m : CoreModule} (hm : m ∈ modsAll) :
    ∀ {ds : List CoreDecl} {view view' lib : CheckState}, Exact view → Exact lib →
      Faithful f view lib → StateInv modsAll lib →
      Agrees f m.name (m.imports.map Prod.snd) view lib →
      checkModDecls fuel m.name (m.imports.map Prod.snd) view ds = .ok view' →
      ∃ cds : List CheckedDecl, view'.revDecls = cds.reverse ++ view.revDecls ∧
        StateInv modsAll (linkDecls f lib cds) ∧
        Agrees f m.name (m.imports.map Prod.snd) view' (linkDecls f lib cds) ∧
        Exact view' ∧ Exact (linkDecls f lib cds) ∧ Faithful f view' (linkDecls f lib cds) ∧
        (∃ own, view'.syms = own ++ view.syms ∧ ∀ e ∈ own, e.mod = m.name) ∧
        ∀ e ∈ (linkDecls f lib cds).syms, e ∈ lib.syms ∨ e.mod = m.name
  | [], view, view', lib, hV, hL, hf, hLib, hA, h => by
      simp only [checkModDecls, Except.ok.injEq] at h
      subst h
      exact ⟨[], rfl, hLib, hA, hV, hL, hf, ⟨[], rfl, fun _ h => (nomatch h)⟩, fun _ h => .inl h⟩
  | sd :: ds, view, view', lib, hV, hL, hf, hLib, hA, h => by
      simp only [checkModDecls] at h
      obtain ⟨view1, h1, h2⟩ := except_bind_ok h
      obtain ⟨cd, hrev, _, _, _, hLib1, hA1⟩ :=
        checkOneDecl_link hm ⟨hV.wf, fun e he => hV.lt he⟩ hLib hA h1
      obtain ⟨hV1, hL1, hf1, ⟨e1, hsyms1, he1⟩, hcd⟩ :=
        checkOneDecl_faithful hV hL hf hA h1 hrev hLib1
      obtain ⟨cds, hrevs, hLib', hA', hV', hL', hf', ⟨own, hown, hownm⟩, hlibs⟩ :=
        checkModDecls_faithful hm hV1 hL1 hf1 hLib1 hA1 h2
      refine ⟨cd :: cds, ?_, hLib', hA', hV', hL', hf', ⟨own ++ [e1], ?_, ?_⟩, ?_⟩
      · rw [hrevs, hrev, List.reverse_cons, List.append_assoc]; rfl
      · rw [hown, hsyms1, List.append_assoc]; rfl
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hownm e he
        · cases List.mem_singleton.mp he; exact he1
      · intro e he
        rcases hlibs e he with he | he
        · rcases List.mem_cons.mp he with rfl | he
          · exact .inr hcd
          · exact .inl he
        · exact .inr he

/-- The interface that a check writes describes the check. -/
theorem interfaceOf_describes {name : ModName} {view view' : CheckState} (hV : Exact view)
    (hV' : Exact view') {own : List SymEntry} (hown : view'.syms = own ++ view.syms)
    (hmod : ∀ e ∈ own, e.mod = name) :
    DescribesCheck (interfaceOf name view.sig.len view') view' ∧
      ∀ e ∈ own, ∃ d ∈ (interfaceOf name view.sig.len view').decls, d.name = e.name := by
  have hlen : view.syms.reverse.length = view.sig.len := by rw [List.length_reverse, hV.length]
  have hrev : view'.syms.reverse = view.syms.reverse ++ own.reverse := by
    rw [hown, List.reverse_append]
  have htake : view'.syms.reverse.take view.sig.len = view.syms.reverse := by
    rw [hrev, ← hlen, List.take_left]
  have hdrop : view'.syms.reverse.drop view.sig.len = own.reverse := by
    rw [hrev, ← hlen, List.drop_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [CheckedInterface.names, interfaceOf, htake, hdrop, List.map_map]
    rw [hrev, List.map_append]
    congr 1
    exact List.map_congr_left fun e he =>
      congrArg (·, e.name) (hmod e (List.mem_reverse.mp he)).symm
  · intro i d hd
    simp only [interfaceOf, hdrop, List.getElem?_map] at hd
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hd
    have hrefs : (interfaceOf name view.sig.len view').refs.length = view.sig.len := by
      simp only [interfaceOf, htake, List.length_map, hlen]
    have hat : view'.syms.reverse[view.sig.len + i]? = some e := by
      rw [hrev, ← hlen, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact he
    have hid := hV'.at hat
    have hmem : e ∈ view'.syms := List.mem_reverse.mp (List.mem_of_getElem? hat)
    obtain ⟨d0, hd0⟩ := Sig.lookup_some_of_lt (hV'.lt hmem)
    rw [hrefs]
    refine ⟨e, d0, hat, hmod e (List.mem_reverse.mp (List.mem_of_getElem? he)), rfl, rfl,
      by rw [← hid]; exact hd0, ?_, by rw [← hid]⟩
    simp only [hd0, Option.map_some, Option.getD_some]
  · intro e he
    simp only [interfaceOf, hdrop]
    exact ⟨_, List.mem_map_of_mem (List.mem_reverse.mpr he), rfl⟩

/-! ## Separate checks -/

/-- `SeparateChecks fuel modsAll Fs ms Fs'`: each module of `ms` was accepted by its own check, which
    knew its imports only from interfaces that earlier checks wrote. `Fs` are the interfaces that
    exist before these checks, and `Fs'` those that exist after them. -/
inductive SeparateChecks (fuel : Nat) (modsAll : List CoreModule) :
    List CheckedInterface → List CoreModule → List CheckedInterface → Prop where
  | nil {Fs} : SeparateChecks fuel modsAll Fs [] Fs
  | cons {Fs Fs' used : List CheckedInterface} {m : CoreModule} {ms : List CoreModule}
      {view view' : CheckState} :
      m ∈ modsAll → (∀ F ∈ Fs, F.name ≠ m.name) →
      (∀ F ∈ used, F ∈ Fs) → (∀ i ∈ m.imports.map Prod.snd, ∃ F ∈ used, F.name = i) →
      viewOf used = some view →
      checkModDecls fuel m.name (m.imports.map Prod.snd) view m.decls = .ok view' →
      SeparateChecks fuel modsAll (interfaceOf m.name view.sig.len view' :: Fs) ms Fs' →
      SeparateChecks fuel modsAll Fs (m :: ms) Fs'

/-- One more check, of a module that comes after the others. -/
theorem SeparateChecks.snoc {fuel : Nat} {modsAll : List CoreModule}
    {Fs Fs' used : List CheckedInterface} {ms : List CoreModule} {m : CoreModule}
    {view view' : CheckState} (h : SeparateChecks fuel modsAll Fs ms Fs') (hm : m ∈ modsAll)
    (hnew : ∀ F ∈ Fs', F.name ≠ m.name) (hused : ∀ F ∈ used, F ∈ Fs')
    (himp : ∀ i ∈ m.imports.map Prod.snd, ∃ F ∈ used, F.name = i) (hview : viewOf used = some view)
    (hchk : checkModDecls fuel m.name (m.imports.map Prod.snd) view m.decls = .ok view') :
    SeparateChecks fuel modsAll Fs (ms ++ [m]) (interfaceOf m.name view.sig.len view' :: Fs') := by
  induction h with
  | nil => exact .cons hm hnew hused himp hview hchk .nil
  | cons h1 h2 h3 h4 h5 h6 _ ih => exact .cons h1 h2 h3 h4 h5 h6 (ih hnew hused)

/-- The library `lib` has what the interfaces `Fs` say, and nothing from other modules. -/
structure Holds (modsAll : List CoreModule) (lib : CheckState) (Fs : List CheckedInterface) :
    Prop where
  inv : StateInv modsAll lib
  exact : Exact lib
  belongs : ∀ F ∈ Fs, Belongs lib F
  only : ∀ e ∈ lib.syms, ∃ F ∈ Fs, F.name = e.mod

theorem holds_init (modsAll : List CoreModule) : Holds modsAll initCheckState [] :=
  ⟨stateInv_init modsAll, exact_init, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem Holds.view {modsAll : List CoreModule} {lib : CheckState} {Fs used : List CheckedInterface}
    (h : Holds modsAll lib Fs) (hused : ∀ F ∈ used, F ∈ Fs) {view : CheckState}
    (hv : viewOf used = some view) :
    ∃ f, Exact view ∧ Faithful f view lib ∧ view.revDecls = [] ∧
      ∀ F ∈ used, ∀ e ∈ lib.syms, e.mod = F.name →
        ∃ e' ∈ view.syms, e'.mod = e.mod ∧ e'.name = e.name := by
  obtain ⟨f, h1, h2, h3, _, h5⟩ := addInterfaces_faithful h.exact
    (fun F hF => h.belongs F (hused F hF)) exact_init (faithful_init id lib) hv
  exact ⟨f, h1, h2, h3, h5⟩

theorem SeparateChecks.joins {fuel : Nat} {modsAll : List CoreModule} {Fs Fs' : List CheckedInterface}
    {ms : List CoreModule} (h : SeparateChecks fuel modsAll Fs ms Fs') :
    ∀ {lib : CheckState}, Holds modsAll lib Fs →
      ∃ lib', Joins fuel modsAll lib ms lib' ∧ Holds modsAll lib' Fs' := by
  induction h with
  | nil => exact fun h => ⟨_, .nil, h⟩
  | @cons Fs Fs' used m ms view view' hm hnew hused himp hview hchk _ ih =>
      intro lib hH
      obtain ⟨f0, hV, hf0, hrev0, hall⟩ := hH.view hused hview
      -- The module's own declarations get the next free numbers.
      let f : DeclId → DeclId := fun c =>
        if c < view.sig.len then f0 c else lib.sig.len + (c - view.sig.len)
      have hff : ∀ c, c < view.sig.len → f c = f0 c := fun c hc => ite_eq_left hc
      have hf := hf0.congr hV hff
      have hnone : ∀ e ∈ lib.syms, e.mod ≠ m.name := by
        intro e he hmod
        obtain ⟨F, hF, hn⟩ := hH.only e he
        exact hnew F hF (hn.trans hmod)
      have hA : Agrees f m.name (m.imports.map Prod.snd) view lib := {
        sig := by
          intro c d hd
          obtain ⟨d', h1, h2⟩ := hf.sig c d hd
          refine ⟨d', h1, ?_⟩
          obtain ⟨A, k, l⟩ := d
          obtain ⟨B, k', l'⟩ := d'
          cases k <;> cases k' <;> simp_all [Decl.iface, Decl.cmap, DeclKind.cmap]
        syms := by
          intro e'
          constructor
          · rintro ⟨he', hv⟩
            obtain ⟨F, hF, hn⟩ := himp e'.mod (hv.resolve_left (hnone e' he'))
            obtain ⟨e, he, hm', hn'⟩ := hall F hF e' he' hn.symm
            exact ⟨e, he, hm' ▸ hv, hH.exact.uniq _ (hf.syms e he) _ he' hm' hn'⟩
          · rintro ⟨e, he, hv, rfl⟩
            exact ⟨hf.syms e he, hv⟩
        ledger := hf.ledger
        next := by
          intro i
          have : ¬ view.sig.len + i < view.sig.len := Nat.not_lt.mpr (Nat.le_add_right _ _)
          simp only [f, this, ↓reduceIte, Nat.add_sub_cancel_left] }
      obtain ⟨cds, hrev, hLib', hA', hV', hL', hf', ⟨own, hown, hownm⟩, hlibs⟩ :=
        checkModDecls_faithful hm hV hH.exact hf hH.inv hA hchk
      obtain ⟨hdesc, hdecls⟩ := interfaceOf_describes hV hV' hown hownm
      obtain ⟨lib', hJ, hH'⟩ := ih (lib := linkDecls f lib cds) {
        inv := hLib'
        exact := hL'
        belongs := by
          intro F hF
          rcases List.mem_cons.mp hF with rfl | hF
          · refine ⟨⟨view', f, hdesc, hV', hf'⟩, ?_⟩
            intro e he hmod
            obtain ⟨e0, h0, hm0, hn0, _⟩ := hA'.syms.of_mem he (.inl hmod)
            rw [hown] at h0
            rcases List.mem_append.mp h0 with h0 | h0
            · obtain ⟨d, hd, hdn⟩ := hdecls e0 h0
              exact ⟨d, hd, hdn.trans hn0⟩
            · exact (hnone (e0.cmap f) (hf.syms e0 h0) (hm0.trans hmod)).elim
          · obtain ⟨⟨K, p, h1, h2, h3⟩, h4⟩ := hH.belongs F hF
            refine ⟨⟨K, p, h1, h2, h3.linkDecls cds⟩, ?_⟩
            intro e he hmod
            rcases hlibs e he with he | he
            · exact h4 e he hmod
            · exact absurd (hmod.symm.trans he) (hnew F hF)
        only := by
          intro e he
          rcases hlibs e he with he | he
          · obtain ⟨F, hF, hn⟩ := hH.only e he
            exact ⟨F, List.mem_cons_of_mem _ hF, hn⟩
          · exact ⟨_, List.mem_cons_self .., he.symm⟩ }
      exact ⟨lib', .cons hm ⟨hV.wf, fun e he => hV.lt he⟩ hchk hrev hA hJ, hH'⟩

/-- **Separate checks join.** If each module of `mods` was accepted by its own check, which knew its
    imports only from the interfaces that earlier checks wrote, then the modules join into a library
    `lib`, so `Joins.report_sound` and `Joins.report_syms_sound` hold for it. Every module with a
    declaration in `lib` has an interface. A view put together from any of the interfaces agrees
    with `lib` on the declarations it has, their statements, the bodies of definitions and the
    axioms that each rests on, and it lacks no declaration of the modules it was made from. -/
theorem SeparateChecks.sound {fuel : Nat} {mods : List CoreModule} {Fs : List CheckedInterface}
    (h : SeparateChecks fuel mods [] mods Fs) :
    ∃ lib, Joins fuel mods initCheckState mods lib ∧
      (∀ e ∈ lib.syms, ∃ F ∈ Fs, F.name = e.mod) ∧
      ∀ {used : List CheckedInterface} {view : CheckState}, (∀ F ∈ used, F ∈ Fs) →
        viewOf used = some view →
        ∃ f, Faithful f view lib ∧
          ∀ F ∈ used, ∀ e ∈ lib.syms, e.mod = F.name →
            ∃ e' ∈ view.syms, e'.mod = e.mod ∧ e'.name = e.name := by
  obtain ⟨lib, hJ, hH⟩ := h.joins (holds_init mods)
  refine ⟨lib, hJ, hH.only, fun hused hv => ?_⟩
  obtain ⟨f, _, h2, _, h4⟩ := hH.view hused hv
  exact ⟨f, h2, h4⟩

end Feijoa.Frontend

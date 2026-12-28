import Feijoa.Frontend.Resolve.Link.Module
import Feijoa.Frontend.Resolve.Link.Renumber

/-!
# The view that a module's check starts from

A check of a module does not run the checks of its imports again. It reads a *checked interface* of
each module that it needs: what that module's own check accepted, without the proofs of theorems and
the bodies of opaque definitions. Every check numbers the declarations it sees in its own way, so an
interface says which name each of its numbers stands for, and `viewOf` puts several interfaces
together by name.

This file shows that a view made this way is well-formed and says of the joined library what is
true, if each interface describes a check whose module is part of that library
(`addInterfaces_faithful`). `Link.Separate` shows that separate checks write such interfaces.
-/

namespace Feijoa.Syntax

/-- A theorem or an opaque definition is still well-formed as a bare statement. -/
theorem _root_.Feijoa.Rules.SigWf.snoc_iface {S : Sig} {d : Decl} (h : Rules.SigWf (S.snoc d)) :
    Rules.SigWf (S.snoc d.iface) := by
  obtain ⟨A, k, u⟩ := d
  cases k with
  | defDecl _ => exact h
  | axiomDecl => exact h
  | opaqueDecl b =>
      generalize hU : S.snoc _ = U at h
      cases h with
      | nil => simp [Sig.snoc, Sig.nil] at hU
      | defDecl _ _ _ _ _ => exact nomatch congrArg Decl.kind (Sig.snoc_inj hU).2
      | axiomDecl _ _ _ => exact nomatch congrArg Decl.kind (Sig.snoc_inj hU).2
      | opaqueDecl h1 h2 _ h4 _ =>
          obtain ⟨rfl, h'⟩ := Sig.snoc_inj hU
          cases h'
          exact .axiomDecl h1 h2 h4

theorem Decl.iface_iface (d : Decl) : d.iface.iface = d.iface := by
  obtain ⟨A, k, u⟩ := d
  cases k <;> rfl

theorem Sig.eq_nil_or_snoc_of_wf {T : Sig} (h : Rules.SigWf T) :
    T = .nil ∨ ∃ S d, T = S.snoc d ∧ Rules.SigWf S := by
  cases h with
  | nil => exact .inl rfl
  | defDecl h _ _ _ _ => exact .inr ⟨_, _, rfl, h⟩
  | opaqueDecl h _ _ _ _ => exact .inr ⟨_, _, rfl, h⟩
  | axiomDecl h _ _ => exact .inr ⟨_, _, rfl, h⟩

/-- Every declaration of a well-formed signature is well-formed over those before it. -/
theorem _root_.Feijoa.Rules.SigWf.before : ∀ (k : Nat) {T : Sig}, T.len = k → Rules.SigWf T →
    ∀ {n d}, T.lookup n = some d →
      ∃ S : Sig, S.len = n ∧ Rules.SigWf (S.snoc d) ∧ ∀ c, c < n → S.lookup c = T.lookup c
  | 0, T, hk, _, n, d, hd => absurd (Sig.lookup_lt hd) (hk ▸ Nat.not_lt_zero _)
  | k + 1, T, hk, hT, n, d, hd => by
      rcases Sig.eq_nil_or_snoc_of_wf hT with rfl | ⟨S, e, rfl, hS⟩
      · cases hd
      rw [Sig.len_snoc] at hk
      by_cases hn : n = S.len
      · subst hn
        rw [Sig.lookup_snoc_eq] at hd
        cases hd
        exact ⟨S, rfl, hT, fun c hc => (Sig.lookup_snoc_of_ne (Nat.ne_of_lt hc)).symm⟩
      · rw [Sig.lookup_snoc_of_ne hn] at hd
        obtain ⟨S', h1, h2, h3⟩ := Rules.SigWf.before k (Nat.succ.inj hk) hS hd
        refine ⟨S', h1, h2, fun c hc => ?_⟩
        rw [h3 c hc, Sig.lookup_snoc_of_ne (Nat.ne_of_lt (Nat.lt_trans hc (Sig.lookup_lt hd)))]

end Feijoa.Syntax

namespace Feijoa.Frontend

open Feijoa.Syntax Feijoa.Rules Feijoa.Kernel

/-! ## Checked interfaces -/

/-- What an importer's check needs to know of a declaration. `core` has no proof, and `axioms` are
    the axioms that the declaration rests on. -/
structure IfaceDecl where
  name : Name
  kind : SDeclKind
  core : Decl
  axioms : List DeclId

/-- What the check of a module writes for the checks of its importers. The number `c` in it stands
    for the `c`-th name of `refs`, which are declarations of other modules, and after those for the
    module's own declarations in order. -/
structure CheckedInterface where
  name : ModName
  refs : List (ModName × Name)
  decls : List IfaceDecl

/-- The names that the numbers in an interface stand for. -/
def CheckedInterface.names (F : CheckedInterface) : List (ModName × Name) :=
  F.refs ++ F.decls.map fun d => (F.name, d.name)

/-- The number that a name has in a view. -/
def findId (syms : List SymEntry) (r : ModName × Name) : Option DeclId :=
  (syms.find? fun e => e.mod = r.1 ∧ e.name = r.2).map (·.declId)

/-- The number in a view of the declaration that `c` stands for in an interface, if there is one. -/
def CheckedInterface.place? (F : CheckedInterface) (syms : List SymEntry) (c : DeclId) :
    Option DeclId :=
  (F.names[c]?).bind (findId syms)

/-- `place?`, for a number that is known to stand for something. -/
def CheckedInterface.place (F : CheckedInterface) (syms : List SymEntry) (c : DeclId) : DeclId :=
  (F.place? syms c).getD 0

/-- Add one declaration of an interface to a view. It fails if the view has the name already, or if
    a number in the declaration stands for nothing. -/
def addIfaceDecl (F : CheckedInterface) (view : CheckState) (d : IfaceDecl) : Option CheckState :=
  let syms := ⟨F.name, d.name, view.sig.len, d.kind⟩ :: view.syms
  if hasDecl view.syms F.name d.name then none
  else if !(declDeps d.core ++ d.axioms).all fun c => (F.place? syms c).isSome then none
  else
    some {
      revDecls := view.revDecls
      syms
      sig := view.sig.snoc (d.core.cmap (F.place syms))
      ledger := (view.sig.len, d.axioms.map (F.place syms)) :: view.ledger }

def addIfaceDecls (F : CheckedInterface) : CheckState → List IfaceDecl → Option CheckState
  | view, [] => some view
  | view, d :: ds => (addIfaceDecl F view d).bind fun view' => addIfaceDecls F view' ds

/-- Add an interface to a view that already has everything the interface refers to. -/
def addInterface (view : CheckState) (F : CheckedInterface) : Option CheckState :=
  if F.refs.all fun r => (findId view.syms r).isSome then addIfaceDecls F view F.decls else none

def addInterfaces : CheckState → List CheckedInterface → Option CheckState
  | view, [] => some view
  | view, F :: Fs => (addInterface view F).bind fun view' => addInterfaces view' Fs

/-- The view of a module's imports that their interfaces give. It fails if an interface comes before
    one that it refers to, if two interfaces declare the same name, or if a number stands for nothing. -/
def viewOf (Fs : List CheckedInterface) : Option CheckState :=
  addInterfaces initCheckState Fs

/-- The interface of the module `name`, whose check started with `n` declarations and ended in
    `st`. -/
def interfaceOf (name : ModName) (n : Nat) (st : CheckState) : CheckedInterface where
  name
  refs := (st.syms.reverse.take n).map fun e => (e.mod, e.name)
  decls := (st.syms.reverse.drop n).map fun e =>
    { name := e.name, kind := e.kind
      core := ((st.sig.lookup e.declId).map Decl.iface).getD ⟨.unit, .axiomDecl, 0⟩
      axioms := lookupAssumptions st.ledger e.declId }

/-! ## States with one name for each declaration -/

/-- Each declaration has one name, no two share a name, and each refers only to earlier ones. -/
structure Exact (st : CheckState) : Prop where
  order : st.syms.reverse.map (·.declId) = List.range st.sig.len
  uniq : ∀ e1 ∈ st.syms, ∀ e2 ∈ st.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2
  deps : ∀ c d, st.sig.lookup c = some d → ∀ a ∈ declDeps d, a < c
  axiomsLe : ∀ c, c < st.sig.len → ∀ a ∈ lookupAssumptions st.ledger c, a ≤ c
  wf : SigWf st.sig

theorem exact_init : Exact initCheckState where
  order := rfl
  uniq := fun _ h => nomatch h
  deps := fun _ _ h => nomatch h
  axiomsLe := fun _ h => absurd h (Nat.not_lt_zero _)
  wf := .nil

theorem Exact.at {st : CheckState} (h : Exact st) {c : Nat} {e : SymEntry}
    (he : st.syms.reverse[c]? = some e) : e.declId = c := by
  have h1 : (st.syms.reverse.map (·.declId))[c]? = some e.declId := by
    rw [List.getElem?_map, he]; rfl
  rw [h.order] at h1
  obtain ⟨_, h2⟩ := List.getElem?_eq_some_iff.mp h1
  rw [List.getElem_range] at h2
  exact h2.symm

theorem Exact.get {st : CheckState} (h : Exact st) {e : SymEntry} (he : e ∈ st.syms) :
    st.syms.reverse[e.declId]? = some e := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem (List.mem_reverse.mpr he)
  rw [h.at hc]; exact hc

theorem Exact.length {st : CheckState} (h : Exact st) : st.syms.length = st.sig.len := by
  have := congrArg List.length h.order
  simpa using this

theorem Exact.lt {st : CheckState} (h : Exact st) {e : SymEntry} (he : e ∈ st.syms) :
    e.declId < st.sig.len := by
  have := (List.getElem?_eq_some_iff.mp (h.get he)).1
  rwa [List.length_reverse, h.length] at this

theorem Exact.entry {st : CheckState} (h : Exact st) {c : DeclId} (hc : c < st.sig.len) :
    ∃ e ∈ st.syms, e.declId = c := by
  have hl : c < st.syms.reverse.length := by rwa [List.length_reverse, h.length]
  exact ⟨_, List.mem_reverse.mp (List.getElem_mem hl), h.at (List.getElem?_eq_getElem hl)⟩

theorem Exact.eq_of_declId {st : CheckState} (h : Exact st) {e1 e2 : SymEntry} (h1 : e1 ∈ st.syms)
    (h2 : e2 ∈ st.syms) (hid : e1.declId = e2.declId) : e1 = e2 := by
  have := h.get h1
  rw [hid, h.get h2] at this
  exact (Option.some.inj this).symm

theorem Exact.snoc {st : CheckState} (h : Exact st) {e : SymEntry} {d : Decl} {v : List DeclId}
    {cds : List CheckedDecl} (hid : e.declId = st.sig.len)
    (hfresh : ∀ e' ∈ st.syms, e'.mod = e.mod → e'.name ≠ e.name)
    (hdeps : ∀ a ∈ declDeps d, a < st.sig.len) (hv : ∀ a ∈ v, a ≤ st.sig.len)
    (hwf : SigWf (st.sig.snoc d)) :
    Exact ⟨cds, e :: st.syms, st.sig.snoc d, (st.sig.len, v) :: st.ledger⟩ where
  order := by
    simp only [List.reverse_cons, List.map_append, h.order, Sig.len_snoc, List.range_succ,
      List.map_cons, List.map_nil, hid]
  uniq := by
    intro e1 h1 e2 h2 hm hn
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd hn.symm (hfresh e2 h2' hm.symm)
    · exact absurd hn (hfresh e1 h1' hm)
    · exact h.uniq e1 h1' e2 h2' hm hn
  deps := by
    intro c d' hd a ha
    by_cases hc : c = st.sig.len
    · subst hc
      rw [Sig.lookup_snoc_eq] at hd
      cases hd
      exact hdeps a ha
    · rw [Sig.lookup_snoc_of_ne hc] at hd
      exact h.deps c d' hd a ha
  axiomsLe := by
    intro c hc a ha
    by_cases hn : c = st.sig.len
    · subst hn
      rw [lookupAssumptions_cons_eq] at ha
      exact hv a ha
    · rw [lookupAssumptions_cons_ne hn] at ha
      rw [Sig.len_snoc] at hc
      exact h.axiomsLe c (by omega) a ha
  wf := hwf

/-! ## Faithful views -/

/-- What `view` holds is what the library `lib` holds, renumbered by `f`, except that either may
    lack the proof of a theorem or the body of an opaque definition. The library may have more
    declarations. -/
structure Faithful (f : DeclId → DeclId) (view lib : CheckState) : Prop where
  syms : ∀ e ∈ view.syms, e.cmap f ∈ lib.syms
  sig : ∀ c d, view.sig.lookup c = some d →
    ∃ d', lib.sig.lookup (f c) = some d' ∧ d'.iface = d.iface.cmap f
  ledger : LedgersAgree f view.sig view.ledger lib.ledger

theorem faithful_init (f : DeclId → DeclId) (lib : CheckState) : Faithful f initCheckState lib where
  syms := fun _ h => nomatch h
  sig := fun _ _ h => nomatch h
  ledger := fun _ h => absurd h (Nat.not_lt_zero _)

theorem Faithful.lt {f : DeclId → DeclId} {view lib : CheckState} (h : Faithful f view lib)
    {c : DeclId} (hc : c < view.sig.len) : f c < lib.sig.len := by
  obtain ⟨d, hd⟩ := Sig.lookup_some_of_lt hc
  obtain ⟨_, h1, _⟩ := h.sig c d hd
  exact Sig.lookup_lt h1

theorem Faithful.inj {f : DeclId → DeclId} {view lib : CheckState} (h : Faithful f view lib)
    (hV : Exact view) (hL : Exact lib) {a b : DeclId} (ha : a < view.sig.len)
    (hb : b < view.sig.len) (hab : f a = f b) : a = b := by
  obtain ⟨e1, h1, rfl⟩ := hV.entry ha
  obtain ⟨e2, h2, rfl⟩ := hV.entry hb
  have := hL.eq_of_declId (h.syms e1 h1) (h.syms e2 h2) hab
  rw [hV.uniq e1 h1 e2 h2 (congrArg (·.mod) this) (congrArg (·.name) this)]

/-- The renumbering of a faithful view can be undone. -/
theorem Faithful.undo {f : DeclId → DeclId} {view lib : CheckState} (h : Faithful f view lib)
    (hV : Exact view) (hL : Exact lib) :
    ∃ g : DeclId → DeclId, ∀ c, c < view.sig.len → g (f c) = c := by
  refine ⟨fun a => ((List.range view.sig.len).find? fun c => f c = a).getD 0, fun c hc => ?_⟩
  simp only
  cases hf : (List.range view.sig.len).find? fun b => f b = f c with
  | none =>
      have := List.find?_eq_none.mp hf c (List.mem_range.mpr hc)
      simp at this
  | some b =>
      have h1 := List.find?_some hf
      have h2 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [decide_eq_true_eq] at h1
      exact h.inj (a := b) hV hL h2 hc h1

/-- Two faithful views of one library agree on what both have. -/
theorem Faithful.between {p f g : DeclId → DeclId} {K view lib : CheckState}
    (hp : Faithful p K lib) (hf : Faithful f view lib) (hK : Exact K) (hV : Exact view)
    (hL : Exact lib) {S : Sig} (hS : ∀ c, c < S.len → S.lookup c = K.sig.lookup c)
    (hg : ∀ c, c < S.len → g c < view.sig.len ∧ f (g c) = p c) : SigMaps g S view.sig := by
  intro c d hd
  have hc := Sig.lookup_lt hd
  rw [hS c hc] at hd
  obtain ⟨hlt, hfg⟩ := hg c hc
  obtain ⟨e, he⟩ := Sig.lookup_some_of_lt hlt
  obtain ⟨d', h1, h2⟩ := hp.sig c d hd
  obtain ⟨e', h3, h4⟩ := hf.sig _ e he
  rw [hfg, h1] at h3
  cases h3
  obtain ⟨u, hu⟩ := hf.undo hV hL
  have hdeps : ∀ a ∈ declDeps d.iface, a < S.len := fun a ha =>
    Nat.lt_trans (hK.deps c d hd a (Decl.iface_deps ha)) hc
  have heq : e.iface = d.iface.cmap g := by
    refine Decl.cmap_inj (f := f) (h := u) ?_ ?_ ?_
    · exact fun a ha => hu a (Nat.lt_trans (hV.deps _ e he a (Decl.iface_deps ha)) hlt)
    · intro a ha
      rw [Decl.deps_cmap] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hu _ (hg b (hdeps b hb)).1
    · rw [Decl.cmap_cmap, ← h4, h2]
      exact Decl.cmap_congr fun a ha => ((hg a (hdeps a ha)).2).symm
  refine ⟨e, he, ?_⟩
  obtain ⟨A, k, l⟩ := d
  obtain ⟨B, k', l'⟩ := e
  cases k <;> cases k' <;> simp_all [Decl.iface, Decl.cmap, DeclKind.cmap]

theorem Faithful.congr {f f' : DeclId → DeclId} {view lib : CheckState} (h : Faithful f view lib)
    (hV : Exact view) (hff : ∀ c, c < view.sig.len → f' c = f c) : Faithful f' view lib where
  syms := by
    intro e he
    have := h.syms e he
    rwa [SymEntry.cmap, ← hff _ (hV.lt he)] at this
  sig := by
    intro c d hd
    have hc := Sig.lookup_lt hd
    obtain ⟨d', h1, h2⟩ := h.sig c d hd
    refine ⟨d', by rw [hff c hc]; exact h1, h2.trans (Decl.cmap_congr fun a ha => ?_)⟩
    exact (hff a (Nat.lt_trans (hV.deps c d hd a (Decl.iface_deps ha)) hc)).symm
  ledger := by
    intro c hc a
    rw [hff c hc, h.ledger c hc a]
    have hb : ∀ b ∈ lookupAssumptions view.ledger c, f' b = f b := fun b hb =>
      hff b (Nat.lt_of_le_of_lt (hV.axiomsLe c hc b hb) hc)
    exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, (hb b h1).trans h2⟩,
      fun ⟨b, h1, h2⟩ => ⟨b, h1, (hb b h1).symm.trans h2⟩⟩

/-- Add the same declaration to a view and, renumbered, find it in the library. -/
theorem Faithful.snoc {f : DeclId → DeclId} {view lib : CheckState} (h : Faithful f view lib)
    {e : SymEntry} {d d' : Decl} {v : List DeclId} {cds : List CheckedDecl}
    (hid : e.declId = view.sig.len) (he : e.cmap f ∈ lib.syms)
    (hd : lib.sig.lookup (f view.sig.len) = some d') (hdd : d'.iface = d.iface.cmap f)
    (hv : ∀ a, a ∈ lookupAssumptions lib.ledger (f view.sig.len) ↔ ∃ b ∈ v, f b = a) :
    Faithful f ⟨cds, e :: view.syms, view.sig.snoc d, (view.sig.len, v) :: view.ledger⟩ lib where
  syms := by
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact he
    · exact h.syms e' he'
  sig := by
    intro c d0 hd0
    by_cases hc : c = view.sig.len
    · subst hc
      rw [Sig.lookup_snoc_eq] at hd0
      cases hd0
      exact ⟨d', hd, hdd⟩
    · rw [Sig.lookup_snoc_of_ne hc] at hd0
      exact h.sig c d0 hd0
  ledger := by
    intro c hc a
    by_cases hn : c = view.sig.len
    · subst hn
      rw [lookupAssumptions_cons_eq]
      exact hv a
    · rw [Sig.len_snoc] at hc
      rw [lookupAssumptions_cons_ne hn]
      exact h.ledger c (by omega) a

/-! ## Putting a view together -/

theorem findId_some {syms : List SymEntry} {r : ModName × Name} {a : DeclId}
    (h : findId syms r = some a) :
    ∃ e ∈ syms, e.mod = r.1 ∧ e.name = r.2 ∧ e.declId = a := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.find?_some he
  simp only [decide_eq_true_eq] at this
  exact ⟨e, List.mem_of_find?_eq_some he, this.1, this.2, rfl⟩

theorem findId_isSome {syms : List SymEntry} {r : ModName × Name} :
    (findId syms r).isSome ↔ ∃ e ∈ syms, e.mod = r.1 ∧ e.name = r.2 := by
  simp [findId]

/-- `F` is what an importer needs to know of the declarations that the check with result `K` added
    after the first `F.refs.length`. -/
structure DescribesCheck (F : CheckedInterface) (K : CheckState) : Prop where
  names : F.names = K.syms.reverse.map fun e => (e.mod, e.name)
  decls : ∀ i d, F.decls[i]? = some d → ∃ e d0,
    K.syms.reverse[F.refs.length + i]? = some e ∧ e.mod = F.name ∧ e.name = d.name ∧
    e.kind = d.kind ∧ K.sig.lookup (F.refs.length + i) = some d0 ∧ d.core = d0.iface ∧
    d.axioms = lookupAssumptions K.ledger (F.refs.length + i)

theorem addIfaceDecl_faithful {F : CheckedInterface} {K view view' lib : CheckState}
    {p f : DeclId → DeclId} (hF : DescribesCheck F K) (hK : Exact K) (hV : Exact view)
    (hL : Exact lib) (hp : Faithful p K lib) (hf : Faithful f view lib) {i : Nat} {d : IfaceDecl}
    (hd : F.decls[i]? = some d)
    (hprev : ∀ c r, c < F.refs.length + i → F.names[c]? = some r →
      ∃ e ∈ view.syms, e.mod = r.1 ∧ e.name = r.2)
    (h : addIfaceDecl F view d = some view') :
    ∃ f', Exact view' ∧ Faithful f' view' lib ∧ view'.revDecls = view.revDecls ∧
      view'.syms = ⟨F.name, d.name, view.sig.len, d.kind⟩ :: view.syms := by
  unfold addIfaceDecl at h
  split at h
  · cases h
  rename_i hdup
  simp only at h
  split at h
  · cases h
  cases h
  have hFresh := hasDecl_false_iff.mp (Bool.eq_false_iff.mpr hdup)
  obtain ⟨en, d0, hen, hmod, hname, hkind, hd0, hcore, hax⟩ := hF.decls i d hd
  have henMem : en ∈ K.syms := List.mem_reverse.mp (List.mem_of_getElem? hen)
  have henId := hK.at hen
  generalize hn : F.refs.length + i = n at *
  generalize hs : (⟨F.name, d.name, view.sig.len, d.kind⟩ : SymEntry) :: view.syms = syms
  have hNameAt : ∀ (c : Nat) (e : SymEntry), K.syms.reverse[c]? = some e → F.names[c]? = some (e.mod, e.name) := by
    intro c e he
    rw [hF.names, List.getElem?_map, he]; rfl
  -- The interface's own number for the new declaration goes to the next free one.
  have hgn : F.place syms n = view.sig.len := by
    unfold CheckedInterface.place CheckedInterface.place?
    rw [hNameAt n en hen, hmod, hname, ← hs]
    simp [findId]
  have hgc : ∀ c, c < n → F.place syms c < view.sig.len ∧ f (F.place syms c) = p c := by
    intro c hc
    have hcK : c < K.sig.len := Nat.lt_trans hc (Sig.lookup_lt hd0)
    obtain ⟨ec, hecMem, hecId⟩ := hK.entry hcK
    have hec := hK.get hecMem
    rw [hecId] at hec
    have hnm := hNameAt c ec hec
    obtain ⟨ev, hev, hm, hx⟩ := hprev c _ hc hnm
    have hne : ¬ (F.name = ec.mod ∧ d.name = ec.name) := fun ⟨h1, h2⟩ =>
      hFresh ev hev (hm.trans h1.symm) (hx.trans h2.symm)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
      (findId_isSome (r := (ec.mod, ec.name)).mpr ⟨ev, hev, hm, hx⟩)
    have hplace : F.place syms c = a := by
      unfold CheckedInterface.place CheckedInterface.place?
      rw [hnm, ← hs]
      simp only [Option.bind_some, findId] at ha ⊢
      rw [List.find?_cons_of_neg (by simpa using hne), ha]; rfl
    obtain ⟨e, he, hm', hx', hid⟩ := findId_some ha
    have hsame := hL.uniq _ (hf.syms e he) _ (hp.syms ec hecMem) hm' hx'
    have hid' : f e.declId = p ec.declId := congrArg (·.declId) hsame
    rw [hplace, ← hid]
    exact ⟨hV.lt he, by rw [hid', hecId]⟩
  have hdeps : ∀ a ∈ declDeps d0.iface, a < n := fun a ha =>
    hK.deps n d0 hd0 a (Decl.iface_deps ha)
  have hnlt := Sig.lookup_lt hd0
  -- The new declaration is well-formed, because it was so in the check that accepted it.
  obtain ⟨S, hSlen, hSwf, hSlook⟩ := hK.wf.before _ rfl hd0
  have hMaps : SigMaps (F.place syms) S view.sig :=
    hp.between hf hK hV hL (hSlen ▸ hSlook) (hSlen ▸ hgc)
  have hWf : SigWf (view.sig.snoc (d.core.cmap (F.place syms))) := by
    rw [hcore, ← Decl.iface_cmap]
    exact (hSwf.link hV.wf hMaps).snoc_iface
  have hV' : Exact ⟨view.revDecls, syms, view.sig.snoc (d.core.cmap (F.place syms)),
      (view.sig.len, d.axioms.map (F.place syms)) :: view.ledger⟩ := by
    rw [← hs]
    refine hV.snoc rfl hFresh ?_ ?_ (hs ▸ hWf)
    · intro a ha
      rw [hs, hcore, Decl.deps_cmap] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (hgc b (hdeps b hb)).1
    · intro a ha
      rw [hs] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [hax] at hb
      rcases Nat.lt_or_eq_of_le (hK.axiomsLe n hnlt b hb) with hlt | rfl
      · exact Nat.le_of_lt (hgc b hlt).1
      · exact Nat.le_of_eq hgn
  let f' : DeclId → DeclId := fun c => if c = view.sig.len then p n else f c
  have hf'n : f' view.sig.len = p n := ite_eq_left rfl
  have hf'c : ∀ c, c < view.sig.len → f' c = f c := fun c hc => ite_eq_right (Nat.ne_of_lt hc)
  have hf'g : ∀ c, c ≤ n → f' (F.place syms c) = p c := by
    intro c hc
    rcases Nat.lt_or_eq_of_le hc with hlt | rfl
    · rw [hf'c _ (hgc c hlt).1, (hgc c hlt).2]
    · rw [hgn, hf'n]
  obtain ⟨d', hd'1, hd'2⟩ := hp.sig n d0 hd0
  refine ⟨f', hV', ?_, rfl, rfl⟩
  rw [← hs]
  refine (hf.congr hV hf'c).snoc rfl ?_ (by rw [hf'n]; exact hd'1) ?_ ?_
  · have := hp.syms en henMem
    rw [SymEntry.cmap, henId] at this
    simp only [SymEntry.cmap, hf'n]
    rw [← hmod, ← hname, ← hkind]
    exact this
  · rw [hs, hd'2, hcore, Decl.iface_cmap, Decl.iface_iface, Decl.cmap_cmap]
    exact Decl.cmap_congr fun a ha => (hf'g a (Nat.le_of_lt (hdeps a ha))).symm
  · intro a
    rw [hs, hf'n, hp.ledger n hnlt a, hax]
    have hle := hK.axiomsLe n hnlt
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, List.mem_map_of_mem hb, hf'g b (hle b hb)⟩
    · rintro ⟨_, hb', rfl⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      exact ⟨b, hb, (hf'g b (hle b hb)).symm⟩

theorem addIfaceDecls_faithful {F : CheckedInterface} {K lib : CheckState}
    {p : DeclId → DeclId} (hF : DescribesCheck F K) (hK : Exact K) (hL : Exact lib)
    (hp : Faithful p K lib) :
    ∀ {ds done : List IfaceDecl} {view view' : CheckState} {f : DeclId → DeclId},
      F.decls = done ++ ds → Exact view → Faithful f view lib →
      (∀ c r, c < F.refs.length + done.length → F.names[c]? = some r →
        ∃ e ∈ view.syms, e.mod = r.1 ∧ e.name = r.2) →
      addIfaceDecls F view ds = some view' →
      ∃ f', Exact view' ∧ Faithful f' view' lib ∧ view'.revDecls = view.revDecls ∧
        (∀ e ∈ view.syms, e ∈ view'.syms) ∧
        (∀ d ∈ ds, ∃ e ∈ view'.syms, e.mod = F.name ∧ e.name = d.name) ∧
        ∀ e ∈ view'.syms, e ∈ view.syms ∨ e.mod = F.name
  | [], done, view, view', f, _, hV, hf, _, h => by
      cases h
      exact ⟨f, hV, hf, rfl, fun _ h => h, fun _ h => (nomatch h), fun _ h => .inl h⟩
  | d :: ds, done, view, view', f, hds, hV, hf, hprev, h => by
      obtain ⟨view1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have hd : F.decls[done.length]? = some d := by rw [hds]; simp
      obtain ⟨f1, hV1, hf1, hrev1, hsyms1⟩ :=
        addIfaceDecl_faithful hF hK hV hL hp hf hd hprev h1
      obtain ⟨f2, hV2, hf2, hrev2, hsub, hnew, hold⟩ :=
        addIfaceDecls_faithful hF hK hL hp (done := done ++ [d]) (by rw [hds]; simp) hV1 hf1
          (by
            intro c r hc hr
            rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at hc
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | rfl
            · obtain ⟨e, he, hk⟩ := hprev c r hlt hr
              exact ⟨e, by rw [hsyms1]; exact List.mem_cons_of_mem _ he, hk⟩
            · have hr' : F.names[F.refs.length + done.length]? = some (F.name, d.name) := by
                rw [CheckedInterface.names, List.getElem?_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left, List.getElem?_map, hd]; rfl
              rw [hr'] at hr
              cases hr
              exact ⟨_, by rw [hsyms1]; exact List.mem_cons_self .., rfl, rfl⟩) h2
      refine ⟨f2, hV2, hf2, hrev2.trans hrev1, ?_, ?_, ?_⟩
      · exact fun e he => hsub e (by rw [hsyms1]; exact List.mem_cons_of_mem _ he)
      · intro d' hd'
        rcases List.mem_cons.mp hd' with rfl | hd'
        · exact ⟨_, hsub _ (by rw [hsyms1]; exact List.mem_cons_self ..), rfl, rfl⟩
        · exact hnew d' hd'
      · intro e he
        rcases hold e he with he | he
        · rw [hsyms1] at he
          rcases List.mem_cons.mp he with rfl | he
          · exact .inr rfl
          · exact .inl he
        · exact .inr he

/-- `F` describes the accepted check of a module that is part of `lib`, and has all its names. -/
def Belongs (lib : CheckState) (F : CheckedInterface) : Prop :=
  (∃ K p, DescribesCheck F K ∧ Exact K ∧ Faithful p K lib) ∧
  ∀ e ∈ lib.syms, e.mod = F.name → ∃ d ∈ F.decls, d.name = e.name

theorem addInterfaces_faithful {lib : CheckState} (hL : Exact lib) :
    ∀ {Fs : List CheckedInterface} {view view' : CheckState} {f : DeclId → DeclId},
      (∀ F ∈ Fs, Belongs lib F) → Exact view → Faithful f view lib →
      addInterfaces view Fs = some view' →
      ∃ f', Exact view' ∧ Faithful f' view' lib ∧ view'.revDecls = view.revDecls ∧
        (∀ e ∈ view.syms, e ∈ view'.syms) ∧
        (∀ F ∈ Fs, ∀ e ∈ lib.syms, e.mod = F.name →
          ∃ e' ∈ view'.syms, e'.mod = e.mod ∧ e'.name = e.name)
  | [], view, view', f, _, hV, hf, h => by
      cases h
      exact ⟨f, hV, hf, rfl, fun _ h => h, fun _ h => (nomatch h)⟩
  | F :: Fs, view, view', f, hFs, hV, hf, h => by
      obtain ⟨view1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨K, p, hF, hK, hp⟩, hall⟩ := hFs F (List.mem_cons_self ..)
      unfold addInterface at h1
      split at h1
      · rename_i hrefs
        obtain ⟨f1, hV1, hf1, hrev1, hsub1, hnew1, _⟩ :=
          addIfaceDecls_faithful hF hK hL hp (done := []) rfl hV hf (by
            intro c r hc hr
            rw [CheckedInterface.names, List.getElem?_append_left (by simpa using hc)] at hr
            exact findId_isSome.mp (List.all_eq_true.mp hrefs r (List.mem_of_getElem? hr))) h1
        obtain ⟨f2, hV2, hf2, hrev2, hsub2, hnew2⟩ :=
          addInterfaces_faithful hL (fun G hG => hFs G (List.mem_cons_of_mem _ hG)) hV1 hf1 h2
        refine ⟨f2, hV2, hf2, hrev2.trans hrev1, fun e he => hsub2 e (hsub1 e he), ?_⟩
        intro G hG e he hm
        rcases List.mem_cons.mp hG with rfl | hG
        · obtain ⟨d, hd, hdn⟩ := hall e he hm
          obtain ⟨e', he', hm', hn'⟩ := hnew1 d hd
          exact ⟨e', hsub2 e' he', hm'.trans hm.symm, hn'.trans hdn⟩
        · exact hnew2 G hG e he hm
      · cases h1

end Feijoa.Frontend

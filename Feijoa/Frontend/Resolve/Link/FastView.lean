import Feijoa.Frontend.Resolve.Link.View
import Std.Data.HashMap.Raw

/-!
# Making a view quickly

`viewOf` looks every name up in a list, so it takes seconds to put a large library's interfaces
together. `fastViewOf` gives the same answer (`fastViewOf_eq`) and looks names up in a hash table.

Nothing here relies on the table being right. It only suggests a number for a name, and `numberIn`
accepts the number after finding that name at that place in an array of all names. So no two names
have the same number, and that is all the proof needs. If a check fails, `fastViewOf` starts again
with `viewOf`: a wrong table, or interfaces that do not fit together, cost time and nothing else.
-/

namespace Feijoa.Frontend

open Feijoa.Syntax

/-! ## Numbers for names -/

/-- The names of all declarations, in the order in which a view numbers them. -/
def allNames (Fs : List CheckedInterface) : List (ModName × Name) :=
  Fs.flatMap fun F => F.decls.map fun d => (F.name, d.name)

abbrev NameTable := Std.HashMap.Raw (ModName × Name) DeclId

/-- A table from each name to its place in the list. The empty table is written out, because `∅`
    brings in `Classical.choice`. -/
def nameTable (names : List (ModName × Name)) : NameTable :=
  (names.foldl (fun (t, n) r => (t.insert r n, n + 1))
    ((⟨⟨0, .replicate 8 .nil⟩⟩ : NameTable), 0)).1

/-- The number that the table suggests for `r`, if `names` has `r` at that place. -/
def numberIn (names : Array (ModName × Name)) (table : NameTable) (r : ModName × Name) :
    Option DeclId :=
  match table[r]? with
  | none => none
  | some a => if names[a]? = some r then some a else none

theorem numberIn_inj {names : Array (ModName × Name)} {table : NameTable} {r r' : ModName × Name}
    {a : DeclId} (h : numberIn names table r = some a) (h' : numberIn names table r' = some a) :
    r = r' := by
  have key : ∀ {q}, numberIn names table q = some a → names[a]? = some q := by
    intro q hq
    unfold numberIn at hq
    split at hq
    · cases hq
    · split at hq
      · cases hq; assumption
      · cases hq
  exact Option.some.inj ((key h).symm.trans (key h'))

/-! ## Adding interfaces

`number` gives the number that a name has in the finished view. `refs` holds the numbers of the
names that an interface refers to, and `base` is the number of its first own declaration. -/

/-- The number in the view of the declaration that `c` stands for in an interface. -/
def fastPlace (refs : Array DeclId) (base c : DeclId) : DeclId :=
  if c < refs.size then refs[c]?.getD 0 else base + (c - refs.size)

def fastAddDecls (number : ModName × Name → Option DeclId) (mod : ModName) (refs : Array DeclId)
    (base : DeclId) : CheckState → List IfaceDecl → Option CheckState
  | view, [] => some view
  | view, d :: ds =>
      let n := view.sig.len
      if number (mod, d.name) = some n ∧
          ((declDeps d.core ++ d.axioms).all fun c => c < refs.size + (n - base) + 1) then
        fastAddDecls number mod refs base
          { revDecls := view.revDecls
            syms := ⟨mod, d.name, n, d.kind⟩ :: view.syms
            sig := view.sig.snoc (d.core.cmap (fastPlace refs base))
            ledger := (n, d.axioms.map (fastPlace refs base)) :: view.ledger
            tables := view.tables.push _ _ } ds
      else none

def fastAddInterfaces (number : ModName × Name → Option DeclId) :
    CheckState → List CheckedInterface → Option CheckState
  | view, [] => some view
  | view, F :: Fs =>
      let base := view.sig.len
      let refs := F.refs.map fun r => (number r).getD base
      if refs.all (· < base) then
        (fastAddDecls number F.name refs.toArray base view F.decls).bind fun view' =>
          fastAddInterfaces number view' Fs
      else none

/-- The view of the interfaces `Fs`, found with a table. It gives up if they do not fit together. -/
def quickView (Fs : List CheckedInterface) : Option CheckState :=
  let names := allNames Fs
  fastAddInterfaces (numberIn names.toArray (nameTable names)) initCheckState Fs

/-- `viewOf`, made faster. -/
def fastViewOf (Fs : List CheckedInterface) : Option CheckState :=
  match quickView Fs with
  | some view => some view
  | none => viewOf Fs

/-! ## It gives the same view -/

/-- Every declaration of the view has the number that `number` gives its name. -/
structure Numbered (number : ModName × Name → Option DeclId) (view : CheckState) : Prop where
  syms : ∀ e ∈ view.syms, number (e.mod, e.name) = some e.declId
  lt : ∀ e ∈ view.syms, e.declId < view.sig.len
  all : ∀ a, a < view.sig.len → ∃ e ∈ view.syms, e.declId = a

theorem Numbered.findId {number : ModName × Name → Option DeclId} {syms : List SymEntry}
    (h : ∀ e ∈ syms, number (e.mod, e.name) = some e.declId) {e : SymEntry} (he : e ∈ syms) :
    findId syms (e.mod, e.name) = some e.declId := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
    (findId_isSome (r := (e.mod, e.name)).mpr ⟨e, he, rfl, rfl⟩)
  obtain ⟨e', he', hm, hn, rfl⟩ := findId_some ha
  have h1 := h e' he'
  rw [hm, hn] at h1
  rw [ha, ← h1, h e he]

theorem fastAddDecls_eq {number : ModName × Name → Option DeclId} {F : CheckedInterface}
    {refs : Array DeclId} {base : DeclId} (hsize : refs.size = F.refs.length) :
    ∀ {ds done : List IfaceDecl} {view view' : CheckState}, F.decls = done ++ ds →
      Numbered number view → view.sig.len = base + done.length →
      (∀ (c : Nat) r, F.refs[c]? = some r →
        ∃ e ∈ view.syms, (e.mod, e.name) = r ∧ refs[c]? = some e.declId) →
      (∀ (j : Nat) d, done[j]? = some d →
        ∃ e ∈ view.syms, (e.mod, e.name) = (F.name, d.name) ∧ e.declId = base + j) →
      fastAddDecls number F.name refs base view ds = some view' →
      addIfaceDecls F view ds = some view' ∧ Numbered number view'
  | [], done, view, view', _, hN, _, _, _, h => by
      cases h; exact ⟨rfl, hN⟩
  | d :: ds, done, view, view', hds, hN, hlen, hrefs, hown, h => by
      unfold fastAddDecls at h
      simp only at h
      split at h
      case isFalse => cases h
      rename_i hc
      obtain ⟨hnum, hall⟩ := hc
      generalize hs : (⟨F.name, d.name, view.sig.len, d.kind⟩ : SymEntry) :: view.syms = syms
      have hnew : (⟨F.name, d.name, view.sig.len, d.kind⟩ : SymEntry) ∈ syms := by
        rw [← hs]; exact List.mem_cons_self ..
      have hsub : ∀ e ∈ view.syms, e ∈ syms := fun e he => by
        rw [← hs]; exact List.mem_cons_of_mem _ he
      have hsyms : ∀ e ∈ syms, number (e.mod, e.name) = some e.declId := by
        intro e he
        rw [← hs] at he
        rcases List.mem_cons.mp he with rfl | he
        · exact hnum
        · exact hN.syms e he
      have hown' : ∀ (j : Nat) d', (done ++ [d])[j]? = some d' →
          ∃ e ∈ syms, (e.mod, e.name) = (F.name, d'.name) ∧ e.declId = base + j := by
        intro j d' hj
        rcases Nat.lt_or_ge j done.length with hlt | hge
        · rw [List.getElem?_append_left hlt] at hj
          obtain ⟨e, he, h1⟩ := hown j d' hj
          exact ⟨e, hsub e he, h1⟩
        · rw [List.getElem?_append_right hge] at hj
          obtain ⟨hj0, hj1⟩ := List.getElem?_eq_some_iff.mp hj
          have hj2 : j = done.length := by
            simp only [List.length_singleton] at hj0; omega
          subst hj2
          simp at hj1
          subst hj1
          exact ⟨_, hnew, rfl, hlen⟩
      have hplace : ∀ c ∈ declDeps d.core ++ d.axioms,
          F.place? syms c = some (fastPlace refs base c) := by
        intro (c : Nat) hc
        have hle : c < refs.size + (view.sig.len - base) + 1 :=
          of_decide_eq_true (List.all_eq_true.mp hall c hc)
        rw [hlen, Nat.add_sub_cancel_left] at hle
        unfold CheckedInterface.place? CheckedInterface.names fastPlace
        by_cases hr : c < refs.size
        · obtain ⟨e, he, h1, h2⟩ := hrefs c _ (List.getElem?_eq_getElem (hsize ▸ hr))
          rw [List.getElem?_append_left (hsize ▸ hr), List.getElem?_eq_getElem (hsize ▸ hr), ← h1,
            Option.bind_some, Numbered.findId hsyms (hsub e he), ite_eq_left hr, h2]
          rfl
        · rw [hsize] at hr hle
          have hj : c - F.refs.length < (done ++ [d]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          obtain ⟨e, he, h1, h2⟩ := hown' _ _ (List.getElem?_eq_getElem hj)
          have hF : F.decls[c - F.refs.length]? = some (done ++ [d])[c - F.refs.length] := by
            rw [hds, show done ++ d :: ds = (done ++ [d]) ++ ds by simp,
              List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
          rw [List.getElem?_append_right (Nat.le_of_not_lt hr), List.getElem?_map, hF,
            Option.map_some, ← h1, Option.bind_some, Numbered.findId hsyms he, hsize, ite_eq_right hr, h2]
      have hplace' : ∀ c ∈ declDeps d.core ++ d.axioms, F.place syms c = fastPlace refs base c :=
        fun c hc => by rw [CheckedInterface.place, hplace c hc]; rfl
      have hfresh : hasDecl view.syms F.name d.name = false := by
        rw [hasDecl_false_iff]
        intro e he hm hn
        have h1 := hN.syms e he
        rw [hm, hn, hnum] at h1
        exact absurd (hN.lt e he) (Option.some.inj h1 ▸ Nat.lt_irrefl _)
      have hsome : ((declDeps d.core ++ d.axioms).all fun c => (F.place? syms c).isSome) = true :=
        List.all_eq_true.mpr fun c hc => by rw [hplace c hc]; rfl
      subst hs
      have hstep : addIfaceDecl F view d = some
          { revDecls := view.revDecls
            syms := ⟨F.name, d.name, view.sig.len, d.kind⟩ :: view.syms
            sig := view.sig.snoc (d.core.cmap (fastPlace refs base))
            ledger := (view.sig.len, d.axioms.map (fastPlace refs base)) :: view.ledger
            tables := view.tables.push _ _ } := by
        unfold addIfaceDecl
        dsimp only
        rw [hfresh, hsome]
        rw [Decl.cmap_congr fun a ha => hplace' a (List.mem_append_left _ ha),
          List.map_congr_left fun a ha => hplace' a (List.mem_append_right _ ha)]
        rfl
      rw [addIfaceDecls, hstep, Option.bind_some]
      refine fastAddDecls_eq hsize (done := done ++ [d]) (by rw [hds]; simp) ⟨hsyms, ?_, ?_⟩ ?_ ?_
        hown' h
      · intro e he
        rw [Sig.len_snoc]
        rcases List.mem_cons.mp he with rfl | he
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hN.lt e he)
      · intro a ha
        rw [Sig.len_snoc] at ha
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with ha | rfl
        · obtain ⟨e, he, h1⟩ := hN.all a ha
          exact ⟨e, hsub e he, h1⟩
        · exact ⟨_, hnew, rfl⟩
      · rw [Sig.len_snoc, hlen, List.length_append, List.length_singleton]; rfl
      · intro c r hr
        obtain ⟨e, he, h1⟩ := hrefs c r hr
        exact ⟨e, hsub e he, h1⟩

theorem fastAddInterfaces_eq {number : ModName × Name → Option DeclId}
    (hinj : ∀ {r r' a}, number r = some a → number r' = some a → r = r') :
    ∀ {Fs : List CheckedInterface} {view view' : CheckState}, Numbered number view →
      fastAddInterfaces number view Fs = some view' → addInterfaces view Fs = some view'
  | [], view, view', _, h => h
  | F :: Fs, view, view', hN, h => by
      unfold fastAddInterfaces at h
      simp only at h
      split at h
      case isFalse => cases h
      rename_i hall
      obtain ⟨view1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have hrefs : ∀ r ∈ F.refs, ∃ e ∈ view.syms, (e.mod, e.name) = r ∧
          (number r).getD view.sig.len = e.declId := by
        intro r hr
        have hlt := List.all_eq_true.mp hall _ (List.mem_map_of_mem hr)
        simp only [decide_eq_true_eq] at hlt
        cases hn : number r with
        | none => rw [hn] at hlt; exact absurd hlt (Nat.lt_irrefl _)
        | some a =>
            rw [hn] at hlt
            obtain ⟨e, he, rfl⟩ := hN.all a hlt
            exact ⟨e, he, hinj (hN.syms e he) hn, rfl⟩
      have hF : (F.refs.all fun r => (findId view.syms r).isSome) = true :=
        List.all_eq_true.mpr fun r hr => by
          obtain ⟨e, he, rfl, _⟩ := hrefs r hr
          exact findId_isSome.mpr ⟨e, he, rfl, rfl⟩
      obtain ⟨h3, hN1⟩ := fastAddDecls_eq (F := F) (by simp) (done := []) rfl hN rfl (by
        intro c r hr
        obtain ⟨e, he, h1, h2⟩ := hrefs r (List.mem_of_getElem? hr)
        exact ⟨e, he, h1, by rw [List.getElem?_toArray, List.getElem?_map, hr, ← h2]; rfl⟩)
        (fun _ _ h => by simp at h) h1
      rw [addInterfaces, addInterface, hF, ite_eq_left rfl, h3, Option.bind_some]
      exact fastAddInterfaces_eq hinj hN1 h2

/-- **The fast view is the view:** `fastViewOf` gives what `viewOf` gives, also when that is no
    view at all. -/
theorem fastViewOf_eq (Fs : List CheckedInterface) : fastViewOf Fs = viewOf Fs := by
  unfold fastViewOf
  split
  · rename_i view h
    exact (fastAddInterfaces_eq numberIn_inj
      ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      h).symm
  · rfl

end Feijoa.Frontend

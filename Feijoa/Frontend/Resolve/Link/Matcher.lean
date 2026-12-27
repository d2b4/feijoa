import Feijoa.Frontend.Surface.Parser
import Feijoa.Frontend.Surface.Validate.Sound

/-!
# Joining separately checked modules: the matcher

The matcher compares a module's core with its source. To read a name from another module it looks up
that module's entries: which arguments are implicit, how many levels there are, the fields of a
record. A separate check of a module gives the matcher the entries of the modules that it reaches
through its imports, and no others.

`MatchJoins.sound` shows that when such checks are joined, each module was matched against the
entries that the joined library has for the modules it reaches. It is a statement about each module
over those entries. It does not say that the matcher would give the same answer over the entries of
all modules, which is what a check of all of them in one run uses.

`EntriesAgree` says that two lists have the same entries, in any order, and the matcher takes the
first entry it finds for a module and a name. So the order does not matter as long as no two
declarations of a module share a name. `Joins.report_syms_sound` shows that for the core, whose
names the matcher compares with the source's.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax Feijoa.Frontend

/-- The modules that `m` reaches through imports, where `mods` says what each module imports. -/
inductive Reaches (mods : List SurfaceModule) (m : SurfaceModule) : ModName → Prop where
  | direct {i} : i ∈ m.imports.map Prod.snd → Reaches mods m i
  | through {m' i} : m' ∈ mods → Reaches mods m m'.name → i ∈ m'.imports.map Prod.snd →
      Reaches mods m i

/-- The entries `view` are those that `lib` has for the modules that `m` reaches. -/
def EntriesAgree (mods : List SurfaceModule) (m : SurfaceModule) (view lib : SurfaceMetaEnv) : Prop :=
  ∀ e, e ∈ view ↔ e ∈ lib ∧ Reaches mods m e.mod

/-- `MatchJoins fuel mods sources cores lib`: the matcher accepted each module of `sources` with its
    core in `cores`, over entries that agree with those of the modules joined before it, and `lib`
    has the entries of all of them. The last module joined comes first in each list. -/
inductive MatchJoins (fuel : Nat) (mods : List SurfaceModule) :
    List SurfaceModule → List CoreModule → SurfaceMetaEnv → Prop where
  | nil : MatchJoins fuel mods [] [] []
  | cons {m : SurfaceModule} {c : CoreModule} {ms : List SurfaceModule} {cs : List CoreModule}
      {view own lib : SurfaceMetaEnv} :
      MatchJoins fuel mods ms cs lib →
      EntriesAgree mods m view lib →
      checkSurfaceModMatches fuel view m c = .ok (own ++ view) →
      MatchJoins fuel mods (m :: ms) (c :: cs) (own ++ lib)

theorem SurfaceDeclsMatch.own {curMod : ModName} {specs : List SurfaceImportSpec} :
    ∀ {env env' : SurfaceMetaEnv} {ds2 : List SurfaceDecl} {ds1 : List CoreDecl},
      SurfaceDeclsMatch curMod specs env ds2 ds1 env' →
      ∃ own, env' = own ++ env ∧ (∀ e ∈ own, e.mod = curMod) ∧
        own.reverse.map (·.name) = ds2.map (·.name)
  | _, _, _, _, .nil => ⟨[], rfl, fun _ h => (nomatch h), rfl⟩
  | _, _, _, _, .cons _ hrest => by
      obtain ⟨own, rfl, hmod, hnames⟩ := hrest.own
      refine ⟨own ++ [_], (List.append_assoc own [_] _).symm, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hmod e he
        · cases List.mem_singleton.mp he; rfl
      · rw [List.reverse_append, List.map_append, hnames]; rfl

/-- Each module of the list, last one first, comes after its imports, and no two share a name. -/
inductive ImportsFirst : List SurfaceModule → Prop where
  | nil : ImportsFirst []
  | cons {m : SurfaceModule} {rest : List SurfaceModule} :
      (∀ r ∈ rest, r.name ≠ m.name) →
      (∀ i ∈ m.imports.map Prod.snd, ∃ r ∈ rest, r.name = i) →
      ImportsFirst rest → ImportsFirst (m :: rest)

/-- The order in which the loader lists the modules is such an order. -/
theorem SurfaceRevTopoOk.importsFirst {files : ModName → Option (List Char)} :
    ∀ {l : List SurfaceModule}, SurfaceRevTopoOk files l → ImportsFirst l
  | _, .nil => .nil
  | _, .cons _ hne himp hrest => .cons hne
      (fun _ hi => by
        obtain ⟨⟨sp, _⟩, hp, rfl⟩ := List.mem_map.mp hi
        exact himp sp _ hp) hrest.importsFirst

/-- In such a list a module reaches only modules that come before it. -/
theorem ImportsFirst.reaches_mem :
    ∀ {pre rest : List SurfaceModule} {m : SurfaceModule}, ImportsFirst (pre ++ m :: rest) →
      ∀ {n}, Reaches (pre ++ m :: rest) m n → ∃ r ∈ rest, r.name = n := by
  have distinct : ∀ {l : List SurfaceModule}, ImportsFirst l →
      ∀ a ∈ l, ∀ b ∈ l, a.name = b.name → a = b := by
    intro l hl
    induction hl with
    | nil => intro a ha; cases ha
    | cons hne _ _ ih =>
        intro a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd hab.symm (hne b hb')
        · exact absurd hab (hne a ha')
        · exact ih a ha' b hb' hab
  have closed : ∀ {l : List SurfaceModule}, ImportsFirst l →
      ∀ a ∈ l, ∀ i ∈ a.imports.map Prod.snd, ∃ r ∈ l, r.name = i := by
    intro l hl
    induction hl with
    | nil => intro a ha; cases ha
    | cons _ himp _ ih =>
        intro a ha i hi
        rcases List.mem_cons.mp ha with rfl | ha
        · obtain ⟨r, hr, hn⟩ := himp i hi
          exact ⟨r, List.mem_cons_of_mem _ hr, hn⟩
        · obtain ⟨r, hr, hn⟩ := ih a ha i hi
          exact ⟨r, List.mem_cons_of_mem _ hr, hn⟩
  have suffix : ∀ {pre l : List SurfaceModule}, ImportsFirst (pre ++ l) → ImportsFirst l := by
    intro pre
    induction pre with
    | nil => exact id
    | cons _ _ ih => intro l h; cases h with | cons _ _ h => exact ih h
  intro pre rest m h n hr
  cases suffix h with
  | cons _ himp hrest =>
    induction hr with
    | direct hi => exact himp _ hi
    | through hm' _ hi ih =>
        obtain ⟨r, hr, hn⟩ := ih
        obtain rfl := distinct h r
          (List.mem_append_right _ (List.mem_cons_of_mem _ hr)) _ hm' hn
        exact closed hrest r hr _ hi

/-- **Joining the matcher's results.** If the modules join in an order in which each comes after its
    imports, then the matcher accepted every module over exactly the entries that the joined library
    has for the modules it reaches, and the library's entries for a module are the ones that this
    check gave its declarations. -/
theorem MatchJoins.sound {fuel : Nat} {mods : List SurfaceModule} {cores : List CoreModule} {lib : SurfaceMetaEnv}
    (hOrder : ImportsFirst mods) (h : MatchJoins fuel mods mods cores lib) :
    mods.length = cores.length ∧
    (∀ e ∈ lib, ∃ m ∈ mods, m.name = e.mod) ∧
    ∀ p ∈ mods.zip cores, ∃ view own,
      EntriesAgree mods p.1 view lib ∧
      SurfaceModMatches view p.1 p.2 (own ++ view) ∧
      (∀ e, e ∈ own ↔ e ∈ lib ∧ e.mod = p.1.name) ∧
      own.reverse.map (·.name) = p.1.decls.map (·.name) := by
  suffices H : ∀ {ms cs lib}, MatchJoins fuel mods ms cs lib → ∀ pre, mods = pre ++ ms →
      ms.length = cs.length ∧ (∀ e ∈ lib, ∃ m ∈ ms, m.name = e.mod) ∧
      ∀ p ∈ ms.zip cs, ∃ view own,
        EntriesAgree mods p.1 view lib ∧ SurfaceModMatches view p.1 p.2 (own ++ view) ∧
        (∀ e, e ∈ own ↔ e ∈ lib ∧ e.mod = p.1.name) ∧
        own.reverse.map (·.name) = p.1.decls.map (·.name) from H h [] rfl
  intro ms cs lib h
  induction h with
  | nil => intro _ _; exact ⟨rfl, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | @cons m c ms cs view own lib hprev hA hchk ih =>
      intro pre hpre
      obtain ⟨hlen, hmods, hall⟩ := ih (pre ++ [m]) (by rw [hpre, List.append_assoc]; rfl)
      have hM := checkSurfaceModMatches_sound hchk
      obtain ⟨own', heq, hown, hnames⟩ := hM.2.2.own
      obtain rfl := List.append_cancel_right heq
      have hOrder' := hOrder
      rw [hpre] at hOrder'
      -- No module joined earlier is `m`, or reaches it.
      have hne : ∀ r ∈ ms, r.name ≠ m.name := by
        clear hall hmods ih hpre
        induction pre with
        | nil => cases hOrder' with | cons h _ _ => exact h
        | cons _ _ ih => cases hOrder' with | cons _ _ h => exact ih h
      refine ⟨congrArg (· + 1) hlen, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact ⟨m, List.mem_cons_self .., (hown e he).symm⟩
        · obtain ⟨r, hr, hn⟩ := hmods e he
          exact ⟨r, List.mem_cons_of_mem _ hr, hn⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨view, own, ?_, hM, ?_, hnames⟩
          · intro e
            refine (hA e).trans ⟨fun ⟨h1, h2⟩ => ⟨List.mem_append_right _ h1, h2⟩, ?_⟩
            rintro ⟨h1, h2⟩
            refine ⟨(List.mem_append.mp h1).resolve_left fun ho => ?_, h2⟩
            rw [hpre] at h2
            obtain ⟨r, hr, hn⟩ := hOrder'.reaches_mem h2
            exact hne r hr (hn.trans (hown e ho))
          · intro e
            refine ⟨fun h => ⟨List.mem_append_left _ h, hown e h⟩, fun ⟨h1, h2⟩ => ?_⟩
            refine (List.mem_append.mp h1).resolve_right fun hl => ?_
            obtain ⟨r, hr, hn⟩ := hmods e hl
            exact hne r hr (hn.trans h2)
        · obtain ⟨view1, own1, h1, h2, h3, h4⟩ := hall p hp
          have hp1 := (List.of_mem_zip hp).1
          refine ⟨view1, own1, ?_, h2, ?_, h4⟩
          · intro e
            refine (h1 e).trans ⟨fun ⟨a, b⟩ => ⟨List.mem_append_right _ a, b⟩, ?_⟩
            rintro ⟨a, b⟩
            refine ⟨(List.mem_append.mp a).resolve_left fun ho => ?_, b⟩
            obtain ⟨s, t, rfl⟩ := List.append_of_mem hp1
            have hsplit : mods = (pre ++ m :: s) ++ p.1 :: t := by rw [hpre]; simp
            have hT := hOrder
            rw [hsplit] at hT b
            obtain ⟨r, hr, hn⟩ := hT.reaches_mem b
            exact hne r (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
              (hn.trans (hown e ho))
          · intro e
            refine (h3 e).trans
              ⟨fun ⟨a, b⟩ => ⟨List.mem_append_right _ a, b⟩, fun ⟨a, b⟩ => ⟨?_, b⟩⟩
            exact (List.mem_append.mp a).resolve_left fun ho =>
              hne p.1 hp1 (b.symm.trans (hown e ho))

end Feijoa.Frontend.Surface

import Feijoa.Frontend.Resolve.Link.Matcher

/-!
# Separate matcher checks that read each other's entries

`MatchJoins` assumes that the matcher saw exactly the library's entries for the modules that each
module reaches. `SeparateMatches` describes how a check gets them: from what earlier checks wrote.
A check cannot see the whole library, so `coversImports` tests that the files it was given are those
of the modules it reaches, neither fewer nor more. `SeparateMatches.joins` shows that this is
enough.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax Feijoa.Frontend

/-- What the matcher's check of a module writes for the checks of its importers: the modules it
    imports directly, and the entries of its declarations, the last one first. -/
structure MatchInterface where
  name : ModName
  imports : List ModName
  entries : SurfaceMetaEnv

/-- Are `Fs` the interfaces of the modules `need` and of all that they reach? Each comes before
    those that it imports. -/
def coversImports : List ModName → List MatchInterface → Bool
  | need, [] => need.isEmpty
  | need, F :: Fs =>
      need.contains F.name && coversImports (need.filter (· != F.name) ++ F.imports) Fs

/-- The entries that the interfaces `Fs` give the matcher. -/
def entriesOf (Fs : List MatchInterface) : SurfaceMetaEnv := Fs.flatMap (·.entries)

/-- The interface of `m`, whose check started with `n` entries and ended with `env`. -/
def matchInterfaceOf (m : SurfaceModule) (n : Nat) (env : SurfaceMetaEnv) : MatchInterface where
  name := m.name
  imports := m.imports.map Prod.snd
  entries := env.take (env.length - n)

/-- `SeparateMatches fuel sources cores Fs`: the matcher accepted each module of `sources` with its
    core in `cores`, over entries that it knew only from interfaces that earlier checks wrote, and
    the checks wrote the interfaces `Fs`. The last module comes first in each list. -/
inductive SeparateMatches (fuel : Nat) :
    List SurfaceModule → List CoreModule → List MatchInterface → Prop where
  | nil : SeparateMatches fuel [] [] []
  | cons {m : SurfaceModule} {c : CoreModule} {ms : List SurfaceModule} {cs : List CoreModule}
      {Fs used : List MatchInterface} {env : SurfaceMetaEnv} :
      SeparateMatches fuel ms cs Fs →
      (∀ F ∈ used, F ∈ Fs) →
      coversImports (m.imports.map Prod.snd) used = true →
      checkSurfaceModMatches fuel (entriesOf used) m c = .ok env →
      SeparateMatches fuel (m :: ms) (c :: cs)
        (matchInterfaceOf m (entriesOf used).length env :: Fs)

theorem coversImports_mem : ∀ {Fs : List MatchInterface} {need : List ModName},
    coversImports need Fs = true →
      (∀ n ∈ need, ∃ F ∈ Fs, F.name = n) ∧ ∀ F ∈ Fs, ∀ i ∈ F.imports, ∃ G ∈ Fs, G.name = i
  | [], need, h => by
      cases List.isEmpty_iff.mp h
      exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | F :: Fs, need, h => by
      obtain ⟨_, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h3, h4⟩ := coversImports_mem h2
      refine ⟨fun n hn => ?_, fun G hG i hi => ?_⟩
      · by_cases hF : n = F.name
        · exact ⟨F, List.mem_cons_self .., hF.symm⟩
        · obtain ⟨G, hG, h5⟩ := h3 n
            (List.mem_append_left _ (List.mem_filter.mpr ⟨hn, bne_iff_ne.mpr hF⟩))
          exact ⟨G, List.mem_cons_of_mem _ hG, h5⟩
      · rcases List.mem_cons.mp hG with rfl | hG
        · obtain ⟨H, hH, h5⟩ := h3 i (List.mem_append_right _ hi)
          exact ⟨H, List.mem_cons_of_mem _ hH, h5⟩
        · obtain ⟨H, hH, h5⟩ := h4 G hG i hi
          exact ⟨H, List.mem_cons_of_mem _ hH, h5⟩

theorem coversImports_reached {P : ModName → Prop} :
    ∀ {Fs : List MatchInterface} {need : List ModName}, coversImports need Fs = true →
      (∀ n ∈ need, P n) → (∀ F ∈ Fs, P F.name → ∀ i ∈ F.imports, P i) → ∀ F ∈ Fs, P F.name
  | [], _, _, _, _ => fun _ h => nomatch h
  | F :: Fs, need, h, hneed, hstep => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have hF := hneed _ (List.contains_iff_mem.mp h1)
      intro G hG
      rcases List.mem_cons.mp hG with rfl | hG
      · exact hF
      · refine coversImports_reached h2 (fun n hn => ?_)
          (fun H hH => hstep H (List.mem_cons_of_mem _ hH)) G hG
        rcases List.mem_append.mp hn with hn | hn
        · exact hneed n (List.mem_filter.mp hn).1
        · exact hstep F (List.mem_cons_self ..) hF n hn

/-- What is known of the interfaces that the checks of the modules `ms` wrote. -/
structure Written (ms : List SurfaceModule) (Fs : List MatchInterface) : Prop where
  source : ∀ F ∈ Fs, ∃ m ∈ ms, m.name = F.name ∧ F.imports = m.imports.map Prod.snd
  mods : ∀ F ∈ Fs, ∀ e ∈ F.entries, e.mod = F.name
  uniq : ∀ F ∈ Fs, ∀ G ∈ Fs, F.name = G.name → F = G

theorem Written.agrees {mods ms : List SurfaceModule} {Fs used : List MatchInterface} {m : SurfaceModule}
    (h : Written ms Fs) (hms : ∀ r ∈ ms, r ∈ mods)
    (hmods : ∀ a ∈ mods, ∀ b ∈ mods, a.name = b.name → a = b) (hused : ∀ F ∈ used, F ∈ Fs)
    (hcov : coversImports (m.imports.map Prod.snd) used = true) :
    EntriesAgree mods m (entriesOf used) (entriesOf Fs) := by
  have hsrc : ∀ F ∈ used, ∃ r ∈ mods, r.name = F.name ∧ F.imports = r.imports.map Prod.snd :=
    fun F hF => let ⟨r, hr, h'⟩ := h.source F (hused F hF); ⟨r, hms r hr, h'⟩
  obtain ⟨hdir, hclosed⟩ := coversImports_mem hcov
  have hreach : ∀ F ∈ used, Reaches mods m F.name :=
    coversImports_reached hcov (fun _ hn => .direct hn) fun F hF hr i hi => by
      obtain ⟨r, hr', hn, himp⟩ := hsrc F hF
      exact .through hr' (hn ▸ hr) (himp ▸ hi)
  have hall : ∀ {n}, Reaches mods m n → ∃ F ∈ used, F.name = n := by
    intro n hr
    induction hr with
    | direct hi => exact hdir _ hi
    | through hm' _ hi ih =>
        obtain ⟨F, hF, hn⟩ := ih
        obtain ⟨r, hr', hn', himp⟩ := hsrc F hF
        obtain rfl := hmods r hr' _ hm' (hn'.trans hn)
        exact hclosed F hF _ (himp ▸ hi)
  intro e
  constructor
  · intro he
    obtain ⟨F, hF, he⟩ := List.mem_flatMap.mp he
    exact ⟨List.mem_flatMap.mpr ⟨F, hused F hF, he⟩,
      h.mods F (hused F hF) e he ▸ hreach F hF⟩
  · rintro ⟨he, hr⟩
    obtain ⟨F, hF, he⟩ := List.mem_flatMap.mp he
    obtain ⟨G, hG, hn⟩ := hall hr
    obtain rfl := h.uniq G (hused G hG) F hF (hn.trans (h.mods F hF e he))
    exact List.mem_flatMap.mpr ⟨G, hG, he⟩

theorem ImportsFirst.distinct {l : List SurfaceModule} (hl : ImportsFirst l) :
    ∀ a ∈ l, ∀ b ∈ l, a.name = b.name → a = b := by
  induction hl with
  | nil => intro a ha; cases ha
  | cons hne _ _ ih =>
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd hab.symm (hne b hb')
      · exact absurd hab (hne a ha')
      · exact ih a ha' b hb' hab

/-- **Separate matcher checks join.** If the modules come in an order in which each is after its
    imports, and the matcher accepted each over the entries that earlier checks wrote for the
    modules it reaches, then the checks join, and the entries in their files are the joined
    library's. So `MatchJoins.sound` holds for them. -/
theorem SeparateMatches.joins {fuel : Nat} {mods : List SurfaceModule} {cores : List CoreModule}
    {Fs : List MatchInterface} (hOrder : ImportsFirst mods)
    (h : SeparateMatches fuel mods cores Fs) :
    MatchJoins fuel mods mods cores (entriesOf Fs) := by
  suffices H : ∀ {ms cs Fs}, SeparateMatches fuel ms cs Fs → ImportsFirst ms →
      (∀ r ∈ ms, r ∈ mods) → MatchJoins fuel mods ms cs (entriesOf Fs) ∧ Written ms Fs from
    (H h hOrder fun _ h => h).1
  intro ms cs Fs h
  induction h with
  | nil =>
      exact fun _ _ => ⟨.nil, fun _ h => (nomatch h), fun _ h => (nomatch h),
        fun _ h => (nomatch h)⟩
  | @cons m c ms cs Fs used env _ hused hcov hchk ih =>
      intro hord hsub
      cases hord with
      | cons hne _ hrest =>
      obtain ⟨hJ, hW⟩ := ih hrest fun r hr => hsub r (List.mem_cons_of_mem _ hr)
      have hA : EntriesAgree mods m (entriesOf used) (entriesOf Fs) :=
        hW.agrees (fun r hr => hsub r (List.mem_cons_of_mem _ hr)) hOrder.distinct hused hcov
      obtain ⟨own, rfl, hown, _⟩ := (checkSurfaceModMatches_sound hchk).2.2.own
      have hent : (matchInterfaceOf m (entriesOf used).length (own ++ entriesOf used)).entries =
          own := by
        simp only [matchInterfaceOf, List.length_append, Nat.add_sub_cancel]
        exact List.take_left
      have hfresh : ∀ F ∈ Fs, F.name ≠ m.name := fun F hF hn =>
        let ⟨r, hr, hrn, _⟩ := hW.source F hF; hne r hr (hrn.trans hn)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := MatchJoins.cons hJ hA hchk
        rwa [← hent] at this
      · intro F hF
        rcases List.mem_cons.mp hF with rfl | hF
        · exact ⟨m, List.mem_cons_self .., rfl, rfl⟩
        · obtain ⟨r, hr, h'⟩ := hW.source F hF
          exact ⟨r, List.mem_cons_of_mem _ hr, h'⟩
      · intro F hF e he
        rcases List.mem_cons.mp hF with rfl | hF
        · rw [hent] at he; exact hown e he
        · exact hW.mods F hF e he
      · intro F hF G hG hn
        rcases List.mem_cons.mp hF with rfl | hF <;> rcases List.mem_cons.mp hG with rfl | hG
        · rfl
        · exact absurd hn.symm (hfresh G hG)
        · exact absurd hn (hfresh F hF)
        · exact hW.uniq F hF G hG hn

end Feijoa.Frontend.Surface

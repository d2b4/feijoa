import Feijoa.Frontend.Resolve.Link.SeparateMatcher

/-!
# Joining separately checked modules: an instance for the matcher

`MatchJoins.sound` would say nothing if `MatchJoins` could never hold, and `SeparateMatches.joins`
nothing if `SeparateMatches` could not. Here both hold for four modules. `C` imports `B` and `D`, and reaches `A` through `B`. `B` does not reach `D`, so its check
does not see `D`'s entries, although `D` joins before it.
-/

namespace Feijoa.Frontend.Tests.LinkMatcher

open Feijoa.Syntax Feijoa.Frontend Feijoa.Frontend.Surface

private def sp : Span := ⟨0, 0⟩

private def src (x : String) (params : List SurfaceParam) (body : SurfaceExpr) : SurfaceDecl :=
  { span := sp, kind := .defDecl, name := x.toList, params, retTy := .leaf .bool, body := some body }

private def core (x : String) (ty body : ETm) : CoreDecl :=
  { span := sp, kind := .defDecl, name := x.toList, ty, body := some body }

/-- `def a {b : Bool} (c : Bool) : Bool := c` -/
def srcA : SurfaceModule :=
  { name := [['A']], imports := []
    decls := [src "a" [⟨.implicit, ['b'], .leaf .bool⟩, ⟨.explicit, ['c'], .leaf .bool⟩]
      (.var ['c'])] }
/-- `def d : Bool := true` -/
def srcD : SurfaceModule := { name := [['D']], imports := [], decls := [src "d" [] (.leaf .true)] }
/-- `import A` and `def b : Bool := a false`, which leaves the argument for `{b : Bool}` out -/
def srcB : SurfaceModule :=
  { name := [['B']], imports := [(sp, [['A']])]
    decls := [src "b" [] (.app (.var ['a']) (.leaf .false))] }
/-- `import B`, `import D`, `def c : Bool := b` and `def e : Bool := d` -/
def srcC : SurfaceModule :=
  { name := [['C']], imports := [(sp, [['B']]), (sp, [['D']])]
    decls := [src "c" [] (.var ['b']), src "e" [] (.var ['d'])] }

def coreA : CoreModule :=
  ⟨[['A']], [], [core "a" (.pi .explicit ['b'] (.leaf .bool) (.pi .explicit ['c'] (.leaf .bool) (.leaf .bool)))
    (.lam ['b'] (.leaf .bool) (.lam ['c'] (.leaf .bool) (.lvar 0)))]⟩
def coreD : CoreModule := ⟨[['D']], [], [core "d" (.leaf .bool) (.leaf .true)]⟩
def coreB : CoreModule :=
  ⟨[['B']], srcB.imports, [core "b" (.leaf .bool)
    (.binOp .app (.binOp .app (.leaf (.gvar none ['a'] [])) (.leaf .true)) (.leaf .false))]⟩
def coreC : CoreModule :=
  ⟨[['C']], srcC.imports, [core "c" (.leaf .bool) (.leaf (.gvar none ['b'] [])),
    core "e" (.leaf .bool) (.leaf (.gvar none ['d'] []))]⟩

/-- The modules, last one first. -/
def sources : List SurfaceModule := [srcC, srcB, srcD, srcA]

def entryA : SurfaceMetaEntry := { mod := [['A']], name := ['a'], modes := [.implicit, .explicit] }
def entryD : SurfaceMetaEntry := { mod := [['D']], name := ['d'], modes := [] }
def entryB : SurfaceMetaEntry := { mod := [['B']], name := ['b'], modes := [] }
def entriesC : SurfaceMetaEnv :=
  [{ mod := [['C']], name := ['e'], modes := [] }, { mod := [['C']], name := ['c'], modes := [] }]

/-- The entries that `C`'s check sees, in another order than the library's. -/
def viewC : SurfaceMetaEnv := [entryA, entryB, entryD]

theorem order : ImportsFirst sources :=
  .cons (by decide) (by decide) <| .cons (by decide) (by decide) <|
    .cons (by decide) (by decide) <| .cons (by decide) (by decide) .nil

theorem reaches_none {m : SurfaceModule} (h : m.imports = []) {n : ModName} :
    ¬ Reaches sources m n := by
  intro hr
  induction hr with
  | direct hi => rw [h] at hi; cases hi
  | through _ _ _ ih => exact ih

theorem reaches_B {n : ModName} (h : Reaches sources srcB n) : n = [['A']] := by
  induction h with
  | direct hi => simpa [srcB] using hi
  | through hm _ hi ih =>
      simp only [sources, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact absurd ih (by decide)
      · exact absurd ih (by decide)
      · cases hi
      · cases hi

theorem agree_B : EntriesAgree sources srcB [entryA] [entryD, entryA] := by
  intro e
  constructor
  · intro he
    cases List.mem_singleton.mp he
    exact ⟨by decide, .direct (by decide)⟩
  · rintro ⟨he, hr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact absurd (reaches_B hr) (by decide)
    · exact List.mem_singleton_self _

theorem reaches_A_of_C : Reaches sources srcC [['A']] :=
  .through (m' := srcB) (by simp [sources]) (.direct (by decide)) (by decide)

theorem agree_C : EntriesAgree sources srcC viewC [entryB, entryD, entryA] := by
  have h : ∀ e ∈ viewC, Reaches sources srcC e.mod := by
    intro e he
    simp only [viewC, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact reaches_A_of_C
    · exact .direct (by decide)
    · exact .direct (by decide)
  intro e
  have hmem : e ∈ viewC ↔ e ∈ [entryB, entryD, entryA] := by
    simp only [viewC, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim (.inr ∘ .inr) (·.elim .inl (.inr ∘ .inl)),
      fun h => h.elim (.inr ∘ .inl) (·.elim (.inr ∘ .inr) .inl)⟩
  exact ⟨fun he => ⟨hmem.mp he, h e he⟩, fun he => hmem.mpr he.1⟩

theorem agree_none {m : SurfaceModule} (h : m.imports = []) (lib : SurfaceMetaEnv) :
    EntriesAgree sources m [] lib :=
  fun _ => ⟨fun he => (nomatch he), fun ⟨_, hr⟩ => absurd hr (reaches_none h)⟩

theorem joins : MatchJoins 64 sources sources [coreC, coreB, coreD, coreA]
    (entriesC ++ [entryB, entryD, entryA]) :=
  .cons (own := entriesC) (.cons (own := [entryB]) (.cons (own := [entryD]) (.cons (own := [entryA])
    .nil (agree_none rfl _) rfl) (agree_none rfl _) rfl) agree_B rfl) agree_C rfl

example : ∀ p ∈ sources.zip [coreC, coreB, coreD, coreA], ∃ view env', SurfaceModMatches view p.1 p.2 env' :=
  fun p hp => let ⟨view, own, _, h, _⟩ := (joins.sound order).2.2 p hp; ⟨view, own ++ view, h⟩

/-! ## Entries that do not agree with the library -/

/-- An entry that calls the first argument of `a` explicit. With it the matcher would read
    `a false` differently, and reject `B`'s core. -/
def wrongA : SurfaceMetaEntry := { entryA with modes := [.explicit, .explicit] }

#guard (checkSurfaceModMatches 64 [wrongA] srcB coreB).toOption.isNone

example : ¬ EntriesAgree sources srcB [wrongA] [entryD, entryA] := fun h =>
  absurd ((h wrongA).mp (List.mem_singleton_self _)).1 (by decide)

/-- `B`'s view if it lacked the entry of `a`. -/
example : ¬ EntriesAgree sources srcB [] [entryD, entryA] := fun h =>
  nomatch (h entryA).mpr ⟨by decide, .direct (by decide)⟩

/-- `B`'s view if it also had the entry of `d`, which `B` does not reach. -/
example : ¬ EntriesAgree sources srcB [entryD, entryA] [entryD, entryA] := fun h =>
  absurd (reaches_B ((h entryD).mp (by decide)).2) (by decide)

/-! ## The same checks, with entries from the files of earlier checks -/

def fileA : MatchInterface := ⟨[['A']], [], [entryA]⟩
def fileD : MatchInterface := ⟨[['D']], [], [entryD]⟩
def fileB : MatchInterface := ⟨[['B']], [[['A']]], [entryB]⟩
def fileC : MatchInterface := ⟨[['C']], [[['B']], [['D']]], entriesC⟩

theorem separate : SeparateMatches 64 sources [coreC, coreB, coreD, coreA]
    [fileC, fileB, fileD, fileA] :=
  .cons (used := [fileD, fileB, fileA]) (env := entriesC ++ [entryD, entryB, entryA])
    (.cons (used := [fileA]) (env := [entryB, entryA])
      (.cons (used := []) (env := [entryD])
        (.cons (used := []) (env := [entryA]) .nil (by simp) rfl rfl) (by simp) rfl rfl)
      (by simp) rfl rfl)
    (by
      intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢
      exact hF.elim (.inr ∘ .inl) (·.elim .inl (.inr ∘ .inr)))
    rfl rfl

example : MatchJoins 64 sources sources [coreC, coreB, coreD, coreA]
    (entriesC ++ [entryB, entryD, entryA]) :=
  separate.joins order

-- `C`'s check refuses files that lack `A`, which `C` reaches through `B`, or its import `D`.
#guard !coversImports (srcC.imports.map Prod.snd) [fileD, fileB]
#guard !coversImports (srcC.imports.map Prod.snd) [fileB, fileA]
-- `B`'s check refuses the file of `D`, which `B` does not reach.
#guard !coversImports (srcB.imports.map Prod.snd) [fileD, fileA]

end Feijoa.Frontend.Tests.LinkMatcher

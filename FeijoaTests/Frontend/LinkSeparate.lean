import Feijoa.Frontend.Resolve.Link.Separate
import Feijoa.Frontend.Resolve.Link.FastView
import FeijoaTests.Frontend.Link

/-!
# Separate checks that read each other's interfaces: an instance

`SeparateChecks.sound` would say nothing if `SeparateChecks` could never hold. Here it holds for the
three modules of `FeijoaTests.Frontend.Link` and a fourth. `C` reads the interfaces of its imports
in the order that numbers their declarations the other way round. `E` imports `C`, whose interface
refers to the declarations of `A` and `B`.
-/

namespace Feijoa.Frontend.Tests.LinkSeparate

open Feijoa.Syntax Feijoa.Rules Feijoa.Frontend Feijoa.Frontend.Tests.Link

/-- `theorem e : Unit := c` -/
def modE : CoreModule :=
  ⟨[['E']], [(⟨0, 0⟩, [['C']])],
   [{ span := ⟨0, 0⟩, kind := .theoremDecl, name := ['e'], ty := .unit,
      body := some (.var ['c'] []) }]⟩

def all : List CoreModule := [modA, modB, modC, modE]

/-- The view that the interfaces `used` give, and the empty one if they do not fit together. -/
def viewFrom (used : List CheckedInterface) : CheckState := (viewOf used).getD initCheckState

/-- The state after the check of `m` over the interfaces `used`. -/
def checked (m : CoreModule) (used : List CheckedInterface) : CheckState :=
  match checkModDecls 64 m.name (m.imports.map Prod.snd) (viewFrom used) m.decls with
  | .ok st => st
  | .error _ => initCheckState

/-- The interface that the check of `m` writes. -/
def written (m : CoreModule) (used : List CheckedInterface) : CheckedInterface :=
  interfaceOf m.name (viewFrom used).sig.len (checked m used)

def fileA : CheckedInterface := written modA []
def fileB : CheckedInterface := written modB []
def fileC : CheckedInterface := written modC [fileB, fileA]
def fileE : CheckedInterface := written modE [fileA, fileB, fileC]

-- The interface of `A` has the statement of `a` and no proof.
#guard fileA.decls.map (·.core) = [⟨.unit, .axiomDecl, 0⟩]
-- `C`'s interface calls `b` 0, `a` 1, `c` 2 and `d` 3. It has the body of the definition `c`, which
-- is `b`, and says that `c` rests on the axiom `b`.
#guard fileC.refs = [([['B']], ['b']), ([['A']], ['a'])]
#guard fileC.decls.map (·.core) = [⟨.unit, .defDecl (.const 0 []), 0⟩, ⟨.unit, .axiomDecl, 0⟩]
#guard fileC.decls.map (·.axioms) = [[0], []]
-- `E` reads `A` first, so `b` is 1 for it.
#guard (viewFrom [fileA, fileB, fileC]).sig.lookup 2 = some ⟨.unit, .defDecl (.const 1 []), 0⟩
#guard fileE.decls.map (·.axioms) = [[1]]

/-- `C` starts from the view that `FeijoaTests.Frontend.Link` writes out by hand. -/
example : viewOf [fileB, fileA] = some viewC := rfl

theorem separate : SeparateChecks 64 all [] all [fileE, fileC, fileB, fileA] :=
  .cons (used := []) (view' := checked modA []) (by simp [all]) (by simp) (by simp)
    (by simp [modA]) rfl rfl <|
  .cons (used := []) (view' := checked modB []) (by simp [all]) (by decide) (by simp)
    (by simp [modB]) rfl rfl <|
  .cons (used := [fileB, fileA]) (view' := checked modC [fileB, fileA]) (by simp [all]) (by decide)
    (by intro F hF; exact hF) (by decide) rfl rfl <|
  .cons (used := [fileA, fileB, fileC]) (view' := checked modE [fileA, fileB, fileC])
    (by simp [all]) (by decide)
    (by
      intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢
      exact hF.elim (.inr ∘ .inr) (·.elim (.inr ∘ .inl) .inl))
    (by decide) rfl rfl .nil

example : ∃ lib, SigWf (reportOfCheckState all lib).sig :=
  let ⟨lib, h, _⟩ := separate.sound; ⟨lib, h.report_sound.2.2.1⟩

/-! ## Interfaces that do not fit -/

-- `C` refers to `A` and `B`, so their interfaces have to come before `C`'s.
example : viewOf [fileC] = none := rfl
example : viewOf [fileA, fileC, fileB] = none := rfl
-- No module can appear twice.
example : viewOf [fileA, fileA] = none := rfl

-- A number that stands for nothing is refused, in the axioms and in a body.
example : viewOf [fileB, fileA, { fileC with decls := fileC.decls.map ({ · with axioms := [7] }) }] =
    none := rfl
example : viewOf [{ fileA with decls := fileA.decls.map ({ · with
    core := ⟨.unit, .defDecl (.const 7 []), 0⟩ }) }] = none := rfl
-- The interfaces of all the modules fit together in the order in which the checks wrote them.
#guard ((viewOf [fileA, fileB, fileC, fileE]).map (·.syms.length)) = some 5

/-! ## The quick way to make a view

`fastViewOf_eq` holds even if `fastViewOf` always falls back on `viewOf`. These tests look at the
quick part alone: it must make a view itself when the interfaces fit, which is then the right one
(`fastAddInterfaces_eq`), and give up when they do not. -/

/-- What `fastViewOf` does before it falls back. -/
def quick (Fs : List CheckedInterface) : Option CheckState :=
  let names := allNames Fs
  fastAddInterfaces (numberIn names.toArray (nameTable names)) initCheckState Fs

#guard (quick [fileA, fileB, fileC, fileE]).isSome
#guard (quick [fileB, fileA, fileC]).isSome
#guard (quick [fileC]).isNone
#guard (quick [fileA, fileC, fileB]).isNone
#guard (quick [fileA, fileA]).isNone
#guard (quick [fileB, fileA, { fileC with decls := fileC.decls.map ({ · with axioms := [7] }) }]).isNone
-- `c` is number 2 in `C`'s interface and may not refer to number 3, which comes after it.
#guard (quick [fileB, fileA, { fileC with decls := fileC.decls.map ({ · with axioms := [3] }) }]).isNone

-- A wrong table is refused: it gives no number, or the right one.
#guard numberIn #[([['A']], ['a']), ([['B']], ['b'])]
  (nameTable [([['B']], ['b']), ([['A']], ['a'])]) ([['A']], ['a']) = none

/-- `C` cannot be checked before its imports. -/
example (Fs : List CheckedInterface) : ¬ SeparateChecks 64 all [] [modC, modA, modB] Fs := by
  intro h
  cases h with
  | cons _ _ hused himp _ _ _ =>
      obtain ⟨F, hF, _⟩ := himp [['A']] (by decide)
      exact nomatch hused F hF

/-- No two checks can be of modules with the same name. -/
example (Fs : List CheckedInterface) : ¬ SeparateChecks 64 all [] [modA, modA] Fs := by
  intro h
  cases h with
  | cons _ _ _ _ _ _ h =>
      cases h with
      | cons _ hnew _ _ _ _ _ => exact hnew _ (List.mem_cons_self ..) rfl

/-- An interface of `B` that does not say that `b` is an axiom. No check of `B` writes it. -/
def wrongB : CheckedInterface := { fileB with decls := fileB.decls.map ({ · with axioms := [] }) }

/-- A view made from the wrong interface does not agree with the library. -/
example : ¬ Faithful swap (viewFrom [wrongB, fileA]) libC := by
  intro h
  obtain ⟨_, hb, _⟩ := (h.ledger 0 (by decide) 1).mp (by decide)
  cases hb

example : Faithful swap (viewFrom [fileB, fileA]) libC where
  syms := by decide
  sig := by
    intro c d hc
    match c, hc with
    | 0, hc => cases hc; exact ⟨_, rfl, rfl⟩
    | 1, hc => cases hc; exact ⟨_, rfl, rfl⟩
    | c + 2, hc => exact absurd (Sig.lookup_lt hc) (Nat.not_lt.mpr (Nat.le_add_left 2 c))
  ledger := by
    intro c hc a
    match c, hc with
    | 0, _ => change a ∈ [1] ↔ ∃ b ∈ [0], swap b = a; simp [swap, eq_comm]
    | 1, _ => change a ∈ [] ↔ ∃ b ∈ [], swap b = a; simp
    | c + 2, hc => exact absurd hc (Nat.not_lt.mpr (Nat.le_add_left 2 c))

end Feijoa.Frontend.Tests.LinkSeparate

import Feijoa.LSP.BeqSound
import Feijoa.LSP.ElabMemo
import Feijoa.LSP.EntryEq

/-!
# The Stored Elaborations Give the Same Answer (`Feijoa.LSP.ElabMemoSound`)

`ElabMemoInv` says what a stored elaboration holds: what `elabSurfaceModule` gives for its fuel,
module and entries. While that is true of the store, `elabDepModulesMemo` returns exactly what
`elabDepModulesWithGlobals` returns, errors included, and leaves a store of which it is true again
(`elabDepModulesMemo_eq`).

A server that reads object files has a second list, `objects`, which never changes. The statements
above are about `elabModuleWith objects`, which takes a module's elaboration from that list if one
fits. If the list holds what the elaborator gives (`ObjectsFaithful`), the answers are those of a
server without files (`elabDepModulesWithGlobals_faithful`).
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile

theorem sameDecls_eq : ∀ {as bs : List SurfaceDecl}, sameDecls as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
      simp only [sameDecls, Bool.and_eq_true] at h
      obtain ⟨⟨hsp, hd⟩, hrest⟩ := h
      have hs := eq_of_beq hsp
      have he := SurfaceDecl.beqNoSpan_eq hd
      rw [sameDecls_eq hrest]
      cases a; cases b
      simp only [SurfaceDecl.eraseSpan, SurfaceDecl.mk.injEq] at he hs ⊢
      simp_all

theorem sameSurfaceModule_eq {a b : SurfaceModule} (h : sameSurfaceModule a b = true) : a = b := by
  cases a; cases b
  simp only [sameSurfaceModule, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, hi⟩, hs⟩, hd⟩ := h
  rw [eq_of_beq hn, eq_of_beq hi, eq_of_beq hs, sameDecls_eq hd]

theorem sameGlobals_eq : ∀ {as bs : List GlobalInfo}, sameGlobals as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
      simp only [sameGlobals, Bool.and_eq_true] at h
      rw [sameGlobal_eq h.1, sameGlobals_eq h.2]

/-- What a stored elaboration holds is what elaborating its module gives. -/
def ElabMemoInv (objects : List ElabMemo) (e : ElabMemo) : Prop :=
  elabModuleWith objects e.fuel e.seen e.surface = .ok (e.core, e.added)

/-- What was read from object files is what the elaborator gives. -/
def ObjectsFaithful (objects : List ElabMemo) : Prop := ∀ e ∈ objects, ElabMemoInv [] e

private theorem holds_eq {e : ElabMemo} {fuel : Nat} {seen : List GlobalInfo} {m : SurfaceModule}
    (h : e.holds fuel seen m = true) : e.fuel = fuel ∧ e.seen = seen ∧ e.surface = m := by
  simp only [ElabMemo.holds, Bool.and_eq_true] at h
  exact ⟨nat_eq_of_beq h.1.1, sameGlobals_eq h.2, sameSurfaceModule_eq h.1.2⟩

/-- Elaborations that the elaborator gives can be used instead of elaborating. -/
theorem elabModuleWith_faithful {objects : List ElabMemo} (h : ObjectsFaithful objects) (fuel : Nat)
    (seen : List GlobalInfo) (m : SurfaceModule) :
    elabModuleWith objects fuel seen m = elabModuleWith [] fuel seen m := by
  conv => lhs; unfold elabModuleWith
  split
  · next e hFind =>
      have he := h e (List.mem_of_find?_eq_some hFind)
      have hHolds := List.find?_some hFind
      obtain ⟨rfl, rfl, rfl⟩ := holds_eq hHolds
      exact he.symm
  · rfl

theorem elabDepModulesWithGlobals_faithful {objects : List ElabMemo} (h : ObjectsFaithful objects) {fuel : Nat} :
    ∀ (blocks : List ElabBlock) (mods : List SurfaceModule),
      elabDepModulesWithGlobals objects fuel blocks mods = elabDepModulesWithGlobals [] fuel blocks mods
  | _, [] => rfl
  | blocks, m :: ms => by
      simp only [elabDepModulesWithGlobals, elabModuleWith_faithful h,
        elabDepModulesWithGlobals_faithful h _ ms]

theorem upsertElabMemo_inv {objects memo : List ElabMemo} {e : ElabMemo}
    (hMemo : ∀ x ∈ memo, ElabMemoInv objects x) (he : ElabMemoInv objects e) :
    ∀ x ∈ upsertElabMemo memo e, ElabMemoInv objects x := by
  intro x hx
  rcases List.mem_cons.mp (List.mem_of_mem_take hx) with rfl | hx
  · exact he
  · exact hMemo x (List.mem_filter.mp hx).1

/-- **The store changes no answer.** If every stored elaboration is what its module elaborates to,
    then elaborating a list of imports with the store returns what elaborating them all returns,
    errors included, and the new store holds only such elaborations too. -/
theorem elabDepModulesMemo_eq {objects : List ElabMemo} {fuel : Nat} :
    ∀ {memo : List ElabMemo} {blocks : List ElabBlock} {mods : List SurfaceModule},
      (∀ e ∈ memo, ElabMemoInv objects e) →
      (∀ e ∈ (elabDepModulesMemo objects fuel memo blocks mods).1, ElabMemoInv objects e) ∧
        (elabDepModulesMemo objects fuel memo blocks mods).2.2 =
          elabDepModulesWithGlobals objects fuel blocks mods
  | _, _, [], hMemo => ⟨hMemo, rfl⟩
  | memo, blocks, m :: ms, hMemo => by
      simp only [elabDepModulesMemo, elabDepModulesWithGlobals]
      split
      · next e hFind =>
          have hElab : elabModuleWith objects fuel
              (globalsAt blocks (importClosure blocks (m.imports.map Prod.snd))) m = .ok (e.core, e.added) := by
            rcases Option.or_eq_some_iff.mp hFind with hFind | ⟨_, hFind⟩
            · have he := hMemo e (List.mem_of_find?_eq_some hFind)
              have hHolds := List.find?_some hFind
              obtain ⟨hf, hs, hm⟩ := holds_eq hHolds
              rw [ElabMemoInv, hf, hs, hm] at he
              exact he
            · simp only [elabModuleWith, hFind]
          have ih := elabDepModulesMemo_eq (objects := objects) (fuel := fuel) (mods := ms)
            (blocks := { name := m.name, imports := importClosure blocks (m.imports.map Prod.snd),
                         globals := e.added } :: blocks) hMemo
          refine ⟨ih.1, ?_⟩
          simp only [ih.2, hElab, bind, Except.bind]
          cases elabDepModulesWithGlobals objects fuel _ ms <;> rfl
      · next hNone =>
        have hGiven := (Option.or_eq_none_iff.mp hNone).2
        split
        · next err hElab =>
            refine ⟨hMemo, ?_⟩
            simp only [elabModuleWith, hGiven, hElab, Except.map, bind, Except.bind]
        · next core globals' hElab =>
            have hWith : elabModuleWith objects fuel
                (globalsAt blocks (importClosure blocks (m.imports.map Prod.snd))) m =
                  .ok (core, globals'.take m.decls.length) := by
              simp only [elabModuleWith, hGiven, hElab, Except.map]
            have ih := elabDepModulesMemo_eq (objects := objects) (fuel := fuel) (mods := ms)
              (blocks := { name := m.name, imports := importClosure blocks (m.imports.map Prod.snd),
                           globals := globals'.take m.decls.length } :: blocks)
              (upsertElabMemo_inv hMemo
                (e := ⟨fuel, m, _, core, globals'.take m.decls.length⟩) hWith)
            refine ⟨ih.1, ?_⟩
            simp only [hWith, bind, Except.bind]
            exact (congrArg _ ih.2).trans (by cases elabDepModulesWithGlobals objects fuel _ ms <;> rfl)

end Feijoa.LSP

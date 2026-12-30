import Feijoa.LSP.BeqSound
import Feijoa.LSP.ElabMemo
import Feijoa.LSP.EntryEq

/-!
# The Stored Elaborations Give the Same Answer (`Feijoa.LSP.ElabMemoSound`)

`ElabMemoInv` says what a stored elaboration holds: what `elabSurfaceModule` gives for its fuel,
module and entries. While that is true of the store, `elabDepModulesMemo` returns exactly what
`elabDepModulesWithGlobals` returns, errors included, and leaves a store of which it is true again
(`elabDepModulesMemo_eq`).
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
def ElabMemoInv (e : ElabMemo) : Prop :=
  ∃ globals', elabSurfaceModule e.fuel e.seen e.surface = .ok (e.core, globals') ∧
    e.added = globals'.take e.surface.decls.length

theorem upsertElabMemo_inv {memo : List ElabMemo} {e : ElabMemo}
    (hMemo : ∀ x ∈ memo, ElabMemoInv x) (he : ElabMemoInv e) :
    ∀ x ∈ upsertElabMemo memo e, ElabMemoInv x := by
  intro x hx
  rcases List.mem_cons.mp (List.mem_of_mem_take hx) with rfl | hx
  · exact he
  · exact hMemo x (List.mem_filter.mp hx).1

/-- **The store changes no answer.** If every stored elaboration is what its module elaborates to,
    then elaborating a list of imports with the store returns what elaborating them all returns,
    errors included, and the new store holds only such elaborations too. -/
theorem elabDepModulesMemo_eq {fuel : Nat} :
    ∀ {memo : List ElabMemo} {blocks : List ElabBlock} {mods : List SurfaceModule},
      (∀ e ∈ memo, ElabMemoInv e) →
      (∀ e ∈ (elabDepModulesMemo fuel memo blocks mods).1, ElabMemoInv e) ∧
        (elabDepModulesMemo fuel memo blocks mods).2.2 = elabDepModulesWithGlobals fuel blocks mods
  | _, _, [], hMemo => ⟨hMemo, rfl⟩
  | memo, blocks, m :: ms, hMemo => by
      simp only [elabDepModulesMemo, elabDepModulesWithGlobals, elabSurfaceBlock]
      split
      · next e hFind =>
          have hHolds := List.find?_some hFind
          simp only [ElabMemo.holds, Bool.and_eq_true] at hHolds
          obtain ⟨⟨hf, hm⟩, hs⟩ := hHolds
          obtain ⟨globals', hElab, hAdded⟩ := hMemo e (List.mem_of_find?_eq_some hFind)
          rw [nat_eq_of_beq hf, sameSurfaceModule_eq hm, sameGlobals_eq hs] at hElab
          rw [sameSurfaceModule_eq hm] at hAdded
          have ih := elabDepModulesMemo_eq (fuel := fuel) (mods := ms)
            (blocks := { name := m.name, imports := importClosure blocks (m.imports.map Prod.snd),
                         globals := e.added } :: blocks) hMemo
          refine ⟨ih.1, ?_⟩
          simp only [ih.2, hElab, bind, Except.bind, ← hAdded]
          cases elabDepModulesWithGlobals fuel _ ms <;> rfl
      · split
        · next err hElab =>
            refine ⟨hMemo, ?_⟩
            simp only [hElab, bind, Except.bind]
        · next core globals' hElab =>
            have ih := elabDepModulesMemo_eq (fuel := fuel) (mods := ms)
              (blocks := { name := m.name, imports := importClosure blocks (m.imports.map Prod.snd),
                           globals := globals'.take m.decls.length } :: blocks)
              (upsertElabMemo_inv hMemo
                (e := ⟨fuel, m, _, core, globals'.take m.decls.length⟩) ⟨globals', hElab, rfl⟩)
            refine ⟨ih.1, ?_⟩
            simp only [hElab, bind, Except.bind]
            exact (congrArg _ ih.2).trans (by cases elabDepModulesWithGlobals fuel _ ms <;> rfl)

end Feijoa.LSP

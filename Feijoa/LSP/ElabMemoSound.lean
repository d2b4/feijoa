import Feijoa.LSP.BeqSound
import Feijoa.LSP.ElabMemo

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

/-! ## Modules that differ only in how to find positions

`sameSurfaceModule` compares everything but `SurfaceDecl.located`, a function. That function is read
only for an error, and a stored elaboration has none, so the comparison is enough. -/

/-- `d` without the function that finds positions inside it. -/
def eraseLocated (d : SurfaceDecl) : SurfaceDecl := { d with located := fun _ => none }

theorem sameDecls_eq : ∀ {as bs : List SurfaceDecl}, sameDecls as bs = true →
    as.map eraseLocated = bs.map eraseLocated
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
      simp only [sameDecls, Bool.and_eq_true] at h
      obtain ⟨⟨hsp, hd⟩, hrest⟩ := h
      have hs := eq_of_beq hsp
      have he := SurfaceDecl.beqNoSpan_eq hd
      rw [List.map_cons, List.map_cons, sameDecls_eq hrest]
      cases a; cases b
      simp only [SurfaceDecl.eraseSpan, SurfaceDecl.mk.injEq, eraseLocated] at he hs ⊢
      simp_all

private theorem sameDecls_eraseLocated : ∀ (as bs : List SurfaceDecl),
    sameDecls as bs = sameDecls as (bs.map eraseLocated)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [List.map_cons, sameDecls, sameDecls_eraseLocated as bs]
      rfl

theorem sameSurfaceModule_eq {a b : SurfaceModule} (h : sameSurfaceModule a b = true) :
    a.name = b.name ∧ a.imports = b.imports ∧ a.importSpecs = b.importSpecs ∧
      a.decls.map eraseLocated = b.decls.map eraseLocated := by
  simp only [sameSurfaceModule, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, hi⟩, hs⟩, hd⟩ := h
  exact ⟨eq_of_beq hn, eq_of_beq hi, eq_of_beq hs, sameDecls_eq hd⟩

/-- Each module is the same as `b` when it is the same as `a`. -/
private theorem sameSurfaceModule_right {a b : SurfaceModule} (h : sameSurfaceModule a b = true)
    (x : SurfaceModule) : sameSurfaceModule x a = sameSurfaceModule x b := by
  obtain ⟨hn, hi, hs, hd⟩ := sameSurfaceModule_eq h
  simp only [sameSurfaceModule, hn, hi, hs]
  rw [sameDecls_eraseLocated, hd, ← sameDecls_eraseLocated]

private theorem elabSurfaceDecl_eraseLocated (fuel : Nat) (mod : ModName) (ss : List SurfaceImportSpec)
    (g : List GlobalInfo) (d : SurfaceDecl) :
    (elabSurfaceDecl fuel mod ss g d).toOption = (elabSurfaceDecl fuel mod ss g (eraseLocated d)).toOption := by
  unfold elabSurfaceDecl
  rw [show (eraseLocated d).eraseSpan = d.eraseSpan from rfl]
  cases elabWithSameHeadFallback (fun eager => elabSurfaceDeclCore fuel mod ss g d.eraseSpan eager) <;> rfl

private theorem ok_of_toOption {ε α : Type} {x y : Except ε α} {a : α}
    (h : x.toOption = y.toOption) (hx : x = .ok a) : y = .ok a := by
  subst hx
  cases y with
  | ok b => cases h; rfl
  | error _ => cases h

private theorem elabSurfaceDecls_ok_congr {fuel : Nat} {mod : ModName} {ss : List SurfaceImportSpec} :
    ∀ {g : List GlobalInfo} {as bs : List SurfaceDecl} {r : List CoreDecl × List GlobalInfo},
      as.map eraseLocated = bs.map eraseLocated →
      elabSurfaceDecls fuel mod ss g as = .ok r → elabSurfaceDecls fuel mod ss g bs = .ok r
  | _, [], [], _, _, h => h
  | _, [], _ :: _, _, hd, _ => by cases hd
  | _, _ :: _, [], _, hd, _ => by cases hd
  | g, a :: as, b :: bs, _, hd, h => by
      simp only [List.map_cons, List.cons.injEq] at hd
      simp only [elabSurfaceDecls] at h ⊢
      obtain ⟨⟨sd, gi⟩, hOne, h1⟩ := except_bind_ok h
      obtain ⟨⟨more, g'⟩, hRest, h2⟩ := except_bind_ok h1
      have hOne' : elabSurfaceDecl fuel mod ss g b = .ok (sd, gi) := by
        refine ok_of_toOption ?_ hOne
        rw [elabSurfaceDecl_eraseLocated, hd.1, ← elabSurfaceDecl_eraseLocated]
      simp only [hOne', elabSurfaceDecls_ok_congr hd.2 hRest, bind, Except.bind]
      exact h2

private theorem elabModuleWith_ok_congr {objects : List ElabMemo} {fuel : Nat} {seen : List GlobalInfo}
    {a b : SurfaceModule} {r : CoreModule × List GlobalInfo} (h : sameSurfaceModule a b = true)
    (ha : elabModuleWith objects fuel seen a = .ok r) : elabModuleWith objects fuel seen b = .ok r := by
  obtain ⟨hn, hi, hs, hd⟩ := sameSurfaceModule_eq h
  have hl : a.decls.length = b.decls.length := by
    simpa only [List.length_map] using congrArg List.length hd
  have hh : (fun e : ElabMemo => e.holds fuel seen a) = fun e => e.holds fuel seen b := by
    funext e
    simp only [ElabMemo.holds, sameSurfaceModule_right h]
  unfold elabModuleWith at ha ⊢
  rw [← hh]
  split at ha
  · exact ha
  · cases hm : elabSurfaceModule fuel seen a with
    | error _ => rw [hm] at ha; cases ha
    | ok p =>
        rw [hm] at ha
        suffices hb : elabSurfaceModule fuel seen b = .ok p by rw [hb, ← hl]; exact ha
        unfold elabSurfaceModule at hm ⊢
        simp only [SurfaceModule.effectiveImportSpecs, hn, hi, hs] at hm ⊢
        obtain ⟨u, hc, h1⟩ := except_bind_ok hm
        obtain ⟨⟨sds, g'⟩, hds, h2⟩ := except_bind_ok h1
        simp only [hc, elabSurfaceDecls_ok_congr hd hds, bind, Except.bind]
        exact h2

/-- What a stored elaboration holds is what elaborating its module gives. -/
def ElabMemoInv (objects : List ElabMemo) (e : ElabMemo) : Prop :=
  elabModuleWith objects e.fuel e.seen e.surface = .ok (e.core, e.added)

/-- What was read from object files is what the elaborator gives. -/
def ObjectsFaithful (objects : List ElabMemo) : Prop := ∀ e ∈ objects, ElabMemoInv [] e

private theorem holds_eq {e : ElabMemo} {fuel : Nat} {seen : List GlobalInfo} {m : SurfaceModule}
    (h : e.holds fuel seen m = true) : e.fuel = fuel ∧ e.seen = seen ∧ sameSurfaceModule e.surface m = true := by
  simp only [ElabMemo.holds, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1, eq_of_beq h.2, h.1.2⟩

/-- Elaborations that the elaborator gives can be used instead of elaborating. -/
theorem elabModuleWith_faithful {objects : List ElabMemo} (h : ObjectsFaithful objects) (fuel : Nat)
    (seen : List GlobalInfo) (m : SurfaceModule) :
    elabModuleWith objects fuel seen m = elabModuleWith [] fuel seen m := by
  conv => lhs; unfold elabModuleWith
  split
  · next e hFind =>
      have he := h e (List.mem_of_find?_eq_some hFind)
      have hHolds := List.find?_some hFind
      obtain ⟨rfl, rfl, hSame⟩ := holds_eq hHolds
      exact (elabModuleWith_ok_congr hSame he).symm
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
              rw [ElabMemoInv, hf, hs] at he
              exact elabModuleWith_ok_congr hm he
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

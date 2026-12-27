import Feijoa.Frontend.Resolve.Elab.Sound
import Feijoa.Rules.Link

/-!
# Name lookup in modules that are checked separately

A module checked on its own numbers its imports' declarations differently from the library it is
joined to. If the names it can refer to stand for the same declarations in both (`SymsAgree`), then
a declaration that elaborates to `d` in the module's own check elaborates to `d`, renumbered, in the
library (`ElaboratesDecl.cmap`).
-/

namespace Feijoa.Frontend

open Feijoa.Syntax

/-- The modules whose names a declaration of `curMod` can refer to. -/
def Visible (curMod : ModName) (impMods : List ModName) (m : ModName) : Prop :=
  m = curMod ∨ m ∈ impMods

/-- The same symbol, with the number of its declaration changed by `f`. -/
def SymEntry.cmap (f : DeclId → DeclId) (e : SymEntry) : SymEntry :=
  { e with declId := f e.declId }

/-- The visible entries of `syms'` are exactly the visible entries of `syms`, renumbered by `f`. -/
def SymsAgree (f : DeclId → DeclId) (curMod : ModName) (impMods : List ModName)
    (syms syms' : List SymEntry) : Prop :=
  ∀ e', (e' ∈ syms' ∧ Visible curMod impMods e'.mod) ↔
    ∃ e ∈ syms, Visible curMod impMods e.mod ∧ e.cmap f = e'

variable {f : DeclId → DeclId} {curMod : ModName} {impMods : List ModName}
  {syms syms' : List SymEntry}

theorem SymsAgree.mem (hs : SymsAgree f curMod impMods syms syms') {e : SymEntry} (he : e ∈ syms)
    (hv : Visible curMod impMods e.mod) : e.cmap f ∈ syms' :=
  ((hs _).mpr ⟨e, he, hv, rfl⟩).1

theorem SymsAgree.of_mem (hs : SymsAgree f curMod impMods syms syms') {e' : SymEntry}
    (he : e' ∈ syms') (hv : Visible curMod impMods e'.mod) :
    ∃ e ∈ syms, e.mod = e'.mod ∧ e.name = e'.name ∧ e.cmap f = e' := by
  obtain ⟨e, h1, _, rfl⟩ := (hs e').mp ⟨he, hv⟩
  exact ⟨e, h1, rfl, rfl, rfl⟩

theorem ResolvesGlobal.cmap (hs : SymsAgree f curMod impMods syms syms') {x : Name} {c : DeclId}
    (h : ResolvesGlobal syms curMod impMods x c) : ResolvesGlobal syms' curMod impMods x (f c) := by
  rcases h with ⟨e, he, hm, hn, rfl⟩ | ⟨hno, ⟨e, he, hm, hn, rfl⟩, huniq⟩
  · exact .inl ⟨e.cmap f, hs.mem he (.inl hm), hm, hn, rfl⟩
  · refine .inr ⟨?_, ⟨e.cmap f, hs.mem he (.inr hm), hm, hn, rfl⟩, ?_⟩
    · intro e' he' hm' hn'
      obtain ⟨e0, h0, hm0, hn0, _⟩ := hs.of_mem he' (.inl hm')
      exact hno e0 h0 (hm0.trans hm') (hn0.trans hn')
    · intro e1 he1 e2 he2 hm1 hm2 hn1 hn2
      obtain ⟨a, ha, ham, han, rfl⟩ := hs.of_mem he1 (.inr hm1)
      obtain ⟨b, hb, hbm, hbn, rfl⟩ := hs.of_mem he2 (.inr hm2)
      rw [huniq a ha b hb hm1 hm2 hn1 hn2]

theorem ResolvesQualGlobal.cmap (hs : SymsAgree f curMod impMods syms syms') {mod : ModName}
    {x : Name} {c : DeclId} (h : ResolvesQualGlobal syms curMod impMods mod x c) :
    ResolvesQualGlobal syms' curMod impMods mod x (f c) := by
  obtain ⟨hv, ⟨e, he, hm, hn, rfl⟩, huniq⟩ := h
  refine ⟨hv, ⟨e.cmap f, hs.mem he (by rw [hm]; exact hv), hm, hn, rfl⟩, ?_⟩
  intro e1 he1 e2 he2 hm1 hm2 hn1 hn2
  obtain ⟨a, ha, ham, han, rfl⟩ := hs.of_mem he1 (by rw [hm1]; exact hv)
  obtain ⟨b, hb, hbm, hbn, rfl⟩ := hs.of_mem he2 (by rw [hm2]; exact hv)
  rw [huniq a ha b hb hm1 hm2 hn1 hn2]

mutual
  theorem ElabTy.cmap (hs : SymsAgree f curMod impMods syms syms') {lctx : List Name} :
      ∀ {dctx tctx : List Name} {se : CoreExpr} {A : Ty dctx.length tctx.length},
        ElabTy syms curMod impMods lctx dctx tctx se A →
        ElabTy syms' curMod impMods lctx dctx tctx se (A.cmap f)
    | _, _, _, _, .empty => .empty
    | _, _, _, _, .unit => .unit
    | _, _, _, _, .bool => .bool
    | _, _, _, _, .nat => .nat
    | _, _, _, _, .sum h1 h2 => .sum (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .pi h1 h2 => .pi (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .sigma h1 h2 => .sigma (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .pathP h1 h2 h3 => .pathP (h1.cmap hs) (h2.cmap hs) (h3.cmap hs)
    | _, _, _, _, .u h1 => .u h1
    | _, _, _, _, .el h1 => .el (h1.cmap hs)
    | _, _, _, _, .glue h1 h2 h3 h4 => .glue h1 (h2.cmap hs) (h3.cmap hs) (h4.cmap hs)
    | _, _, _, _, .list h1 => .list (h1.cmap hs)
    | _, _, _, _, .s1 => .s1
    | _, _, _, _, .susp h1 => .susp (h1.cmap hs)
    | _, _, _, _, .trunc h1 => .trunc (h1.cmap hs)
    | _, _, _, _, .id h1 h2 h3 => .id (h1.cmap hs) (h2.cmap hs) (h3.cmap hs)
    | _, _, _, _, .quot h1 h2 => .quot (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .pushout h1 h2 h3 h4 h5 => .pushout (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs) (h5.cmap hs)

  theorem ElabTm.cmap (hs : SymsAgree f curMod impMods syms syms') {lctx : List Name} :
      ∀ {dctx tctx : List Name} {se : CoreExpr} {t : Tm dctx.length tctx.length},
        ElabTm syms curMod impMods lctx dctx tctx se t →
        ElabTm syms' curMod impMods lctx dctx tctx se (t.cmap f)
    | _, _, _, _, .var_local h1 => .var_local h1
    | _, _, _, _, .var_global h1 h2 h3 => .var_global h1 (h2.cmap hs) h3
    | _, _, _, _, .qvar h1 h2 => .qvar (h1.cmap hs) h2
    | _, _, _, _, .emptyRec h1 h2 => .emptyRec (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .tt => .tt
    | _, _, _, _, .true => .true
    | _, _, _, _, .false => .false
    | _, _, _, _, .boolRec h1 h2 h3 h4 => .boolRec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs)
    | _, _, _, _, .zero => .zero
    | _, _, _, _, .natLit k => .natLit k
    | _, _, _, _, .succ h1 => .succ (h1.cmap hs)
    | _, _, _, _, .natRec h1 h2 h3 h4 => .natRec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs)
    | _, _, _, _, .inl h1 => .inl (h1.cmap hs)
    | _, _, _, _, .inr h1 => .inr (h1.cmap hs)
    | _, _, _, _, .sumRec h1 h2 h3 h4 => .sumRec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs)
    | _, _, _, _, .lam h1 h2 => .lam (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .app h1 h2 => .app (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .pair h1 h2 => .pair (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .fst h1 => .fst (h1.cmap hs)
    | _, _, _, _, .snd h1 => .snd (h1.cmap hs)
    | _, _, _, _, .plam h1 => .plam (h1.cmap hs)
    | _, _, _, _, .papp h1 h2 => .papp (h1.cmap hs) h2
    | _, _, _, _, .abort => .abort
    | _, _, _, _, .split h1 h2 h3 h4 => .split h1 (h2.cmap hs) h3 (h4.cmap hs)
    | _, _, _, _, .com h1 h2 h3 h4 h5 h6 => .com (h1.cmap hs) h2 h3 h4 (h5.cmap hs) (h6.cmap hs)
    | _, _, _, _, .fhcom h1 h2 h3 h4 h5 h6 => .fhcom (h1.cmap hs) h2 h3 h4 (h5.cmap hs) (h6.cmap hs)
    | _, _, _, _, .coe h1 h2 h3 h4 => .coe (h1.cmap hs) h2 h3 (h4.cmap hs)
    | _, _, _, _, .hcom h1 h2 h3 h4 h5 h6 => by
        simp only [Tm.hcom, Tm.cmap, ← Ty.dsubst_cmap_comm]
        exact .hcom (h1.cmap hs) h2 h3 h4 (h5.cmap hs) (h6.cmap hs)
    | _, _, _, _, .ann h1 h2 => .ann (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .cEmpty h1 => .cEmpty h1
    | _, _, _, _, .cUnit h1 => .cUnit h1
    | _, _, _, _, .cBool h1 => .cBool h1
    | _, _, _, _, .cNat h1 => .cNat h1
    | _, _, _, _, .cU h1 h2 => .cU h1 h2
    | _, _, _, _, .cSum h1 h2 => .cSum (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .cPi h1 h2 => .cPi (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .cSigma h1 h2 => .cSigma (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .cPathP h1 h2 h3 => .cPathP (h1.cmap hs) (h2.cmap hs) (h3.cmap hs)
    | _, _, _, _, .cGlue h1 h2 h3 h4 => .cGlue h1 (h2.cmap hs) (h3.cmap hs) (h4.cmap hs)
    | _, _, _, _, .lift h1 => .lift (h1.cmap hs)
    | _, _, _, _, .glueTm h1 h2 h3 h4 h5 h6 => .glueTm h1 (h2.cmap hs) (h3.cmap hs) (h4.cmap hs) (h5.cmap hs) (h6.cmap hs)
    | _, _, _, _, .unglue h1 h2 h3 h4 => .unglue h1 (h2.cmap hs) (h3.cmap hs) (h4.cmap hs)
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons h1 h2 => .cons (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .listRec h1 h2 h3 h4 => .listRec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs)
    | _, _, _, _, .cList h1 => .cList (h1.cmap hs)
    | _, _, _, _, .cS1 h1 => .cS1 h1
    | _, _, _, _, .base => .base
    | _, _, _, _, .loop h1 => .loop h1
    | _, _, _, _, .s1Rec h1 h2 h3 h4 => .s1Rec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs)
    | _, _, _, _, .cSusp h1 => .cSusp (h1.cmap hs)
    | _, _, _, _, .north => .north
    | _, _, _, _, .south => .south
    | _, _, _, _, .merid h1 h2 => .merid (h1.cmap hs) h2
    | _, _, _, _, .suspRec h1 h2 h3 h4 h5 => .suspRec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs) (h5.cmap hs)
    | _, _, _, _, .coeSusp h1 h2 h3 h4 => .coeSusp (h1.cmap hs) h2 h3 (h4.cmap hs)
    | _, _, _, _, .cTrunc h1 => .cTrunc (h1.cmap hs)
    | _, _, _, _, .inTrunc h1 => .inTrunc (h1.cmap hs)
    | _, _, _, _, .squash h1 h2 h3 => .squash (h1.cmap hs) (h2.cmap hs) h3
    | _, _, _, _, .truncRec h1 h2 h3 h4 => .truncRec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs)
    | _, _, _, _, .coeTrunc h1 h2 h3 h4 => .coeTrunc (h1.cmap hs) h2 h3 (h4.cmap hs)
    | _, _, _, _, .cId h1 h2 h3 => .cId (h1.cmap hs) (h2.cmap hs) (h3.cmap hs)
    | _, _, _, _, .idIn h1 h2 => .idIn h1 (h2.cmap hs)
    | _, _, _, _, .idRec h1 h2 h3 h4 h5 => .idRec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs) (h5.cmap hs)
    | _, _, _, _, .coeId h1 h2 h3 h4 h5 h6 => .coeId (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) h4 h5 (h6.cmap hs)
    | _, _, _, _, .cQuot h1 h2 => .cQuot (h1.cmap hs) (h2.cmap hs)
    | _, _, _, _, .quotIn h1 => .quotIn (h1.cmap hs)
    | _, _, _, _, .quotEq h1 h2 h3 h4 => .quotEq (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) h4
    | _, _, _, _, .quotTrunc h1 h2 h3 h4 h5 h6 => .quotTrunc (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs) h5 h6
    | _, _, _, _, .quotRec h1 h2 h3 h4 h5 => .quotRec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs) (h5.cmap hs)
    | _, _, _, _, .coeQuot h1 h2 h3 h4 h5 => .coeQuot (h1.cmap hs) (h2.cmap hs) h3 h4 (h5.cmap hs)
    | _, _, _, _, .cPushout h1 h2 h3 h4 h5 => .cPushout (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs) (h5.cmap hs)
    | _, _, _, _, .inlP h1 => .inlP (h1.cmap hs)
    | _, _, _, _, .inrP h1 => .inrP (h1.cmap hs)
    | _, _, _, _, .glueP h1 h2 h3 h4 => .glueP (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) h4
    | _, _, _, _, .pushoutRec h1 h2 h3 h4 h5 => .pushoutRec (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs) (h5.cmap hs)
    | _, _, _, _, .coePushout h1 h2 h3 h4 h5 h6 h7 h8 => .coePushout (h1.cmap hs) (h2.cmap hs) (h3.cmap hs) (h4.cmap hs) (h5.cmap hs) h6 h7 (h8.cmap hs)
end

/-- A declaration that elaborates to `d` in a module's own check elaborates to `d`, renumbered, in a
    library where the names it can refer to stand for the same declarations. -/
theorem ElaboratesDecl.cmap (hs : SymsAgree f curMod impMods syms syms') {sd : CoreDecl} {d : Decl}
    (h : ElaboratesDecl syms curMod impMods sd d) :
    ElaboratesDecl syms' curMod impMods sd (d.cmap f) := by
  cases h with
  | defDecl h1 h2 h3 h4 h5 => exact .defDecl h1 h2 h3 (h4.cmap hs) (h5.cmap hs)
  | opaqueDecl h1 h2 h3 h4 h5 => exact .opaqueDecl h1 h2 h3 (h4.cmap hs) (h5.cmap hs)
  | theoremDecl h1 h2 h3 h4 h5 => exact .theoremDecl h1 h2 h3 (h4.cmap hs) (h5.cmap hs)
  | axiomDecl h1 h2 h3 h4 => exact .axiomDecl h1 h2 h3 (h4.cmap hs)

end Feijoa.Frontend

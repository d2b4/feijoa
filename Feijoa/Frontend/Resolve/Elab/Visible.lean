import Feijoa.Frontend.Resolve.Elab.Defs

/-!
# Visible Symbols

A declaration can refer only to names of its own module and of the modules it imports directly.
Resolving it against those entries alone gives the same result as resolving it against the whole
symbol table (`elabDecl_visibleSyms`), and each name lookup scans a much shorter list.
-/

namespace Feijoa.Frontend

open Feijoa.Syntax Feijoa.Frontend.Surface

/-- The entries of `syms` that a declaration of `curMod` can refer to. -/
def visibleSyms (syms : List SymEntry) (curMod : ModName) (impMods : List ModName) :
    List SymEntry :=
  syms.filter fun e => modNameEq e.mod curMod || memMod e.mod impMods

/-- Filtering first by a weaker predicate changes nothing. -/
private theorem filter_filter_of_imp {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true)
    (xs : List α) : (xs.filter q).filter p = xs.filter p := by
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  cases hp : p x with
  | false => rfl
  | true => rw [h x hp]; rfl

theorem resolveGlobal_visibleSyms (syms : List SymEntry) (curMod : ModName)
    (impMods : List ModName) (sp : Span) (x : Name) :
    resolveGlobal (visibleSyms syms curMod impMods) curMod impMods sp x =
      resolveGlobal syms curMod impMods sp x := by
  unfold resolveGlobal visibleSyms
  rw [filter_filter_of_imp, filter_filter_of_imp]
  · intro e he; rw [(Bool.and_eq_true_iff.mp he).2, Bool.or_true]
  · intro e he; rw [(Bool.and_eq_true_iff.mp he).2, Bool.true_or]

theorem resolveQualGlobal_visibleSyms (syms : List SymEntry) (curMod : ModName)
    (impMods : List ModName) (sp : Span) (mod : ModName) (x : Name) :
    resolveQualGlobal (visibleSyms syms curMod impMods) curMod impMods sp mod x =
      resolveQualGlobal syms curMod impMods sp mod x := by
  unfold resolveQualGlobal visibleSyms
  cases hvis : (modNameEq mod curMod || memMod mod impMods) with
  | false => rfl
  | true =>
      rw [filter_filter_of_imp]
      intro e he
      rw [modNameEq_true_iff.mp (Bool.and_eq_true_iff.mp he).2]
      exact hvis

private theorem elabTyTm_visibleSyms (syms : List SymEntry) (curMod : ModName)
    (impMods : List ModName) (lctx : List Name) (sp : Span) (se : ETm) :
    ∀ (d n : Nat),
      elabTy (visibleSyms syms curMod impMods) curMod impMods lctx sp d n se =
          elabTy syms curMod impMods lctx sp d n se ∧
        elabTm (visibleSyms syms curMod impMods) curMod impMods lctx sp d n se =
          elabTm syms curMod impMods lctx sp d n se := by
  induction se using ETm.rec (motive_2 := fun _ => True) with
  | nil | cons => trivial
  | leaf k =>
      intro d n
      cases k with
      | gvar m x ls => cases m <;> constructor <;>
          simp only [elabTy, elabTm, resolveGlobal_visibleSyms, resolveQualGlobal_visibleSyms]
      | _ => constructor <;> simp only [elabTy, elabTm]
  | unOp op | binOp op =>
      intro d n
      cases op <;> constructor <;> simp only [elabTy, elabTm, *]
  | _ => intro d n; constructor <;> simp only [elabTy, elabTm, *]

/-- **Visible symbols suffice:** resolving a declaration against the entries it can refer to gives
    the same core declaration, or the same error, as resolving it against the whole table. -/
theorem elabDecl_visibleSyms (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (sd : CoreDecl) :
    elabDecl (visibleSyms syms curMod impMods) curMod impMods sd =
      elabDecl syms curMod impMods sd := by
  have hTy := fun d n se =>
    (elabTyTm_visibleSyms syms curMod impMods sd.levelParams sd.span se d n).1
  have hTm := fun d n se =>
    (elabTyTm_visibleSyms syms curMod impMods sd.levelParams sd.span se d n).2
  simp only [elabDecl, hTy, hTm]

end Feijoa.Frontend

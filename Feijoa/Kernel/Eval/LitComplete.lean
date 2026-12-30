import Feijoa.Kernel.Eval.Lit
import Feijoa.Kernel.Conv.Core

/-!
# Literal Evaluator & Conversion Hook Completeness (`Feijoa.Kernel.Eval.LitComplete`, `M10.0n`)

Specifies the closed `Nat` evaluation fragment `LitEval S t v d i` promised by the literal
evaluator (`Feijoa.Kernel.litAll`) and its `Nat` conversion hook (`Feijoa.Kernel.convNatLit`),
and proves both complete on that fragment (`Issue #14`):

- `litAll_complete`: every `LitEval S t v d i` derivation evaluates to `.ok (some (v, b'))`
  whenever `d ≤ fuel` and `i ≤ budget`, regardless of whether `litRec` takes the additive
  closed form (`succ^c ih`), the ignored-result shortcut, or `litIter`.
- `convNatLit_complete`: whenever both sides have `LitEval` derivations within `fuel` and
  `litBudget fuel`, and either side satisfies `hasLitArg`, `convNatLit` decides
  `.ok (decide (a = b))` without invoking the lazy fallback continuation `k`.

All definitions and proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

section Algorithms

variable [cmp : GlueCmp]

/-! ## 1. Big-Step Literal Evaluation Specification (`LitEval` / `LitSteps`) -/

mutual
  /-- Big-step evaluation relation `LitEval S t v d i` on closed `Nat` terms (`Tm 0 0`):
      `t` evaluates to natural number `v` with nesting depth `d` and naive iteration count `i`
      (one unit per step of every `natRec` scrutinee; `litRec`'s closed forms and its
      ignored-result shortcut only consume less budget than `i`). Calls of truncated subtraction
      and of division with remainder, which recurse into a function, are evaluated by their
      closed forms from the values of their arguments. -/
  inductive LitEval (S : Sig) : Tm 0 0 → Nat → Nat → Nat → Prop where
    | natLit (k : Nat) : LitEval S (.natLit k) k 1 0
    | zero : LitEval S .zero 0 1 0
    | succ {t : Tm 0 0} {v d i : Nat} :
        LitEval S t v d i →
        LitEval S (.succ t) (v + 1) d i
    | const {c : DeclId} {ls : List Lvl} {A : Ty 0 0} {body : Tm 0 0} {u v d i : Nat} :
        S.lookup c = some ⟨A, .defDecl body, u⟩ →
        ls.length = u →
        LitEval S (body.lsubst ls) v d i →
        LitEval S (.const c ls) v (d + 1) i
    | ann {e : Tm 0 0} {A : Ty 0 0} {v d i : Nat} :
        LitEval S e v d i →
        LitEval S (.ann e A) v (d + 1) i
    | app {f a : Tm 0 0} {A : Ty 0 0} {body : Tm 0 1} {fw v d i : Nat} :
        subArg? S f = none →
        whnfTm fw true S [] .nil f = .ok (.lam A body) →
        LitEval S (body.tsubst1 a) v d i →
        LitEval S (.app f a) v (max fw d + 1) i
    | sub {f x y : Tm 0 0} {xv yv dx ix dy iy : Nat} :
        subArg? S f = some x →
        LitEval S x xv dx ix →
        LitEval S y yv dy iy →
        LitEval S (.app f y) (xv - yv) (max dx dy + 1) (ix + iy)
    | subZero {f x y : Tm 0 0} {dx ix : Nat} :
        subArg? S f = some x →
        LitEval S x 0 dx ix →
        LitEval S (.app f y) 0 (dx + 1) ix
    | divModFst {p x y q u : Tm 0 0} {xv yv qv uv dx ix dy iy dq iq du iu : Nat} :
        divModArgs? S p = some (x, y, q, u) →
        LitEval S x xv dx ix → LitEval S y yv dy iy → LitEval S q qv dq iq → LitEval S u uv du iu →
        LitEval S (.fst p) (divModQuot xv yv qv uv) (max (max dx dy) (max dq du) + 1)
          (ix + iy + iq + iu)
    | divModSnd {p x y q u : Tm 0 0} {xv yv qv uv dx ix dy iy dq iq du iu : Nat} :
        divModArgs? S p = some (x, y, q, u) →
        LitEval S x xv dx ix → LitEval S y yv dy iy → LitEval S q qv dq iq → LitEval S u uv du iu →
        LitEval S (.snd p) (divModRest xv yv uv) (max (max dx dy) (max dq du) + 1)
          (ix + iy + iq + iu)
    | natRec {z m : Tm 0 0} {s : Tm 0 2} {cnt r0 v dm im dz iz dsteps isteps : Nat} :
        LitEval S m cnt dm im →
        LitEval S z r0 dz iz →
        LitSteps S s cnt 0 r0 v dsteps isteps →
        LitEval S (.natRec .nat z s m) v (max dm (max dz dsteps) + 1) (im + iz + isteps)

  /-- Iterated step relation `LitSteps S s k idx r v d i`: starting from index `idx` and
      accumulator `r`, running step `s` `k` times yields `v` with maximum step depth `d`
      and naive iteration count `i` (`1` per step plus the inner counts of each step). -/
  inductive LitSteps (S : Sig) : Tm 0 2 → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
    | zero (s : Tm 0 2) (idx r : Nat) : LitSteps S s 0 idx r r 0 0
    | succ {s : Tm 0 2} {k idx r r1 v ds is drest irest : Nat} :
        LitEval S (s.tsubst2 (.natLit idx) (.natLit r)) r1 ds is →
        LitSteps S s k (idx + 1) r1 v drest irest →
        LitSteps S s (k + 1) idx r v (max ds drest) (1 + is + irest)
end

/-! ## 2. Substitution Constancy for Ignored-Variable Shortcut (`litRec`) -/

end Algorithms

private theorem tm_tshift_inj {d n : Nat} {t1 t2 : Tm d n} (h : t1.tshift = t2.tshift) :
    t1 = t2 := by
  have h' := congrArg (fun x => x.tsubst1 .tt) h
  simpa only [Tm.tsubst1_tshift] using h'

private theorem tm_dshift_inj {d n : Nat} {t1 t2 : Tm d n} (h : t1.dshift = t2.dshift) :
    t1 = t2 := by
  have h' := congrArg (fun x => x.dsubst1 .zero) h
  simpa only [Tm.dsubst1_dshift] using h'

private theorem tsub_lift_const {d m n : Nat} {γ1 γ2 γ3 : TSub d m n}
    (h : ∀ x, γ1 x = γ2 x → γ3 x = γ2 x) :
    ∀ x, γ1.lift x = γ2.lift x → γ3.lift x = γ2.lift x := by
  intro x hx
  refine Fin.cases ?_ ?_ x hx
  · intro _; rfl
  · intro y hy
    simp only [TSub.lift, Fin.cases_succ] at hy ⊢
    exact congrArg Tm.tshift (h y (tm_tshift_inj hy))

private theorem tsub_dshift_const {d m n : Nat} {γ1 γ2 γ3 : TSub d m n}
    (h : ∀ x, γ1 x = γ2 x → γ3 x = γ2 x) :
    ∀ x, γ1.dshift x = γ2.dshift x → γ3.dshift x = γ2.dshift x := by
  intro x hx
  simp only [TSub.dshift] at hx ⊢
  exact congrArg Tm.dshift (h x (tm_dshift_inj hx))

mutual
  private theorem ty_tsubst_const {d m n : Nat} {γ1 γ2 γ3 : TSub d m n}
      (hsub : ∀ x, γ1 x = γ2 x → γ3 x = γ2 x) :
      ∀ (A : Ty d n), A.tsubst γ1 = A.tsubst γ2 → A.tsubst γ3 = A.tsubst γ2
    | .leaf _, _ => rfl
    | .unOp _ A, h => by
        simp only [Ty.tsubst, Ty.unOp.injEq, true_and] at h ⊢
        exact ty_tsubst_const hsub A h
    | .sum A B, h => by
        simp only [Ty.tsubst, Ty.sum.injEq] at h ⊢
        exact ⟨ty_tsubst_const hsub A h.1, ty_tsubst_const hsub B h.2⟩
    | .binder _ A B, h => by
        simp only [Ty.tsubst, Ty.binder.injEq, true_and] at h ⊢
        exact ⟨ty_tsubst_const hsub A h.1, ty_tsubst_const (tsub_lift_const hsub) B h.2⟩
    | .pathP A a0 a1, h => by
        simp only [Ty.tsubst, Ty.pathP.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_dshift_const hsub) A h.1,
               tm_tsubst_const hsub a0 h.2.1, tm_tsubst_const hsub a1 h.2.2⟩
    | .el a, h => by
        simp only [Ty.tsubst, Ty.el.injEq] at h ⊢
        exact tm_tsubst_const hsub a h
    | .glue φ T e B, h => by
        simp only [Ty.tsubst, Ty.glue.injEq, true_and] at h ⊢
        exact ⟨ty_tsubst_const hsub T h.1, tm_tsubst_const hsub e h.2.1,
               ty_tsubst_const hsub B h.2.2⟩
    | .id A a0 a1, h => by
        simp only [Ty.tsubst, Ty.id.injEq] at h ⊢
        exact ⟨ty_tsubst_const hsub A h.1, tm_tsubst_const hsub a0 h.2.1,
               tm_tsubst_const hsub a1 h.2.2⟩
    | .quot A R, h => by
        simp only [Ty.tsubst, Ty.quot.injEq] at h ⊢
        exact ⟨ty_tsubst_const hsub A h.1,
               ty_tsubst_const (tsub_lift_const (tsub_lift_const hsub)) R h.2⟩
    | .pushout A B C f g, h => by
        simp only [Ty.tsubst, Ty.pushout.injEq] at h ⊢
        exact ⟨ty_tsubst_const hsub A h.1, ty_tsubst_const hsub B h.2.1,
               ty_tsubst_const hsub C h.2.2.1, tm_tsubst_const hsub f h.2.2.2.1,
               tm_tsubst_const hsub g h.2.2.2.2⟩

  private theorem tm_tsubst_const {d m n : Nat} {γ1 γ2 γ3 : TSub d m n}
      (hsub : ∀ x, γ1 x = γ2 x → γ3 x = γ2 x) :
      ∀ (t : Tm d n), t.tsubst γ1 = t.tsubst γ2 → t.tsubst γ3 = t.tsubst γ2
    | .var x, h => hsub x h
    | .const _ _, _ | .leaf _, _ | .loop _, _ => rfl
    | .unOp _ t, h => by
        simp only [Tm.tsubst, Tm.unOp.injEq, true_and] at h ⊢
        exact tm_tsubst_const hsub t h
    | .binOp _ a b, h => by
        simp only [Tm.tsubst, Tm.binOp.injEq, true_and] at h ⊢
        exact ⟨tm_tsubst_const hsub a h.1, tm_tsubst_const hsub b h.2⟩
    | .cBinder _ a b, h => by
        simp only [Tm.tsubst, Tm.cBinder.injEq, true_and] at h ⊢
        exact ⟨tm_tsubst_const hsub a h.1, tm_tsubst_const (tsub_lift_const hsub) b h.2⟩
    | .dim1 _ t _, h => by
        simp only [Tm.tsubst, Tm.dim1.injEq, true_and, and_true] at h ⊢
        exact tm_tsubst_const hsub t h
    | .triDim1 _ a b c _, h => by
        simp only [Tm.tsubst, Tm.triDim1.injEq, true_and, and_true] at h ⊢
        exact ⟨tm_tsubst_const hsub a h.1, tm_tsubst_const hsub b h.2.1,
               tm_tsubst_const hsub c h.2.2⟩
    | .coeHit A _ _ b, h => by
        simp only [Tm.tsubst, Tm.coeHit.injEq, true_and] at h ⊢
        exact ⟨ty_tsubst_const (tsub_dshift_const hsub) A h.1, tm_tsubst_const hsub b h.2⟩
    | .emptyRec C t, h => by
        simp only [Tm.tsubst, Tm.emptyRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) C h.1, tm_tsubst_const hsub t h.2⟩
    | .boolRec C s u0 u1, h => by
        simp only [Tm.tsubst, Tm.boolRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) C h.1,
               tm_tsubst_const hsub s h.2.1, tm_tsubst_const hsub u0 h.2.2.1,
               tm_tsubst_const hsub u1 h.2.2.2⟩
    | .natRec C z s t, h => by
        simp only [Tm.tsubst, Tm.natRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) C h.1,
               tm_tsubst_const hsub z h.2.1,
               tm_tsubst_const (tsub_lift_const (tsub_lift_const hsub)) s h.2.2.1,
               tm_tsubst_const hsub t h.2.2.2⟩
    | .sumRec C u v t, h => by
        simp only [Tm.tsubst, Tm.sumRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) C h.1,
               tm_tsubst_const (tsub_lift_const hsub) u h.2.1,
               tm_tsubst_const (tsub_lift_const hsub) v h.2.2.1,
               tm_tsubst_const hsub t h.2.2.2⟩
    | .lam A t, h => by
        simp only [Tm.tsubst, Tm.lam.injEq] at h ⊢
        exact ⟨ty_tsubst_const hsub A h.1, tm_tsubst_const (tsub_lift_const hsub) t h.2⟩
    | .plam t, h => by
        simp only [Tm.tsubst, Tm.plam.injEq] at h ⊢
        exact tm_tsubst_const (tsub_dshift_const hsub) t h
    | .split φ t ψ u, h => by
        simp only [Tm.tsubst, Tm.split.injEq, true_and] at h ⊢
        exact ⟨tm_tsubst_const hsub t h.1, tm_tsubst_const hsub u h.2⟩
    | .com A r r' φ t b, h => by
        simp only [Tm.tsubst, Tm.com.injEq, true_and] at h ⊢
        exact ⟨ty_tsubst_const (tsub_dshift_const hsub) A h.1,
               tm_tsubst_const (tsub_dshift_const hsub) t h.2.1,
               tm_tsubst_const hsub b h.2.2⟩
    | .fhcom A r r' φ t b, h => by
        simp only [Tm.tsubst, Tm.fhcom.injEq, true_and] at h ⊢
        exact ⟨ty_tsubst_const hsub A h.1,
               tm_tsubst_const (tsub_dshift_const hsub) t h.2.1,
               tm_tsubst_const hsub b h.2.2⟩
    | .ann t A, h => by
        simp only [Tm.tsubst, Tm.ann.injEq] at h ⊢
        exact ⟨tm_tsubst_const hsub t h.1, ty_tsubst_const hsub A h.2⟩
    | .cPathP a a0 a1, h => by
        simp only [Tm.tsubst, Tm.cPathP.injEq] at h ⊢
        exact ⟨tm_tsubst_const (tsub_dshift_const hsub) a h.1,
               tm_tsubst_const hsub a0 h.2.1, tm_tsubst_const hsub a1 h.2.2⟩
    | .cGlue φ t e b, h => by
        simp only [Tm.tsubst, Tm.cGlue.injEq, true_and] at h ⊢
        exact ⟨tm_tsubst_const hsub t h.1, tm_tsubst_const hsub e h.2.1,
               tm_tsubst_const hsub b h.2.2⟩
    | .glueTm φ T e B t a, h => by
        simp only [Tm.tsubst, Tm.glueTm.injEq, true_and] at h ⊢
        exact ⟨ty_tsubst_const hsub T h.1, tm_tsubst_const hsub e h.2.1,
               ty_tsubst_const hsub B h.2.2.1, tm_tsubst_const hsub t h.2.2.2.1,
               tm_tsubst_const hsub a h.2.2.2.2⟩
    | .unglue φ e B g, h => by
        simp only [Tm.tsubst, Tm.unglue.injEq, true_and] at h ⊢
        exact ⟨tm_tsubst_const hsub e h.1, ty_tsubst_const hsub B h.2.1,
               tm_tsubst_const hsub g h.2.2⟩
    | .listRec C z c xs, h => by
        simp only [Tm.tsubst, Tm.listRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) C h.1,
               tm_tsubst_const hsub z h.2.1,
               tm_tsubst_const (tsub_lift_const (tsub_lift_const (tsub_lift_const hsub))) c h.2.2.1,
               tm_tsubst_const hsub xs h.2.2.2⟩
    | .s1Rec C b l x, h => by
        simp only [Tm.tsubst, Tm.s1Rec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) C h.1,
               tm_tsubst_const hsub b h.2.1,
               tm_tsubst_const (tsub_dshift_const hsub) l h.2.2.1,
               tm_tsubst_const hsub x h.2.2.2⟩
    | .suspRec C nTerm sTerm m x, h => by
        simp only [Tm.tsubst, Tm.suspRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) C h.1,
               tm_tsubst_const hsub nTerm h.2.1,
               tm_tsubst_const hsub sTerm h.2.2.1,
               tm_tsubst_const (tsub_lift_const (tsub_dshift_const hsub)) m h.2.2.2.1,
               tm_tsubst_const hsub x h.2.2.2.2⟩
    | .squash x y r, h => by
        simp only [Tm.tsubst, Tm.squash.injEq, and_true] at h ⊢
        exact ⟨tm_tsubst_const hsub x h.1, tm_tsubst_const hsub y h.2⟩
    | .truncRec C f sq x, h => by
        simp only [Tm.tsubst, Tm.truncRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) C h.1,
               tm_tsubst_const (tsub_lift_const hsub) f h.2.1,
               tm_tsubst_const hsub sq h.2.2.1,
               tm_tsubst_const hsub x h.2.2.2⟩
    | .idIn φ p, h => by
        simp only [Tm.tsubst, Tm.idIn.injEq, true_and] at h ⊢
        exact tm_tsubst_const hsub p h
    | .idRec A a0 C dTerm e, h => by
        simp only [Tm.tsubst, Tm.idRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const hsub A h.1,
               tm_tsubst_const hsub a0 h.2.1,
               ty_tsubst_const (tsub_lift_const (tsub_lift_const hsub)) C h.2.2.1,
               tm_tsubst_const hsub dTerm h.2.2.2.1,
               tm_tsubst_const hsub e h.2.2.2.2⟩
    | .cId a a0 a1, h => by
        simp only [Tm.tsubst, Tm.cId.injEq] at h ⊢
        exact ⟨tm_tsubst_const hsub a h.1, tm_tsubst_const hsub a0 h.2.1,
               tm_tsubst_const hsub a1 h.2.2⟩
    | .quotTrunc x y p q r s, h => by
        simp only [Tm.tsubst, Tm.quotTrunc.injEq, and_true] at h ⊢
        exact ⟨tm_tsubst_const hsub x h.1, tm_tsubst_const hsub y h.2.1,
               tm_tsubst_const hsub p h.2.2.1, tm_tsubst_const hsub q h.2.2.2⟩
    | .quotRec C f eq tr x, h => by
        simp only [Tm.tsubst, Tm.quotRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) C h.1,
               tm_tsubst_const (tsub_lift_const hsub) f h.2.1,
               tm_tsubst_const hsub eq h.2.2.1, tm_tsubst_const hsub tr h.2.2.2.1,
               tm_tsubst_const hsub x h.2.2.2.2⟩
    | .cQuot a r, h => by
        simp only [Tm.tsubst, Tm.cQuot.injEq] at h ⊢
        exact ⟨tm_tsubst_const hsub a h.1,
               tm_tsubst_const (tsub_lift_const (tsub_lift_const hsub)) r h.2⟩
    | .pushoutRec M fl fr fg x, h => by
        simp only [Tm.tsubst, Tm.pushoutRec.injEq] at h ⊢
        exact ⟨ty_tsubst_const (tsub_lift_const hsub) M h.1,
               tm_tsubst_const (tsub_lift_const hsub) fl h.2.1,
               tm_tsubst_const (tsub_lift_const hsub) fr h.2.2.1,
               tm_tsubst_const (tsub_lift_const (tsub_dshift_const hsub)) fg h.2.2.2.1,
               tm_tsubst_const hsub x h.2.2.2.2⟩
    | .cPushout a b c f g, h => by
        simp only [Tm.tsubst, Tm.cPushout.injEq] at h ⊢
        exact ⟨tm_tsubst_const hsub a h.1, tm_tsubst_const hsub b h.2.1,
               tm_tsubst_const hsub c h.2.2.1, tm_tsubst_const hsub f h.2.2.2.1,
               tm_tsubst_const hsub g h.2.2.2.2⟩
end

/-- If substituting two distinct terms `u1 ≠ u2` for the innermost variable (`var 0`) of `s`
    yields identical terms, then `var 0` does not occur in `s`, so substituting any `u3`
    yields the same term. -/
private theorem tsubst2_const_of_ne {d n : Nat} {a u1 u2 : Tm d n} (hne : u1 ≠ u2)
    (s : Tm d (n + 2)) (heq : s.tsubst2 a u1 = s.tsubst2 a u2) (u3 : Tm d n) :
    s.tsubst2 a u3 = s.tsubst2 a u2 := by
  refine tm_tsubst_const (γ1 := TSub.pair2 a u1) (γ2 := TSub.pair2 a u2) (γ3 := TSub.pair2 a u3)
    ?_ s heq
  intro x hx
  refine Fin.cases ?_ ?_ x hx
  · intro h0
    simp only [TSub.pair2, Fin.cases_zero] at h0
    exact absurd h0 hne
  · intro y _
    exact Fin.cases rfl (fun _ => rfl) y

/-! ## 3. Helper Lemmas on `peelSucc`, `litAdd`, and `LitSteps` -/

private theorem peelSucc_succ_acc {d n : Nat} :
    ∀ (t : Tm d n) (j : Nat),
      peelSucc (j + 1) t = ((peelSucc j t).1 + 1, (peelSucc j t).2)
  | .succ t, j => peelSucc_succ_acc t (j + 1)
  | .var _, _ | .const _ _, _ | .leaf _, _
  | .inl _, _ | .inr _, _ | .fst _, _ | .snd _, _ | .lift _, _
  | .cList _, _ | .cSusp _, _ | .inTrunc _, _ | .cTrunc _, _ | .quotIn _, _
  | .inlP _, _ | .inrP _, _
  | .binOp _ _ _, _ | .cBinder _ _ _, _ | .dim1 _ _ _, _ | .triDim1 _ _ _ _ _, _
  | .coeHit _ _ _ _, _
  | .emptyRec _ _, _ | .boolRec _ _ _ _, _ | .natRec _ _ _ _, _ | .sumRec _ _ _ _, _
  | .lam _ _, _ | .plam _, _ | .split _ _ _ _, _ | .com _ _ _ _ _ _, _
  | .fhcom _ _ _ _ _ _, _ | .ann _ _, _ | .cPathP _ _ _, _ | .cGlue _ _ _ _, _
  | .glueTm _ _ _ _ _ _, _ | .unglue _ _ _ _, _ | .listRec _ _ _ _, _ | .loop _, _
  | .s1Rec _ _ _ _, _ | .suspRec _ _ _ _ _, _ | .squash _ _ _, _ | .truncRec _ _ _ _, _
  | .idIn _ _, _ | .idRec _ _ _ _ _, _ | .cId _ _ _, _
  | .quotTrunc _ _ _ _ _ _, _ | .quotRec _ _ _ _ _, _ | .cQuot _ _, _
  | .pushoutRec _ _ _ _ _, _ | .cPushout _ _ _ _ _, _ => rfl

private theorem litAdd_add (j k : Nat) (o : LitResult) :
    litAdd j (litAdd k o) = litAdd (k + j) o := by
  unfold litAdd
  cases o with
  | outOfFuel _ => rfl
  | error _ => rfl
  | ok opt =>
      cases opt with
      | none => rfl
      | some p =>
          simp only [CheckOutcome.map, Option.map_some, CheckOutcome.ok.injEq,
            Option.some.injEq, Prod.mk.injEq, and_true]
          exact Nat.add_assoc p.1 k j

variable [cmp : GlueCmp]

private theorem litStep_succ (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (ev : Nat → Tm d n → LitResult) (b : Nat) (t : Tm d n) :
    litStep fuel S Φ Γ ev b (.succ t) = litAdd 1 (litStep fuel S Φ Γ ev b t) := by
  unfold litStep
  simp only [peelSucc, peelSucc_succ_acc t 0]
  cases h0 : (peelSucc 0 t).1 with
  | zero =>
      simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
  | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, litAdd_add]

private theorem litEval_depth_pos {S : Sig} :
    ∀ {t : Tm 0 0} {v d i : Nat}, LitEval S t v d i → 1 ≤ d
  | _, _, _, _, .natLit _ => Nat.le_refl 1
  | _, _, _, _, .zero => Nat.le_refl 1
  | _, _, _, _, .succ h' => litEval_depth_pos h'
  | _, _, _, _, .const _ _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, _, _, .ann _ => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, _, _, .app _ _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, _, _, .sub _ _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, _, _, .subZero _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, _, _, .divModFst _ _ _ _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, _, _, .divModSnd _ _ _ _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, _, _, .natRec _ _ _ => Nat.succ_le_succ (Nat.zero_le _)

private theorem litEval_succIter_natLit {S : Sig} :
    ∀ (c r v d i : Nat), LitEval S (succIter c (.natLit r)) v d i → v = r + c
  | 0, r, v, _, _, h => by
      cases h; rfl
  | c + 1, r, v, _, _, h => by
      cases h with
      | succ h' =>
          have ih := litEval_succIter_natLit c r _ _ _ h'
          omega

private theorem litSteps_succIter {S : Sig} (c : Nat) :
    ∀ {k idx r v d i : Nat},
      LitSteps S (succIter c (.var 0)) k idx r v d i → v = r + c * k
  | 0, _, _, _, _, _, .zero _ _ _ => by simp
  | k + 1, idx, r, v, _, _, .succ hstep hrest => by
      have hsub : (succIter c (.var 0 : Tm 0 2)).tsubst2 (.natLit idx) (.natLit r) =
          succIter c (.natLit r) := by
        rw [Tm.tsubst2, succIter_tsubst]
        rfl
      rw [hsub] at hstep
      have hr1 := litEval_succIter_natLit c r _ _ _ hstep
      have ih := litSteps_succIter c hrest
      rw [ih, hr1]
      have : c * (k + 1) = c + c * k := by
        rw [Nat.mul_succ, Nat.add_comm]
      omega

private theorem litSteps_last {S : Sig} {s : Tm 0 2} :
    ∀ {k idx r v d i : Nat},
      LitSteps S s (k + 1) idx r v d i →
      ∃ rk dlast ilast,
        dlast ≤ d ∧ ilast ≤ i ∧
        LitEval S (s.tsubst2 (.natLit (idx + k)) (.natLit rk)) v dlast ilast
  | 0, idx, r, v, _, _, @LitSteps.succ _ _ _ _ _ _ _ _ ds is _ _ hstep (.zero _ _ _) => by
      refine ⟨r, ds, is, Nat.le_max_left _ _, by omega, ?_⟩
      simpa using hstep
  | k + 1, idx, r, v, _, _, .succ _ hrest => by
      obtain ⟨rk, dlast, ilast, hd, hi, he⟩ := litSteps_last hrest
      refine ⟨rk, dlast, ilast, Nat.le_trans hd (Nat.le_max_right _ _), by omega, ?_⟩
      simpa [show idx + 1 + k = idx + (k + 1) by omega] using he

/-! ## 4. Closed Forms of Recognized Steps -/

/-- Partial application of a constant that is a function of two numbers. -/
private theorem whnfTm_const2 {S : Sig} {c : DeclId} {ls : List Lvl} {t : Tm 0 2}
    (hc : constBody? S c ls = some (.lam .nat (.lam .nat t))) (a : Tm 0 0) :
    whnfTm 4 true S [] .nil (.app (.const c ls) a) =
      .ok (.lam .nat (t.tsubst (TSub.lift (TSub.single a)))) := by
  obtain ⟨A, body, u, hlu, hlen, hb⟩ := constBody_spec hc
  simp only [whnfTm, peelApps, ↓reduceIte, hlu, hlen, hb, Tm.closedShiftFast_eq,
    Tm.closedShift_zero, CheckOutcome.bind, betaSpineStep, mkApps]
  have hs : TSub.spine (#[].push a) (by simp) = TSub.single a := TSub.spine_single a
  simp only [Tm.tsubstFast_eq, FastTSub.toTSub, Tm.tsubst, hs]
  rfl

/-- An evaluated call of a two-argument constant evaluates its body. -/
private theorem litEval_const2 {S : Sig} {c : DeclId} {ls : List Lvl} {t : Tm 0 2}
    (hc : constBody? S c ls = some (.lam .nat (.lam .nat t))) {a b : Tm 0 0} {v d i : Nat}
    (h : LitEval S (.app (.app (.const c ls) a) b) v d i) :
    ∃ d', d' < d ∧ LitEval S (t.tsubst2 a b) v d' i := by
  have hns : subArg? S (.app (.const c ls) a : Tm 0 0) = none := by
    simp only [subArg?, hc]
    exact ite_eq_right (by intro h; cases eq_of_beqFast h)
  generalize hf : (Tm.app (.const c ls) a : Tm 0 0) = f at h hns
  cases h with
  | app _ hwh hbody =>
      rename_i A body fw d' _
      subst hf
      have h1 := whnfTm_mono_ok (Nat.le_max_left fw 4) hwh
      have h2 := whnfTm_mono_ok (Nat.le_max_right fw 4) (whnfTm_const2 hc a)
      rw [h1] at h2
      cases h2
      rw [tsubst_lift_single] at hbody
      exact ⟨_, by omega, hbody⟩
  | sub hsub _ _ => rw [hns] at hsub; cases hsub
  | subZero hsub _ => rw [hns] at hsub; cases hsub

private theorem litSteps_count {S : Sig} {s : Tm 0 2} :
    ∀ {k idx r v d i : Nat}, LitSteps S s k idx r v d i → k ≤ i
  | 0, _, _, _, _, _, _ => Nat.zero_le _
  | k + 1, _, _, _, _, _, .succ _ hrest => by have := litSteps_count hrest; omega

/-- An evaluated addition evaluates its first argument and takes that many steps. -/
private theorem litEval_add {S : Sig} {c : DeclId} {ls : List Lvl} (hc : isAddConst S c ls = true)
    {a b : Tm 0 0} {v d i : Nat} (h : LitEval S (.app (.app (.const c ls) a) b) v d i) :
    ∃ av da ia bv db ib, LitEval S a av da ia ∧ LitEval S b bv db ib ∧ da < d ∧ db < d ∧
      ia + ib + av ≤ i ∧ v = av + bv := by
  obtain ⟨d', hd', h⟩ := litEval_const2
    (t := .natRec .nat (.var 0) (.succ (.var 0)) (.var 1)) (isAddConst_spec hc) h
  have h : LitEval S (.natRec .nat b (.succ (.var 0)) a) v d' i := h
  cases h with
  | natRec hm hz hsteps =>
      have hv := litSteps_succIter (cmp := cmp) 1 hsteps
      have hk := litSteps_count hsteps
      exact ⟨_, _, _, _, _, _, hm, hz, by omega, by omega, by omega, by omega⟩

/-- An evaluated operation evaluates its first argument, and takes at least that many steps. -/
private theorem litEval_litOp {S : Sig} {c : DeclId} {ls : List Lvl} {op : LitOp}
    (hc : litOp? S c ls = some op) {a : Tm 0 0} {r v d i : Nat}
    (h : LitEval S (.app (.app (.const c ls) a) (.natLit r)) v d i) :
    ∃ av da ia, LitEval S a av da ia ∧ da < d ∧ ia + av ≤ i ∧ v = op.eval av r := by
  unfold litOp? at hc
  split at hc
  · rename_i h1
    cases hc
    obtain ⟨av, da, ia, bv, db, ib, ha, hb, hda, _, hi, hv⟩ := litEval_add h1 h
    cases hb
    exact ⟨av, da, ia, ha, hda, by omega, hv⟩
  · split at hc
    · rename_i h1
      cases hc
      obtain ⟨c', ls', hbody, hadd⟩ := isMulConst_spec h1
      obtain ⟨d', hd', h⟩ := litEval_const2
        (t := .natRec .nat .zero (.app (.app (.const c' ls') (.var 2)) (.var 0)) (.var 1)) hbody h
      have h : LitEval S (.natRec .nat .zero
        (.app (.app (.const c' ls') (Tm.natLit r).tshift.tshift) (.var 0)) a) v d' i := h
      cases h with
      | @natRec _ _ _ cnt r0 _ dm im dz iz ds is hm hz hsteps =>
          have hk := litSteps_count hsteps
          have hv : ∀ {k idx r0 v ds is : Nat}, LitSteps S
              (.app (.app (.const c' ls') (Tm.natLit r).tshift.tshift) (.var 0)) k idx r0 v ds is →
              v = r0 + r * k := by
            intro k
            induction k with
            | zero => intro _ _ _ _ _ h; cases h; simp
            | succ k ihk =>
                intro _ _ _ _ _ h
                cases h with
                | succ hstep hrest =>
                    rw [litStepOp_tsubst2] at hstep
                    obtain ⟨_, _, _, _, _, _, ha, hb, _, _, _, hv⟩ := litEval_add hadd hstep
                    cases ha; cases hb
                    rw [ihk hrest, hv, Nat.mul_succ]; omega
          cases hz
          refine ⟨cnt, dm, im, hm, by omega, by omega, ?_⟩
          rw [hv hsteps, Nat.zero_add]
          exact Nat.mul_comm _ _
    · cases hc

omit cmp in
private theorem log2_le (x : Nat) : x.log2 ≤ x := by
  by_cases h : x = 0
  · subst h; exact Nat.le_refl 0
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le h))

/-- The steps of a recognized recursion evaluate its number, reach its closed form, and take at
    least the budget that the closed form is charged. -/
private theorem litSteps_litOp {S : Sig} {f : Nat}
    (huniq : ∀ {t : Tm 0 0} {v v' d d' i i' : Nat}, LitEval S t v d i → LitEval S t v' d' i' →
      d ≤ f → d' ≤ f → v = v')
    {s : Tm 0 2} {op : LitOp} {a : Tm 0 0} (hop : litStepOp? S s = some (op, a))
    {k idx r v d i : Nat} (h : LitSteps S s (k + 1) idx r v d i) (hd : d ≤ f) :
    ∃ av da ia, LitEval S a av da ia ∧ da ≤ d ∧ ia + op.cost av (k + 1) ≤ i ∧
      v = op.iter av (k + 1) r := by
  obtain ⟨c, ls, hc, rfl⟩ := litStepOp_spec hop
  have key : ∀ {k idx r v d i : Nat}, LitSteps S
      (.app (.app (.const c ls) a.tshift.tshift) (.var 0)) (k + 1) idx r v d i → d ≤ f →
      ∃ av da ia, LitEval S a av da ia ∧ da ≤ d ∧ ia + (k + 1) * (1 + av) ≤ i ∧
        v = op.iter av (k + 1) r := by
    intro k
    induction k with
    | zero =>
        intro idx r v d i h hd
        cases h with
        | succ hstep hrest =>
            cases hrest
            rw [litStepOp_tsubst2] at hstep
            obtain ⟨av, da, ia, ha, hda, hi, hv⟩ := litEval_litOp hc hstep
            exact ⟨av, da, ia, ha, by omega, by omega,
              by rw [LitOp.iter_succ, LitOp.iter_zero]; exact hv⟩
    | succ k ihk =>
        intro idx r v d i h hd
        cases h with
        | succ hstep hrest =>
            rw [litStepOp_tsubst2] at hstep
            obtain ⟨av, da, ia, ha, hda, hi, hv⟩ := litEval_litOp hc hstep
            obtain ⟨av', da', ia', ha', hda', hi', hv'⟩ := ihk hrest (by omega)
            have := huniq ha ha' (by omega) (by omega)
            subst this
            refine ⟨av, da, ia, ha, by omega, ?_, ?_⟩
            · rw [Nat.succ_mul]; omega
            · rw [hv', hv]; exact LitOp.iter_shift op av (k + 1) r
  obtain ⟨av, da, ia, ha, hda, hi, hv⟩ := key h hd
  refine ⟨av, da, ia, ha, hda, ?_, hv⟩
  have h1 := log2_le av
  have h2 := log2_le (k + 1)
  have hcost : op.cost av (k + 1) ≤ (k + 1) * (1 + av) := by
    rw [Nat.mul_add, Nat.mul_one]
    cases op
    · simp only [LitOp.cost]
      have : av ≤ (k + 1) * av := Nat.le_mul_of_pos_left av (Nat.succ_pos k)
      omega
    · simp only [LitOp.cost]
      have : av.log2 * (k + 1) ≤ (k + 1) * av := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
      omega
  omega

/-- Two evaluations within the reach of a complete evaluator agree. -/
private theorem litEval_unique_of_ev {S : Sig} {f : Nat} {ev : Nat → Tm 0 0 → LitResult}
    (hev : ∀ {t : Tm 0 0} {v d i : Nat}, LitEval S t v d i →
      ∀ {b : Nat}, d ≤ f → i ≤ b →
        ∃ b', b - i ≤ b' ∧ ev b t = .ok (some (v, b')))
    {t : Tm 0 0} {v v' d d' i i' : Nat} (h : LitEval S t v d i) (h' : LitEval S t v' d' i')
    (hd : d ≤ f) (hd' : d' ≤ f) : v = v' := by
  obtain ⟨b1, _, e1⟩ := hev h hd (Nat.le_max_left i i')
  obtain ⟨b2, _, e2⟩ := hev h' hd' (Nat.le_max_right i i')
  rw [e1] at e2
  cases e2
  rfl

/-! ## 5. Main Completeness Theorems (`litAll_complete` & `convNatLit_complete`) -/

/-- Completeness of `litIter` given any evaluator `ev` complete up to depth `f`. -/
private theorem litIter_complete_of_ev {S : Sig} {f : Nat} {ev : Nat → Tm 0 0 → LitResult}
    (hev : ∀ {t : Tm 0 0} {v d i : Nat}, LitEval S t v d i →
      ∀ {b : Nat}, d ≤ f → i ≤ b →
        ∃ b', b - i ≤ b' ∧ ev b t = .ok (some (v, b')))
    {s : Tm 0 2} :
    ∀ {k idx r v d i : Nat}, LitSteps S s k idx r v d i →
      ∀ {budget : Nat}, d ≤ f → i ≤ budget →
        ∃ b', budget - i ≤ b' ∧ litIter ev s k idx r budget = .ok (some (v, b'))
  | _, _, _, _, _, _, .zero _ _ _, budget, _, _ =>
      ⟨budget, Nat.sub_le _ _, rfl⟩
  | _, _, _, _, _, _, @LitSteps.succ _ _ _ k idx r r1 v ds is drest irest hstep hrest,
      budget, hfuel, hbud => by
      obtain ⟨b0, rfl⟩ : ∃ b0, budget = b0 + 1 := ⟨budget - 1, by omega⟩
      have hds : ds ≤ f := Nat.le_trans (Nat.le_max_left _ _) hfuel
      have hdrest : drest ≤ f := Nat.le_trans (Nat.le_max_right _ _) hfuel
      have his : is ≤ b0 := by omega
      obtain ⟨b1, hb1, hevalS⟩ := hev hstep hds his
      have hirest : irest ≤ b1 := by omega
      obtain ⟨b2, hb2, hevalR⟩ := litIter_complete_of_ev hev hrest hdrest hirest
      refine ⟨b2, by omega, ?_⟩
      simp only [litIter, Tm.tsubst2Fast_eq, hevalS]
      exact hevalR

/-- One fuel step of `litAll` completeness, given completeness `ih` at depth `f`.
    Only `.succ` recurses structurally on `LitEval`; all other constructors invoke `ih`. -/
private theorem litStep_complete_of_ih {S : Sig} {f : Nat}
    (ih : ∀ {t : Tm 0 0} {v d i : Nat}, LitEval S t v d i →
      ∀ {b : Nat}, d ≤ f → i ≤ b →
        ∃ b', b - i ≤ b' ∧ litAll S [] .nil f b t = .ok (some (v, b'))) :
    ∀ {t : Tm 0 0} {v d i : Nat}, LitEval S t v d i →
      ∀ {budget : Nat}, d ≤ f + 1 → i ≤ budget →
        ∃ b', budget - i ≤ b' ∧ litAll S [] .nil (f + 1) budget t = .ok (some (v, b'))
  | _, _, _, _, .natLit _, budget, _, _ =>
      ⟨budget, Nat.sub_le _ _, rfl⟩
  | _, _, _, _, .zero, budget, _, _ =>
      ⟨budget, Nat.sub_le _ _, rfl⟩
  | _, _, _, _, .succ ht, budget, hfuel, hbud => by
      obtain ⟨b', hb', heval⟩ := litStep_complete_of_ih ih ht hfuel hbud
      refine ⟨b', hb', ?_⟩
      change litStep f S [] .nil (litAll S [] .nil f) budget (.succ _) = _
      rw [litStep_succ]
      change litAdd 1 (litAll S [] .nil (f + 1) budget _) = _
      rw [heval]
      rfl
  | _, _, _, _, .const hlu hlen hbody, budget, hfuel, hbud => by
      have hdf : _ ≤ f := Nat.le_of_succ_le_succ hfuel
      obtain ⟨b', hb', heval⟩ := ih hbody hdf hbud
      refine ⟨b', hb', ?_⟩
      simp only [litAll, litStep, peelSucc, ↓reduceIte, litHead, hlu, hlen,
        Tm.closedShiftFast_eq, Tm.closedShift_zero]
      exact heval
  | _, _, _, _, .ann he, budget, hfuel, hbud => by
      have hdf : _ ≤ f := Nat.le_of_succ_le_succ hfuel
      obtain ⟨b', hb', heval⟩ := ih he hdf hbud
      refine ⟨b', hb', ?_⟩
      simp only [litAll, litStep, peelSucc, ↓reduceIte, litHead]
      exact heval
  | _, _, _, _, .app hsub hwh hbody, budget, hfuel, hbud => by
      have hfw : _ ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hfuel)
      have hdf : _ ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hfuel)
      have hwh' := whnfTm_mono_ok hfw hwh
      obtain ⟨b', hb', heval⟩ := ih hbody hdf hbud
      refine ⟨b', hb', ?_⟩
      simp only [litAll, litStep, peelSucc, ↓reduceIte, litHead, hsub, hwh',
        CheckOutcome.bind, Tm.tsubst1Fast_eq]
      exact heval
  | _, _, _, _, .subZero hsub hx, budget, hfuel, hbud => by
      obtain ⟨b1, hb1, hevalX⟩ := ih hx (Nat.le_of_succ_le_succ hfuel) hbud
      refine ⟨b1, hb1, ?_⟩
      simp only [litAll, litStep, peelSucc, ↓reduceIte, litHead, hsub, litSub, litThen, hevalX,
        CheckOutcome.bind]
  | _, _, _, _, @LitEval.sub _ _ _ _ _ xv yv _ _ _ _ hsub hx hy, budget, hfuel, hbud => by
      obtain ⟨b1, hb1, hevalX⟩ := ih hx (by omega) (by omega : _ ≤ budget)
      obtain ⟨b2, hb2, hevalY⟩ := ih hy (by omega) (by omega : _ ≤ b1)
      by_cases h0 : xv = 0
      · refine ⟨b1, by omega, ?_⟩
        simp only [litAll, litStep, peelSucc, ↓reduceIte, litHead, hsub, litSub, litThen, hevalX,
          CheckOutcome.bind, h0, Nat.zero_sub]
      · refine ⟨b2, by omega, ?_⟩
        simp only [litAll, litStep, peelSucc, ↓reduceIte, litHead, hsub, litSub, litThen, hevalX,
          CheckOutcome.bind, h0, hevalY]
  | _, _, _, _, .divModFst hp hx hy hq hu, budget, hfuel, hbud => by
      obtain ⟨b1, hb1, hevalX⟩ := ih hx (by omega) (by omega : _ ≤ budget)
      obtain ⟨b2, hb2, hevalY⟩ := ih hy (by omega) (by omega : _ ≤ b1)
      obtain ⟨b3, hb3, hevalQ⟩ := ih hq (by omega) (by omega : _ ≤ b2)
      obtain ⟨b4, hb4, hevalU⟩ := ih hu (by omega) (by omega : _ ≤ b3)
      refine ⟨b4, by omega, ?_⟩
      simp only [litAll, litStep, peelSucc, ↓reduceIte, litHead, hp, litDivMod, litThen, hevalX,
        hevalY, hevalQ, hevalU, CheckOutcome.bind]
  | _, _, _, _, .divModSnd hp hx hy hq hu, budget, hfuel, hbud => by
      obtain ⟨b1, hb1, hevalX⟩ := ih hx (by omega) (by omega : _ ≤ budget)
      obtain ⟨b2, hb2, hevalY⟩ := ih hy (by omega) (by omega : _ ≤ b1)
      obtain ⟨b3, hb3, hevalQ⟩ := ih hq (by omega) (by omega : _ ≤ b2)
      obtain ⟨b4, hb4, hevalU⟩ := ih hu (by omega) (by omega : _ ≤ b3)
      refine ⟨b4, by omega, ?_⟩
      simp only [litAll, litStep, peelSucc, ↓reduceIte, litHead, hp, litDivMod, litThen, hevalX,
        hevalY, hevalQ, hevalU, CheckOutcome.bind]
  | _, _, _, _, @LitEval.natRec _ _ z m s cnt r0 v dm im dz iz dsteps isteps hm hz hsteps,
      budget, hfuel, hbud => by
      have hdm : dm ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hfuel)
      have hdz : dz ≤ f := Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hfuel))
      have hds : dsteps ≤ f := Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hfuel))
      have him : im ≤ budget := by omega
      obtain ⟨b1, hb1, hevalM⟩ := ih hm hdm him
      simp only [litAll, litStep, peelSucc, ↓reduceIte, litHead, hevalM, CheckOutcome.bind]
      unfold litRec
      if hadd : (peelSucc 0 s).2 = .var 0 then
        simp only [hadd, ↓reduceIte]
        have hiz : iz ≤ b1 := by omega
        obtain ⟨b2, hb2, hevalZ⟩ := ih hz hdz hiz
        obtain ⟨c, hc1, hc2⟩ := peelSucc_spec 0 s
        simp only [Nat.zero_add] at hc1
        rw [hadd] at hc2
        have hv : v = r0 + c * cnt := by
          have hs' := hc2.symm ▸ hsteps
          exact litSteps_succIter c hs'
        refine ⟨b2, by omega, ?_⟩
        rw [hevalZ, hc1, hv]
        rfl
      else
        simp only [hadd, ↓reduceIte]
        cases cnt with
        | zero =>
            cases hsteps with
            | zero =>
                have hiz : iz ≤ b1 := by omega
                obtain ⟨b2, hb2, hevalZ⟩ := ih hz hdz hiz
                exact ⟨b2, by omega, hevalZ⟩
        | succ k =>
            dsimp only
            simp only [Tm.tsubst2Fast_eq]
            if hind :
                s.tsubst2 (.natLit k) (.natRec .nat z s (.natLit k)) =
                s.tsubst2 (.natLit k) (.natLit 0) then
              simp only [hind, ↓reduceIte]
              obtain ⟨rk, dlast, ilast, hdlast, hilast, hlast⟩ := litSteps_last hsteps
              simp only [Nat.zero_add] at hlast
              have hne : (Tm.natRec .nat z s (.natLit k) : Tm 0 0) ≠ .natLit 0 := by
                intro h; cases h
              have heq0 : s.tsubst2 (.natLit k) (.natLit rk) = s.tsubst2 (.natLit k) (.natLit 0) :=
                tsubst2_const_of_ne hne s hind (.natLit rk)
              rw [heq0] at hlast
              have hdlast' : dlast ≤ f := Nat.le_trans hdlast hds
              have hilast' : ilast ≤ b1 := by omega
              obtain ⟨b2, hb2, heval0⟩ := ih hlast hdlast' hilast'
              exact ⟨b2, by omega, heval0⟩
            else
              simp only [hind, ↓reduceIte]
              have hiz : iz ≤ b1 := by omega
              obtain ⟨b2, hb2, hevalZ⟩ := ih hz hdz hiz
              have histeps : isteps ≤ b2 := by omega
              split
              · rename_i op a hop
                obtain ⟨av, da, ia, ha, hda, hcost, hval⟩ :=
                  litSteps_litOp (litEval_unique_of_ev ih) hop hsteps hds
                obtain ⟨b3, hb3, hevalA⟩ := ih ha (Nat.le_trans hda hds) (by omega : ia ≤ b2)
                refine ⟨b3 - op.cost av (k + 1), by omega, ?_⟩
                have hle : op.cost av (k + 1) ≤ b3 := by omega
                simp only [litOpIter, litThen, hevalZ, hevalA, CheckOutcome.bind, hle, ↓reduceIte,
                  hval]
              · unfold litRecIter
                simp only [hevalZ, CheckOutcome.bind]
                obtain ⟨b3, hb3, hevalIt⟩ := litIter_complete_of_ev ih hsteps hds histeps
                exact ⟨b3, by omega, hevalIt⟩

/-- Budget-tracking completeness of `litAll` on `LitEval` derivations:
    evaluating `t` succeeds with value `v` and leaves at least `budget - i` budget. -/
theorem litAll_complete_budget {S : Sig} :
    ∀ {fuel : Nat} {t : Tm 0 0} {v d i : Nat}, LitEval S t v d i →
      ∀ {budget : Nat}, d ≤ fuel → i ≤ budget →
        ∃ b', budget - i ≤ b' ∧ litAll S [] .nil fuel budget t = .ok (some (v, b'))
  | 0, _, _, _, _, he, _, hfuel, _ =>
      False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (litEval_depth_pos he) hfuel))
  | f + 1, _, _, _, _, he, _, hfuel, hbud =>
      litStep_complete_of_ih (fun {_ _ _ _} he' {_} hf hb => litAll_complete_budget (fuel := f) he' hf hb) he hfuel hbud

/-- **Literal Evaluator Completeness (`[propext, Quot.sound]`, Issue #14):**
    Every closed `Nat` term with a `LitEval S t v d i` derivation evaluates via `litAll` to
    `.ok (some (v, b'))` for some remaining budget `b'` whenever `d ≤ fuel` and `i ≤ budget`. -/
theorem litAll_complete {S : Sig} {t : Tm 0 0} {v d i : Nat}
    (he : LitEval S t v d i) {fuel budget : Nat} (hfuel : d ≤ fuel) (hbud : i ≤ budget) :
    ∃ b', litAll S [] .nil fuel budget t = .ok (some (v, b')) := by
  obtain ⟨b', _, h⟩ := litAll_complete_budget he hfuel hbud
  exact ⟨b', h⟩

/-- **`evalNatLit` Completeness (`[propext, Quot.sound]`):**
    Whenever `LitEval S t v d i` holds with `d ≤ fuel` and `i ≤ litBudget fuel`,
    `evalNatLit fuel S [] .nil t = .ok (some v)`. -/
theorem evalNatLit_complete {S : Sig} {t : Tm 0 0} {v d i : Nat}
    (he : LitEval S t v d i) {fuel : Nat} (hfuel : d ≤ fuel) (hbud : i ≤ litBudget fuel) :
    evalNatLit fuel S [] .nil t = .ok (some v) := by
  obtain ⟨b', h⟩ := litAll_complete he hfuel hbud
  simp only [evalNatLit, h, CheckOutcome.map, Option.map_some]

/-- **Literal Conversion Hook Completeness (`[propext, Quot.sound]`, Issue #14):**
    Whenever `t` and `u` have `LitEval` derivations to `a` and `b` within `fuel` and
    `litBudget fuel`, and either side has a literal along its application spine (`hasLitArg`),
    `convNatLit` decides `.ok (decide (a = b))` without running the fallback continuation `k`. -/
theorem convNatLit_complete {S : Sig} {t u : Tm 0 0} {a b dt it du iu : Nat}
    (ht : LitEval S t a dt it) (hu : LitEval S u b du iu)
    (hguard : hasLitArg t = true ∨ hasLitArg u = true)
    {fuel : Nat} (hdt : dt ≤ fuel) (hdu : du ≤ fuel)
    (hit : it ≤ litBudget fuel) (hiu : iu ≤ litBudget fuel)
    (k : Unit → CheckOutcome Bool) :
    convNatLit fuel S [] .nil t u k = .ok (decide (a = b)) := by
  have hg : (hasLitArg t || hasLitArg u) = true := by
    rcases hguard with h | h <;> simp [h]
  have het := evalNatLit_complete ht hdt hit
  have heu := evalNatLit_complete hu hdu hiu
  simp only [convNatLit, hg, ↓reduceIte, het, heu, CheckOutcome.bind]
  exact congrArg CheckOutcome.ok (Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq]))

/-- **Direct-Core `Nat` Lifting (`[propext, Quot.sound]`, Issue #14):**
    Once conversion enters `convTmDirectCore` at type `Nat` (i.e. whenever `convTmDirect`
    does not short-circuit or block on `sameFastHead` neutral comparison before unfolding),
    any pair of `LitEval`-evaluable closed `Nat` terms with a literal along either spine
    is decided to `.ok (decide (a = b))` at the stated fuel. -/
theorem convTmDirectCore_nat_lit_complete {S : Sig} {ctm : ConvTmFn} {cneut : ConvNeutFn}
    {t u : Tm 0 0} {a b dt it du iu : Nat}
    (ht : LitEval S t a dt it) (hu : LitEval S u b du iu)
    (hguard : hasLitArg t = true ∨ hasLitArg u = true)
    {fuel : Nat} (hdt : dt ≤ fuel) (hdu : du ≤ fuel)
    (hit : it ≤ litBudget fuel) (hiu : iu ≤ litBudget fuel) :
    convTmDirectCore fuel S ctm cneut [] .nil t u .nat = .ok (decide (a = b)) := by
  have hpos := litEval_depth_pos ht
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  simp only [convTmDirectCore, whnfTy, CheckOutcome.bind]
  exact convNatLit_complete ht hu hguard hdt hdu hit hiu _

end Feijoa.Kernel

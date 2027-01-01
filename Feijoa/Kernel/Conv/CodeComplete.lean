import Feijoa.Kernel.Conv.Mono

/-!
# Declarative Completeness for Reducible Universe Codes (`D16`, Issue #4)

Proves completeness of `convTm` and `convTy` directly against a purely declarative
β/projection/δ reduction relation `CodeBetaProjRed` on universe codes inside `cPi`
domains and codomains (strictly within `[propext, Quot.sound]`), without mentioning
`BidirSig`, `headTm`, or `inferCodeLvl` in the theorem statements.

Pinned in `Feijoa/Audit.lean` so any future regression in `Kernel/Conv` that drops
redex normalization inside `cPi` domains or codomains fails Gate `[4/7]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-- Canonical ground universe codes at level `l`. -/
inductive GroundCode {d n : Nat} (l : Lvl) : Tm d n → Prop where
  | cEmpty : GroundCode l (.cEmpty l)
  | cUnit : GroundCode l (.cUnit l)
  | cBool : GroundCode l (.cBool l)
  | cNat : GroundCode l (.cNat l)
  | cU (j : Lvl) : GroundCode l (.cU l j)
  | cS1 : GroundCode l (.cS1 l)

/-- Declarative multi-step β/projection/δ reduction from a code term `a` to a
    canonical ground code `c` at level `l`. Covers both `D16` witnesses:
    - `(fun (A : U l) => A) a` (`beta_id`) and constant β-redexes (`beta_const`);
    - unannotated pair projections `fst (a, u)` / `snd (u, b)` (`fst_pair`, `snd_pair`);
    - transparent zero-universe-param `defDecl` definitions of type `U l` (`const_def`). -/
inductive CodeBetaProjRed (S : Sig) {d n : Nat} (l : Lvl) : Tm d n → Tm d n → Prop where
  | ground {c : Tm d n} :
      GroundCode l c → CodeBetaProjRed S l c c
  | beta_id {a c : Tm d n} :
      CodeBetaProjRed S l a c →
      CodeBetaProjRed S l (.app (.lam (.u l) (.var 0)) a) c
  | beta_const {A : Ty d n} {a c u : Tm d n} :
      CodeBetaProjRed S l a c →
      CodeBetaProjRed S l (.app (.lam A a.tshift) u) c
  | fst_pair {a c u : Tm d n} :
      CodeBetaProjRed S l a c →
      CodeBetaProjRed S l (.fst (.pair a u)) c
  | snd_pair {u b c : Tm d n} :
      CodeBetaProjRed S l b c →
      CodeBetaProjRed S l (.snd (.pair u b)) c
  | const_def {name : DeclId} {l0 : Lvl} {body : Tm 0 0} {c : Tm d n} :
      S.lookup name = some ⟨.u l0, .defDecl body, 0⟩ →
      l0.subst [] = l →
      CodeBetaProjRed S l (body.lsubst []).closedShift c →
      CodeBetaProjRed S l (.const name []) c

/-- Height-indexed counterpart of `CodeBetaProjRed` for induction on `k1 + k2`. -/
private inductive CodeRedN (S : Sig) {d n : Nat} (l : Lvl) : Nat → Tm d n → Tm d n → Prop where
  | ground {c : Tm d n} :
      GroundCode l c → CodeRedN S l 0 c c
  | beta_id {k : Nat} {a c : Tm d n} :
      CodeRedN S l k a c →
      CodeRedN S l (k + 1) (.app (.lam (.u l) (.var 0)) a) c
  | beta_const {k : Nat} {A : Ty d n} {a c u : Tm d n} :
      CodeRedN S l k a c →
      CodeRedN S l (k + 1) (.app (.lam A a.tshift) u) c
  | fst_pair {k : Nat} {a c u : Tm d n} :
      CodeRedN S l k a c →
      CodeRedN S l (k + 1) (.fst (.pair a u)) c
  | snd_pair {k : Nat} {u b c : Tm d n} :
      CodeRedN S l k b c →
      CodeRedN S l (k + 1) (.snd (.pair u b)) c
  | const_def {k : Nat} {name : DeclId} {l0 : Lvl} {body : Tm 0 0} {c : Tm d n} :
      S.lookup name = some ⟨.u l0, .defDecl body, 0⟩ →
      l0.subst [] = l →
      CodeRedN S l k (body.lsubst []).closedShift c →
      CodeRedN S l (k + 1) (.const name []) c

private theorem tm_tsubst1_tshift {d n : Nat} (a u : Tm d n) :
    a.tshift.tsubst1 u = a := by
  rw [Tm.tshift, Tm.tsubst1, Tm.tsubst_tren]
  have hid : (fun x => TSub.single u (TRen.shift x)) = TSub.id (d := d) (n := n) := by
    funext x; rfl
  rw [hid, Tm.tsubst_id]

private theorem codeBetaProjRed_toN {S : Sig} {d n : Nat} {l : Lvl} {a c : Tm d n}
    (h : CodeBetaProjRed S l a c) : ∃ k, CodeRedN S l k a c := by
  induction h with
  | ground hc => exact ⟨0, .ground hc⟩
  | beta_id _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .beta_id hk⟩
  | beta_const _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .beta_const hk⟩
  | fst_pair _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .fst_pair hk⟩
  | snd_pair _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .snd_pair hk⟩
  | const_def hlook hl _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .const_def hlook hl hk⟩

private theorem codeRedN_ofN {S : Sig} {d n : Nat} {l : Lvl} {k : Nat} {a c : Tm d n}
    (h : CodeRedN S l k a c) : CodeBetaProjRed S l a c := by
  induction h with
  | ground hc => exact .ground hc
  | beta_id _ ih => exact .beta_id ih
  | beta_const _ ih => exact .beta_const ih
  | fst_pair _ ih => exact .fst_pair ih
  | snd_pair _ ih => exact .snd_pair ih
  | const_def hlook hl _ ih => exact .const_def hlook hl ih

private theorem groundCode_whnfTm [GlueCmp] {S : Sig} {d n : Nat} {Γ : Ctx d n} {l : Lvl} {c : Tm d n}
    (hc : GroundCode l c) (unfoldDefs : Bool) (fuel : Nat) :
    whnfTm (fuel + 1) unfoldDefs S [] Γ c = .ok c := by
  cases hc <;> rfl

private theorem groundCode_inferCodeLvlExact [GlueCmp] {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l : Lvl} {c : Tm d n} (hc : GroundCode l c) (fuel : Nat) :
    inferCodeLvlExact fuel S [] Γ c = .ok (some l) := by
  cases fuel <;> cases hc <;> rfl

private theorem groundCode_inferCodeLvl [GlueCmp] {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l : Lvl} {c : Tm d n} (hc : GroundCode l c) (fuel : Nat) :
    inferCodeLvl fuel S [] Γ c = .ok (some l) := by
  cases hc <;> rfl

private theorem codeBetaProjRed_target_ground {S : Sig} {d n : Nat} {l : Lvl} {a c : Tm d n}
    (h : CodeBetaProjRed S l a c) : GroundCode l c := by
  induction h with
  | ground hc => exact hc
  | beta_id _ ih | beta_const _ ih | fst_pair _ ih | snd_pair _ ih | const_def _ _ _ ih => exact ih

private theorem groundCode_ne_app {d n : Nat} {l : Lvl} {c f u : Tm d n}
    (hc : GroundCode l c) : c ≠ .app f u := by
  cases hc <;> intro h <;> cases h

private theorem groundCode_ne_fst {d n : Nat} {l : Lvl} {c p : Tm d n}
    (hc : GroundCode l c) : c ≠ .fst p := by
  cases hc <;> intro h <;> cases h

private theorem groundCode_ne_snd {d n : Nat} {l : Lvl} {c p : Tm d n}
    (hc : GroundCode l c) : c ≠ .snd p := by
  cases hc <;> intro h <;> cases h

private theorem groundCode_sameFastHead_false {d n : Nat} {l : Lvl} {c u : Tm d n}
    (hc : GroundCode l c) : sameFastHead c u = false := by
  cases hc <;> rfl

private theorem groundCode_sameFastHead_false_right {d n : Nat} {l : Lvl} {t c : Tm d n}
    (hc : GroundCode l c) : sameFastHead t c = false := by
  cases hc <;> cases t with
  | unOp op _ => cases op <;> rfl
  | binOp op _ _ => cases op <;> rfl
  | dim1 op _ _ => cases op <;> rfl
  | coeHit A _ _ _ => cases A with | unOp op _ => cases op <;> rfl | _ => rfl
  | _ => rfl

variable [cmp : GlueCmp]

private theorem whnfTm_lam {S : Sig} {d n : Nat} {Γ : Ctx d n} (f : Nat) (u : Bool) (A : Ty d n)
    (b : Tm d (n + 1)) : whnfTm (f + 1) u S [] Γ (.lam A b) = .ok (.lam A b) := by
  simp only [whnfTm, stepTm]

private theorem codeBetaProjRed_whnfTm {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l : Lvl} {a c : Tm d n} (h : CodeBetaProjRed S l a c) :
    ∃ fuel, whnfTm fuel true S [] Γ a = .ok c := by
  induction h with
  | ground hc => exact ⟨1, groundCode_whnfTm hc true 0⟩
  | @beta_id a c _ ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨f + 2, ?_⟩
      rw [whnfTm]
      simp only [stepTm, whnfTm_lam, peelApps, CheckOutcome.bind, betaSpineStep, mkApps,
        Tm.tsubstFast_eq, FastTSub.toTSub, Array.push_empty, TSub.spine_single,
        Tm.tsubst, TSub.single, Fin.cases_zero]
      exact whnfTm_mono_ok (Nat.le_succ f) hf
  | @beta_const A a c u _ ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨f + 2, ?_⟩
      rw [whnfTm]
      simp only [stepTm, whnfTm_lam, peelApps, CheckOutcome.bind, betaSpineStep, mkApps,
        Tm.tsubstFast_eq, FastTSub.toTSub, Array.push_empty, TSub.spine_single]
      rw [← Tm.tsubst1, tm_tsubst1_tshift]
      exact whnfTm_mono_ok (Nat.le_succ f) hf
  | @fst_pair a c u _ ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨f + 2, ?_⟩
      exact whnfTm_mono_ok (Nat.le_succ f) hf
  | @snd_pair u b c _ ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨f + 2, ?_⟩
      exact whnfTm_mono_ok (Nat.le_succ f) hf
  | @const_def name l0 body c hlook _ _ ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨f + 1, ?_⟩
      simp only [whnfTm, stepTm, hlook, List.length_nil, ↓reduceIte, Tm.closedShiftFast_eq]
      exact hf

private theorem codeBetaProjRed_whnfTm_false {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l : Lvl} {a c : Tm d n} (h : CodeBetaProjRed S l a c) :
    ∃ a1 fuel, whnfTm fuel false S [] Γ a = .ok a1 ∧ CodeBetaProjRed S l a1 c := by
  induction h with
  | ground hc => exact ⟨_, 1, groundCode_whnfTm hc false 0, .ground hc⟩
  | @beta_id a c _ ih =>
      obtain ⟨a1, f, hf, hred⟩ := ih
      refine ⟨a1, f + 2, ?_, hred⟩
      rw [whnfTm]
      simp only [stepTm, whnfTm_lam, peelApps, CheckOutcome.bind, betaSpineStep, mkApps,
        Tm.tsubstFast_eq, FastTSub.toTSub, Array.push_empty, TSub.spine_single,
        Tm.tsubst, TSub.single, Fin.cases_zero]
      exact whnfTm_mono_ok (Nat.le_succ f) hf
  | @beta_const A a c u _ ih =>
      obtain ⟨a1, f, hf, hred⟩ := ih
      refine ⟨a1, f + 2, ?_, hred⟩
      rw [whnfTm]
      simp only [stepTm, whnfTm_lam, peelApps, CheckOutcome.bind, betaSpineStep, mkApps,
        Tm.tsubstFast_eq, FastTSub.toTSub, Array.push_empty, TSub.spine_single]
      rw [← Tm.tsubst1, tm_tsubst1_tshift]
      exact whnfTm_mono_ok (Nat.le_succ f) hf
  | @fst_pair a c u _ ih =>
      obtain ⟨a1, f, hf, hred⟩ := ih
      refine ⟨a1, f + 2, ?_, hred⟩
      exact whnfTm_mono_ok (Nat.le_succ f) hf
  | @snd_pair u b c _ ih =>
      obtain ⟨a1, f, hf, hred⟩ := ih
      refine ⟨a1, f + 2, ?_, hred⟩
      exact whnfTm_mono_ok (Nat.le_succ f) hf
  | @const_def name l0 body c hlook hl hred _ =>
      refine ⟨.const name [], 1, ?_, .const_def hlook hl hred⟩
      simp only [whnfTm, stepTm, Bool.false_eq_true, ↓reduceIte]

private theorem headTy_u (k : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (l : Lvl) :
    headTy (k + 1) S Φ Γ (.u l) = .ok (.u l) := headTy_of_ok rfl

private theorem inferCodeLvl_app_of_exact {S : Sig} {d n : Nat} {Γ : Ctx d n} {f u : Tm d n} {l : Lvl}
    {fuel : Nat} (h : inferCodeLvlExact fuel S [] Γ (.app f u) = .ok (some l)) :
    inferCodeLvl fuel S [] Γ (.app f u) = .ok (some l) := by
  simp only [inferCodeLvl, h, CheckOutcome.bind]

private theorem codeBetaProjRed_inferCodeLvl {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l : Lvl} {a c : Tm d n} (h : CodeBetaProjRed S l a c) :
    ∃ f0, ∀ f ≥ f0, inferCodeLvl f S [] Γ a = .ok (some l) := by
  have hgc := codeBetaProjRed_target_ground h
  cases h with
  | ground hc => exact ⟨0, fun f _ => groundCode_inferCodeLvl hc f⟩
  | beta_id _ =>
      refine ⟨1, fun f hf => ?_⟩
      cases f with
      | zero => omega
      | succ f =>
          refine inferCodeLvl_app_of_exact ?_
          simp only [inferCodeLvlExact, inferCodeLvlExactStep]
          change (headTy (f + 1) S [] Γ (.u l)).bind _ = _
          rw [headTy_u]
          rfl
  | @beta_const A a c u hred =>
      obtain ⟨f0, hf0⟩ := codeBetaProjRed_whnfTm (Γ := Γ) (.beta_const (A := A) (u := u) hred)
      refine ⟨f0 + 1, fun f hf => ?_⟩
      cases f with
      | zero => omega
      | succ f =>
          have hne : c ≠ .app (.lam A a.tshift) u := groundCode_ne_app hgc
          have hwh : headTm (f + 1) true S [] Γ (.app (.lam A a.tshift) u) = .ok c :=
            headTm_of_ok (whnfTm_mono_ok (by omega) hf0)
          have hStep :
              inferCodeLvlExact (f + 1) S [] Γ (.app (.lam A a.tshift) u) =
                (headTm (f + 1) true S [] Γ (.app (.lam A a.tshift) u)).bind fun t'' =>
                  if t'' = .app (.lam A a.tshift) u then .ok none else inferCodeLvlExact f S [] Γ t'' := by
            cases ha : a.tshift with
            | var i =>
                cases i with
                | mk val isLt =>
                    cases val with
                    | zero =>
                        cases a with
                        | var j => simp only [Tm.tshift, Tm.tren, TRen.shift] at ha; cases ha
                        | _ => simp only [Tm.tshift, Tm.tren] at ha; cases ha
                    | succ m =>
                        simp only [inferCodeLvlExact, inferCodeLvlExactStep, synthNeutralTyWith,
                          CheckOutcome.bind]
            | _ =>
                simp only [inferCodeLvlExact, inferCodeLvlExactStep, synthNeutralTyWith,
                  CheckOutcome.bind]
          refine inferCodeLvl_app_of_exact ?_
          rw [hStep, hwh]
          simp only [CheckOutcome.bind, hne, ↓reduceIte]
          exact groundCode_inferCodeLvlExact hgc f
  | @fst_pair a c u hred =>
      obtain ⟨f0, hf0⟩ := codeBetaProjRed_whnfTm (Γ := Γ) (.fst_pair (u := u) hred)
      refine ⟨f0 + 1, fun f hf => ?_⟩
      cases f with
      | zero => omega
      | succ f =>
          have hne : c ≠ .fst (.pair a u) := groundCode_ne_fst hgc
          have hwh : headTm (f + 1) true S [] Γ (.fst (.pair a u)) = .ok c :=
            headTm_of_ok (whnfTm_mono_ok (by omega) hf0)
          simp only [inferCodeLvl, inferCodeLvlExact, inferCodeLvlExactStep,
            synthNeutralTyWith, CheckOutcome.bind, hwh, hne, ↓reduceIte]
          exact groundCode_inferCodeLvlExact hgc f
  | @snd_pair u b c hred =>
      obtain ⟨f0, hf0⟩ := codeBetaProjRed_whnfTm (Γ := Γ) (.snd_pair (u := u) hred)
      refine ⟨f0 + 1, fun f hf => ?_⟩
      cases f with
      | zero => omega
      | succ f =>
          have hne : c ≠ .snd (.pair u b) := groundCode_ne_snd hgc
          have hwh : headTm (f + 1) true S [] Γ (.snd (.pair u b)) = .ok c :=
            headTm_of_ok (whnfTm_mono_ok (by omega) hf0)
          simp only [inferCodeLvl, inferCodeLvlExact, inferCodeLvlExactStep,
            synthNeutralTyWith, CheckOutcome.bind, hwh, hne, ↓reduceIte]
          exact groundCode_inferCodeLvlExact hgc f
  | @const_def name l0 body c hlook hl _ =>
      refine ⟨1, fun f hf => ?_⟩
      cases f with
      | zero => omega
      | succ f =>
          simp only [inferCodeLvl, inferCodeLvlExact, inferCodeLvlExactStep,
            synthNeutralTyWith, hlook, Option.bind_some, List.length_nil, ↓reduceIte,
            Ty.lsubst, Ty.lmap, Ty.closedShiftFast_eq, Ty.closedShift, Ty.dsubst, Ty.tren,
            CheckOutcome.bind, headTy_u]
          exact congrArg (CheckOutcome.ok ∘ some) hl

omit cmp in
private theorem codeRedN_stripLazyHead {S : Sig} {d n : Nat} {l : Lvl} {k : Nat} {a c : Tm d n}
    (h : CodeRedN S l k a c) : ∃ k', k' ≤ k ∧ CodeRedN S l k' (stripLazyHead [] a) c := by
  cases h with
  | ground hc =>
      refine ⟨0, Nat.le_refl _, ?_⟩
      cases hc <;> exact .ground (by constructor)
  | beta_id hred =>
      refine ⟨_, Nat.le_succ _, ?_⟩
      simpa only [stripLazyHead, stripLazyApp, applyBetaSpine, betaSpineStep, mkApps,
        Tm.tsubstFast_eq, FastTSub.toTSub, Array.push_empty, TSub.spine_single,
        Tm.tsubst, TSub.single, Fin.cases_zero]
        using hred
  | beta_const hred =>
      refine ⟨_, Nat.le_succ _, ?_⟩
      simp only [stripLazyHead, stripLazyApp, applyBetaSpine, betaSpineStep, mkApps,
        Tm.tsubstFast_eq, FastTSub.toTSub, Array.push_empty, TSub.spine_single]
      rw [← Tm.tsubst1, tm_tsubst1_tshift]
      exact hred
  | fst_pair hred =>
      refine ⟨_, Nat.le_succ _, ?_⟩
      simpa only [stripLazyHead] using hred
  | snd_pair hred =>
      refine ⟨_, Nat.le_succ _, ?_⟩
      simpa only [stripLazyHead] using hred
  | const_def hlook hl hred =>
      exact ⟨_, Nat.le_refl _, CodeRedN.const_def hlook hl hred⟩

omit cmp in
private theorem codeBetaProjRed_sameFastHead_false {S : Sig} {d n : Nat} {l : Lvl}
    {a1 a2 c : Tm d n} (h1 : CodeBetaProjRed S l a1 c) (h2 : CodeBetaProjRed S l a2 c)
    (hne : a1 ≠ a2) : sameFastHead a1 a2 = false := by
  cases h1 with
  | ground hc1 => exact groundCode_sameFastHead_false hc1
  | beta_id _ | beta_const _ =>
      cases h2 with
      | ground hc2 => exact groundCode_sameFastHead_false_right hc2
      | beta_id _ | beta_const _ => rfl
      | fst_pair _ | snd_pair _ | const_def _ _ _ => rfl
  | fst_pair _ =>
      cases h2 with
      | ground hc2 => exact groundCode_sameFastHead_false_right hc2
      | beta_id _ | beta_const _ | fst_pair _ | snd_pair _ | const_def _ _ _ => rfl
  | snd_pair _ =>
      cases h2 with
      | ground hc2 => exact groundCode_sameFastHead_false_right hc2
      | beta_id _ | beta_const _ | fst_pair _ | snd_pair _ | const_def _ _ _ => rfl
  | @const_def n1 _ _ _ _ _ =>
      cases h2 with
      | ground hc2 => exact groundCode_sameFastHead_false_right hc2
      | beta_id _ | beta_const _ | fst_pair _ | snd_pair _ => rfl
      | @const_def n2 _ _ _ _ _ =>
          by_cases hn : n1 = n2
          · subst hn; exact absurd rfl hne
          · change (Nat.beq n1 n2 && Lvl.listEqDec [] []) = false
            simp [Nat.beq_eq, hn]

private theorem codeBetaProjRed_convTmDirectCore {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l : Lvl} {a1 a2 c : Tm d n}
    (h1 : CodeBetaProjRed S l a1 c) (h2 : CodeBetaProjRed S l a2 c) :
    ∃ fuel, ∀ (ctm : ConvTmFn) (cneut : ConvNeutFn),
      convTmDirectCore fuel S ctm cneut [] Γ a1 a2 (.u l) = .ok true := by
  obtain ⟨t1, ft1, hft1, ht1⟩ := codeBetaProjRed_whnfTm_false (Γ := Γ) h1
  obtain ⟨u1, fu1, hfu1, hu1⟩ := codeBetaProjRed_whnfTm_false (Γ := Γ) h2
  obtain ⟨ft2, hft2⟩ := codeBetaProjRed_whnfTm (Γ := Γ) ht1
  obtain ⟨fu2, hfu2⟩ := codeBetaProjRed_whnfTm (Γ := Γ) hu1
  let f := max (max ft1 fu1) (max ft2 fu2) + 1
  have hle_t1 : ft1 ≤ f := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_succ _)
  have hle_u1 : fu1 ≤ f := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_succ _)
  have hle_t2 : ft2 ≤ f := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_succ _)
  have hle_u2 : fu2 ≤ f := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_succ _)
  refine ⟨f, fun ctm cneut => ?_⟩
  have hwt1 := headTm_of_ok (whnfTm_mono_ok hle_t1 hft1)
  have hwu1 := headTm_of_ok (whnfTm_mono_ok hle_u1 hfu1)
  have hwt2 := headTm_of_ok (whnfTm_mono_ok hle_t2 hft2)
  have hwu2 := headTm_of_ok (whnfTm_mono_ok hle_u2 hfu2)
  simp only [convTmDirectCore, headTy_u, f, CheckOutcome.bind, convTmLazy, Steps.after_outcome, Steps.done_outcome]
  rw [show headTm (max (max ft1 fu1) (max ft2 fu2) + 1) false S [] Γ a1 = .ok t1 from hwt1]
  rw [show headTm (max (max ft1 fu1) (max ft2 fu2) + 1) false S [] Γ a2 = .ok u1 from hwu1]
  by_cases htu : t1 = u1
  · simp [htu]
  · simp only [htu, ↓reduceIte]
    rw [show headTm (max (max ft1 fu1) (max ft2 fu2) + 1) true S [] Γ t1 = .ok c from hwt2]
    rw [show headTm (max (max ft1 fu1) (max ft2 fu2) + 1) true S [] Γ u1 = .ok c from hwu2]
    simp only [convTmCanon, ↓reduceIte, Steps.done_outcome]

private theorem codeRedN_convTm {S : Sig} {d n : Nat} {Γ : Ctx d n} {l : Lvl} {c : Tm d n} :
    ∀ (bound : Nat) {k1 k2 : Nat} {a1 a2 : Tm d n},
      k1 + k2 ≤ bound →
      CodeRedN S l k1 a1 c → CodeRedN S l k2 a2 c →
      ∃ fuel, convTmWith true fuel S [] Γ a1 a2 (.u l) = .ok true := by
  intro bound
  induction bound with
  | zero =>
      intro k1 k2 a1 a2 hbound h1 h2
      have hk1 : k1 = 0 := by omega
      have hk2 : k2 = 0 := by omega
      subst hk1; subst hk2
      cases h1 with
      | ground hc1 =>
          cases h2 with
          | ground hc2 =>
              exact ⟨1, convTmWith_refl true 0 S [] Γ c (.u l)⟩
  | succ bound' ih =>
      intro k1 k2 a1 a2 hbound h1 h2
      by_cases heq : a1 = a2
      · subst heq; exact ⟨1, convTmWith_refl true 0 S [] Γ a1 (.u l)⟩
      · obtain ⟨k1', hk1', h1'⟩ := codeRedN_stripLazyHead h1
        obtain ⟨k2', hk2', h2'⟩ := codeRedN_stripLazyHead h2
        by_cases heq0 : stripLazyHead [] a1 = stripLazyHead [] a2
        · refine ⟨1, ?_⟩
          simp only [convTmWith, convTmStep, heq, ↓reduceIte, List.isEmpty_nil,
            convTmDirect, heq0, Steps.done_outcome]
        · have hsf : sameFastHead (stripLazyHead [] a1) (stripLazyHead [] a2) = false :=
            codeBetaProjRed_sameFastHead_false (codeRedN_ofN h1') (codeRedN_ofN h2') heq0
          obtain ⟨fCore, hCore⟩ := codeBetaProjRed_convTmDirectCore (Γ := Γ) (codeRedN_ofN h1') (codeRedN_ofN h2')
          have hStepCore :
              unfoldConstHeadOnce S (stripLazyHead [] a1) = none ∨
              unfoldConstHeadOnce S (stripLazyHead [] a2) = none →
              ∃ fuel, convTmWith true fuel S [] Γ a1 a2 (.u l) = .ok true := by
            intro hnone
            refine ⟨fCore + 1, ?_⟩
            simp only [convTmWith, convTmStep, heq, ↓reduceIte, List.isEmpty_nil,
              convTmDirect, heq0, hsf, Bool.and_false, Bool.false_eq_true]
            rcases hnone with hu1 | hu2
            · rw [hu1]; exact hCore _ _
            · cases unfoldConstHeadOnce S (stripLazyHead [] a1) <;> rw [hu2] <;> exact hCore _ _
          generalize ht0 : stripLazyHead [] a1 = t0 at h1' heq0 hsf hCore hStepCore
          generalize hu0 : stripLazyHead [] a2 = u0 at h2' heq0 hsf hCore hStepCore
          cases h1' with
          | const_def hlook1 hl1 hbody1 =>
              cases h2' with
              | const_def hlook2 hl2 hbody2 =>
                  rename_i m1 name1 l01 body1 m2 name2 l02 body2
                  have hne_names : name1 ≠ name2 := fun hn => by subst hn; exact heq0 rfl
                  by_cases hgt1 : name1 > name2
                  · obtain ⟨fsub, hfsub⟩ := ih (by omega) hbody1 (.const_def hlook2 hl2 hbody2)
                    refine ⟨fsub + 1, ?_⟩
                    simp only [convTmWith, convTmStep, heq, ↓reduceIte, List.isEmpty_nil,
                      convTmDirect, ht0, hu0, heq0, hsf, Bool.and_false, Bool.false_eq_true]
                    simp only [unfoldConstHeadOnce, hlook1, hlook2, List.length_nil, ↓reduceIte,
                      Tm.closedShiftFast_eq, hgt1]
                    exact hfsub
                  · have hgt2 : name2 > name1 := by
                      rcases Nat.lt_or_gt_of_ne hne_names with hlt | hgt
                      · exact hlt
                      · exact absurd hgt hgt1
                    obtain ⟨fsub, hfsub⟩ := ih (by omega) (.const_def hlook1 hl1 hbody1) hbody2
                    refine ⟨fsub + 1, ?_⟩
                    simp only [convTmWith, convTmStep, heq, ↓reduceIte, List.isEmpty_nil,
                      convTmDirect, ht0, hu0, heq0, hsf, Bool.and_false, Bool.false_eq_true]
                    simp only [unfoldConstHeadOnce, hlook1, hlook2, List.length_nil, ↓reduceIte,
                      Tm.closedShiftFast_eq, hgt1, hgt2]
                    exact hfsub
              | ground hc2 =>
                  exact hStepCore (.inr (by cases hc2 <;> rfl))
              | beta_id _ | beta_const _ | fst_pair _ | snd_pair _ =>
                  exact hStepCore (.inr rfl)
          | ground hc1 =>
              exact hStepCore (.inl (by cases hc1 <;> rfl))
          | beta_id _ | beta_const _ | fst_pair _ | snd_pair _ =>
              exact hStepCore (.inl rfl)

private theorem codeBetaProjRed_convTm {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l : Lvl} {a1 a2 c : Tm d n}
    (h1 : CodeBetaProjRed S l a1 c) (h2 : CodeBetaProjRed S l a2 c) :
    ∃ fuel, convTmWith true fuel S [] Γ a1 a2 (.u l) = .ok true := by
  obtain ⟨k1, hk1⟩ := codeBetaProjRed_toN h1
  obtain ⟨k2, hk2⟩ := codeBetaProjRed_toN h2
  exact codeRedN_convTm (k1 + k2) (Nat.le_refl _) hk1 hk2

omit cmp in
private theorem lvl_eqDec_refl (l : Lvl) : l.eqDec l = true :=
  (Lvl.eqDec_iff l l).mpr (fun _ => rfl)

omit cmp in
private theorem stripLazyHead_cPi {d n : Nat} (Φ : FaceCtx d) (a : Tm d n) (b : Tm d (n + 1)) :
    stripLazyHead Φ (.cPi a b) = .cPi a b := rfl

omit cmp in
private theorem sameFastHead_cPi {d n : Nat} (a1 a2 : Tm d n) (b1 b2 : Tm d (n + 1)) :
    sameFastHead (.cPi a1 b1) (.cPi a2 b2) = false := rfl

omit cmp in
private theorem unfoldConstHeadOnce_cPi (S : Sig) {d n : Nat} (a : Tm d n) (b : Tm d (n + 1)) :
    unfoldConstHeadOnce S (.cPi a b) = none := rfl

private theorem headTm_cPi (k : Nat) (u : Bool) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (a : Tm d n) (b : Tm d (n + 1)) :
    headTm (k + 1) u S Φ Γ (.cPi a b) = .ok (.cPi a b) := headTm_of_ok rfl

private theorem headTy_el_cPi (k : Nat) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (a : Tm d n) (b : Tm d (n + 1)) :
    headTy (k + 2) S Φ Γ (.el (.cPi a b)) = .ok (.pi (.el a) (.el b)) := headTy_of_ok rfl

private theorem convTm_cPi_step (k : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n)
    (a1 a2 : Tm d n) (b1 b2 : Tm d (n + 1)) (l : Lvl)
    (hEq : Tm.cPi a1 b1 ≠ Tm.cPi a2 b2) :
    convTmWith true (k + 2) S [] Γ (.cPi a1 b1) (.cPi a2 b2) (.u l) =
      convTmCanonCore (k + 1) S (convTmWith true (k + 1) S) (convNeutWith true (k + 1) S)
        [] Γ (.cPi a1 b1) (.cPi a2 b2) (.u l) := by
  rw [convTmWith, convTmStep]
  simp only [hEq, ↓reduceIte, List.isEmpty_nil, convTmDirect, stripLazyHead_cPi,
    sameFastHead_cPi, Bool.and_false, Bool.false_eq_true, CheckOutcome.bind,
    unfoldConstHeadOnce_cPi, convTmDirectCore, headTy_u, convTmLazy, headTm_cPi, convTmCanon, Steps.after_outcome, Steps.done_outcome]

/-- **Declarative `D16` Completeness (`cPi` term conversion, Issue #4):**
    Whenever two `cPi` codes have domains and codomains related by declarative
    β/projection/δ reduction (`CodeBetaProjRed`) to common canonical codes, `convTm`
    accepts them at `U (max l1 l2)` for some fuel — covering both `D16` witnesses
    (β-redex and unannotated `fst` projection inside a `cPi` domain) and codomain redexes. -/
theorem convTm_cPi_codeRed_complete {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l1 l2 : Lvl} {a1 a2 cA : Tm d n} {b1 b2 cB : Tm d (n + 1)}
    (ha1 : CodeBetaProjRed S l1 a1 cA) (ha2 : CodeBetaProjRed S l1 a2 cA)
    (hb1 : CodeBetaProjRed S l2 b1 cB) (hb2 : CodeBetaProjRed S l2 b2 cB) :
    ∃ fuel, convTm fuel S [] Γ (.cPi a1 b1) (.cPi a2 b2) (.u (.lmax l1 l2)) = .ok true := by
  suffices h : ∃ fuel, convTmWith true fuel S [] Γ (.cPi a1 b1) (.cPi a2 b2) (.u (.lmax l1 l2)) = .ok true from
    let ⟨fuel, h⟩ := h
    ⟨fuel, (convTmWith_le_convTm fuel S _ _ _ _ _).ok_eq h⟩
  by_cases hEq : Tm.cPi a1 b1 = Tm.cPi a2 b2
  · rw [hEq]; exact ⟨1, convTmWith_refl true 0 S [] Γ _ _⟩
  · obtain ⟨fla1, hfla1⟩ := codeBetaProjRed_inferCodeLvl (Γ := Γ) ha1
    obtain ⟨fla2, hfla2⟩ := codeBetaProjRed_inferCodeLvl (Γ := Γ) ha2
    obtain ⟨flb1, hflb1⟩ := codeBetaProjRed_inferCodeLvl (Γ := .snoc Γ (.el a1)) hb1
    obtain ⟨flb2, hflb2⟩ := codeBetaProjRed_inferCodeLvl (Γ := .snoc Γ (.el a2)) hb2
    obtain ⟨fa, hfa⟩ := codeBetaProjRed_convTm (Γ := Γ) ha1 ha2
    obtain ⟨fb, hfb⟩ := codeBetaProjRed_convTm (Γ := .snoc Γ (.el a1)) hb1 hb2
    let k := max (max (max fla1 fla2) (max flb1 flb2)) (max fa fb)
    refine ⟨k + 2, ?_⟩
    have hla1' : inferCodeLvl (k + 1) S [] Γ a1 = .ok (some l1) := hfla1 (k + 1) (by omega)
    have hla2' : inferCodeLvl (k + 1) S [] Γ a2 = .ok (some l1) := hfla2 (k + 1) (by omega)
    have hlb1' : inferCodeLvl (k + 1) S [] (.snoc Γ (.el a1)) b1 = .ok (some l2) := hflb1 (k + 1) (by omega)
    have hlb2' : inferCodeLvl (k + 1) S [] (.snoc Γ (.el a2)) b2 = .ok (some l2) := hflb2 (k + 1) (by omega)
    have hfa' : convTmWith true (k + 1) S [] Γ a1 a2 (.u l1) = .ok true := convTmWith_mono_ok (by omega) hfa
    have hfb' : convTmWith true (k + 1) S [] (.snoc Γ (.el a1)) b1 b2 (.u l2) = .ok true := convTmWith_mono_ok (by omega) hfb
    rw [convTm_cPi_step k S Γ a1 a2 b1 b2 (.lmax l1 l2) hEq]
    simp only [convTmCanonCore, hla1', hla2', hlb1', hlb2', CheckOutcome.bind,
      lvl_eqDec_refl, Bool.and_true, ↓reduceIte, convAnd, Steps.bind_outcome, Steps.after_outcome, Steps.done_outcome]
    rw [show convTmWith true (k + 1) S [] Γ a1 a2 (.u l1) = .ok true from hfa']
    rw [show convTmWith true (k + 1) S [] (.snoc Γ (.el a1)) b1 b2 (.u l2) = .ok true from hfb']
    rfl

private theorem groundCode_el_headTy {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l : Lvl} {a c : Tm d n} (h : CodeBetaProjRed S l a c) :
    ∃ (T : Ty d n) (fuel : Nat),
      (match c with
       | .cEmpty _ => T = .empty
       | .cUnit _ => T = .unit
       | .cBool _ => T = .bool
       | .cNat _ => T = .nat
       | .cU _ j => T = .u j
       | .cS1 _ => T = .s1
       | _ => False) ∧
      headTy fuel S [] Γ (.el a) = .ok T := by
  have hgc := codeBetaProjRed_target_ground h
  obtain ⟨f, hf⟩ := codeBetaProjRed_whnfTm (Γ := Γ) h
  cases hgc with
  | cEmpty =>
      refine ⟨.empty, f + 1, rfl, ?_⟩
      exact headTy_of_ok (by simp only [whnfTy, stepTy, hf, CheckOutcome.bind])
  | cUnit =>
      refine ⟨.unit, f + 1, rfl, ?_⟩
      exact headTy_of_ok (by simp only [whnfTy, stepTy, hf, CheckOutcome.bind])
  | cBool =>
      refine ⟨.bool, f + 1, rfl, ?_⟩
      exact headTy_of_ok (by simp only [whnfTy, stepTy, hf, CheckOutcome.bind])
  | cNat =>
      refine ⟨.nat, f + 1, rfl, ?_⟩
      exact headTy_of_ok (by simp only [whnfTy, stepTy, hf, CheckOutcome.bind])
  | cU j =>
      refine ⟨.u j, f + 1, rfl, ?_⟩
      exact headTy_of_ok (by simp only [whnfTy, stepTy, hf, CheckOutcome.bind])
  | cS1 =>
      refine ⟨.s1, f + 1, rfl, ?_⟩
      exact headTy_of_ok (by simp only [whnfTy, stepTy, hf, CheckOutcome.bind])

private theorem codeBetaProjRed_convTy_el {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l : Lvl} {a1 a2 c : Tm d n}
    (h1 : CodeBetaProjRed S l a1 c) (h2 : CodeBetaProjRed S l a2 c) :
    ∃ fuel, convTyWith true fuel S [] Γ (.el a1) (.el a2) = .ok true := by
  by_cases hEq : Ty.el a1 = Ty.el a2
  · rw [hEq]; exact ⟨1, convTyWith_refl true 0 S [] Γ _⟩
  · obtain ⟨k1, hk1⟩ := codeBetaProjRed_toN h1
    obtain ⟨k2, hk2⟩ := codeBetaProjRed_toN h2
    obtain ⟨_, _, h1'⟩ := codeRedN_stripLazyHead hk1
    obtain ⟨_, _, h2'⟩ := codeRedN_stripLazyHead hk2
    obtain ⟨T1, f1, hT1, hw1⟩ := groundCode_el_headTy (Γ := Γ) h1
    obtain ⟨T2, f2, hT2, hw2⟩ := groundCode_el_headTy (Γ := Γ) h2
    have hT : T1 = T2 := by
      have hgc := codeBetaProjRed_target_ground h1
      cases hgc <;> simp only at hT1 hT2 <;> rw [hT1, hT2]
    subst hT
    let f := max f1 f2
    refine ⟨f + 1, ?_⟩
    rw [convTyWith, convTyStep]
    simp only [hEq, ↓reduceIte, List.isEmpty_nil, convTyDirect, Steps.bind_outcome, Steps.done_outcome]
    by_cases hEq0 : stripLazyHead [] a1 = stripLazyHead [] a2
    · simp only [hEq0, ↓reduceIte]
    · have hsf : sameFastHead (stripLazyHead [] a1) (stripLazyHead [] a2) = false :=
        codeBetaProjRed_sameFastHead_false (codeRedN_ofN h1') (codeRedN_ofN h2') hEq0
      simp only [hEq0, hsf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, convTyDirectCore, Steps.after_outcome, Steps.done_outcome]
      rw [headTy_mono_ok (Nat.le_max_left f1 f2) hw1, headTy_mono_ok (Nat.le_max_right f1 f2) hw2]
      simp only [CheckOutcome.bind, ↓reduceIte]

private theorem convTy_el_cPi_step (k : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n)
    (a1 a2 : Tm d n) (b1 b2 : Tm d (n + 1))
    (hEq : Ty.el (.cPi a1 b1) ≠ Ty.el (.cPi a2 b2))
    (hEqTm : Tm.cPi a1 b1 ≠ Tm.cPi a2 b2) :
    convTyWith true (k + 3) S [] Γ (.el (.cPi a1 b1)) (.el (.cPi a2 b2)) =
      if Ty.pi (.el a1) (.el b1) = Ty.pi (.el a2) (.el b2) then .ok true
      else convAnd (convTyWith true (k + 2) S [] Γ (.el a1) (.el a2))
                   (fun _ => convTyWith true (k + 2) S [] (.snoc Γ (.el a1)) (.el b1) (.el b2)) := by
  rw [convTyWith, convTyStep]
  simp only [hEq, ↓reduceIte, List.isEmpty_nil, convTyDirect,
    stripLazyHead_cPi, hEqTm, sameFastHead_cPi, Bool.and_false, Bool.false_eq_true,
    convTyDirectCore, headTy_el_cPi, CheckOutcome.bind, Steps.after_outcome, Steps.done_outcome]

/-- **Declarative `D16` Completeness (`El (cPi ...)` type conversion, Issue #4):**
    Whenever two `cPi` codes have domains and codomains related by `CodeBetaProjRed`
    to common canonical codes, `convTy` accepts `El (cPi a1 b1) ≡ El (cPi a2 b2)` at
    some fuel. -/
theorem convTy_el_cPi_codeRed_complete {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {l1 l2 : Lvl} {a1 a2 cA : Tm d n} {b1 b2 cB : Tm d (n + 1)}
    (ha1 : CodeBetaProjRed S l1 a1 cA) (ha2 : CodeBetaProjRed S l1 a2 cA)
    (hb1 : CodeBetaProjRed S l2 b1 cB) (hb2 : CodeBetaProjRed S l2 b2 cB) :
    ∃ fuel, convTy fuel S [] Γ (.el (.cPi a1 b1)) (.el (.cPi a2 b2)) = .ok true := by
  suffices h : ∃ fuel, convTyWith true fuel S [] Γ (.el (.cPi a1 b1)) (.el (.cPi a2 b2)) = .ok true from
    let ⟨fuel, h⟩ := h
    ⟨fuel, (convTyWith_le_convTy fuel S _ _ _ _).ok_eq h⟩
  by_cases hEq : Ty.el (.cPi a1 b1) = Ty.el (.cPi a2 b2)
  · rw [hEq]; exact ⟨1, convTyWith_refl true 0 S [] Γ _⟩
  · have hEqTm : Tm.cPi a1 b1 ≠ Tm.cPi a2 b2 := fun h => hEq (congrArg Ty.el h)
    obtain ⟨fa, hfa⟩ := codeBetaProjRed_convTy_el (Γ := Γ) ha1 ha2
    obtain ⟨fb, hfb⟩ := codeBetaProjRed_convTy_el (Γ := .snoc Γ (.el a1)) hb1 hb2
    let k := max fa fb
    refine ⟨k + 3, ?_⟩
    rw [convTy_el_cPi_step k S Γ a1 a2 b1 b2 hEq hEqTm]
    by_cases hPi : Ty.pi (.el a1) (.el b1) = Ty.pi (.el a2) (.el b2)
    · simp [hPi]
    · simp only [hPi, ↓reduceIte, convAnd, Steps.bind_outcome, Steps.done_outcome]
      have hfa' : convTyWith true (k + 2) S [] Γ (.el a1) (.el a2) = .ok true :=
        convTyWith_mono_ok (by omega : fa ≤ k + 2) hfa
      have hfb' : convTyWith true (k + 2) S [] (.snoc Γ (.el a1)) (.el b1) (.el b2) = .ok true :=
        convTyWith_mono_ok (by omega : fb ≤ k + 2) hfb
      rw [hfa', hfb']
      rfl

end Feijoa.Kernel

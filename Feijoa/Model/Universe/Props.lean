import Feijoa.Model.Universe.SemTy

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ### Top-level `SemTyAt` Properties -/

theorem semTyAt_valid {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1 T2 R) : PerValid S R :=
  (semTyStep_core (semTyBelow_props S l) h).1

theorem semTyAt_unique_left {S : Sig} {l d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d}
    (h1 : SemTyAt S l T1 T2 R1) (h2 : SemTyAt S l T1 T3 R2) : R1 = R2 :=
  (semTyStep_core (semTyBelow_props S l) h1).2.1 h2

theorem semTyAt_unique_right {S : Sig} {l d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d}
    (h1 : SemTyAt S l T1 T2 R1) (h2 : SemTyAt S l T3 T2 R2) : R1 = R2 :=
  (semTyStep_core (semTyBelow_props S l) h1).2.2.1 h2

theorem semTyAt_unique_mid {S : Sig} {l d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d}
    (h1 : SemTyAt S l T1 T2 R1) (h2 : SemTyAt S l T2 T3 R2) : R1 = R2 :=
  (semTyStep_core (semTyBelow_props S l) h1).2.2.2.1 h2

theorem semTyAt_sym {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1 T2 R) : SemTyAt S l T2 T1 R :=
  (semTyStep_core (semTyBelow_props S l) h).2.2.2.2.1

theorem semTyAt_trans {S : Sig} {l d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d}
    (h1 : SemTyAt S l T1 T2 R1) (h2 : SemTyAt S l T2 T3 R2) : SemTyAt S l T1 T3 R1 :=
  (semTyStep_core (semTyBelow_props S l) h1).2.2.2.2.2 h2

theorem semTyAt_refl_left {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1 T2 R) : SemTyAt S l T1 T1 R :=
  semTyAt_trans h (semTyAt_sym h)

theorem semTyAt_refl_right {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l T1 T2 R) : SemTyAt S l T2 T2 R :=
  semTyAt_trans (semTyAt_sym h) h

theorem semTyAt_dsubst {S : Sig} {l k d : Nat} (σ : DSub k d)
    {T1 T2 : Ty d 0} {R : CubPer d} (h : SemTyAt S l T1 T2 R) :
    SemTyAt S l (T1.dsubst σ) (T2.dsubst σ) (R.res σ) :=
  semTyStep_dsubst (semTyBelow_props S l) σ h

theorem semTyAt_coh_exp {S : Sig} {l d : Nat} {T1 T2 T1' T2' : Ty d 0} {R' : CubPer d}
    (h' : SemTyAt S l T1' T2' R')
    (hexp : ∀ {k : Nat} (ψ : DSub k d), ∃ U1 U2 R1 R2,
      TySteps S (T1.dsubst ψ) U1 ∧ TySteps S (T2.dsubst ψ) U2 ∧
      SemTyAt S l U1 (T1'.dsubst ψ) R1 ∧ SemTyAt S l U2 (T2'.dsubst ψ) R2) :
    SemTyAt S l T1 T2 R' :=
  semTyStep_coh_exp (semTyBelow_props S l) h' hexp

theorem semTyAt_coh_exp_left {S : Sig} {l d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h2 : SemTyAt S l T2 T2 R)
    (hexp : ∀ {k : Nat} (ψ : DSub k d), ∃ U1 R1,
      TySteps S (T1.dsubst ψ) U1 ∧ SemTyAt S l U1 (T2.dsubst ψ) R1) :
    SemTyAt S l T1 T2 R := by
  refine semTyAt_coh_exp h2 (fun ψ => ?_)
  obtain ⟨U1, R1, hs1, h1⟩ := hexp ψ
  exact ⟨U1, T2.dsubst ψ, R1, R.res ψ, hs1, .refl, h1, semTyAt_dsubst ψ h2⟩

theorem perValid_univ {S : Sig} {j d : Nat} : PerValid S (UnivPer S j (d := d)) := by
  rw [← univPerBelow_eq_univPer (Nat.lt_succ_self j)]
  exact perValid_univBelow (semTyBelow_props S (j + 1)) j (Nat.lt_succ_self j)

/-- Level cumulativity: `SemTyAt S l1` embeds into `SemTyAt S l2` for `l1 ≤ l2`. -/
theorem semTyAt_mono {S : Sig} {l1 l2 : Nat} (hle : l1 ≤ l2) {d : Nat}
    {T1 T2 : Ty d 0} {R : CubPer d} (h : SemTyAt S l1 T1 T2 R) :
    SemTyAt S l2 T1 T2 R := by
  refine SemTyStep.ind (fun T1 T2 R => SemTyAt S l2 T1 T2 R)
    (fun h => .empty h) (fun h => .unit h) (fun h => .bool h) (fun h => .nat h)
    (fun {d'} T1 T2 j hj h => by
      have hj2 : j < l2 := Nat.lt_of_lt_of_le hj hle
      have heq : UnivPerBelow (SemTyBelow S l1) j hj (d := d') =
          UnivPerBelow (SemTyBelow S l2) j hj2 (d := d') := by
        rw [univPerBelow_eq_univPer hj, univPerBelow_eq_univPer hj2]
      rw [heq]; exact .u j hj2 h)
    (fun hs10 hs20 _ ihA0 _ ihB0 hBr => .sum hs10 hs20 ihA0 ihB0 fun ψ => by
      obtain ⟨_, _, _, _, hs1, hs2, _, ihA1, _, ihB1, _, ihA2, _, ihB2⟩ := hBr ψ
      exact .mk hs1 hs2 ihA1 ihB1 ihA2 ihB2)
    (fun hs10 hs20 _ ihA0 hB0 hBr =>
      .pi hs10 hs20 ihA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).2) fun ψ => by
        obtain ⟨_, _, _, _, hs1, hs2, _, ihA1, _, ihA2, hB1, hB2⟩ := hBr ψ
        exact .mk hs1 hs2 ihA1 ihA2
          (fun {_} τ {_} ha => (hB1 τ ha).2) (fun {_} τ {_} ha => (hB2 τ ha).2))
    (fun hs10 hs20 _ ihA0 hB0 hBr =>
      .sigma hs10 hs20 ihA0 (fun {_} ψ {_ _} ha => (hB0 ψ ha).2) fun ψ => by
        obtain ⟨_, _, _, _, hs1, hs2, _, ihA1, _, ihA2, hB1, hB2⟩ := hBr ψ
        exact .mk hs1 hs2 ihA1 ihA2
          (fun {_} τ {_} ha => (hB1 τ ha).2) (fun {_} τ {_} ha => (hB2 τ ha).2))
    (fun hs10 hs20 _ ihA0 ha00 hb00 ha10 hb10 hBr =>
      .pathP hs10 hs20 ihA0 ha00 hb00 ha10 hb10 fun ψ => by
        obtain ⟨_, _, _, _, _, _, hs1, hs2, _, ihA1, _, ihA2, ha0, hb0, ha1, hb1⟩ := hBr ψ
        exact .mk hs1 hs2 ihA1 ihA2 ha0 hb0 ha1 hb1)
    (fun hf hf10 hf20 hs10 hs20 hφ10 hφ20 hG0 _ ihB0 he0 hF hF1 hF2 hBody =>
      .glue hf hf10 hf20 hs10 hs20 hφ10 hφ20
        (fun ψ hψ => (hG0 ψ hψ).2) ihB0 he0
        (fun ψ hψ => (hF ψ hψ).2) (fun ψ hψ => (hF1 ψ hψ).2) (fun ψ hψ => (hF2 ψ hψ).2)
        fun ψ hψ => by
          obtain ⟨_, _, _, _, _, _, _, _, hf1, hf2, hs1, hs2, hφ1, hφ2,
            hG1, hG2, _, ihB1, _, ihB2, he⟩ := hBody ψ hψ
          exact .mk hf1 hf2 hs1 hs2 hφ1 hφ2
            (fun τ hτ => (hG1 τ hτ).2) (fun τ hτ => (hG2 τ hτ).2) ihB1 ihB2 he)
    (fun hs10 hs20 _ ihA0 hBr => .list hs10 hs20 ihA0 fun ψ => by
      obtain ⟨_, _, hs1, hs2, _, ihA1, _, ihA2⟩ := hBr ψ
      exact .mk hs1 hs2 ihA1 ihA2)
    (fun h => .s1 h)
    (fun hs10 hs20 _ ihA0 hBr => .susp hs10 hs20 ihA0 fun ψ => by
      obtain ⟨_, _, hs1, hs2, _, ihA1, _, ihA2⟩ := hBr ψ
      exact .mk hs1 hs2 ihA1 ihA2)
    (fun hs10 hs20 _ ihA0 hBr => .trunc hs10 hs20 ihA0 fun ψ => by
      obtain ⟨_, _, hs1, hs2, _, ihA1, _, ihA2⟩ := hBr ψ
      exact .mk hs1 hs2 ihA1 ihA2)
    (fun hs10 hs20 _ ihA0 ha00 hb00 ha10 hb10 hBr =>
      .id hs10 hs20 ihA0 ha00 hb00 ha10 hb10 fun ψ => by
        obtain ⟨_, _, _, _, _, _, hs1, hs2, _, ihA1, _, ihA2, ha0, hb0, ha1, hb1⟩ := hBr ψ
        exact .mk hs1 hs2 ihA1 ihA2 ha0 hb0 ha1 hb1)
    (fun hs10 hs20 _ ihA0 hR0 hBr =>
      .quot hs10 hs20 ihA0 (fun {_} ψ {_ _ _ _} ha0 ha1 => (hR0 ψ ha0 ha1).2) fun ψ => by
        obtain ⟨_, _, _, _, hs1, hs2, _, ihA1, _, ihA2, hR1, hR2⟩ := hBr ψ
        exact .mk hs1 hs2 ihA1 ihA2
          (fun {_} τ {_ _} ha0 ha1 => (hR1 τ ha0 ha1).2)
          (fun {_} τ {_ _} ha0 ha1 => (hR2 τ ha0 ha1).2))
    (fun hs10 hs20 _ ihA0 _ ihB0 _ ihC0 hf10 hf20 hg10 hg20 hBr =>
      .pushout hs10 hs20 ihA0 ihB0 ihC0 hf10 hf20 hg10 hg20 fun ψ => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hs1, hs2,
          _, ihA1, _, ihA2, _, ihB1, _, ihB2, _, ihC1, _, ihC2, hf1, hf2, hg1, hg2⟩ := hBr ψ
        exact .mk hs1 hs2 ihA1 ihA2 ihB1 ihB2 ihC1 ihC2 hf1 hf2 hg1 hg2)
    h

/-- Constructive PER extraction for a semantic type `A` at level `l` (no `Classical.choice`). -/
def ElPer (S : Sig) (l : Nat) {d : Nat} (A : Ty d 0) : CubPer d where
  rel {_} ψ t1 t2 := ∃ R : CubPer d, SemTyAt S l A A R ∧ R.rel ψ t1 t2

theorem elPer_eq {S : Sig} {l d : Nat} {A B : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l A B R) : ElPer S l A = R := by
  have hAA := semTyAt_refl_left h
  ext k ψ t1 t2
  exact ⟨fun ⟨R', hR', ht⟩ => by rw [semTyAt_unique_left hAA hR']; exact ht,
         fun ht => ⟨R, hAA, ht⟩⟩

theorem semTyAt_elPer {S : Sig} {l d : Nat} {A B : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l A B R) : SemTyAt S l A B (ElPer S l A) := by
  rwa [elPer_eq h]

theorem elPer_res {S : Sig} {l k d : Nat} (σ : DSub k d) {A : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l A A R) :
    (ElPer S l A).res σ = ElPer S l (A.dsubst σ) := by
  rw [elPer_eq h, elPer_eq (semTyAt_dsubst σ h)]

/-! ### Semantic Type Formation Rules (`SemTyAt`) -/

theorem semTyAt_empty {S : Sig} {l d : Nat} :
    SemTyAt S l (.empty : Ty d 0) .empty EmptyPer :=
  .empty fun _ => ⟨.refl, .refl⟩

theorem semTyAt_unit {S : Sig} {l d : Nat} :
    SemTyAt S l (.unit : Ty d 0) .unit (UnitPer S) :=
  .unit fun _ => ⟨.refl, .refl⟩

theorem semTyAt_bool {S : Sig} {l d : Nat} :
    SemTyAt S l (.bool : Ty d 0) .bool (BoolPer S) :=
  .bool fun _ => ⟨.refl, .refl⟩

theorem semTyAt_nat {S : Sig} {l d : Nat} :
    SemTyAt S l (.nat : Ty d 0) .nat (NatPer S) :=
  .nat fun _ => ⟨.refl, .refl⟩

theorem semTyAt_s1 {S : Sig} {l d : Nat} :
    SemTyAt S l (.s1 : Ty d 0) .s1 (S1Per S) :=
  .s1 fun _ => ⟨.refl, .refl⟩

theorem semTyAt_u_eq {S : Sig} {l d : Nat} {j1 j2 : Lvl}
    (heq : j1.eval0 = j2.eval0) (hj : j1.eval0 < l) :
    SemTyAt S l (.u j1 : Ty d 0) (.u j2) (UnivPer S j1.eval0) := by
  rw [← univPerBelow_eq_univPer hj]
  exact .u j1.eval0 hj fun _ => ⟨⟨j1, rfl, .refl⟩, ⟨j2, heq.symm, .refl⟩⟩

theorem semTyAt_u {S : Sig} {l d : Nat} {j : Lvl} (hj : j.eval0 < l) :
    SemTyAt S l (.u j : Ty d 0) (.u j) (UnivPer S j.eval0) :=
  semTyAt_u_eq rfl hj

theorem semTyAt_sum {S : Sig} {l d : Nat} {A1 A2 B1 B2 : Ty d 0} {RA RB : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) (hB : SemTyAt S l B1 B2 RB) :
    SemTyAt S l (.sum A1 B1) (.sum A2 B2) (SumPer S RA RB) :=
  .sum .refl .refl hA hB fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA)) (semTyAt_dsubst ψ (semTyAt_refl_left hB))
      (semTyAt_dsubst ψ (semTyAt_refl_right hA)) (semTyAt_dsubst ψ (semTyAt_refl_right hB))

theorem semTyAt_list {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) :
    SemTyAt S l (.list A1) (.list A2) (ListPer S RA) :=
  .list .refl .refl hA fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA))
      (semTyAt_dsubst ψ (semTyAt_refl_right hA))

theorem semTyAt_susp {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) :
    SemTyAt S l (.susp A1) (.susp A2) (SuspPer S RA) :=
  .susp .refl .refl hA fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA))
      (semTyAt_dsubst ψ (semTyAt_refl_right hA))

theorem semTyAt_trunc {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) :
    SemTyAt S l (.trunc A1) (.trunc A2) (TruncPer S RA) :=
  .trunc .refl .refl hA fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA))
      (semTyAt_dsubst ψ (semTyAt_refl_right hA))

theorem semTyAt_id {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {a0 a1 b0 b1 : Tm d 0}
    {RA : CubPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (h0 : RA.rel DSub.id a0 b0)
    (h1 : RA.rel DSub.id a1 b1) :
    SemTyAt S l (.id A1 a0 a1) (.id A2 b0 b1) (IdPer S RA a0 a1) := by
  have hAv := semTyAt_valid hA
  refine .id .refl .refl hA (hAv.refl_left h0) (hAv.sym h0) (hAv.refl_left h1) (hAv.sym h1) fun ψ => ?_
  have h0ψ : (RA.res ψ).rel DSub.id (a0.dsubst ψ) (b0.dsubst ψ) := by
    rw [CubPer.res_rel, DSub.id_comp]; exact hAv.res ψ h0
  have h1ψ : (RA.res ψ).rel DSub.id (a1.dsubst ψ) (b1.dsubst ψ) := by
    rw [CubPer.res_rel, DSub.id_comp]; exact hAv.res ψ h1
  have hAvψ := hAv.res_valid ψ
  exact .mk .refl .refl
    (semTyAt_dsubst ψ (semTyAt_refl_left hA))
    (semTyAt_dsubst ψ (semTyAt_refl_right hA))
    (hAvψ.refl_left h0ψ) (hAvψ.sym h0ψ) (hAvψ.refl_left h1ψ) (hAvψ.sym h1ψ)

theorem semTyAt_quot {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {R1 R2 : Ty d 2}
    {RA : CubPer d} {RR : RelPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (hR : ∀ {k : Nat} (ψ : DSub k d) {a01 a02 a11 a12 : Tm k 0},
      RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
      SemTyAt S l ((R1.dsubst ψ).tsubst2 a01 a11) ((R2.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11)) :
    SemTyAt S l (.quot A1 R1) (.quot A2 R2) (QuotPer S RA RR) :=
  .quot .refl .refl hA hR fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA)) (semTyAt_dsubst ψ (semTyAt_refl_right hA))
      (fun {_} τ {a0 a1} ha0 ha1 => by
        rw [CubPer.res_rel] at ha0 ha1
        simpa only [Ty.dsubst_comp, RelPer.res_at] using semTyAt_refl_left (hR (DSub.comp τ ψ) ha0 ha1))
      (fun {_} τ {a0 a1} ha0 ha1 => by
        rw [CubPer.res_rel] at ha0 ha1
        simpa only [Ty.dsubst_comp, RelPer.res_at] using semTyAt_refl_right (hR (DSub.comp τ ψ) ha0 ha1))

theorem semTyAt_pushout {S : Sig} {l d : Nat} {A1 A2 B1 B2 C1 C2 : Ty d 0}
    {f1 g1 f2 g2 : Tm d 0} {RA RB RC : CubPer d}
    (hA : SemTyAt S l A1 A2 RA) (hB : SemTyAt S l B1 B2 RB) (hC : SemTyAt S l C1 C2 RC)
    (hf : (ArrowPer RC RA).rel DSub.id f1 f2)
    (hg : (ArrowPer RC RB).rel DSub.id g1 g2) :
    SemTyAt S l (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2) (PushoutPer S RA RB RC f1 g1) := by
  have hAv := semTyAt_valid hA
  have hBv := semTyAt_valid hB
  have hCv := semTyAt_valid hC
  have hCA := perValid_arrow hCv hAv
  have hCB := perValid_arrow hCv hBv
  refine .pushout .refl .refl hA hB hC
    (hCA.refl_left hf) (hCA.sym hf) (hCB.refl_left hg) (hCB.sym hg) fun ψ => ?_
  have hfψ : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id (f1.dsubst ψ) (f2.dsubst ψ) := by
    rw [← arrowPer_res, CubPer.res_rel, DSub.id_comp]; exact hCA.res ψ hf
  have hgψ : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id (g1.dsubst ψ) (g2.dsubst ψ) := by
    rw [← arrowPer_res, CubPer.res_rel, DSub.id_comp]; exact hCB.res ψ hg
  have hCAψ := perValid_arrow (hCv.res_valid ψ) (hAv.res_valid ψ)
  have hCBψ := perValid_arrow (hCv.res_valid ψ) (hBv.res_valid ψ)
  exact .mk .refl .refl
    (semTyAt_dsubst ψ (semTyAt_refl_left hA)) (semTyAt_dsubst ψ (semTyAt_refl_right hA))
    (semTyAt_dsubst ψ (semTyAt_refl_left hB)) (semTyAt_dsubst ψ (semTyAt_refl_right hB))
    (semTyAt_dsubst ψ (semTyAt_refl_left hC)) (semTyAt_dsubst ψ (semTyAt_refl_right hC))
    (hCAψ.refl_left hfψ) (hCAψ.sym hfψ) (hCBψ.refl_left hgψ) (hCBψ.sym hgψ)

theorem semTyAt_pi {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (hB : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) :
    SemTyAt S l (.pi A1 B1) (.pi A2 B2) (PiPer RA RB) :=
  .pi .refl .refl hA hB fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA)) (semTyAt_dsubst ψ (semTyAt_refl_right hA))
      (fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_left (hB (DSub.comp τ ψ) ha))
      (fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_right (hB (DSub.comp τ ψ) ha))

theorem semTyAt_sigma {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1}
    {RA : CubPer d} {RB : FamPer d}
    (hA : SemTyAt S l A1 A2 RA)
    (hB : ∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
      SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) :
    SemTyAt S l (.sigma A1 B1) (.sigma A2 B2) (SigmaPer RA RB) :=
  .sigma .refl .refl hA hB fun ψ =>
    .mk .refl .refl
      (semTyAt_dsubst ψ (semTyAt_refl_left hA)) (semTyAt_dsubst ψ (semTyAt_refl_right hA))
      (fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_left (hB (DSub.comp τ ψ) ha))
      (fun {_} τ {a} ha => by
        rw [CubPer.res_rel] at ha
        simpa only [Ty.dsubst_comp, FamPer.res_at] using semTyAt_refl_right (hB (DSub.comp τ ψ) ha))

theorem semTyAt_pathP {S : Sig} {l d : Nat} {A1 A2 : Ty (d + 1) 0} {a0 a1 b0 b1 : Tm d 0}
    {RA : CubPer (d + 1)}
    (hA : SemTyAt S l A1 A2 RA)
    (h0 : RA.rel (DSub.single .zero) a0 b0)
    (h1 : RA.rel (DSub.single .one) a1 b1) :
    SemTyAt S l (.pathP A1 a0 a1) (.pathP A2 b0 b1) (PathPPer RA a0 a1) := by
  have hAv := semTyAt_valid hA
  refine .pathP .refl .refl hA (hAv.refl_left h0) (hAv.sym h0) (hAv.refl_left h1) (hAv.sym h1) fun ψ => ?_
  have hd0 : DSub.comp ψ (DSub.single .zero) = dsubExt ψ .zero := by
    have := dsubExt_comp ψ DSub.id .zero
    simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
  have hd1 : DSub.comp ψ (DSub.single .one) = dsubExt ψ .one := by
    have := dsubExt_comp ψ DSub.id .one
    simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
  have h0ψ : (RA.res (DSub.lift ψ)).rel (DSub.single .zero) (a0.dsubst ψ) (b0.dsubst ψ) := by
    rw [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
    have hr := hAv.res ψ h0; rwa [hd0] at hr
  have h1ψ : (RA.res (DSub.lift ψ)).rel (DSub.single .one) (a1.dsubst ψ) (b1.dsubst ψ) := by
    rw [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
    have hr := hAv.res ψ h1; rwa [hd1] at hr
  have hAvψ := hAv.res_valid (DSub.lift ψ)
  exact .mk .refl .refl
    (semTyAt_dsubst (DSub.lift ψ) (semTyAt_refl_left hA))
    (semTyAt_dsubst (DSub.lift ψ) (semTyAt_refl_right hA))
    (hAvψ.refl_left h0ψ) (hAvψ.sym h0ψ) (hAvψ.refl_left h1ψ) (hAvψ.sym h1ψ)

theorem semTyAt_glue_face {S : Sig} {l d : Nat} {φ : Cof d} {G B : Ty d 0} {e : Tm d 0}
    {RT : CubPer d} (hφ : CofSat DSub.id φ) (hG : SemTyAt S l G G RT) :
    SemTyAt S l (.glue φ G e B) G RT := by
  refine semTyAt_coh_exp_left hG fun ψ => ?_
  have hψ : CofSat ψ φ := by simpa only [DSub.comp_id] using cofSat_mono ψ DSub.id φ hφ
  have ht : cofEvalId (φ.dsubst ψ) = true := (cofEvalId_dsubst_iff ψ φ).mpr hψ
  exact ⟨G.dsubst ψ, RT.res ψ, TySteps.head (TyStep.glue_face _ _ _ _ ht) .refl, semTyAt_dsubst ψ hG⟩

theorem semTyAt_glue {S : Sig} {l d : Nat} {φ1 φ2 : Cof d} {G1 G2 B1 B2 : Ty d 0}
    {e1 e2 : Tm d 0} {RT RB : CubPer d}
    (hφ : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 ↔ CofSat ψ φ2)
    (hG : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 → SemTyAt S l (G1.dsubst ψ) (G2.dsubst ψ) (RT.res ψ))
    (hB : SemTyAt S l B1 B2 RB)
    (he : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ1 →
      (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e1.dsubst ψ) (e2.dsubst ψ)) :
    SemTyAt S l (.glue φ1 G1 e1 B1) (.glue φ2 G2 e2 B2) (GluePer φ1 e1 RT RB) := by
  have hBv := semTyAt_valid hB
  by_cases h0 : CofSat DSub.id φ1
  · have hEq : GluePer φ1 e1 RT RB = RT := by
      have h := gluePer_res_true (e := e1) (RT := RT) (RB := RB) h0
      rwa [CubPer.res_id, CubPer.res_id] at h
    rw [hEq]
    have hG0 : SemTyAt S l G1 G2 RT := by
      simpa only [Ty.dsubst_id, CubPer.res_id] using hG DSub.id h0
    refine semTyAt_coh_exp hG0 fun ψ => ?_
    have hψ : CofSat ψ φ1 := by simpa only [DSub.comp_id] using cofSat_mono ψ DSub.id φ1 h0
    have hψ2 := (hφ ψ).mp hψ
    have ht1 := (cofEvalId_dsubst_iff ψ φ1).mpr hψ
    have ht2 := (cofEvalId_dsubst_iff ψ φ2).mpr hψ2
    exact ⟨G1.dsubst ψ, G2.dsubst ψ, RT.res ψ, RT.res ψ,
      TySteps.head (TyStep.glue_face _ _ _ _ ht1) .refl,
      TySteps.head (TyStep.glue_face _ _ _ _ ht2) .refl,
      semTyAt_refl_left (hG ψ hψ), semTyAt_refl_right (hG ψ hψ)⟩
  · have hf0 : cofEvalId φ1 = false := (cofEvalId_false_iff _).mpr h0
    have hf02 : cofEvalId φ2 = false := (cofEvalId_false_iff _).mpr (fun h => h0 ((hφ DSub.id).mpr h))
    refine .glue hf0 hf0 hf02 .refl .refl (fun _ => Iff.rfl) (fun ψ => (hφ ψ).symm)
      hG hB (fun ψ hψ => by
        have hEv := perValid_equiv (semTyAt_valid (hG ψ hψ)) (hBv.res_valid ψ)
        exact ⟨hEv.refl_left (he ψ hψ), hEv.sym (he ψ hψ)⟩)
      (fun ψ hψ => semTyAt_coh_exp (hG ψ hψ) fun τ => by
        have hτφ1 := cofSat_mono τ ψ φ1 hψ
        have hτφ2 := (hφ _).mp hτφ1
        have ht1 := (cofEvalId_dsubst_iff (DSub.comp τ ψ) φ1).mpr hτφ1
        have ht2 := (cofEvalId_dsubst_iff (DSub.comp τ ψ) φ2).mpr hτφ2
        rw [← Cof.dsubst_comp] at ht1 ht2
        exact ⟨(G1.dsubst ψ).dsubst τ, (G2.dsubst ψ).dsubst τ,
          (RT.res ψ).res τ, (RT.res ψ).res τ,
          TySteps.head (TyStep.glue_face _ _ _ _ ht1) .refl,
          TySteps.head (TyStep.glue_face _ _ _ _ ht2) .refl,
          semTyAt_dsubst τ (semTyAt_refl_left (hG ψ hψ)),
          semTyAt_dsubst τ (semTyAt_refl_right (hG ψ hψ))⟩)
      (fun ψ hψ => semTyAt_glue_face ((cofSat_dsubst DSub.id ψ φ1).mpr (by simpa only [DSub.id_comp] using hψ))
        (semTyAt_refl_left (hG ψ hψ)))
      (fun ψ hψ => semTyAt_glue_face ((cofSat_dsubst DSub.id ψ φ2).mpr (by simpa only [DSub.id_comp] using (hφ ψ).mp hψ))
        (semTyAt_refl_right (hG ψ hψ)))
      (fun ψ hψ => ?_)
    have hψ2 : ¬ CofSat ψ φ2 := fun h => hψ ((hφ ψ).mpr h)
    have hf1 : cofEvalId (φ1.dsubst ψ) = false := (cofEvalId_dsubst_false_iff ψ φ1).mpr hψ
    have hf2 : cofEvalId (φ2.dsubst ψ) = false := (cofEvalId_dsubst_false_iff ψ φ2).mpr hψ2
    refine .mk hf1 hf2 .refl .refl (fun _ => Iff.rfl)
      (fun τ => by rw [cofSat_dsubst, cofSat_dsubst]; exact (hφ _).symm)
      (fun τ hτ => by
        rw [cofSat_dsubst] at hτ
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_refl_left (hG (DSub.comp τ ψ) hτ))
      (fun τ hτ => by
        rw [cofSat_dsubst] at hτ
        simpa only [Ty.dsubst_comp, CubPer.res_comp] using semTyAt_refl_right (hG (DSub.comp τ ψ) hτ))
      (semTyAt_dsubst ψ (semTyAt_refl_left hB)) (semTyAt_dsubst ψ (semTyAt_refl_right hB))
      (fun τ hτ => ?_)
    rw [cofSat_dsubst] at hτ
    have hEv := perValid_equiv (semTyAt_valid (hG (DSub.comp τ ψ) hτ)) (hBv.res_valid (DSub.comp τ ψ))
    have heτ := he (DSub.comp τ ψ) hτ
    rw [CubPer.res_comp, CubPer.res_comp, Tm.dsubst_comp, Tm.dsubst_comp]
    exact ⟨hEv.refl_left heτ, hEv.sym heτ⟩

/-! ## 7. Structural Type-Former Injectivity & Universe Disjointness -/

theorem semTyAt_sum_inj {S : Sig} {l d : Nat} {A1 B1 A2 B2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l (.sum A1 B1) (.sum A2 B2) R) :
    ∃ RA RB : CubPer d, SemTyAt S l A1 A2 RA ∧ SemTyAt S l B1 B2 RB ∧ R = SumPer S RA RB := by
  cases h with
  | sum hs10 hs20 hA0 hB0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_sum
    cases tySteps_nf_eq hs20 not_tyStep_sum
    exact ⟨_, _, hA0, hB0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_sum

theorem semTyAt_list_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l (.list A1) (.list A2) R) :
    ∃ RA : CubPer d, SemTyAt S l A1 A2 RA ∧ R = ListPer S RA := by
  cases h with
  | list hs10 hs20 hA0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_list
    cases tySteps_nf_eq hs20 not_tyStep_list
    exact ⟨_, hA0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_list

theorem semTyAt_susp_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l (.susp A1) (.susp A2) R) :
    ∃ RA : CubPer d, SemTyAt S l A1 A2 RA ∧ R = SuspPer S RA := by
  cases h with
  | susp hs10 hs20 hA0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_susp
    cases tySteps_nf_eq hs20 not_tyStep_susp
    exact ⟨_, hA0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_susp

theorem semTyAt_trunc_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {R : CubPer d}
    (h : SemTyAt S l (.trunc A1) (.trunc A2) R) :
    ∃ RA : CubPer d, SemTyAt S l A1 A2 RA ∧ R = TruncPer S RA := by
  cases h with
  | trunc hs10 hs20 hA0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_trunc
    cases tySteps_nf_eq hs20 not_tyStep_trunc
    exact ⟨_, hA0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_trunc

theorem semTyAt_id_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {a0 a1 b0 b1 : Tm d 0}
    {R : CubPer d} (h : SemTyAt S l (.id A1 a0 a1) (.id A2 b0 b1) R) :
    ∃ RA : CubPer d,
      SemTyAt S l A1 A2 RA ∧
      RA.rel DSub.id a0 b0 ∧
      RA.rel DSub.id a1 b1 ∧
      R = IdPer S RA a0 a1 := by
  cases h with
  | @id _ _ _ _ _ c0 c1 _ _ _ _ RA hs10 hs20 hA0 ha0 hb0 ha1 hb1 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_id
    cases tySteps_nf_eq hs20 not_tyStep_id
    have hAv := semTyAt_valid hA0
    exact ⟨RA, hA0, hAv.trans ha0 (hAv.sym hb0), hAv.trans ha1 (hAv.sym hb1),
      idPer_eq hAv (hAv.sym ha0) (hAv.sym ha1)⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_id

theorem semTyAt_quot_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {R1 R2 : Ty d 2} {R : CubPer d}
    (h : SemTyAt S l (.quot A1 R1) (.quot A2 R2) R) :
    ∃ (RA : CubPer d) (RR : RelPer d),
      SemTyAt S l A1 A2 RA ∧
      (∀ {k : Nat} (ψ : DSub k d) {a01 a02 a11 a12 : Tm k 0},
        RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
        SemTyAt S l ((R1.dsubst ψ).tsubst2 a01 a11) ((R2.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11)) ∧
      R = QuotPer S RA RR := by
  cases h with
  | quot hs10 hs20 hA0 hR0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_quot
    cases tySteps_nf_eq hs20 not_tyStep_quot
    exact ⟨_, _, hA0, hR0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_quot

theorem semTyAt_pushout_inj {S : Sig} {l d : Nat} {A1 A2 B1 B2 C1 C2 : Ty d 0}
    {f1 g1 f2 g2 : Tm d 0} {R : CubPer d}
    (h : SemTyAt S l (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2) R) :
    ∃ (RA RB RC : CubPer d),
      SemTyAt S l A1 A2 RA ∧ SemTyAt S l B1 B2 RB ∧ SemTyAt S l C1 C2 RC ∧
      (ArrowPer RC RA).rel DSub.id f1 f2 ∧
      (ArrowPer RC RB).rel DSub.id g1 g2 ∧
      R = PushoutPer S RA RB RC f1 g1 := by
  cases h with
  | @pushout _ _ _ _ _ _ _ _ _ f0 g0 _ _ _ _ RA RB RC hs10 hs20 hA0 hB0 hC0 hf1 hf2 hg1 hg2 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_pushout
    cases tySteps_nf_eq hs20 not_tyStep_pushout
    have hAv := semTyAt_valid hA0
    have hBv := semTyAt_valid hB0
    have hCv := semTyAt_valid hC0
    have hCA := perValid_arrow hCv hAv
    have hCB := perValid_arrow hCv hBv
    exact ⟨RA, RB, RC, hA0, hB0, hC0,
      hCA.trans hf1 (hCA.sym hf2), hCB.trans hg1 (hCB.sym hg2),
      pushoutPer_eq hAv hBv hCv (hCA.sym hf1) (hCB.sym hg1)⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_pushout

theorem semTyAt_pi_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1} {R : CubPer d}
    (h : SemTyAt S l (.pi A1 B1) (.pi A2 B2) R) :
    ∃ (RA : CubPer d) (RB : FamPer d),
      SemTyAt S l A1 A2 RA ∧
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) ∧
      R = PiPer RA RB := by
  cases h with
  | pi hs10 hs20 hA0 hB0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_pi
    cases tySteps_nf_eq hs20 not_tyStep_pi
    exact ⟨_, _, hA0, hB0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_pi

theorem semTyAt_sigma_inj {S : Sig} {l d : Nat} {A1 A2 : Ty d 0} {B1 B2 : Ty d 1} {R : CubPer d}
    (h : SemTyAt S l (.sigma A1 B1) (.sigma A2 B2) R) :
    ∃ (RA : CubPer d) (RB : FamPer d),
      SemTyAt S l A1 A2 RA ∧
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyAt S l ((B1.dsubst ψ).tsubst1 a1) ((B2.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) ∧
      R = SigmaPer RA RB := by
  cases h with
  | sigma hs10 hs20 hA0 hB0 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_sigma
    cases tySteps_nf_eq hs20 not_tyStep_sigma
    exact ⟨_, _, hA0, hB0, rfl⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_sigma

theorem semTyAt_pathP_inj {S : Sig} {l d : Nat} {A1 A2 : Ty (d + 1) 0} {a0 a1 b0 b1 : Tm d 0}
    {R : CubPer d} (h : SemTyAt S l (.pathP A1 a0 a1) (.pathP A2 b0 b1) R) :
    ∃ RA : CubPer (d + 1),
      SemTyAt S l A1 A2 RA ∧
      RA.rel (DSub.single .zero) a0 b0 ∧
      RA.rel (DSub.single .one) a1 b1 ∧
      R = PathPPer RA a0 a1 := by
  cases h with
  | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA hs10 hs20 hA0 ha0 hb0 ha1 hb1 _ =>
    cases tySteps_nf_eq hs10 not_tyStep_pathP
    cases tySteps_nf_eq hs20 not_tyStep_pathP
    have hAv := semTyAt_valid hA0
    exact ⟨RA, hA0, hAv.trans ha0 (hAv.sym hb0), hAv.trans ha1 (hAv.sym hb1),
      pathPPer_eq hAv (hAv.sym ha0) (hAv.sym ha1)⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_pathP

theorem semTyAt_u_inj {S : Sig} {l d : Nat} {j1 j2 : Lvl} {R : CubPer d}
    (h : SemTyAt S l (.u j1) (.u j2) R) :
    j1.eval0 = j2.eval0 ∧ j1.eval0 < l ∧ R = UnivPer S j1.eval0 := by
  cases h with
  | u j hj h =>
    obtain ⟨j1', hj1', h1⟩ := (h DSub.id).1
    obtain ⟨j2', hj2', h2⟩ := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    cases tySteps_nf_eq h1 not_tyStep_u
    cases tySteps_nf_eq h2 not_tyStep_u
    subst hj1'
    exact ⟨hj2'.symm, hj, univPerBelow_eq_univPer hj⟩
  | _ => sem_contra_l TySteps.refl not_tyStep_u

/-! ## 8. Semantic Type Formers for Equivalences (`hfiber`, `isContr`, `isEquivTy`, `equivTy`) -/

private theorem ty_tshift_dsubst_tsubst1 {k d : Nat} (ψ : DSub k d) (A : Ty d 0) (u : Tm k 0) :
    (A.tshift.dsubst ψ).tsubst1 u = A.dsubst ψ := by
  rw [Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift, Ty.tsubst1_tshift]

private theorem tm_tshift_dsubst_tsubst1 {k d : Nat} (ψ : DSub k d) (t : Tm d 0) (u : Tm k 0) :
    (t.tshift.dsubst ψ).tsubst1 u = t.dsubst ψ := by
  rw [Tm.tshift, Tm.dsubst_tren_comm, ← Tm.tshift, Tm.tsubst1_tshift]

private theorem tsub_dshift_lift {d m n : Nat} (γ : TSub d m n) :
    TSub.dshift (TSub.lift γ) = TSub.lift (TSub.dshift γ) := by
  funext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rfl
  · simp only [TSub.dshift, TSub.dsubst, TSub.lift, Fin.cases_succ, Tm.dsubst_tren_comm]

private theorem ty_dshift_tshift_tsubst1 {k d : Nat} (ψ : DSub k d) (A : Ty d 0) (u : Tm k 0) :
    (A.dshift.tshift.dsubst (DSub.lift ψ)).tsubst (TSub.dshift (TSub.single u)) = (A.dsubst ψ).dshift := by
  rw [Ty.tshift, Ty.dsubst_tren_comm, Ty.tsubst_tren]
  have h0 : (fun x : Fin 0 => TSub.dshift (TSub.single u) (TRen.shift x)) = TSub.id := by
    funext x; exact Fin.elim0 x
  rw [h0, Ty.tsubst_id, ← Ty.dshift_dsubst]

theorem semTyAt_hfiber {S : Sig} {l d : Nat} {T1 T2 B1 B2 : Ty d 0} {fn1 fn2 b1 b2 : Tm d 0}
    {RT RB : CubPer d}
    (hT : SemTyAt S l T1 T2 RT) (hB : SemTyAt S l B1 B2 RB)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2)
    (hb : RB.rel DSub.id b1 b2) :
    SemTyAt S l (hfiber T1 B1 fn1 b1) (hfiber T2 B2 fn2 b2) (HfiberPer RT RB fn1 b1) := by
  have hBv := semTyAt_valid hB
  refine semTyAt_sigma hT (fun {k} ψ {a1 a2} ha => ?_)
  have hAt : (FamPer.mk fun {_} ψ x t1 t2 =>
        (PathPPer (RB.res ψ).dshift (.app (fn1.dsubst ψ) x) (b1.dsubst ψ)).rel DSub.id t1 t2).at ψ a1 =
      PathPPer (RB.res ψ).dshift (.app (fn1.dsubst ψ) a1) (b1.dsubst ψ) := by
    ext m τ p1 p2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id, Tm.dsubst]
  rw [hAt]
  have hsub : ∀ (B : Ty d 0) (fn b : Tm d 0) (a : Tm k 0),
      ((Ty.pathP B.dshift.tshift (.app fn.tshift (.var 0)) b.tshift).dsubst ψ).tsubst1 a =
      .pathP (B.dsubst ψ).dshift (.app (fn.dsubst ψ) a) (b.dsubst ψ) := by
    intro B fn b a
    simp only [Ty.dsubst, Tm.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [ty_dshift_tshift_tsubst1, ← Tm.tsubst1, ← Tm.tsubst1,
      tm_tshift_dsubst_tsubst1, tm_tshift_dsubst_tsubst1]
  rw [hsub B1 fn1 b1 a1, hsub B2 fn2 b2 a2]
  have happ : RB.rel ψ (.app (fn1.dsubst ψ) a1) (.app (fn2.dsubst ψ) a2) := by
    have h := hfn ψ a1 a2 (by rwa [DSub.comp_id])
    rwa [DSub.comp_id] at h
  have hbψ : RB.rel ψ (b1.dsubst ψ) (b2.dsubst ψ) := by
    simpa only [DSub.comp_id] using hBv.res ψ hb
  exact semTyAt_pathP (semTyAt_dsubst DSub.shift (semTyAt_dsubst ψ hB))
    (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using happ)
    (by simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hbψ)

theorem semTyAt_isContr {S : Sig} {l d : Nat} {C1 C2 : Ty d 0} {RC : CubPer d}
    (hC : SemTyAt S l C1 C2 RC) :
    SemTyAt S l (isContr C1) (isContr C2) (IsContrPer RC) := by
  have hCv := semTyAt_valid hC
  refine semTyAt_sigma hC (fun {k} ψ {c1 c2} hc => ?_)
  have hAt : (FamPer.mk fun {_} ψ c t1 t2 =>
        (PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
          (PathPPer ((RC.res ψ).res τ).dshift (c.dsubst τ) x).rel DSub.id u1 u2⟩).rel DSub.id t1 t2).at ψ c1 =
      PiPer (RC.res ψ) ⟨fun {_} τ x u1 u2 =>
        (PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x).rel DSub.id u1 u2⟩ := by
    ext m τ f1 f2
    simp only [FamPer.at_rel, PiPer, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
  rw [hAt]
  have hsub : ∀ (C : Ty d 0) (c : Tm k 0),
      ((Ty.pi C.tshift (.pathP C.dshift.tshift.tshift (.var 1) (.var 0))).dsubst ψ).tsubst1 c =
      .pi (C.dsubst ψ) (.pathP (C.dsubst ψ).dshift.tshift c.tshift (.var 0)) := by
    intro C c
    simp only [Ty.dsubst, Tm.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst]
    congr 1
    · rw [← Ty.tsubst1, ty_tshift_dsubst_tsubst1]
    · congr 1
      rw [tsub_dshift_lift, Ty.tshift, Ty.dsubst_tren_comm, ← Ty.tshift,
        ← Ty.tshift_tsubst, ty_dshift_tshift_tsubst1]
  rw [hsub C1 c1, hsub C2 c2]
  refine semTyAt_pi (semTyAt_dsubst ψ hC) (fun {m} τ {x1 x2} hx => ?_)
  have hAtP : (FamPer.mk fun {_} τ x u1 u2 =>
        (PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x).rel DSub.id u1 u2).at τ x1 =
      PathPPer ((RC.res ψ).res τ).dshift (c1.dsubst τ) x1 := by
    ext p ρ u1 u2
    simp only [FamPer.at_rel, PathPPer, CubPer.res_rel, DSub.comp_assoc, dsubExt_shift,
      Tm.dsubst_comp, DSub.comp_id, DSub.id_comp, Tm.dsubst_id]
  rw [hAtP]
  have hsubP : ∀ (C : Ty k 0) (c : Tm k 0) (x : Tm m 0),
      ((Ty.pathP C.dshift.tshift c.tshift (.var 0)).dsubst τ).tsubst1 x =
      .pathP (C.dsubst τ).dshift (c.dsubst τ) x := by
    intro C c x
    simp only [Ty.dsubst, Tm.dsubst, Ty.tsubst1, Ty.tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [ty_dshift_tshift_tsubst1, ← Tm.tsubst1, tm_tshift_dsubst_tsubst1]
  rw [hsubP (C1.dsubst ψ) c1 x1, hsubP (C2.dsubst ψ) c2 x2]
  have hcτ : ((RC.res ψ).res τ).dshift.rel (DSub.single .zero) (c1.dsubst τ) (c2.dsubst τ) := by
    simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hCv.res τ hc
  have hxτ : ((RC.res ψ).res τ).dshift.rel (DSub.single .one) x1 x2 := by
    simpa only [CubPer.res_rel, DSub.single_shift, DSub.id_comp] using hx
  exact semTyAt_pathP (semTyAt_dsubst DSub.shift (semTyAt_dsubst τ (semTyAt_dsubst ψ hC))) hcτ hxτ

theorem semTyAt_isEquivTy {S : Sig} {l d : Nat} {T1 T2 B1 B2 : Ty d 0} {fn1 fn2 : Tm d 0}
    {RT RB : CubPer d}
    (hT : SemTyAt S l T1 T2 RT) (hB : SemTyAt S l B1 B2 RB)
    (hfn : (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩).rel DSub.id fn1 fn2) :
    SemTyAt S l (isEquivTy T1 B1 fn1) (isEquivTy T2 B2 fn2) (IsEquivPer RT RB fn1) := by
  refine semTyAt_pi hB (fun {k} ψ {b1 b2} hb => ?_)
  have hAt : (FamPer.mk fun {_} ψ b t1 t2 =>
        (IsContrPer (HfiberPer (RT.res ψ) (RB.res ψ) (fn1.dsubst ψ) b)).rel DSub.id t1 t2).at ψ b1 =
      IsContrPer (HfiberPer (RT.res ψ) (RB.res ψ) (fn1.dsubst ψ) b1) := by
    ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isContrPer_res, hfiberPer_res,
      CubPer.res_comp, CubPer.res_comp, Tm.dsubst_comp]
  rw [hAt]
  have hsub : ∀ (T B : Ty d 0) (fn : Tm d 0) (b : Tm k 0),
      ((isContr (hfiber T.tshift B.tshift fn.tshift (.var 0))).dsubst ψ).tsubst1 b =
      isContr (hfiber (T.dsubst ψ) (B.dsubst ψ) (fn.dsubst ψ) b) := by
    intro T B fn b
    simp only [isContr_dsubst, hfiber_dsubst, Tm.dsubst,
      Ty.tsubst1, isContr_tsubst, hfiber_tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [← Ty.tsubst1, ← Ty.tsubst1, ← Tm.tsubst1,
      ty_tshift_dsubst_tsubst1, ty_tshift_dsubst_tsubst1, tm_tshift_dsubst_tsubst1]
  rw [hsub T1 B1 fn1 b1, hsub T2 B2 fn2 b2]
  refine semTyAt_isContr (semTyAt_hfiber (semTyAt_dsubst ψ hT) (semTyAt_dsubst ψ hB) ?_ ?_)
  · intro m τ a1 a2 ha
    have h := hfn (DSub.comp τ ψ) a1 a2 (by
      simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc] using ha)
    simpa only [CubPer.res_rel, DSub.comp_id, DSub.comp_assoc, Tm.dsubst_comp] using h
  · simpa only [CubPer.res_rel, DSub.id_comp] using hb

theorem semTyAt_equivTy {S : Sig} {l d : Nat} {T1 T2 B1 B2 : Ty d 0} {RT RB : CubPer d}
    (hT : SemTyAt S l T1 T2 RT) (hB : SemTyAt S l B1 B2 RB) :
    SemTyAt S l (equivTy T1 B1) (equivTy T2 B2) (EquivPer RT RB) := by
  have hPi : SemTyAt S l (.pi T1 B1.tshift) (.pi T2 B2.tshift)
      (PiPer RT ⟨fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2⟩) := by
    refine semTyAt_pi hT (fun {k} ψ {a1 a2} _ => ?_)
    have hAt : (FamPer.mk fun {_} ψ _ t1 t2 => RB.rel ψ t1 t2).at ψ a1 = RB.res ψ := by
      ext m τ u1 u2; rfl
    rw [hAt, ty_tshift_dsubst_tsubst1, ty_tshift_dsubst_tsubst1]
    exact semTyAt_dsubst ψ hB
  refine semTyAt_sigma hPi (fun {k} ψ {f1 f2} hf => ?_)
  have hAt : (FamPer.mk fun {_} ψ fn t1 t2 =>
        (IsEquivPer (RT.res ψ) (RB.res ψ) fn).rel DSub.id t1 t2).at ψ f1 =
      IsEquivPer (RT.res ψ) (RB.res ψ) f1 := by
    ext m τ u1 u2
    rw [FamPer.at_rel, ← CubPer.res_rel_id, isEquivPer_res, CubPer.res_comp, CubPer.res_comp]
  rw [hAt]
  have hsub : ∀ (T B : Ty d 0) (f : Tm k 0),
      ((isEquivTy T.tshift B.tshift (.var 0)).dsubst ψ).tsubst1 f =
      isEquivTy (T.dsubst ψ) (B.dsubst ψ) f := by
    intro T B f
    simp only [isEquivTy_dsubst, Tm.dsubst,
      Ty.tsubst1, isEquivTy_tsubst, Tm.tsubst, TSub.single, Fin.cases_zero]
    rw [← Ty.tsubst1, ← Ty.tsubst1, ty_tshift_dsubst_tsubst1, ty_tshift_dsubst_tsubst1]
  rw [hsub T1 B1 f1, hsub T2 B2 f2]
  refine semTyAt_isEquivTy (semTyAt_dsubst ψ hT) (semTyAt_dsubst ψ hB) ?_
  intro m τ a1 a2 ha
  have h := hf τ a1 a2 (by simpa only [CubPer.res_rel, DSub.comp_id] using ha)
  simpa only [CubPer.res_rel, DSub.comp_id] using h

end Feijoa.Model

import Feijoa.Kernel.Conv.RenameTm
import Feijoa.Kernel.Conv.Stored
import Feijoa.Syntax.Uses

/-!
# Leaving out variables that a question doesn't read (`Feijoa.Kernel.Conv.Trim`)

`Question.trim` leaves out the variables that a question doesn't read. This changes no answer (`Question.trim_direct`),
because the old question is the new one with its variables renamed (`conv_tren`).
-/

namespace Feijoa.Kernel
open Feijoa.Syntax

variable {d n : Nat}

/-- `ρ` leads back to the old variables from those that `T` keeps, and `T` keeps all that have a bit in `b`. -/
private structure Keeps (Γ : Ctx d n) (b : Nat) (T : Trimmed d) (ρ : TRen n T.vars) : Prop where
  renames : Renames ρ Γ T.ctx
  bits : ∀ x : Nat, x < n → b.testBit x = true → T.bits.testBit x = true
  back : ∀ x : Fin n, T.bits.testBit x = true → ∃ h : rank T.bits x < T.vars, ρ ⟨_, h⟩ = x

private theorem Keeps.agree {Γ : Ctx d n} {b : Nat} {T : Trimmed d} {ρ : TRen n T.vars} (h : Keeps Γ b T ρ) {c : Nat}
    (hc : ∀ x, c.testBit x = true → b.testBit x = true) :
    TSub.Agree (fun x => ((TSub.pick T.bits T.vars : TSub d T.vars n) x).tren ρ) (fun x => .var x) 0 n c := by
  intro x hx
  have ⟨h1, h2⟩ := h.back x (h.bits x x.isLt (hc _ (hx (Nat.zero_le _) (by omega))))
  simp only [TSub.pick, dite_eq_left h1, Tm.tren, h2]

private theorem Keeps.ty {Γ : Ctx d n} {b : Nat} {T : Trimmed d} {ρ : TRen n T.vars} (h : Keeps Γ b T ρ) (A : Ty d n)
    (hA : ∀ x, (A.used 0 n).testBit x = true → b.testBit x = true) : A = (A.tsubstFast (.pick T.bits)).tren ρ := by
  rw [Ty.tsubstFast_eq, FastTSub.toTSub, Ty.tren_tsubst, Ty.tsubst_congr_used A 0 n (h.agree hA)]
  exact A.tsubst_id.symm

private theorem Keeps.tm {Γ : Ctx d n} {b : Nat} {T : Trimmed d} {ρ : TRen n T.vars} (h : Keeps Γ b T ρ) (t : Tm d n)
    (ht : ∀ x, (t.used 0 n).testBit x = true → b.testBit x = true) : t = (t.tsubstFast (.pick T.bits)).tren ρ := by
  rw [Tm.tsubstFast_eq, FastTSub.toTSub, Tm.tren_tsubst, Tm.tsubst_congr_used t 0 n (h.agree ht)]
  exact t.tsubst_id.symm

private theorem Renames.skip {m : Nat} {ρ : TRen n m} {Γ : Ctx d n} {Δ : Ctx d m} (h : Renames ρ Γ Δ) (A : Ty d n) :
    Renames (fun x => (ρ x).succ) (Γ.snoc A) Δ where
  back := by
    have ⟨β, hβ⟩ := h.back
    exact ⟨Fin.cases (motive := fun _ => Option (Fin _)) none β, hβ⟩
  types x := by
    show (Γ.lookup (ρ x)).tshift = _
    rw [h.types, Ty.tshift, Ty.tren_comp]; rfl

private theorem trim_keeps : ∀ {n : Nat} (Γ : Ctx d n) (σ b : Nat) {T : Trimmed d}, Γ.trim σ b = some T →
    ∃ ρ, Keeps Γ b T ρ
  | _, .nil, _, _, _, e => by
      cases e
      exact ⟨fun x => x, ⟨⟨some, fun _ => rfl⟩, fun x => x.elim0⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun x => x.elim0⟩
  | n + 1, .snoc Γ A, σ, b, T, e => by
      unfold Ctx.trim at e
      split at e
      · rename_i hb
        split at e <;> cases e
        rename_i T e
        have ⟨ρ, h⟩ := trim_keeps Γ _ _ e
        refine ⟨_, Renames.skip h.renames A, fun x hx hx' => ?_, Fin.cases (fun h0 => ?_) fun x hx => ?_⟩
        · cases x with
          | zero => rw [Nat.testBit_zero, hb] at hx'; cases hx'
          | succ x =>
              rw [Nat.testBit_succ] at hx' ⊢
              rw [Nat.mul_div_cancel_left _ Nat.two_pos]
              exact h.bits x (Nat.lt_of_succ_lt_succ hx) hx'
        · rw [Fin.val_zero, Nat.testBit_zero, Nat.mul_mod_right] at h0; cases h0
        · rw [Fin.val_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ Nat.two_pos] at hx
          have e : rank (2 * T.bits) x.succ = rank T.bits x := by
            show rank (2 * T.bits / 2) x + 2 * T.bits % 2 = _
            rw [Nat.mul_div_cancel_left _ Nat.two_pos, Nat.mul_mod_right, Nat.add_zero]
          have ⟨h1, h2⟩ := h.back x hx
          exact ⟨e ▸ h1, by simp only [e, h2]⟩
      · rename_i hb
        dsimp only at e
        split at e
        · cases e
        split at e <;> cases e
        rename_i T e
        have ⟨ρ, h⟩ := trim_keeps Γ _ _ e
        have half : (2 * T.bits + 1) / 2 = T.bits := by omega
        refine ⟨TRen.lift ρ, ?_, fun x hx hx' => ?_, Fin.cases (fun h0 => ⟨Nat.succ_pos _, rfl⟩) fun x hx => ?_⟩
        · have hA := h.ty A fun x hx => by rw [Nat.testBit_or, hx, Bool.or_true]
          have h := h.renames.snoc (A.tsubstFast (.pick T.bits))
          rw [← hA] at h
          exact h
        · cases x with
          | zero => rw [Nat.testBit_zero, Nat.mul_add_mod]; rfl
          | succ x =>
              rw [Nat.testBit_succ] at hx' ⊢
              rw [half]
              exact h.bits x (Nat.lt_of_succ_lt_succ hx) (by rw [Nat.testBit_or, hx', Bool.true_or])
        · rw [Fin.val_succ, Nat.testBit_succ, half] at hx
          have e : rank (2 * T.bits + 1) x.succ = rank T.bits x + 1 := by
            show rank ((2 * T.bits + 1) / 2) x + (2 * T.bits + 1) % 2 = _
            rw [half, Nat.mul_add_mod]
          have ⟨h1, h2⟩ := h.back x hx
          refine ⟨e ▸ Nat.succ_lt_succ h1, ?_⟩
          simp only [e]
          exact congrArg Fin.succ h2

private theorem ty_trim {fast : Bool} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {q' : Question} {k : Nat}
    (e : (Question.ty fast Φ Γ A B).trim k = some q') : ∃ (T : Trimmed d) (ρ : TRen n T.vars), Renames ρ Γ T.ctx ∧
      A = (A.tsubstFast (.pick T.bits)).tren ρ ∧ B = (B.tsubstFast (.pick T.bits)).tren ρ ∧
      q' = .ty fast Φ T.ctx (A.tsubstFast (.pick T.bits)) (B.tsubstFast (.pick T.bits)) := by
  unfold Question.trim at e
  dsimp only at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i T e'
  rw [Ctx.trimFast_eq] at e'
  cases e
  have ⟨ρ, h⟩ := trim_keeps Γ _ _ e'
  exact ⟨T, ρ, h.renames, h.ty A fun x hx => by rw [Nat.testBit_or, hx, Bool.true_or],
    h.ty B fun x hx => by rw [Nat.testBit_or, hx, Bool.or_true], rfl⟩

private theorem tm_trim {fast : Bool} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} {q' : Question} {k : Nat}
    (e : (Question.tm fast Φ Γ t u A).trim k = some q') : ∃ (T : Trimmed d) (ρ : TRen n T.vars), Renames ρ Γ T.ctx ∧
      t = (t.tsubstFast (.pick T.bits)).tren ρ ∧ u = (u.tsubstFast (.pick T.bits)).tren ρ ∧
      A = (A.tsubstFast (.pick T.bits)).tren ρ ∧
      q' = .tm fast Φ T.ctx (t.tsubstFast (.pick T.bits)) (u.tsubstFast (.pick T.bits)) (A.tsubstFast (.pick T.bits)) := by
  unfold Question.trim at e
  dsimp only at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i T e'
  rw [Ctx.trimFast_eq] at e'
  cases e
  have ⟨ρ, h⟩ := trim_keeps Γ _ _ e'
  exact ⟨T, ρ, h.renames, h.tm t fun x hx => by rw [Nat.testBit_or, Nat.testBit_or, hx, Bool.true_or, Bool.true_or],
    h.tm u fun x hx => by rw [Nat.testBit_or, Nat.testBit_or, hx, Bool.or_true, Bool.true_or],
    h.ty A fun x hx => by rw [Nat.testBit_or, hx, Bool.or_true], rfl⟩

private theorem neut_trim {fast : Bool} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {q' : Question} {k : Nat}
    (e : (Question.neut fast Φ Γ t u).trim k = some q') : q' = .neut fast Φ Γ t u := by
  unfold Question.trim at e
  dsimp only at e
  split at e <;> cases e
  rfl

variable [cmp : GlueCmp]

/-- **Leaving out variables that a question doesn't read changes no answer.** -/
theorem Question.trim_direct (hc : cmp.head = .terms) (fuel : Nat) (S : Sig) {k : Nat} {q q' : Question}
    (e : q.trim k = some q') : q.direct fuel S = q.trim_answer e ▸ q'.direct fuel S := by
  cases q with
  | neut fast Φ Γ t u => cases neut_trim e; rfl
  | ty fast Φ Γ A B =>
      obtain ⟨T, ρ, h, hA, hB, rfl⟩ := ty_trim e
      exact (conv_tren hc S fuel fast).ty h Φ hA hB
  | tm fast Φ Γ t u A =>
      obtain ⟨T, ρ, h, ht, hu, hA, rfl⟩ := tm_trim e
      exact (conv_tren hc S fuel fast).tm h Φ ht hu hA

end Feijoa.Kernel

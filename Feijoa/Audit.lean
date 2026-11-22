import Feijoa

/-!
# Feijoa Headline Theorem & Axiom Audit (`Feijoa.Audit`)

This module pins the **exact Lean type signatures** of every headline theorem
claimed in `docs/capability-map.md`, and prints their Lean axiom dependencies
via `#print axioms` for mechanical inspection by `scripts/verify.sh`.

- Any accidental weakening of a theorem statement fails elaboration here.
- `scripts/verify.sh` mechanically enforces:
  1. Zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` everywhere.
  2. Strictly `[propext, Quot.sound]` (zero `Classical.choice`) on every
     theorem in the constructive core (`Syntax`, `Rules`, `Kernel`, `F1 Model`,
     `Frontend` token/char core, `Extract` `CoreIR` & codecs).
  3. Any `Classical.choice` from Lean `4.36.0` UTF-8 `String` I/O boundaries
     (`ADR-05`) is isolated to explicitly audited boundary theorems.
-/

namespace Feijoa.Audit

/-! ## Fragment `F0` (Boolean Path Prototype — Baseline) -/

example :
    ∀ {p d k : Nat} (e : Feijoa.Cubical.Expr p d) (dims : Fin d → Feijoa.Cubical.Dim k)
      (input : Bool) (paths : Fin p → Feijoa.Cubical.Dim k → Bool),
      (e.reduce dims).eval input paths =
        e.interpret ⟨id, fun t y n => if t then y else n⟩ input paths dims :=
  @Feijoa.Cubical.Expr.reduce_correct

example :
    ∀ (checked : Feijoa.Cubical.Checked) (b : Bool),
      checked.program.evalLine b .zero = checked.program.left.evalClosed b ∧
      checked.program.evalLine b .one = checked.program.right.evalClosed b :=
  @Feijoa.Cubical.Checked.endpoints_correct

example :
    ∀ (checked : Feijoa.Cubical.Checked) (input : Bool),
      checked.extract.run input = checked.eval input :=
  @Feijoa.Cubical.Checked.extract_correct

#print axioms Feijoa.Cubical.Expr.reduce_correct
#print axioms Feijoa.Cubical.Checked.endpoints_correct
#print axioms Feijoa.Cubical.Checked.extract_correct

/-! ## Fragment `F1` — Layer 1: Dual-Scope Syntax & Substitution Algebra -/

example :
    ∀ {k d m n : Nat} (σ : Feijoa.Syntax.DSub k d) (γ : Feijoa.Syntax.TSub d m n)
      (t : Feijoa.Syntax.Tm d n),
      (t.tsubst γ).dsubst σ = (t.dsubst σ).tsubst (Feijoa.Syntax.TSub.dsubst σ γ) :=
  @Feijoa.Syntax.Tm.tsubst_dsubst_comm

example :
    ∀ {d p m n : Nat} (δ : Feijoa.Syntax.TSub d p m) (γ : Feijoa.Syntax.TSub d m n)
      (t : Feijoa.Syntax.Tm d n),
      (t.tsubst γ).tsubst δ = t.tsubst (Feijoa.Syntax.TSub.comp δ γ) :=
  @Feijoa.Syntax.Tm.tsubst_comp

#print axioms Feijoa.Syntax.Ty.dsubst_id
#print axioms Feijoa.Syntax.Ty.dsubst_comp
#print axioms Feijoa.Syntax.Tm.tsubst_id
#print axioms Feijoa.Syntax.Tm.tsubst_dsubst_comm
#print axioms Feijoa.Syntax.Tm.tsubst_comp

/-! ## Fragment `F1` — Layer 2: Declarative Rules & Structural Stability -/

example :
    ∀ {S S' : Feijoa.Syntax.Sig} (_ : Feijoa.Rules.SigPrefix S S')
      {d n : Nat} {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Γ t A → Feijoa.Rules.HasType S' Γ t A :=
  @Feijoa.Rules.HasType.sigWeaken

example :
    ∀ {S : Feijoa.Syntax.Sig} {k d n : Nat} (σ : Feijoa.Syntax.DSub k d)
      {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Γ t A →
      Feijoa.Rules.HasType S (Γ.dsubst σ) (t.dsubst σ) (A.dsubst σ) :=
  @Feijoa.Rules.HasType.dsubst

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Γ : Feijoa.Syntax.Ctx d n}
      {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Γ t A →
      ∀ {m : Nat} {Δ : Feijoa.Syntax.Ctx d m} {γ : Feijoa.Syntax.TSub d m n},
        Feijoa.Rules.CtxWf S Δ → Feijoa.Rules.SubValid S Δ Γ γ →
        Feijoa.Rules.HasType S Δ (t.tsubst γ) (A.tsubst γ) :=
  @Feijoa.Rules.HasType.tsubst

#print axioms Feijoa.Rules.HasType.sigWeaken
#print axioms Feijoa.Rules.HasType.dsubst
#print axioms Feijoa.Rules.HasType.tren
#print axioms Feijoa.Rules.HasType.tsubst

end Feijoa.Audit

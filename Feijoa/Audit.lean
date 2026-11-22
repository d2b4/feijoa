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

end Feijoa.Audit

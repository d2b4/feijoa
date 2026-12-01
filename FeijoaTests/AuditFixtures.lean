/-!
# Planted violations for the `feijoa-audit` cost checks (issue #100)

`scripts/test-verify-gates.sh` runs `feijoa-audit --cost-only` on these definitions and checks that
each one is rejected for its stated reason, and that `cleanRoot` passes. Nothing else imports them.
-/

namespace FeijoaTests.AuditFixtures

/-- References `Fin.cases` in its compiled Core value. -/
def finCasesHit (i : Fin 2) : Nat :=
  Fin.cases (motive := fun _ => Nat) 0 (fun _ => 1) i

/-- References `Decidable.decide` in its compiled Core value. -/
def decideHit (n : Nat) : Bool :=
  decide (n = 3)

/-- Well-founded recursion on a `Nat` measure: the Core value goes through `WellFounded.Nat.fix`. -/
def wfHit (n : Nat) : Nat :=
  if h : n = 0 then 0 else wfHit (n / 2)
termination_by n
decreasing_by omega

/-- Applies a function argument, which the compiled IR represents as an `ap` node (a call
    through a closure). -/
def apHit (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

/-- Calls `finCasesHit`, so it is clean itself but its closure is not. -/
def viaFinCases (i : Fin 2) : Nat :=
  finCasesHit i + 1

/-- No forbidden constant and no partial application, here or below. -/
def cleanRoot (x : Nat) : Nat :=
  x + 1

end FeijoaTests.AuditFixtures

import Feijoa.Frontend.Lexer
import Feijoa.Extract.Codec

/-!
# Reading a numeral (`Feijoa.Frontend.LexerSound`)

`takeNatChars` joins digits two by two. `takeNatChars_eq` says that it reads the same number, and stops at
the same place, as reading digit by digit.
-/

namespace Feijoa.Frontend

/-- Read decimal digits one at a time: `(value, digitCount, remainingChars)`. -/
def readDigits (acc count : Nat) : List Char → Nat × Nat × List Char
  | [] => (acc, count, [])
  | c :: cs =>
      match digitVal c with
      | some d => readDigits (acc * 10 + d) (count + 1) cs
      | none => (acc, count, c :: cs)

private theorem takeDigits_eq : ∀ (cs : List Char) (acc : List Nat) (count : Nat),
    (Extract.digitsValue 10 (takeDigits acc count cs).1, (takeDigits acc count cs).2) =
      readDigits (Extract.digitsValue 10 acc) count cs
  | [], _, _ => rfl
  | c :: cs, acc, count => by
      unfold takeDigits readDigits
      cases digitVal c with
      | none => rfl
      | some d => exact takeDigits_eq cs (d :: acc) (count + 1)

/-- The numeral that starts with the digit `d` has the value that its digits have one by one. -/
theorem takeNatChars_eq (d : Nat) (cs : List Char) : takeNatChars d cs = readDigits d 1 cs := by
  have h := takeDigits_eq cs [d] 1
  simp only [Extract.digitsValue, Nat.zero_mul, Nat.zero_add] at h
  rw [← h]
  exact Prod.ext (Extract.digitsValueFast_eq ..) rfl

end Feijoa.Frontend

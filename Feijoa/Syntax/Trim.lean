module

public import Feijoa.Syntax.FastSubst
public import Feijoa.Syntax.Hash
public import Feijoa.Syntax.Uses.Defs

@[expose] public section

/-!
# Leaving out variables that nothing reads (`Feijoa.Syntax.Trim`)

Most questions of the kernel's comparison differ from an earlier one only in variables that they don't read
(`docs/design/conversion-table.md`). `Ctx.trim` keeps the variables that a term reads, and those that the types of
kept variables read. `Feijoa/Kernel/Conv/Trim.lean` proves that this changes no answer.
-/

namespace Feijoa.Syntax

/-- Some variables of a context: one bit for each of the old context, how many they are, and their types. -/
structure Trimmed (d : Nat) where
  bits : Nat
  vars : Nat
  ctx : Ctx d vars

/-- Keep the variables with a bit in `b` and those that their types read. `none` if the types have `k` nodes or more. -/
def Ctx.trim (k : Nat) {d n : Nat} : Ctx d n → (b : Nat) → Option (Trimmed d)
  | .nil, _ => some ⟨0, 0, .nil⟩
  | .snoc (n := n) Γ A, b =>
      if b % 2 = 0 then
        match Γ.trim k (b / 2) with
        | none => none
        | some T => some ⟨2 * T.bits, T.vars, T.ctx⟩
      else
        let k := A.left (k - 1)
        if k = 0 then none
        else
          match Γ.trim k (b / 2 ||| A.used 0 n) with
          | none => none
          | some T => some ⟨2 * T.bits + 1, T.vars + 1, T.ctx.snoc (A.tsubstFast (.pick T.bits))⟩

/-- `trim` for `w + b * 2 ^ r` in place of `b`, with `z` zeros below the bits of the result, as the program computes it.
    `w` holds the next `r` bits as `rankFrom` does, and a run of variables without a bit is one shift of the result. -/
def Ctx.trimFrom (k : Nat) {d n : Nat} (z w r b : Nat) : Ctx d n → Option (Trimmed d)
  | .nil => some ⟨0, 0, .nil⟩
  | .snoc (n := n) Γ A =>
      match r, b with
      | 0, 0 => some ⟨0, 0, .nil⟩
      | r, b =>
          let w := if r = 0 then b % 2147483648 else w
          let b := if r = 0 then b / 2147483648 else b
          let r := if r = 0 then 30 else r - 1
          if w % 2 = 0 then Γ.trimFrom k (z + 1) (w / 2) r b
          else
            let k := A.left (k - 1)
            if k = 0 then none
            else
              match Γ.trimFrom k 0 0 0 (w / 2 + b <<< r ||| A.used 0 n) with
              | none => none
              | some T => some ⟨(2 * T.bits + 1) <<< z, T.vars + 1, T.ctx.snoc (A.tsubstFast (.pick T.bits))⟩

theorem Ctx.trim_zero (k : Nat) {d : Nat} : ∀ {n : Nat} (Γ : Ctx d n), Γ.trim k 0 = some ⟨0, 0, .nil⟩
  | _, .nil => rfl
  | _, .snoc Γ A => by
      unfold trim
      rw [ite_eq_left (Nat.zero_mod 2), Nat.zero_div, Γ.trim_zero k]
      rfl

theorem Ctx.trimFrom_eq {d : Nat} : ∀ {n : Nat} (Γ : Ctx d n) (k z w r b : Nat), w < 2 ^ r →
    Γ.trimFrom k z w r b = (Γ.trim k (w + b * 2 ^ r)).map fun T => ⟨T.bits * 2 ^ z, T.vars, T.ctx⟩
  | _, .nil, _, _, _, _, _, _ => by rw [trim, Option.map_some, Nat.zero_mul]; rfl
  | _, .snoc Γ A, k, z, w, r, b, h => by
      unfold trimFrom
      split
      · obtain rfl : w = 0 := by omega
        rw [trim_zero, Option.map_some, Nat.zero_mul]
      · have split : ∃ w' r' b', w' < 2 ^ (r' + 1) ∧ w + b * 2 ^ r = w' + b' * 2 ^ (r' + 1) ∧
            (if r = 0 then b % 2147483648 else w) = w' ∧
            (if r = 0 then b / 2147483648 else b) = b' ∧ (if r = 0 then 30 else r - 1) = r' := by
          cases r with
          | zero => exact ⟨b % 2147483648, 30, b / 2147483648, by omega, by omega, rfl, rfl, rfl⟩
          | succ r => exact ⟨w, r, b, h, rfl, rfl, rfl, rfl⟩
        obtain ⟨w', r', b', hw, e, e1, e2, e3⟩ := split
        dsimp only
        rw [e1, e2, e3, e]
        have h0 : b' * 2 ^ (r' + 1) = 2 * (b' * 2 ^ r') := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
        rw [Nat.pow_succ] at hw
        have h1 : (w' + 2 * (b' * 2 ^ r')) / 2 = w' / 2 + b' * 2 ^ r' := by omega
        have h2 : (w' + 2 * (b' * 2 ^ r')) % 2 = w' % 2 := by omega
        unfold trim
        rw [h0, h1, h2]
        split
        · rw [trimFrom_eq Γ _ _ _ _ _ (by omega)]
          cases trim k Γ _ with
          | none => rfl
          | some T =>
              simp only [Option.map_some]
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ z), ← Nat.mul_assoc, Nat.mul_comm T.bits]
        · dsimp only
          split
          · rfl
          · rw [trimFrom_eq Γ _ _ _ _ _ Nat.one_pos, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.shiftLeft_eq]
            cases trim _ Γ _ with
            | none => rfl
            | some T => simp only [Option.map_some, Nat.mul_one, Nat.shiftLeft_eq]

/-- `trim`, as the program computes it. -/
def Ctx.trimFast (k : Nat) {d n : Nat} (Γ : Ctx d n) (b : Nat) : Option (Trimmed d) := Γ.trimFrom k 0 0 0 b

theorem Ctx.trimFast_eq (k : Nat) {d n : Nat} (Γ : Ctx d n) (b : Nat) : Γ.trimFast k b = Γ.trim k b := by
  rw [trimFast, trimFrom_eq _ _ _ _ _ _ Nat.one_pos, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
  cases trim k Γ b with
  | none => rfl
  | some T => rw [Option.map_some, Nat.mul_one]

end Feijoa.Syntax

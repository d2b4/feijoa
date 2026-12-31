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

/-- Keep the variables with a bit in `b` and those that their types read. `none` if the types have too many nodes; `σ`
    says how many are left (`Digest`). -/
def Ctx.trim (σ : Nat) {d n : Nat} : Ctx d n → (b : Nat) → Option (Trimmed d)
  | .nil, _ => some ⟨0, 0, .nil⟩
  | .snoc (n := n) Γ A, b =>
      if b % 2 = 0 then
        match Γ.trim σ (b / 2) with
        | none => none
        | some T => some ⟨2 * T.bits, T.vars, T.ctx⟩
      else
        let σ := A.digest (Digest.node 1 σ)
        if Digest.full σ then none
        else
          match Γ.trim σ (b / 2 ||| A.used 0 n) with
          | none => none
          | some T => some ⟨2 * T.bits + 1, T.vars + 1, T.ctx.snoc (A.tsubstFast (.pick T.bits))⟩

end Feijoa.Syntax

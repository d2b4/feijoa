import CountSteps
import Feijoa.Extract.CoreIR.Defs

/-! # The size of a program, and the steps to read a variable (`Feijoa.Cost.Nodes`) -/

namespace Feijoa.Extract

/-- The number of nodes. -/
def IRExpr.nodes {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.nodes + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.nodes + b.nodes + 1
  | .ite a b c | .natCase a b c | .natFold a b c | .natFoldFun a b c | .sumCase a b c | .listCase a b c
  | .listFold a b c | .listFoldFun a b c | .natFoldStop a b c | .listFoldStop a b c =>
      a.nodes + b.nodes + c.nodes + 1

/-- How deep a program is, where a part below `n` new variables counts as `n` deeper. -/
def IRExpr.height {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.height + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => max a.height b.height + 1
  | .ite a b c | .natCase a b c | .sumCase a b c | .natFoldStop a b c => max (max a.height b.height) c.height + 1
  | .listCase a b c | .natFold a b c | .listFoldStop a b c => max (max a.height b.height) c.height + 2
  | .natFoldFun a b c | .listFold a b c => max (max a.height b.height) c.height + 3
  | .listFoldFun a b c => max (max a.height b.height) c.height + 4

count_steps IRMem.idx

theorem IRMem.idx_steps {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : idx.steps m = m.idx + 1 := by
  induction m with
  | here => rfl
  | there m ih => unfold_steps; simp only [idx]; omega

end Feijoa.Extract

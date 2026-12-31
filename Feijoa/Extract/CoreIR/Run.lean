import Feijoa.Extract.CoreIR.Sound

/-!
# The evaluator that `feijoa extract --run` runs (#627)

`IRExpr.run` computes what `IRExpr.eval` does (`IRExpr.run_eq`) and differs from it in two cases, the folds
to functions, which it writes so that a loop whose recursive call is the last thing that a turn does runs in
constant stack. `IRExpr.eval` says what a program means, so it keeps the plain form. The evaluator that counts
steps, `IRExpr.evalSteps`, has such loops too. To run it and drop the count would need no evaluator here, but a
`--run` would then take the time of a `--run --steps`, up to 1.6 times as long in the programs we tried.
-/

namespace Feijoa.Extract

/-- `natFoldFunHost` for a turn that is given as a function of its environment: the argument, the recursive
    result, the counter, and `ρ`. The base case is passed the number of turns left, which is `0`, and has no
    use for it. Both are for the stack, as in `natFoldFunHostC` (`Steps.lean`). -/
def natFoldFunRun {α β ε : Type} (z : Nat → α → β) (body : α × (α → β) × Nat × ε → β) (ρ : ε) (n : Nat) (a : α) :
    β :=
  match n with
  | 0 => z n a
  | k + 1 => body (a, natFoldFunRun z body ρ k, k, ρ)

/-- `listFoldFunHost` in the same form. -/
def listFoldFunRun {α β γ ε : Type} (z : β → γ) (body : β × (β → γ) × List α × α × ε → γ) (ρ : ε) :
    List α → β → γ
  | [], b => z b
  | h :: t, b => body (b, listFoldFunRun z body ρ t, t, h, ρ)

/-- `IRExpr.eval` with these two loops, and with the cases of a number, a sum or a list written as `match`. -/
def IRExpr.run {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → EnvIR Γ → A.denote
  | .var m, ρ => EnvIR.get m ρ
  | .unitLit, _ => ()
  | .bLit b, _ => b
  | .nLit n, _ => n
  | .succ e, ρ => Nat.succ (e.run ρ)
  | .natOp o a b, ρ => o.eval (a.run ρ) (b.run ρ)
  | .ite c t e, ρ => if c.run ρ then t.run ρ else e.run ρ
  | .natCase z s n, ρ => match n.run ρ with | 0 => z.run ρ | k + 1 => s.run (k, ρ)
  | .natFold z s n, ρ => natFoldHost (z.run ρ) (fun k ih => s.run (ih, k, ρ)) (n.run ρ)
  | .natFoldFun z s n, ρ =>
      let z := z.run ρ
      natFoldFunRun (fun _ => z) s.run ρ (n.run ρ)
  | .pair a b, ρ => (a.run ρ, b.run ρ)
  | .fst p, ρ => (p.run ρ).1
  | .snd p, ρ => (p.run ρ).2
  | .inl a, ρ => .inl (a.run ρ)
  | .inr b, ρ => .inr (b.run ρ)
  | .sumCase u v s, ρ => match s.run ρ with | .inl a => u.run (a, ρ) | .inr b => v.run (b, ρ)
  | .nil, _ => []
  | .cons h t, ρ => h.run ρ :: t.run ρ
  | .listCase z c xs, ρ => match xs.run ρ with | [] => z.run ρ | h :: t => c.run (t, h, ρ)
  | .listFold z c xs, ρ => listFoldHost (z.run ρ) (fun h t ih => c.run (ih, t, h, ρ)) (xs.run ρ)
  | .listFoldFun z c xs, ρ => listFoldFunRun (z.run ρ) c.run ρ (xs.run ρ)
  | .natFoldStop z s n, ρ => natFoldStopHost (fun _ => z.run ρ) (fun k => s.run (k, ρ)) (n.run ρ)
  | .listFoldStop z c xs, ρ => listFoldStopHost (fun _ => z.run ρ) (fun h t => c.run (t, h, ρ)) (xs.run ρ)
  | .lam body, ρ => fun x => body.run (x, ρ)
  | .app f u, ρ => f.run ρ (u.run ρ)
  | .letIn e body, ρ => body.run (e.run ρ, ρ)

theorem natFoldFunRun_eq {α β ε : Type} (z : Nat → α → β) (body : α × (α → β) × Nat × ε → β) (ρ : ε) :
    ∀ n, natFoldFunRun z body ρ n = natFoldFunHost (z 0) (fun k ih a => body (a, ih, k, ρ)) n
  | 0 => rfl
  | k + 1 => by funext a; simp only [natFoldFunRun, natFoldFunHost, natFoldFunRun_eq z body ρ k]

theorem listFoldFunRun_eq {α β γ ε : Type} (z : β → γ) (body : β × (β → γ) × List α × α × ε → γ) (ρ : ε) :
    ∀ xs, listFoldFunRun z body ρ xs = listFoldFunHost z (fun h t ih b => body (b, ih, t, h, ρ)) xs
  | [] => rfl
  | h :: t => by funext b; simp only [listFoldFunRun, listFoldFunHost, listFoldFunRun_eq z body ρ t]

/-- **`IRExpr.run` computes what `IRExpr.eval` does (#627).** -/
theorem IRExpr.run_eq {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ ρ, e.run ρ = e.eval ρ := by
  induction e with
  | natCase z s n ihz ihs ihn => intro ρ; simp only [run, eval, ihz, ihs, ihn]; cases n.eval ρ <;> rfl
  | sumCase u v s ihu ihv ihs => intro ρ; simp only [run, eval, ihu, ihv, ihs]; cases s.eval ρ <;> rfl
  | listCase z c xs ihz ihc ihx => intro ρ; simp only [run, eval, ihz, ihc, ihx]; cases xs.eval ρ <;> rfl
  | _ => intro ρ; simp only [run, eval, natFoldFunRun_eq, listFoldFunRun_eq, *]

end Feijoa.Extract

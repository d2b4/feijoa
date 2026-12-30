import Feijoa.Extract.CoreIR
import Feijoa.Extract.Codec
namespace Feijoa.Extract

/-- The type of a value of type `A` in a counted program: a function also returns the steps that a call takes. -/
@[reducible] def IRTy.counted : IRTy → IRTy
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .pair A.counted B.counted
  | .sum A B => .sum A.counted B.counted
  | .list A => .list A.counted
  | .arr A B => .arr A.counted (.pair .nat B.counted)

@[reducible] def countedCtx : List IRTy → List IRTy
  | [] => []
  | A :: Γ => A.counted :: countedCtx Γ

@[reducible] def IRTy.stepsDenote (A : IRTy) : Type := A.counted.denote
@[reducible] def EnvC (Γ : List IRTy) : Type := EnvIR (countedCtx Γ)

def IRMem.counted {Γ : List IRTy} {A : IRTy} : IRMem Γ A → IRMem (countedCtx Γ) A.counted
  | .here => .here
  | .there m => .there m.counted

def EnvC.get {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) (ρ : EnvC Γ) : A.stepsDenote := EnvIR.get m.counted ρ

@[specialize] def natFoldC {α : Type} (s : Nat → α → Nat × α) : Nat → Nat → Nat → α → Nat × α
  | 0, _, c, acc => (c, acc)
  | r + 1, k, c, acc => let (c', a') := s k acc; natFoldC s r (k + 1) (c + c' + 1) a'

def natFoldFunC {α β : Type} (z : α → Nat × β) (s : Nat → (α → Nat × β) → α → Nat × β) :
    Nat → α → Nat × β
  | 0, a => z a
  | k + 1, a => let (c, b) := s k (natFoldFunC z s k) a; (c + 1, b)

@[specialize] def listFoldC {α β : Type} (c : α → List α → β → Nat × β) : List (α × List α) → Nat → β → Nat × β
  | [], n, acc => (n, acc)
  | (h, t) :: rest, n, acc => let (n', a') := c h t acc; listFoldC c rest (n + n' + 1) a'

/-- Every node of the expression that is evaluated costs one step. -/
def IRExpr.steps {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → EnvC Γ → Nat × A.stepsDenote
  | .var m, ρ => (1, EnvC.get m ρ)
  | .unitLit, _ => (1, ())
  | .bLit b, _ => (1, b)
  | .nLit n, _ => (1, n)
  | .succ e, ρ => let (c, v) := e.steps ρ; (c + 1, Nat.succ v)
  | .natOp o a b, ρ => let (c, v) := a.steps ρ; let (d, w) := b.steps ρ; (c + d + 1, o.eval v w)
  | .ite c t e, ρ => let (n, b) := c.steps ρ
      let (m, v) := if b then t.steps ρ else e.steps ρ
      (n + m + 1, v)
  | .natCase z s n, ρ => let (c, v) := n.steps ρ
      match v with
      | 0 => let (d, w) := z.steps ρ; (c + d + 1, w)
      | k + 1 => let (d, w) := s.steps (k, ρ); (c + d + 1, w)
  | .natFold z s n, ρ => let (c, v) := z.steps ρ; let (d, m) := n.steps ρ
      natFoldC (fun k ih => s.steps (ih, k, ρ)) m 0 (c + d + 1) v
  | .natFoldFun z s n, ρ => let (c, v) := z.steps ρ; let (d, m) := n.steps ρ
      (c + d + 1, natFoldFunC v (fun k ih a => s.steps (a, ih, k, ρ)) m)
  | .pair a b, ρ => let (c, v) := a.steps ρ; let (d, w) := b.steps ρ; (c + d + 1, (v, w))
  | .fst p, ρ => let (c, v) := p.steps ρ; (c + 1, v.1)
  | .snd p, ρ => let (c, v) := p.steps ρ; (c + 1, v.2)
  | .inl a, ρ => let (c, v) := a.steps ρ; (c + 1, .inl v)
  | .inr b, ρ => let (c, v) := b.steps ρ; (c + 1, .inr v)
  | .sumCase u v s, ρ => let (c, x) := s.steps ρ
      match x with
      | .inl a => let (d, w) := u.steps (a, ρ); (c + d + 1, w)
      | .inr b => let (d, w) := v.steps (b, ρ); (c + d + 1, w)
  | .nil, _ => (1, [])
  | .cons h t, ρ => let (c, v) := h.steps ρ; let (d, w) := t.steps ρ; (c + d + 1, v :: w)
  | .listCase z c xs, ρ => let (n, v) := xs.steps ρ
      match v with
      | [] => let (d, w) := z.steps ρ; (n + d + 1, w)
      | h :: t => let (d, w) := c.steps (t, h, ρ); (n + d + 1, w)
  | .listFold z c xs, ρ => let (n, v) := z.steps ρ; let (d, l) := xs.steps ρ
      listFoldC (fun h t ih => c.steps (ih, t, h, ρ)) (revSuffixes l []) (n + d + 1) v
  | .lam body, ρ => (1, fun x => body.steps (x, ρ))
  | .app f u, ρ => let (c, g) := f.steps ρ; let (d, v) := u.steps ρ; let (e, w) := g v; (c + d + e + 1, w)
  | .letIn e body, ρ => let (c, v) := e.steps ρ; let (d, w) := body.steps (v, ρ); (c + d + 1, w)

/-! Reading the arguments of a program, and printing the steps of one run. -/
def toSteps : (D : DataTy) → HostTy D → D.toIR.stepsDenote
  | .unit, _ => () | .bool, b => b | .nat, n => n
  | .pair A B, (a, b) => (toSteps A a, toSteps B b)
  | .sum A _, .inl a => .inl (toSteps A a) | .sum _ B, .inr b => .inr (toSteps B b)
  | .list A, l => l.map (toSteps A)
def stepsArgs : (ins : List DataTy) → (out : DataTy) →
    Nat × (ins.foldr (fun D acc => IRTy.arr D.toIR acc) out.toIR).stepsDenote → HostArgs ins → Nat
  | [], _, (c, _), _ => c
  | D :: rest, out, (c, f), (h, hs) => let (c', g) := f (toSteps D h); stepsArgs rest out (c + c' + 1, g) hs
def countMain (es : ExportSig) (e : IRExpr [] es.toIRTy) (args : List String) : IO UInt32 := do
  match decodeArgsChars es.inputs (args[0]!.toList) with
  | .ok v => IO.println (stepsArgs es.inputs es.output (e.steps ()) v); return 0
  | .error _ => IO.println "bad"; return 1
end Feijoa.Extract

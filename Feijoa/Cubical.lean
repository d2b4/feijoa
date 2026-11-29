namespace Feijoa.Cubical

/-- Cartesian dimensions in a context of exactly `d` dimension variables. -/
inductive Dim (d : Nat) where
  | zero
  | one
  | var (index : Fin d)
  deriving DecidableEq, Repr

def Dim.subst (r : Dim d) (env : Fin d → Dim k) : Dim k :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i => env i

/-- Boolean expressions with one ordinary input, `p` named Boolean paths and
    `d` dimensions. In `lineApp body r`, only `body` gains a dimension binder. -/
inductive Expr (p : Nat) : Nat → Type where
  | input : Expr p d
  | lit (b : Bool) : Expr p d
  | branch (test yes no : Expr p d) : Expr p d
  | pathApp (path : Fin p) (r : Dim d) : Expr p d
  | lineApp (body : Expr p (d + 1)) (r : Dim d) : Expr p d

/-- Choose concrete Boolean computation or symbolic reduction under an input. -/
structure BoolOps (α : Type) where
  lit : Bool → α
  branch : α → α → α → α

def Expr.interpret (ops : BoolOps α) (input : α) (paths : Fin p → Dim k → α)
    (term : Expr p d) (dims : Fin d → Dim k) : α :=
  match term with
  | .input => input
  | .lit b => ops.lit b
  | .branch test yes no =>
    ops.branch (test.interpret ops input paths dims)
      (yes.interpret ops input paths dims) (no.interpret ops input paths dims)
  | .pathApp i r => paths i (r.subst dims)
  | .lineApp body r => body.interpret ops input paths (Fin.cases (r.subst dims) dims)

/-- Residual syntax after reducing Boolean and path redexes. An application of
    a free path stays neutral until a definition for that path is supplied. -/
inductive Residual (p d : Nat) where
  | input
  | lit (b : Bool)
  | pathApp (path : Fin p) (r : Dim d)
  | branch (test yes no : Residual p d)
  deriving DecidableEq, Repr

private def symbolicOps : BoolOps (Residual p d) where
  lit := .lit
  branch test yes no := match test with
    | .lit true => yes
    | .lit false => no
    | _ => .branch test yes no

def Expr.reduce (term : Expr p d) (dims : Fin d → Dim k) : Residual p k :=
  term.interpret symbolicOps .input Residual.pathApp dims

/-- In context `b : Bool`, declare `p : Path Bool left right := ⟨i⟩ line`.
    The exported Boolean expression may use `p` at any scoped dimension. -/
structure Program where
  left : Expr 0 0
  right : Expr 0 0
  line : Expr 0 1
  result : Expr 1 0

def Program.face (prog : Program) (r : Dim 0) : Residual 0 0 :=
  prog.line.reduce (Fin.cases r Fin.elim0)

def Expr.reduceClosed (e : Expr p 0) : Residual p 0 :=
  e.reduce Fin.elim0

structure Checked where
  program : Program
  leftBoundary : program.face .zero = program.left.reduceClosed
  rightBoundary : program.face .one = program.right.reduceClosed

inductive BoundaryError where
  | leftMismatch
  | rightMismatch
  deriving DecidableEq, Repr

def Program.check (prog : Program) : Except BoundaryError Checked :=
  if hl : prog.face .zero = prog.left.reduceClosed then
    if hr : prog.face .one = prog.right.reduceClosed then
      .ok ⟨prog, hl, hr⟩
    else .error .rightMismatch
  else .error .leftMismatch

private def concreteOps : BoolOps Bool where
  lit := id
  branch test yes no := if test then yes else no

/-- Observe a residual expression at an ordinary input and an interpretation of its free paths. -/
def Residual.eval (expr : Residual p k) (input : Bool) (paths : Fin p → Dim k → Bool) : Bool :=
  match expr with
  | .input => input
  | .lit b => b
  | .pathApp i r => paths i r
  | .branch test yes no =>
    if test.eval input paths then yes.eval input paths else no.eval input paths

private theorem reduceBranch_correct (test yes no : Residual p k) :
    (symbolicOps.branch test yes no).eval input paths =
      (if test.eval input paths then yes.eval input paths else no.eval input paths) := by
  cases test with
  | lit b => cases b <;> rfl
  | _ => rfl

theorem Expr.reduce_correct (e : Expr p d) (dims : Fin d → Dim k) (input : Bool)
    (paths : Fin p → Dim k → Bool) :
    (e.reduce dims).eval input paths = e.interpret concreteOps input paths dims := by
  induction e with
  | input | lit | pathApp => rfl
  | lineApp body r ih => exact ih _
  | branch test yes no iht ihy ihn =>
    change (symbolicOps.branch (test.reduce dims) (yes.reduce dims) (no.reduce dims)).eval _ _ = _
    rw [reduceBranch_correct, iht, ihy, ihn]
    rfl

def Program.evalLine (prog : Program) (input : Bool) (r : Dim 0) : Bool :=
  prog.line.interpret concreteOps input Fin.elim0 (Fin.cases r Fin.elim0)

def Expr.evalClosed (term : Expr 0 0) (input : Bool) : Bool :=
  term.interpret (k := 0) concreteOps input Fin.elim0 Fin.elim0

/-- Symbolically checked boundaries hold for every runtime input. -/
theorem Checked.endpoints_correct (checked : Checked) (b : Bool) :
    checked.program.evalLine b .zero = checked.program.left.evalClosed b ∧
    checked.program.evalLine b .one = checked.program.right.evalClosed b := by
  let observe := fun nf : Residual 0 0 => nf.eval b Fin.elim0
  constructor
  · simpa only [observe, Program.face, Expr.reduceClosed, Expr.reduce_correct,
      Program.evalLine, Expr.evalClosed] using congrArg observe checked.leftBoundary
  · simpa only [observe, Program.face, Expr.reduceClosed, Expr.reduce_correct,
      Program.evalLine, Expr.evalClosed] using congrArg observe checked.rightBoundary

/-- Run the result using the line body as the meaning of the declared path. -/
def Checked.eval (checked : Checked) (b : Bool) : Bool :=
  checked.program.result.interpret concreteOps b (fun _ => checked.program.evalLine b) Fin.elim0

structure Table where
  onFalse : Bool
  onTrue : Bool
  deriving DecidableEq, Repr

def Table.run (table : Table) (input : Bool) : Bool :=
  if input then table.onTrue else table.onFalse

def Checked.extract (checked : Checked) : Table :=
  ⟨checked.eval false, checked.eval true⟩

theorem Checked.extract_correct (checked : Checked) (input : Bool) :
    checked.extract.run input = checked.eval input := by
  cases input <;> rfl

def Table.emitLean (table : Table) : String :=
  s!"def extracted (b : Bool) : Bool :=\n  if b then {table.onTrue} else {table.onFalse}"

def Program.emitLean (prog : Program) : Except BoundaryError String := do
  let checked ← prog.check
  return checked.extract.emitLean

/-- Re-abstract a path to Boolean negation and apply it at the right endpoint. -/
def negation : Program :=
  let neg {d : Nat} : Expr 0 d := .branch .input (.lit false) (.lit true)
  { left := neg, right := neg
    line := neg
    result := .lineApp (.pathApp 0 (.var 0)) .one }

end Feijoa.Cubical

namespace Feijoa

/-- A variable counts binders outwards. Index zero names the nearest binder. -/
inductive Term where
  | var (index : Nat)
  | lam (body : Term)
  | app (fn arg : Term)

/-- Every variable in the term has a binder among the `depth` surrounding binders
    or the binders introduced by the term itself. -/
def Term.isScoped (term : Term) (depth : Nat) : Bool :=
  match term with
  | .var index => decide (index < depth)
  | .lam body => body.isScoped (depth + 1)
  | .app fn arg => fn.isScoped depth && arg.isScoped depth

end Feijoa

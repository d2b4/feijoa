import Feijoa

open Feijoa

-- A free variable becomes bound when checked in a context with one binder.
example : (Term.var 0).isScoped 0 = false := rfl
example : (Term.var 0).isScoped 1 = true := rfl

-- λx. λy. x y refers to both binders.
example : (Term.lam (.lam (.app (.var 1) (.var 0)))).isScoped 0 = true := rfl

-- Either side of an application can introduce an out-of-scope reference.
example : (Term.lam (.app (.var 1) (.var 0))).isScoped 0 = false := rfl
example : (Term.lam (.app (.var 0) (.var 1))).isScoped 0 = false := rfl

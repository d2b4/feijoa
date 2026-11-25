import Feijoa.Cubical
import Feijoa.Syntax
import Feijoa.Rules
import Feijoa.Kernel
import Feijoa.Model
import Feijoa.Frontend
import Feijoa.Extract
import Feijoa.CLI
import Feijoa.LSP
import Feijoa.Bridge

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

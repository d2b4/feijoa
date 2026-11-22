import Feijoa

def main : IO Unit := do
  let identity : Feijoa.Term := .lam (.var 0)
  IO.println s!"λx. x is closed: {identity.isScoped 0}"

import Feijoa

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let identity : Feijoa.Term := .lam (.var 0)
    IO.println s!"λx. x is closed: {identity.isScoped 0}"
    return 0
  | ["extract"] =>
    match Feijoa.Cubical.negation.emitLean with
    | .ok source => IO.println source; return 0
    | .error err => IO.eprintln s!"path boundary rejected: {repr err}"; return 1
  | _ =>
    IO.eprintln "Usage: feijoa [extract]"
    return 2

import FeijoaTests.Surface.Base

/-! # The universe of a type that is an argument (#670)

`size` takes a type of any universe, so the elaborator has to find the universe of the type that is given.
`tools/FjRewrites.lean` found that it often took a wrong one, once the kernel saw the rewritten declarations too.
Every check marked "was refused" failed on f47ab42. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-- Whether `T` is accepted where any type is, and in the universe `l` that it belongs to. -/
private def leveled (T l : String) : Bool :=
  let params := "{A : U u} {C : U v} {x : A}"
  match hygFile "TypeLevels" ("module TypeLevels\ndef size.{u} (A : U u) : Nat := zero\n" ++
    s!"def found.\{u, v} {params} : Nat := size ({T})\ndef given.\{u, v} {params} : Nat := size.\{{l}} ({T})\n") with
  | .ok _ => true
  | .error _ => false

/-! ## A type such as `Nat`, which is in every universe, does not fix the universe -/

#guard leveled "Nat" "0"
#guard leveled "Nat -> A" "u"
#guard leveled "Nat -> A -> Nat" "u" -- was refused
#guard leveled "Sum Nat (Sum Nat A)" "u" -- was refused
#guard leveled "Nat -> A -> C -> Nat" "max u v" -- was refused

/-! ## Each universe in the type counts, not only the first one, and so do the types around it -/

#guard leveled "U u" "succ u"
#guard leveled "Sum (U u) (U v)" "max (succ u) (succ v)" -- was refused
#guard leveled "Pi (n : Nat) (B : U u) (D : U v) -> B -> D" "succ (max u v)" -- was refused
#guard leveled "Pi (B : U u) -> C" "max (succ u) v" -- was refused
#guard leveled "Sigma (B : U u) * (B -> C)" "max (succ u) v" -- was refused
#guard leveled "(U u -> C) -> U 3" "max (succ u) (max v 4)" -- was refused

-- A universe that is too small is still wrong.
#guard !leveled "Sum (U u) (U v)" "succ u"

/-! ## `El A` where a code is expected

The elaborator writes the code `A` there. The matcher compared `El A` with it, and refused every such program. -/

private def coded (decl : String) : Bool :=
  (hygFile "TypeLevels" ("module TypeLevels\ndef size (A : U 0) : Nat := zero\n" ++ decl ++ "\n")).isOk

#guard coded "def t (A : U 0) : U 0 := El A" -- was refused
#guard coded "def t (A : U 0) : U 0 := Nat -> List (El A)" -- was refused
#guard coded "def t (A : U 0) (x : A) : U 0 := Path (El A) x x" -- was refused
#guard coded "def t (A : U 0) : U 0 := let B := A in El B" -- was refused
#guard coded "def t (A : U 0) : Nat := size (El A)" -- was refused
#guard coded "def t (A : U 0) : Path Nat (size (El A)) (size A) := <i> size A"

-- `El a` says the code `a`, where the annotation in core shows that a code is expected, and nothing else. Here `a` is
-- variable 1 of two, and variable 0 is another one.
private def says (e : SurfaceExpr) (t : ETm) : Bool :=
  Numbered.check { self := [], lvls := [], mod := [], specs := [], env := [] }
    { scope := [.var ['b'] 1, .var ['a'] 0], vars := 2 } e t

private def elA : SurfaceExpr := .unOp .el (.var ['a'])

#guard says elA (.binOp .ann (.lvar 1) (.leaf (.u 0)))
#guard says elA (.unOp .lift (.binOp .ann (.lvar 1) (.leaf (.u 0))))
#guard !says elA (.binOp .ann (.lvar 0) (.leaf (.u 0)))
#guard !says elA (.lvar 1)
#guard !says elA (.binOp .ann (.lvar 1) (.leaf .nat))
-- `El zero` does not say `zero`.
#guard !says (.unOp .el (.leaf .zero)) (.leaf .zero)
#guard !says (.unOp .el (.leaf .zero)) (.binOp .ann (.leaf .zero) (.leaf .nat))
#guard !coded "def t : Nat := El zero"

end Feijoa.Surface.Tests

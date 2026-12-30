import FeijoaTests.Surface.Base

/-! # Universe Levels Are Compared by Value (#471)

The elaborator emits levels in normal form, so the validator must accept `U 1` for a source that
says `U (succ 0)`, and must still refuse a level with another value. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-! ## Sources that write a level another way than its normal form -/

private def accepts (body : String) : Bool :=
  let src := "module LvlEq\n" ++ body
  match checkSurfaceFiles (fun k => if k == "LvlEq" then some src else none) "LvlEq" 128 with
  | .ok rep => rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- Statements
#guard accepts "def f (A : U (succ 0)) : U (succ 0) := A\n"
#guard accepts "def f (A : U (succ 0)) : U 1 := A\n"
#guard accepts "def f (A : U 1) : U (succ 0) := A\n"
#guard accepts "def f (A : U (succ 1)) : U 2 := A\n"
#guard accepts "def f (A : U (max 0 0)) : U 0 := A\n"
#guard accepts "def f.{u} (A : U (max u 0)) : U u := A\n"
#guard accepts "def f.{u} (A : U (max u u)) : U u := A\n"
#guard accepts "def f.{u} (A : U (max u (succ u))) : U (succ u) := A\n"
#guard accepts "def f.{u, v} (A : U (max (succ u) (succ v))) : U (succ (max u v)) := A\n"
#guard accepts "theorem f (A : U (succ 0)) (x : A) : A := x\n"
#guard accepts "structure Mag : U (succ 0) where\n  carrier : U 0;\n  op : carrier -> carrier\nend\n"
-- Levels in `def` bodies: explicit instantiations and codes
#guard accepts "def g.{u} (A : U u) : Nat := zero\ndef f (A : U 1) : Nat := g.{succ 0} A\n"
#guard accepts "def f : U 1 := cNat (succ 0)\n"
#guard accepts "def f : U 1 := cU (succ 0) (max 0 0)\n"
-- Levels with another value are type errors, as before
#guard !accepts "def f (A : U (succ 0)) : U 0 := A\n"
#guard !accepts "def f.{u} (A : U (succ u)) : U (max u 0) := A\n"
#guard !accepts "def f.{u, v} (A : U (max u 0)) : U v := A\n"

/-! ## A wrong level from the elaborator is refused

Each forged module passes the kernel, so only the validator can refuse it. -/

private def stmtRefused (v2 v1 : String) : Bool :=
  coreChecksOk (mustParseCore v1) &&
    match checkSurfaceValidatedModules 64 [mustParseSurface v2] [mustParseCore v1] with
    | .error (.valErr (.stmtMismatch _ _ _)) => true
    | _ => false

private def bodyRefused (v2 v1 : String) : Bool :=
  coreChecksOk (mustParseCore v1) &&
    match checkSurfaceValidatedModules 64 [mustParseSurface v2] [mustParseCore v1] with
    | .error (.valErr (.bodyMismatch _ _ _)) => true
    | _ => false

private def ident (params src : String) : String :=
  "module LvlAdv\ntheorem t" ++ params ++ " (A : U (" ++ src ++ ")) : U (" ++ src ++ ") := A\n"

private def identCore (params lvl : String) : String :=
  "module LvlAdv\ntheorem t" ++ params ++ " : Pi (A : U (" ++ lvl ++ ")) -> U (" ++ lvl ++
    ") := fun (A : U (" ++ lvl ++ ")) => A\n"

#guard stmtRefused (ident "" "succ 0") (identCore "" "0")
#guard stmtRefused (ident "" "succ 0") (identCore "" "2")
#guard stmtRefused (ident ".{u}" "max u 0") (identCore ".{u}" "0")
#guard stmtRefused (ident ".{u}" "max u 1") (identCore ".{u}" "u")
#guard stmtRefused (ident ".{u}" "max u 1") (identCore ".{u}" "succ u")
#guard stmtRefused (ident ".{u, v}" "max u 0") (identCore ".{u, v}" "v")
#guard stmtRefused (ident ".{u, v}" "max u v") (identCore ".{u, v}" "u")
#guard bodyRefused
  "module LvlAdv\ndef g.{u} : Nat := zero\ndef f : Nat := g.{succ 0}\n"
  "module LvlAdv\ndef g.{u} : Nat := zero\ndef f : Nat := g.{0}\n"
#guard bodyRefused
  "module LvlAdv\ndef f : U 2 := cU 2 (succ 0)\n"
  "module LvlAdv\ndef f : U 2 := cU 2 0\n"

/-! ## Every small level

`lvls 2` has the 624 levels of depth at most 2 over `0`, `1`, `u` and `v`. -/

private def lvls : Nat → List SLvl
  | 0 => [.nat 0, .nat 1, .var ['u'], .var ['v']]
  | n + 1 =>
      let ls := lvls n
      ls ++ ls.map .succ ++ ls.flatMap fun a => ls.map (SLvl.lmax a)

private def valuations : List (Name → Nat) :=
  (List.range 5).flatMap fun m => (List.range 5).map fun n =>
    fun x => if x == ['u'] then m else n

#guard (lvls 2).length == 624

-- The form the elaborator emits is accepted for the source.
#guard (lvls 2).all fun l =>
  match (ELvl.ofSLvl [] [] ⟨1, 1⟩ [['u'], ['v']] l).bind (ELvl.toCore [] [] ⟨1, 1⟩) with
  | .ok l' => sLvlEqv l l'.toText && sLvlEqv l'.toText l
  | .error _ => false

private def evalLvl (ρ : Name → Nat) : SLvl → Nat
  | .nat n => n
  | .var x => ρ x
  | .succ l => evalLvl ρ l + 1
  | .lmax a b => max (evalLvl ρ a) (evalLvl ρ b)

-- The answer is what evaluating both levels gives. Values up to 4 tell apart levels of this depth.
#guard (lvls 1).all fun a => (lvls 2).all fun b =>
  sLvlEqv a b == valuations.all fun ρ => evalLvl ρ a == evalLvl ρ b

end Feijoa.Surface.Tests

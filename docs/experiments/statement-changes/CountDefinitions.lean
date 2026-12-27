import Feijoa
import Feijoa.Cost.Size
import Feijoa.Cost.ElabLet
import Feijoa.Syntax.FastSubst.Shape
open Lean
/-- Feijoa definitions that the meaning of `n`'s type rests on: types of everything, bodies of definitions. -/
partial def go (env : Environment) (todo : List Name) (seen : NameSet) : NameSet := match todo with
  | [] => seen
  | n :: ns => if seen.contains n then go env ns seen else match env.find? n with
    | none => go env ns seen
    | some c =>
      let own := (env.getModuleIdxFor? n).any fun i => (env.header.moduleNames[i.toNat]!).getRoot == `Feijoa
      if !own then go env ns seen else
      let b := match c with
        | .defnInfo d => d.value.getUsedConstants.toList
        | .opaqueInfo d => d.value.getUsedConstants.toList
        | .inductInfo d => d.ctors
        | _ => []
      go env (c.type.getUsedConstants.toList ++ b ++ ns) (seen.insert n)
#eval show CoreM Unit from do
  let env ← getEnv
  let txt ← IO.FS.readFile "Feijoa/Audit.lean"
  let names := (txt.splitOn "\n").filterMap fun l => if l.startsWith "#print axioms " then some ((l.drop 14).trimAscii.toString.toName) else none
  let mut cnt : NameMap Nat := {}
  let mut sizes : Array Nat := #[]
  let mut miss := 0
  for n in names do
    match env.find? n <|> env.find? (`Feijoa ++ n) with
    | none => miss := miss + 1
    | some c =>
      let s := go env c.type.getUsedConstants.toList {}
      let s := s.toList.filter fun x => !(env.find? x matches some (.thmInfo _)) && !x.isInternal
      sizes := sizes.push s.length
      for x in s do cnt := cnt.insert x ((cnt.find? x).getD 0 + 1)
  let sorted := sizes.qsort (· < ·)
  IO.println s!"theorems {names.length} missing {miss} median {sorted[sorted.size/2]!} max {sorted.back!}"
  IO.println s!"distinct definitions {cnt.toList.length}"
  for m in [`Feijoa.Frontend.V2.V2ModsMatch, `Feijoa.Rules.HasType, `Feijoa.Rules.SigWf, `Feijoa.Kernel.convTm] do
    IO.println s!"{m} {cnt.find? m}"
  IO.println s!"{((cnt.toList.toArray.qsort (fun a b => a.2 > b.2)).toList.take 14)}"
  -- The definitions that somebody wrote, by top-level directory.
  let written ← cnt.toList.filterM fun (x, _) => do
    return (← findDeclarationRanges? x).isSome
      && !(env.find? x matches some (.ctorInfo _)) && !(env.find? x matches some (.recInfo _))
  let mut byDir : Std.HashMap String Nat := {}
  for (x, _) in written do
    let m := env.header.moduleNames[(env.getModuleIdxFor? x).get!.toNat]!
    let dir := ".".intercalate ((m.components.take 2).map toString)
    byDir := byDir.insert dir (byDir.getD dir 0 + 1)
  IO.println s!"written by hand {written.length}: {byDir.toList}"

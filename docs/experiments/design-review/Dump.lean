import Lean
import Feijoa
import Feijoa.Audit
import Main
open Lean

/-! Writes `deps.tsv` for `measure.py`: each constant of Feijoa with its module, kind, source lines and
the constants that it mentions. -/

def mine (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some i => let m := env.header.moduleNames[i.toNat]!; if m.getRoot == `Feijoa || m.getRoot == `Main then some m else none
  | none => none

run_cmd do
  let env ← getEnv
  let h ← IO.FS.Handle.mk "deps.tsv" .write
  let mut buf := ""
  for (n, ci) in env.constants.map₁.toList do
    if let some m := mine env n then
      let kind := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | _ => "other"
      let ty := ci.type.getUsedConstants
      let v := match ci with | .thmInfo t => t.value.getUsedConstants | .defnInfo t => t.value.getUsedConstants | .opaqueInfo t => t.value.getUsedConstants | .inductInfo t => t.ctors.toArray | .ctorInfo t => #[t.induct] | .recInfo t => #[t.getMajorInduct] ++ t.all.toArray | _ => #[]
      let ds := (ty ++ v).filter (fun d => (mine env d).isSome && d != n) |>.toList.eraseDups
      let r := declRangeExt.find? env n
      let rs := match r with | some r => s!"{r.range.pos.line}\t{r.range.endPos.line}" | none => "\t"
      buf := buf ++ s!"{n}\t{m}\t{kind}\t{rs}\t{" ".intercalate (ds.map toString)}\n"
      if buf.length > 1000000 then h.putStr buf; buf := ""
  h.putStr buf

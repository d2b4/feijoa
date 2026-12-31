import Feijoa.Frontend.ObjectFile.CheckModule
import Feijoa.Frontend.Surface.Parser
import Feijoa.CLI.Diagnostics

/-!
# Hypotheses that `include` brings in and nothing uses (`unused-includes`, issue #708)

`include h` in a section gives `h` to each declaration after it, whether it uses `h` or not. A theorem that
takes a hypothesis without using it says less than it could. This prints a line for each declaration with such a
hypothesis: a name of an `include` that neither the body nor the result type uses, nor the type of a parameter that
is used. `scripts/gates/unused_includes.sh` compares the lines with a list.

    unused-includes BUILD SOURCE.fj ...

`BUILD` is the folder with the core of the modules, `NAME.fjo`.
-/

open Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.Frontend.ObjectFile

/-- The declarations of `items`, each with its number of parameters and the names of the `include`s before it. -/
def withIncludes (fuel : Nat) (ctx : SectionCtx) (items : List SurfaceItem) :
    Except FrontErr (List (Name × Nat × List Name)) :=
  match fuel, items with
  | 0, _ | _, [] => .ok []
  | fuel + 1, it :: rest => do
      let (ctx', ds) ← expandSectionItem ctx it
      let own ← match it with
        | .sectionBlock _ _ sub => withIncludes fuel ctx sub
        | _ => .ok (ds.map fun d => (d.name, d.params.length, ctx.includes))
      return own ++ (← withIncludes fuel ctx' rest)

/-- Whether each of the first `n` parameters of `d` is used, by the result type, the body or the type of a used
    parameter. -/
def usedParams (d : CoreDecl) (n : Nat) : List (Name × Bool) := Id.run do
  let mut (ty, body, params) := (d.ty, d.body, #[])
  let mut lams := 0
  for _ in [0:n] do
    if let .pi _ x A B := ty then params := params.push (x, A); ty := B
    if let some (.lam _ _ b) := body then body := some b; lams := lams + 1
  let m := params.size
  let mut used := Array.replicate m false
  for k in [0:m] do
    let i := m - 1 - k
    let inBody := i ≥ lams || body.any (·.countVar (lams - 1 - i) != 0)
    let inTypes := (List.range m).any fun j => j > i && used[j]! && (params[j]?.any fun p => p.2.countVar (j - 1 - i) != 0)
    used := used.set! i (inBody || inTypes || ty.countVar k != 0)
  return (params.toList.map (·.1)).zip used.toList

/-- The lines for the module with the source `f`, whose core is in `dir`. -/
def linesOf (dir f : String) : IO (List String) := do
  let fail {α} (e : FrontErr) : IO α := throw (.userError s!"{f}: {(Feijoa.CLI.diagnosticOfFrontErr e).code}")
  let toks ← match lexSurfaceChars (← IO.FS.readFile f).toList with | .ok t => pure t | .error e => fail e
  let fuel := toks.length * 4 + 64
  let parsed := do
    let (m, r) ← parseSurfaceModName fuel (← expectCoreTok .kwModule toks)
    let (specs, r) ← parseSurfaceImportSpecs fuel r
    let (items, _) ← parseSurfaceItems false fuel r
    return (m, ← withIncludes fuel {} (rewriteKnownModItems (← buildModAliasesChecked m specs) items))
  let (m, decls) ← match parsed with | .ok p => pure p | .error e => fail e
  if decls.all (·.2.2.isEmpty) then return []
  let m := ".".intercalate (m.map String.ofList)
  let .ok core := decodeCore (← IO.FS.readBinFile s!"{dir}/{m}.fjo")
    | throw (.userError s!"{dir}/{m}.fjo is not an object file of this version")
  return decls.filterMap fun (d, n, incs) => do
    let c ← core.module.decls.find? (·.name == d)
    let idle := (usedParams c n).filterMap fun (x, used) => if !used && incs.contains x then some (String.ofList x) else none
    if idle.isEmpty then none else s!"{m}.{String.ofList d}: {" ".intercalate idle}"

def main (args : List String) : IO UInt32 := do
  let dir :: files := args | throw (.userError "usage: unused-includes BUILD SOURCE.fj ...")
  let lines := (← files.mapM (linesOf dir)).flatten
  for l in lines.mergeSort do IO.println l
  return 0

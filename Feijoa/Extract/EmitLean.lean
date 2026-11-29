import Feijoa.Extract.Runtime
import Feijoa.Extract.CoreIR
import Feijoa.Extract.Residualize
import Feijoa.Extract.Codec

namespace Feijoa.Extract

/-!
# Stage 3: Self-Certifying Lean 4 Emitter (`Feijoa/Extract/EmitLean.lean`)

Translates an `ExtractedProg` (a typed closed `CoreIR` expression with
multi-argument observable `ExportSig`) into executable Lean 4 source code:

1. **Standalone mode (`verify = false`):** Emits a 100% dependency-free Lean 4
   file (zero `import`s) containing the minimal verified runtime prelude
   (`Feijoa.Extract.natFoldHost` + verified `Codec` definitions), the native
   `def exported`, and the JSON CLI `def main`. Compiles directly with
   `lean -c` and `leanc` even with `LEAN_PATH` unset.
2. **Self-certifying mode (`verify = true`):** Imports `Feijoa.Extract.CoreIR`
   and `Feijoa.Extract.Codec`, emits the **character-for-character identical**
   `def exported` and `def main`, plus the exact `CoreIR` AST (`def exportedIR`)
   and Lean-kernel-checked agreement theorem:
   ```lean
   theorem exported_matches_ir :
       exported = Feijoa.Extract.IRExpr.eval exportedIR () := rfl
   ```
-/

/-! ## 1. Host Type & AST Printers -/

/-- Emit the native Lean host type corresponding to an `IRTy`. -/
def emitIRTy : IRTy → String
  | .unit => "Unit"
  | .bool => "Bool"
  | .nat => "Nat"
  | .pair A B => s!"({emitIRTy A} × {emitIRTy B})"
  | .sum A B => s!"(Sum {emitIRTy A} {emitIRTy B})"
  | .list A => s!"(List {emitIRTy A})"
  | .arr A B => s!"({emitIRTy A} → {emitIRTy B})"

/-- Emit the Lean term representing an `IRTy` value. -/
def emitIRTyAST : IRTy → String
  | .unit => "Feijoa.Extract.IRTy.unit"
  | .bool => "Feijoa.Extract.IRTy.bool"
  | .nat => "Feijoa.Extract.IRTy.nat"
  | .pair A B => s!"(Feijoa.Extract.IRTy.pair {emitIRTyAST A} {emitIRTyAST B})"
  | .sum A B => s!"(Feijoa.Extract.IRTy.sum {emitIRTyAST A} {emitIRTyAST B})"
  | .list A => s!"(Feijoa.Extract.IRTy.list {emitIRTyAST A})"
  | .arr A B => s!"(Feijoa.Extract.IRTy.arr {emitIRTyAST A} {emitIRTyAST B})"

/-- Emit the Lean term representing a `DataTy` value. -/
def emitDataTyAST : DataTy → String
  | .unit => "Feijoa.Extract.DataTy.unit"
  | .bool => "Feijoa.Extract.DataTy.bool"
  | .nat => "Feijoa.Extract.DataTy.nat"
  | .pair A B => s!"(Feijoa.Extract.DataTy.pair {emitDataTyAST A} {emitDataTyAST B})"
  | .sum A B => s!"(Feijoa.Extract.DataTy.sum {emitDataTyAST A} {emitDataTyAST B})"
  | .list A => s!"(Feijoa.Extract.DataTy.list {emitDataTyAST A})"

/-- Emit a Lean list literal of `DataTy` values. -/
def emitDataTyListAST (ds : List DataTy) : String :=
  "[" ++ String.intercalate ", " (ds.map emitDataTyAST) ++ "]"

/-- Emit the Lean term representing an `IRMem` de Bruijn proof. -/
def emitIRMemAST {Γ : List IRTy} {A : IRTy} : IRMem Γ A → String
  | .here => "Feijoa.Extract.IRMem.here"
  | .there m => s!"(Feijoa.Extract.IRMem.there {emitIRMemAST m})"

/-- Emit the exact `IRExpr` AST as a Lean term with unambiguous type annotations. -/
def emitIRExprAST {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → String
  | .var m => s!"(Feijoa.Extract.IRExpr.var {emitIRMemAST m})"
  | .unitLit => "Feijoa.Extract.IRExpr.unitLit"
  | .bLit true => "(Feijoa.Extract.IRExpr.bLit true)"
  | .bLit false => "(Feijoa.Extract.IRExpr.bLit false)"
  | .nLit n => s!"(Feijoa.Extract.IRExpr.nLit {n})"
  | .succ e => s!"(Feijoa.Extract.IRExpr.succ {emitIRExprAST e})"
  | .ite c t e =>
      s!"(Feijoa.Extract.IRExpr.ite {emitIRExprAST c} {emitIRExprAST t} {emitIRExprAST e})"
  | .natCase z s n =>
      s!"(Feijoa.Extract.IRExpr.natCase {emitIRExprAST z} {emitIRExprAST s} {emitIRExprAST n})"
  | .natFold z s n =>
      s!"(Feijoa.Extract.IRExpr.natFold {emitIRExprAST z} {emitIRExprAST s} {emitIRExprAST n})"
  | .pair a b =>
      s!"(Feijoa.Extract.IRExpr.pair {emitIRExprAST a} {emitIRExprAST b})"
  | @IRExpr.fst _ A0 B0 p =>
      s!"(@Feijoa.Extract.IRExpr.fst _ {emitIRTyAST A0} {emitIRTyAST B0} {emitIRExprAST p})"
  | @IRExpr.snd _ A0 B0 p =>
      s!"(@Feijoa.Extract.IRExpr.snd _ {emitIRTyAST A0} {emitIRTyAST B0} {emitIRExprAST p})"
  | @IRExpr.inl _ A0 B0 a =>
      s!"(@Feijoa.Extract.IRExpr.inl _ {emitIRTyAST A0} {emitIRTyAST B0} {emitIRExprAST a})"
  | @IRExpr.inr _ A0 B0 b =>
      s!"(@Feijoa.Extract.IRExpr.inr _ {emitIRTyAST A0} {emitIRTyAST B0} {emitIRExprAST b})"
  | @IRExpr.sumCase _ A0 B0 C0 u v s =>
      s!"(@Feijoa.Extract.IRExpr.sumCase _ {emitIRTyAST A0} {emitIRTyAST B0} {emitIRTyAST C0} {emitIRExprAST u} {emitIRExprAST v} {emitIRExprAST s})"
  | @IRExpr.nil _ A0 =>
      s!"(@Feijoa.Extract.IRExpr.nil _ {emitIRTyAST A0})"
  | @IRExpr.cons _ A0 h t =>
      s!"(@Feijoa.Extract.IRExpr.cons _ {emitIRTyAST A0} {emitIRExprAST h} {emitIRExprAST t})"
  | @IRExpr.listCase _ A0 B0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listCase _ {emitIRTyAST A0} {emitIRTyAST B0} {emitIRExprAST z} {emitIRExprAST c} {emitIRExprAST xs})"
  | @IRExpr.listFold _ A0 B0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listFold _ {emitIRTyAST A0} {emitIRTyAST B0} {emitIRExprAST z} {emitIRExprAST c} {emitIRExprAST xs})"
  | .lam body =>
      s!"(Feijoa.Extract.IRExpr.lam {emitIRExprAST body})"
  | @IRExpr.app _ A0 B0 f u =>
      s!"(@Feijoa.Extract.IRExpr.app _ {emitIRTyAST A0} {emitIRTyAST B0} {emitIRExprAST f} {emitIRExprAST u})"
  | @IRExpr.letIn _ A0 B0 e body =>
      s!"(@Feijoa.Extract.IRExpr.letIn _ {emitIRTyAST A0} {emitIRTyAST B0} {emitIRExprAST e} {emitIRExprAST body})"

/-! ## 2. Native Lean 4 Code Emitter -/

private def lookupVarName {Γ : List IRTy} {A : IRTy} : List String → IRMem Γ A → String
  | name :: _, .here => name
  | _ :: rest, .there m => lookupVarName rest m
  | [], _ => "_unbound"

/-- Emit native Lean 4 code for a `CoreIR` expression, matching `IRExpr.eval`
    definitionally (`rfl`). -/
def emitIRExpr (depth : Nat) (names : List String) {Γ : List IRTy} {A : IRTy} :
    IRExpr Γ A → String
  | .var m => lookupVarName names m
  | .unitLit => "()"
  | .bLit true => "true"
  | .bLit false => "false"
  | .nLit n => s!"({n} : Nat)"
  | .succ e => s!"(Nat.succ {emitIRExpr depth names e})"
  | .ite c t e =>
      s!"(if {emitIRExpr depth names c} then {emitIRExpr depth names t} else {emitIRExpr depth names e})"
  | .natCase z s n =>
      let vk := s!"_v{depth}"
      let ez := emitIRExpr depth names z
      let es := emitIRExpr (depth + 1) (vk :: names) s
      let en := emitIRExpr depth names n
      s!"(Nat.casesOn {en} {ez} (fun ({vk} : Nat) => {es}))"
  | @IRExpr.natFold _ A0 z s n =>
      let vk := s!"_v{depth}"
      let vih := s!"_v{depth + 1}"
      let ez := emitIRExpr depth names z
      let es := emitIRExpr (depth + 2) (vih :: vk :: names) s
      let en := emitIRExpr depth names n
      s!"(Feijoa.Extract.natFoldHost {ez} (fun ({vk} : Nat) ({vih} : {emitIRTy A0}) => {es}) {en})"
  | .pair a b =>
      s!"({emitIRExpr depth names a}, {emitIRExpr depth names b})"
  | .fst p => s!"({emitIRExpr depth names p}.1)"
  | .snd p => s!"({emitIRExpr depth names p}.2)"
  | @IRExpr.inl _ A0 B0 a =>
      s!"((Sum.inl {emitIRExpr depth names a}) : Sum {emitIRTy A0} {emitIRTy B0})"
  | @IRExpr.inr _ A0 B0 b =>
      s!"((Sum.inr {emitIRExpr depth names b}) : Sum {emitIRTy A0} {emitIRTy B0})"
  | @IRExpr.sumCase _ A0 B0 _ u v s =>
      let vx := s!"_v{depth}"
      let es := emitIRExpr depth names s
      let eu := emitIRExpr (depth + 1) (vx :: names) u
      let ev := emitIRExpr (depth + 1) (vx :: names) v
      s!"(Sum.casesOn {es} (fun ({vx} : {emitIRTy A0}) => {eu}) (fun ({vx} : {emitIRTy B0}) => {ev}))"
  | @IRExpr.nil _ A0 =>
      s!"(([] : List {emitIRTy A0}))"
  | .cons h t =>
      s!"(({emitIRExpr depth names h} :: {emitIRExpr depth names t}))"
  | @IRExpr.listCase _ A0 _ z c xs =>
      let vh := s!"_v{depth}"
      let vt := s!"_v{depth + 1}"
      let ez := emitIRExpr depth names z
      let ec := emitIRExpr (depth + 2) (vt :: vh :: names) c
      let exs := emitIRExpr depth names xs
      s!"(List.casesOn {exs} {ez} (fun ({vh} : {emitIRTy A0}) ({vt} : List {emitIRTy A0}) => {ec}))"
  | @IRExpr.listFold _ A0 B0 z c xs =>
      let vh := s!"_v{depth}"
      let vt := s!"_v{depth + 1}"
      let vih := s!"_v{depth + 2}"
      let ez := emitIRExpr depth names z
      let ec := emitIRExpr (depth + 3) (vih :: vt :: vh :: names) c
      let exs := emitIRExpr depth names xs
      s!"(Feijoa.Extract.listFoldHost {ez} (fun ({vh} : {emitIRTy A0}) ({vt} : List {emitIRTy A0}) ({vih} : {emitIRTy B0}) => {ec}) {exs})"
  | @IRExpr.lam _ A0 _ body =>
      let vx := s!"_v{depth}"
      let eb := emitIRExpr (depth + 1) (vx :: names) body
      s!"(fun ({vx} : {emitIRTy A0}) => {eb})"
  | .app f u =>
      s!"({emitIRExpr depth names f} {emitIRExpr depth names u})"
  | @IRExpr.letIn _ A0 _ e body =>
      let vx := s!"_v{depth}"
      let ee := emitIRExpr depth names e
      let eb := emitIRExpr (depth + 1) (vx :: names) body
      s!"(let {vx} : {emitIRTy A0} := {ee}; {eb})"

/-! ## 3. Standalone Runtime Prelude (Zero Imports, Verbatim from `Runtime.lean`) -/

/-- Exact source text of `Feijoa/Extract/Runtime.lean` embedded verbatim at compile time.
    Because `Feijoa.Extract.CoreIR` and `Feijoa.Extract.Codec` import `Feijoa.Extract.Runtime`
    and prove all fold and JSON codec theorems directly about it, standalone binaries run the
    exact verified runtime definitions with zero manual string duplication. -/
def standaloneRuntimePrelude : String :=
  (include_str "Runtime.lean") ++ "\n"

/-! ## 4. Export Metadata & Complete Module Emitter (Standalone or Verification Mode) -/

/-- Provenance and erasure metadata rendered in the emitted Lean module header. -/
structure EmitMeta where
  entry : String
  assumptions : List String := []
  hasErasedInputPreconds : Bool := false
  deriving Repr

/-- Emit a complete Lean 4 module with provenance metadata, `exported`, optional
    `--verify` printed-form check (`exportedIR` + `theorem exported_matches_ir := rfl`),
    and a JSON CLI `main` entry point. -/
def emitLeanModuleWith (info : EmitMeta) (verify : Bool) (prog : ExtractedProg) : String :=
  let irTyStr := emitIRTy prog.sig.toIRTy
  let bodyStr := emitIRExpr 0 [] prog.ir
  let preamble :=
    if verify then
      "import Feijoa.Extract.CoreIR\n" ++
      "import Feijoa.Extract.Codec\n\n"
    else
      standaloneRuntimePrelude
  let assumpsStr :=
    if info.assumptions.isEmpty then "[]"
    else "[" ++ String.intercalate ", " info.assumptions ++ "]"
  let precondStr :=
    if info.hasErasedInputPreconds then
      "yes (caller must satisfy erased source proof obligations)"
    else
      "none"
  let modeStr :=
    if verify then
      "verify (Lean kernel checks printed `exported = IRExpr.eval exportedIR ()` by rfl)"
    else
      "standalone (zero-import; embeds verified Feijoa/Extract/Runtime.lean verbatim; printer, lean -c/leanc, and OS runtime in TCB)"
  let header :=
    preamble ++
    "/-!\n" ++
    "Generated by Feijoa extractor:\n" ++
    s!"- entry: `{info.entry}`\n" ++
    s!"- assumptions: `{assumpsStr}`\n" ++
    s!"- erased-input-preconditions: {precondStr}\n" ++
    s!"- mode: {modeStr}\n" ++
    "-/\n\n" ++
    s!"def exported : {irTyStr} :=\n  {bodyStr}\n"
  let verifyBlock :=
    if verify then
      "\n" ++
      s!"def exportedIR : Feijoa.Extract.IRExpr [] {emitIRTyAST prog.sig.toIRTy} :=\n" ++
      s!"  {emitIRExprAST prog.ir}\n\n" ++
      "theorem exported_matches_ir :\n" ++
      "    exported = Feijoa.Extract.IRExpr.eval exportedIR () :=\n" ++
      "  rfl\n"
    else
      ""
  let sigBlock :=
    "\n" ++
    "def exportSig : Feijoa.Extract.ExportSig :=\n" ++
    s!"  \{ inputs := {emitDataTyListAST prog.sig.inputs}, output := {emitDataTyAST prog.sig.output} }\n\n" ++
    "def main (args : List String) : IO UInt32 := do\n" ++
    "  let inputStr ← match args with\n" ++
    "    | [s] => pure s\n" ++
    "    | [] => do\n" ++
    "        try\n" ++
    "          let stdin ← IO.getStdin\n" ++
    "          stdin.readToEnd\n" ++
    "        catch e =>\n" ++
    "          IO.eprintln s!\"feijoa-extracted: input error: {e}\"\n" ++
    "          return 1\n" ++
    "    | _ => do\n" ++
    "        IO.eprintln \"usage: <extracted> [json-args]\"\n" ++
    "        return 2\n" ++
    "  match Feijoa.Extract.decodeArgsChars exportSig.inputs inputStr.toList with\n" ++
    "  | .error err =>\n" ++
    "      IO.eprintln s!\"feijoa-extracted: decode error: {err.render}\"\n" ++
    "      return 1\n" ++
    "  | .ok vals =>\n" ++
    "      let res := Feijoa.Extract.evalArgs exportSig.inputs exportSig.output exported vals\n" ++
    "      IO.println (String.ofList (Feijoa.Extract.encodeJsonChars exportSig.output res))\n" ++
    "      return 0\n"
  header ++ verifyBlock ++ sigBlock

/-- Backwards-compatible wrapper emitting a module with decoded precondition metadata. -/
def emitLeanModule (entryLabel : String) (verify : Bool) (prog : ExtractedProg) : String :=
  emitLeanModuleWith
    { entry := entryLabel, hasErasedInputPreconds := prog.hasErasedInputPreconds }
    verify prog

end Feijoa.Extract

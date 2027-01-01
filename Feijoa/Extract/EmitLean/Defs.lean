import Feijoa.Extract.Runtime
import Feijoa.Extract.CoreIR.Defs
import Feijoa.Extract.EmitLean.TypeNames
import Feijoa.Extract.Residualize.EntryDefs

namespace Feijoa.Extract

/-!
# Stage 3: Self-Certifying Lean 4 Emitter — Executable Definitions (`Feijoa/Extract/EmitLean/Defs.lean`)

Translates an `ExtractedProg` (a typed closed `CoreIR` expression with
multi-argument observable `ExportSig`) into executable Lean 4 source code:

1. **Intrinsically scoped variable environments (`EnvNames Γ`):**
   Indexed by `Γ : List IRTy` so `lookupVarName` is total with no `"_unbound"`
   fallback and multi-binder extensions (`natFold`, `listCase`, `listFold`) are
   typechecked in exact context order by Lean's kernel (#151).
2. **Linear difference-list emission (`emitIRExprAcc`, `emitIRExprASTAcc`):**
   Accumulates string fragments in `O(|e|)` without intermediate tail-string
   reallocations, proved equal to the direct recursive specifications
   `emitIRExprSpec` and `emitIRExprASTSpec` in `EmitLean/Sound.lean` (#151).
-/

/-! ## 1. Intrinsically Scoped Emitter Environments (`EnvNames`) -/

/-- Type-context-indexed local variable name environment for `CoreIR` emission (#151). -/
inductive EnvNames : List IRTy → Type where
  | nil : EnvNames []
  | cons {A : IRTy} {Γ : List IRTy} (name : String) (rest : EnvNames Γ) : EnvNames (A :: Γ)
  deriving Repr

/-- Total, fallback-free variable lookup over `EnvNames Γ` and `IRMem Γ A` (#151). -/
def lookupVarName : {Γ : List IRTy} → {A : IRTy} → EnvNames Γ → IRMem Γ A → String
  | _ :: _, _, .cons name _, .here => name
  | _ :: _, _, .cons _ rest, .there m => lookupVarName rest m

/-- Fresh variable name `_v<depth>` emitted at binder depth `depth`. -/
def freshVarName (depth : Nat) : String := s!"_v{depth}"

/-! ## 2. Reference Specifications (`*Spec`) & Linear Accumulators (`*Acc`) -/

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

/-- Reference specification for `IRMem` de Bruijn proof terms. -/
def emitIRMemASTSpec {Γ : List IRTy} {A : IRTy} : IRMem Γ A → String
  | .here => "Feijoa.Extract.IRMem.here"
  | .there m => s!"(Feijoa.Extract.IRMem.there {emitIRMemASTSpec m})"

/-- Difference-list accumulator for `emitIRMemAST`. -/
def emitIRMemASTAcc {Γ : List IRTy} {A : IRTy} : IRMem Γ A → List String → List String
  | .here, k => "Feijoa.Extract.IRMem.here" :: k
  | .there m, k => "(Feijoa.Extract.IRMem.there " :: emitIRMemASTAcc m (")" :: k)

/-- Emit the Lean term representing an `IRMem` de Bruijn proof. -/
def emitIRMemAST {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : String :=
  String.join (emitIRMemASTAcc m [])

/-- The Lean function that computes a `NatOp`. -/
def emitNatOp : NatOp → String
  | .add => "Nat.add"
  | .sub => "Nat.sub"
  | .mul => "Nat.mul"
  | .div => "Nat.div"
  | .mod => "Nat.mod"
  | .pow => "Feijoa.Extract.natPowHost"

/-- Emit the Lean term representing a `NatOp`. -/
def emitNatOpAST : NatOp → String
  | .add => "Feijoa.Extract.NatOp.add"
  | .sub => "Feijoa.Extract.NatOp.sub"
  | .mul => "Feijoa.Extract.NatOp.mul"
  | .div => "Feijoa.Extract.NatOp.div"
  | .mod => "Feijoa.Extract.NatOp.mod"
  | .pow => "Feijoa.Extract.NatOp.pow"

/-- Reference specification for emitting the exact `IRExpr` AST as a Lean term. -/
def emitIRExprASTSpec (ty : IRTy → String) {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → String
  | .var m => s!"(Feijoa.Extract.IRExpr.var {emitIRMemASTSpec m})"
  | .unitLit => "Feijoa.Extract.IRExpr.unitLit"
  | .bLit true => "(Feijoa.Extract.IRExpr.bLit true)"
  | .bLit false => "(Feijoa.Extract.IRExpr.bLit false)"
  | .nLit n => s!"(Feijoa.Extract.IRExpr.nLit {n})"
  | .succ e => s!"(Feijoa.Extract.IRExpr.succ {emitIRExprASTSpec ty e})"
  | .natOp o a b =>
      s!"(Feijoa.Extract.IRExpr.natOp {emitNatOpAST o} {emitIRExprASTSpec ty a} {emitIRExprASTSpec ty b})"
  | .ite c t e =>
      s!"(Feijoa.Extract.IRExpr.ite {emitIRExprASTSpec ty c} {emitIRExprASTSpec ty t} {emitIRExprASTSpec ty e})"
  | .natCase z s n =>
      s!"(Feijoa.Extract.IRExpr.natCase {emitIRExprASTSpec ty z} {emitIRExprASTSpec ty s} {emitIRExprASTSpec ty n})"
  | .natFold z s n =>
      s!"(Feijoa.Extract.IRExpr.natFold {emitIRExprASTSpec ty z} {emitIRExprASTSpec ty s} {emitIRExprASTSpec ty n})"
  | .natFoldFun z s n =>
      s!"(Feijoa.Extract.IRExpr.natFoldFun {emitIRExprASTSpec ty z} {emitIRExprASTSpec ty s} {emitIRExprASTSpec ty n})"
  | .pair a b =>
      s!"(Feijoa.Extract.IRExpr.pair {emitIRExprASTSpec ty a} {emitIRExprASTSpec ty b})"
  | @IRExpr.fst _ A0 B0 p =>
      s!"(@Feijoa.Extract.IRExpr.fst _ {ty A0} {ty B0} {emitIRExprASTSpec ty p})"
  | @IRExpr.snd _ A0 B0 p =>
      s!"(@Feijoa.Extract.IRExpr.snd _ {ty A0} {ty B0} {emitIRExprASTSpec ty p})"
  | @IRExpr.inl _ A0 B0 a =>
      s!"(@Feijoa.Extract.IRExpr.inl _ {ty A0} {ty B0} {emitIRExprASTSpec ty a})"
  | @IRExpr.inr _ A0 B0 b =>
      s!"(@Feijoa.Extract.IRExpr.inr _ {ty A0} {ty B0} {emitIRExprASTSpec ty b})"
  | @IRExpr.sumCase _ A0 B0 C0 u v s =>
      s!"(@Feijoa.Extract.IRExpr.sumCase _ {ty A0} {ty B0} {ty C0} {emitIRExprASTSpec ty u} {emitIRExprASTSpec ty v} {emitIRExprASTSpec ty s})"
  | @IRExpr.nil _ A0 =>
      s!"(@Feijoa.Extract.IRExpr.nil _ {ty A0})"
  | @IRExpr.cons _ A0 h t =>
      s!"(@Feijoa.Extract.IRExpr.cons _ {ty A0} {emitIRExprASTSpec ty h} {emitIRExprASTSpec ty t})"
  | @IRExpr.listCase _ A0 B0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listCase _ {ty A0} {ty B0} {emitIRExprASTSpec ty z} {emitIRExprASTSpec ty c} {emitIRExprASTSpec ty xs})"
  | @IRExpr.listFold _ A0 B0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listFold _ {ty A0} {ty B0} {emitIRExprASTSpec ty z} {emitIRExprASTSpec ty c} {emitIRExprASTSpec ty xs})"
  | @IRExpr.listFoldFun _ A0 B0 C0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listFoldFun _ {ty A0} {ty B0} {ty C0} {emitIRExprASTSpec ty z} {emitIRExprASTSpec ty c} {emitIRExprASTSpec ty xs})"
  | .natFoldStop z s n =>
      s!"(Feijoa.Extract.IRExpr.natFoldStop {emitIRExprASTSpec ty z} {emitIRExprASTSpec ty s} {emitIRExprASTSpec ty n})"
  | @IRExpr.listFoldStop _ A0 B0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listFoldStop _ {ty A0} {ty B0} {emitIRExprASTSpec ty z} {emitIRExprASTSpec ty c} {emitIRExprASTSpec ty xs})"
  | .lam body =>
      s!"(Feijoa.Extract.IRExpr.lam {emitIRExprASTSpec ty body})"
  | @IRExpr.app _ A0 B0 f u =>
      s!"(@Feijoa.Extract.IRExpr.app _ {ty A0} {ty B0} {emitIRExprASTSpec ty f} {emitIRExprASTSpec ty u})"
  | @IRExpr.letIn _ A0 B0 e body =>
      s!"(@Feijoa.Extract.IRExpr.letIn _ {ty A0} {ty B0} {emitIRExprASTSpec ty e} {emitIRExprASTSpec ty body})"

/-- Linear difference-list accumulator for `emitIRExprAST` (#151). -/
def emitIRExprASTAcc (ty : IRTy → String) {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → List String → List String
  | .var m, k => "(Feijoa.Extract.IRExpr.var " :: emitIRMemASTAcc m (")" :: k)
  | .unitLit, k => "Feijoa.Extract.IRExpr.unitLit" :: k
  | .bLit true, k => "(Feijoa.Extract.IRExpr.bLit true)" :: k
  | .bLit false, k => "(Feijoa.Extract.IRExpr.bLit false)" :: k
  | .nLit n, k => "(Feijoa.Extract.IRExpr.nLit " :: toString n :: ")" :: k
  | .succ e, k => "(Feijoa.Extract.IRExpr.succ " :: emitIRExprASTAcc ty e (")" :: k)
  | .natOp o a b, k =>
      "(Feijoa.Extract.IRExpr.natOp " :: emitNatOpAST o :: " " ::
        emitIRExprASTAcc ty a (" " :: emitIRExprASTAcc ty b (")" :: k))
  | .ite c t e, k =>
      "(Feijoa.Extract.IRExpr.ite " ::
        emitIRExprASTAcc ty c (" " :: emitIRExprASTAcc ty t (" " :: emitIRExprASTAcc ty e (")" :: k)))
  | .natCase z s n, k =>
      "(Feijoa.Extract.IRExpr.natCase " ::
        emitIRExprASTAcc ty z (" " :: emitIRExprASTAcc ty s (" " :: emitIRExprASTAcc ty n (")" :: k)))
  | .natFold z s n, k =>
      "(Feijoa.Extract.IRExpr.natFold " ::
        emitIRExprASTAcc ty z (" " :: emitIRExprASTAcc ty s (" " :: emitIRExprASTAcc ty n (")" :: k)))
  | .natFoldFun z s n, k =>
      "(Feijoa.Extract.IRExpr.natFoldFun " ::
        emitIRExprASTAcc ty z (" " :: emitIRExprASTAcc ty s (" " :: emitIRExprASTAcc ty n (")" :: k)))
  | .pair a b, k =>
      "(Feijoa.Extract.IRExpr.pair " :: emitIRExprASTAcc ty a (" " :: emitIRExprASTAcc ty b (")" :: k))
  | @IRExpr.fst _ A0 B0 p, k =>
      "(@Feijoa.Extract.IRExpr.fst _ " ::
        ty A0 :: (" " :: ty B0 :: (" " :: emitIRExprASTAcc ty p (")" :: k)))
  | @IRExpr.snd _ A0 B0 p, k =>
      "(@Feijoa.Extract.IRExpr.snd _ " ::
        ty A0 :: (" " :: ty B0 :: (" " :: emitIRExprASTAcc ty p (")" :: k)))
  | @IRExpr.inl _ A0 B0 a, k =>
      "(@Feijoa.Extract.IRExpr.inl _ " ::
        ty A0 :: (" " :: ty B0 :: (" " :: emitIRExprASTAcc ty a (")" :: k)))
  | @IRExpr.inr _ A0 B0 b, k =>
      "(@Feijoa.Extract.IRExpr.inr _ " ::
        ty A0 :: (" " :: ty B0 :: (" " :: emitIRExprASTAcc ty b (")" :: k)))
  | @IRExpr.sumCase _ A0 B0 C0 u v s, k =>
      "(@Feijoa.Extract.IRExpr.sumCase _ " ::
        ty A0 :: (" " :: ty B0 :: (" " :: ty C0 :: (" " ::
          emitIRExprASTAcc ty u (" " :: emitIRExprASTAcc ty v (" " :: emitIRExprASTAcc ty s (")" :: k))))))
  | @IRExpr.nil _ A0, k =>
      "(@Feijoa.Extract.IRExpr.nil _ " :: ty A0 :: (")" :: k)
  | @IRExpr.cons _ A0 h t, k =>
      "(@Feijoa.Extract.IRExpr.cons _ " ::
        ty A0 :: (" " :: emitIRExprASTAcc ty h (" " :: emitIRExprASTAcc ty t (")" :: k)))
  | @IRExpr.listCase _ A0 B0 z c xs, k =>
      "(@Feijoa.Extract.IRExpr.listCase _ " ::
        ty A0 :: (" " :: ty B0 :: (" " ::
          emitIRExprASTAcc ty z (" " :: emitIRExprASTAcc ty c (" " :: emitIRExprASTAcc ty xs (")" :: k)))))
  | @IRExpr.listFold _ A0 B0 z c xs, k =>
      "(@Feijoa.Extract.IRExpr.listFold _ " ::
        ty A0 :: (" " :: ty B0 :: (" " ::
          emitIRExprASTAcc ty z (" " :: emitIRExprASTAcc ty c (" " :: emitIRExprASTAcc ty xs (")" :: k)))))
  | @IRExpr.listFoldFun _ A0 B0 C0 z c xs, k =>
      "(@Feijoa.Extract.IRExpr.listFoldFun _ " ::
        ty A0 :: (" " :: ty B0 :: (" " :: ty C0 :: (" " ::
          emitIRExprASTAcc ty z (" " :: emitIRExprASTAcc ty c (" " :: emitIRExprASTAcc ty xs (")" :: k))))))
  | .natFoldStop z s n, k =>
      "(Feijoa.Extract.IRExpr.natFoldStop " ::
        emitIRExprASTAcc ty z (" " :: emitIRExprASTAcc ty s (" " :: emitIRExprASTAcc ty n (")" :: k)))
  | @IRExpr.listFoldStop _ A0 B0 z c xs, k =>
      "(@Feijoa.Extract.IRExpr.listFoldStop _ " ::
        ty A0 :: (" " :: ty B0 :: (" " ::
          emitIRExprASTAcc ty z (" " :: emitIRExprASTAcc ty c (" " :: emitIRExprASTAcc ty xs (")" :: k)))))
  | .lam body, k =>
      "(Feijoa.Extract.IRExpr.lam " :: emitIRExprASTAcc ty body (")" :: k)
  | @IRExpr.app _ A0 B0 f u, k =>
      "(@Feijoa.Extract.IRExpr.app _ " ::
        ty A0 :: (" " :: ty B0 :: (" " ::
          emitIRExprASTAcc ty f (" " :: emitIRExprASTAcc ty u (")" :: k))))
  | @IRExpr.letIn _ A0 B0 e body, k =>
      "(@Feijoa.Extract.IRExpr.letIn _ " ::
        ty A0 :: (" " :: ty B0 :: (" " ::
          emitIRExprASTAcc ty e (" " :: emitIRExprASTAcc ty body (")" :: k))))

/-- Emit the exact `IRExpr` AST as a Lean term in linear time (#151), with `ty A` where it has the type `A`. -/
def emitIRExprAST (ty : IRTy → String) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : String :=
  String.join (emitIRExprASTAcc ty e [])

/-! ## 3. Native Lean 4 Code Emitter (`emitIRExprSpec`, `emitIRExprAcc`, `emitIRExpr`) -/

/-- Reference specification for native Lean 4 code emission over typed `EnvNames Γ` (#151). -/
def emitIRExprSpec (ty : IRTy → String) (depth : Nat) {Γ : List IRTy} {A : IRTy} (names : EnvNames Γ) :
    IRExpr Γ A → String
  | .var m => lookupVarName names m
  | .unitLit => "()"
  | .bLit true => "true"
  | .bLit false => "false"
  | .nLit n => s!"({n} : Nat)"
  | .succ e => s!"(Nat.succ {emitIRExprSpec ty depth names e})"
  | .natOp o a b =>
      s!"({emitNatOp o} {emitIRExprSpec ty depth names a} {emitIRExprSpec ty depth names b})"
  | .ite c t e =>
      s!"(if (id {emitIRExprSpec ty depth names c} : Bool) then {emitIRExprSpec ty depth names t} else {emitIRExprSpec ty depth names e})"
  | @IRExpr.natCase _ A0 z s n =>
      let vk := freshVarName depth
      let ez := emitIRExprSpec ty depth names z
      let es := emitIRExprSpec ty (depth + 1) (.cons vk names) s
      let en := emitIRExprSpec ty depth names n
      s!"(Nat.casesOn {en} {ez} (fun ({vk} : Nat) => {es}) : {ty A0})"
  | @IRExpr.natFold _ A0 z s n =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      let ez := emitIRExprSpec ty depth names z
      let es := emitIRExprSpec ty (depth + 2) (.cons vih (.cons vk names)) s
      let en := emitIRExprSpec ty depth names n
      s!"(Feijoa.Extract.natFoldHost {ez} (fun ({vk} : Nat) ({vih} : {ty A0}) => {es}) {en})"
  | @IRExpr.natFoldFun _ A0 B0 z s n =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      let va := freshVarName (depth + 2)
      let ez := emitIRExprSpec ty depth names z
      let es := emitIRExprSpec ty (depth + 3) (.cons va (.cons vih (.cons vk names))) s
      let en := emitIRExprSpec ty depth names n
      s!"(Feijoa.Extract.natFoldFunHost {ez} (fun ({vk} : Nat) ({vih} : ({ty A0} → {ty B0})) ({va} : {ty A0}) => {es}) {en})"
  | .pair a b =>
      s!"({emitIRExprSpec ty depth names a}, {emitIRExprSpec ty depth names b})"
  | .fst p => s!"({emitIRExprSpec ty depth names p}.1)"
  | .snd p => s!"({emitIRExprSpec ty depth names p}.2)"
  | @IRExpr.inl _ A0 B0 a =>
      s!"((Sum.inl {emitIRExprSpec ty depth names a}) : Sum {ty A0} {ty B0})"
  | @IRExpr.inr _ A0 B0 b =>
      s!"((Sum.inr {emitIRExprSpec ty depth names b}) : Sum {ty A0} {ty B0})"
  | @IRExpr.sumCase _ A0 B0 C0 u v s =>
      let vx := freshVarName depth
      let es := emitIRExprSpec ty depth names s
      let eu := emitIRExprSpec ty (depth + 1) (.cons vx names) u
      let ev := emitIRExprSpec ty (depth + 1) (.cons vx names) v
      s!"(Sum.casesOn {es} (fun ({vx} : {ty A0}) => {eu}) (fun ({vx} : {ty B0}) => {ev}) : {ty C0})"
  | @IRExpr.nil _ A0 =>
      s!"(([] : List {ty A0}))"
  | .cons h t =>
      s!"(({emitIRExprSpec ty depth names h} :: {emitIRExprSpec ty depth names t}))"
  | @IRExpr.listCase _ A0 B0 z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let ez := emitIRExprSpec ty depth names z
      let ec := emitIRExprSpec ty (depth + 2) (.cons vt (.cons vh names)) c
      let exs := emitIRExprSpec ty depth names xs
      s!"(List.casesOn {exs} {ez} (fun ({vh} : {ty A0}) ({vt} : List {ty A0}) => {ec}) : {ty B0})"
  | @IRExpr.listFold _ A0 B0 z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      let ez := emitIRExprSpec ty depth names z
      let ec := emitIRExprSpec ty (depth + 3) (.cons vih (.cons vt (.cons vh names))) c
      let exs := emitIRExprSpec ty depth names xs
      s!"(Feijoa.Extract.listFoldHost {ez} (fun ({vh} : {ty A0}) ({vt} : List {ty A0}) ({vih} : {ty B0}) => {ec}) {exs})"
  | @IRExpr.listFoldFun _ A0 B0 C0 z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      let vb := freshVarName (depth + 3)
      let ez := emitIRExprSpec ty depth names z
      let ec := emitIRExprSpec ty (depth + 4) (.cons vb (.cons vih (.cons vt (.cons vh names)))) c
      let exs := emitIRExprSpec ty depth names xs
      s!"(Feijoa.Extract.listFoldFunHost {ez} (fun ({vh} : {ty A0}) ({vt} : List {ty A0}) ({vih} : ({ty B0} → {ty C0})) ({vb} : {ty B0}) => {ec}) {exs})"
  | .natFoldStop z s n =>
      let vk := freshVarName depth
      let ez := emitIRExprSpec ty depth names z
      let es := emitIRExprSpec ty (depth + 1) (.cons vk names) s
      let en := emitIRExprSpec ty depth names n
      s!"(Feijoa.Extract.natFoldStopHost (fun (_ : Unit) => {ez}) (fun ({vk} : Nat) => {es}) {en})"
  | @IRExpr.listFoldStop _ A0 _ z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let ez := emitIRExprSpec ty depth names z
      let ec := emitIRExprSpec ty (depth + 2) (.cons vt (.cons vh names)) c
      let exs := emitIRExprSpec ty depth names xs
      s!"(Feijoa.Extract.listFoldStopHost (fun (_ : Unit) => {ez}) (fun ({vh} : {ty A0}) ({vt} : List {ty A0}) => {ec}) {exs})"
  | @IRExpr.lam _ A0 _ body =>
      let vx := freshVarName depth
      let eb := emitIRExprSpec ty (depth + 1) (.cons vx names) body
      s!"(fun ({vx} : {ty A0}) => {eb})"
  | .app f u =>
      s!"({emitIRExprSpec ty depth names f} {emitIRExprSpec ty depth names u})"
  | @IRExpr.letIn _ A0 _ e body =>
      let vx := freshVarName depth
      let ee := emitIRExprSpec ty depth names e
      let eb := emitIRExprSpec ty (depth + 1) (.cons vx names) body
      s!"(let {vx} : {ty A0} := {ee}; {eb})"

/-- Linear-time difference-list accumulator for `emitIRExpr` (#151). Every `casesOn` carries its type,
    because Lean refuses one whose type the context does not give, as under a projection (#591). The
    condition of an `if` carries its type because Lean would elaborate it as a proposition (#562), and stands
    under `id` because Lean finds no decision procedure for a condition that begins with a `let`. -/
def emitIRExprAcc (ty : IRTy → String) (depth : Nat) {Γ : List IRTy} {A : IRTy} (names : EnvNames Γ) :
    IRExpr Γ A → List String → List String
  | .var m, k => lookupVarName names m :: k
  | .unitLit, k => "()" :: k
  | .bLit true, k => "true" :: k
  | .bLit false, k => "false" :: k
  | .nLit n, k => "(" :: toString n :: " : Nat)" :: k
  | .succ e, k => "(Nat.succ " :: emitIRExprAcc ty depth names e (")" :: k)
  | .natOp o a b, k =>
      "(" :: emitNatOp o :: " " :: emitIRExprAcc ty depth names a
        (" " :: emitIRExprAcc ty depth names b (")" :: k))
  | .ite c t e, k =>
      "(if (id " :: emitIRExprAcc ty depth names c
        (" : Bool) then " :: emitIRExprAcc ty depth names t
          (" else " :: emitIRExprAcc ty depth names e (")" :: k)))
  | @IRExpr.natCase _ A0 z s n, k =>
      let vk := freshVarName depth
      "(Nat.casesOn " :: emitIRExprAcc ty depth names n
        (" " :: emitIRExprAcc ty depth names z
          (" (fun (" :: vk :: " : Nat) => " ::
            emitIRExprAcc ty (depth + 1) (.cons vk names) s (") : " :: ty A0 :: (")" :: k))))
  | @IRExpr.natFold _ A0 z s n, k =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      "(Feijoa.Extract.natFoldHost " :: emitIRExprAcc ty depth names z
        (" (fun (" :: vk :: " : Nat) (" :: vih :: " : " ::
          ty A0 :: (") => " ::
            emitIRExprAcc ty (depth + 2) (.cons vih (.cons vk names)) s
              (") " :: emitIRExprAcc ty depth names n (")" :: k))))
  | @IRExpr.natFoldFun _ A0 B0 z s n, k =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      let va := freshVarName (depth + 2)
      "(Feijoa.Extract.natFoldFunHost " :: emitIRExprAcc ty depth names z
        (" (fun (" :: vk :: " : Nat) (" :: vih :: " : (" ::
          ty A0 :: (" → " :: ty B0 :: (")) (" :: va :: " : " ::
            ty A0 :: (") => " ::
              emitIRExprAcc ty (depth + 3) (.cons va (.cons vih (.cons vk names))) s
                (") " :: emitIRExprAcc ty depth names n (")" :: k))))))
  | .pair a b, k =>
      "(" :: emitIRExprAcc ty depth names a (", " :: emitIRExprAcc ty depth names b (")" :: k))
  | .fst p, k => "(" :: emitIRExprAcc ty depth names p (".1)" :: k)
  | .snd p, k => "(" :: emitIRExprAcc ty depth names p (".2)" :: k)
  | @IRExpr.inl _ A0 B0 a, k =>
      "((Sum.inl " :: emitIRExprAcc ty depth names a
        (") : Sum " :: ty A0 :: (" " :: ty B0 :: (")" :: k)))
  | @IRExpr.inr _ A0 B0 b, k =>
      "((Sum.inr " :: emitIRExprAcc ty depth names b
        (") : Sum " :: ty A0 :: (" " :: ty B0 :: (")" :: k)))
  | @IRExpr.sumCase _ A0 B0 C0 u v s, k =>
      let vx := freshVarName depth
      "(Sum.casesOn " :: emitIRExprAcc ty depth names s
        (" (fun (" :: vx :: " : " :: ty A0 :: (") => " ::
          emitIRExprAcc ty (depth + 1) (.cons vx names) u
            (") (fun (" :: vx :: " : " :: ty B0 :: (") => " ::
              emitIRExprAcc ty (depth + 1) (.cons vx names) v
                (") : " :: ty C0 :: (")" :: k))))))
  | @IRExpr.nil _ A0, k =>
      "(([] : List " :: ty A0 :: ("))" :: k)
  | .cons h t, k =>
      "((" :: emitIRExprAcc ty depth names h (" :: " :: emitIRExprAcc ty depth names t ("))" :: k))
  | @IRExpr.listCase _ A0 B0 z c xs, k =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      "(List.casesOn " :: emitIRExprAcc ty depth names xs
        (" " :: emitIRExprAcc ty depth names z
          (" (fun (" :: vh :: " : " :: ty A0 :: (") (" :: vt :: " : List " ::
            ty A0 :: (") => " ::
              emitIRExprAcc ty (depth + 2) (.cons vt (.cons vh names)) c
                (") : " :: ty B0 :: (")" :: k))))))
  | @IRExpr.listFold _ A0 B0 z c xs, k =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      "(Feijoa.Extract.listFoldHost " :: emitIRExprAcc ty depth names z
        (" (fun (" :: vh :: " : " :: ty A0 :: (") (" :: vt :: " : List " ::
          ty A0 :: (") (" :: vih :: " : " :: ty B0 :: (") => " ::
            emitIRExprAcc ty (depth + 3) (.cons vih (.cons vt (.cons vh names))) c
              (") " :: emitIRExprAcc ty depth names xs (")" :: k))))))
  | @IRExpr.listFoldFun _ A0 B0 C0 z c xs, k =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      let vb := freshVarName (depth + 3)
      "(Feijoa.Extract.listFoldFunHost " :: emitIRExprAcc ty depth names z
        (" (fun (" :: vh :: " : " :: ty A0 :: (") (" :: vt :: " : List " ::
          ty A0 :: (") (" :: vih :: " : (" :: ty B0 :: (" → " :: ty C0 :: (")) (" ::
            vb :: " : " :: ty B0 :: (") => " ::
              emitIRExprAcc ty (depth + 4) (.cons vb (.cons vih (.cons vt (.cons vh names)))) c
                (") " :: emitIRExprAcc ty depth names xs (")" :: k))))))))
  | .natFoldStop z s n, k =>
      let vk := freshVarName depth
      "(Feijoa.Extract.natFoldStopHost (fun (_ : Unit) => " :: emitIRExprAcc ty depth names z
        (") (fun (" :: vk :: " : Nat) => " ::
          emitIRExprAcc ty (depth + 1) (.cons vk names) s
            (") " :: emitIRExprAcc ty depth names n (")" :: k)))
  | @IRExpr.listFoldStop _ A0 _ z c xs, k =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      "(Feijoa.Extract.listFoldStopHost (fun (_ : Unit) => " :: emitIRExprAcc ty depth names z
        (") (fun (" :: vh :: " : " :: ty A0 :: (") (" :: vt :: " : List " ::
          ty A0 :: (") => " ::
            emitIRExprAcc ty (depth + 2) (.cons vt (.cons vh names)) c
              (") " :: emitIRExprAcc ty depth names xs (")" :: k)))))
  | @IRExpr.lam _ A0 _ body, k =>
      let vx := freshVarName depth
      "(fun (" :: vx :: " : " :: ty A0 :: (") => " ::
        emitIRExprAcc ty (depth + 1) (.cons vx names) body (")" :: k))
  | .app f u, k =>
      "(" :: emitIRExprAcc ty depth names f (" " :: emitIRExprAcc ty depth names u (")" :: k))
  | @IRExpr.letIn _ A0 _ e body, k =>
      let vx := freshVarName depth
      "(let " :: vx :: " : " :: ty A0 :: (" := " ::
        emitIRExprAcc ty depth names e ("; " ::
          emitIRExprAcc ty (depth + 1) (.cons vx names) body (")" :: k)))

/-- Emit native Lean 4 code for a `CoreIR` expression in linear time (#151),
    matching `IRExpr.eval` definitionally (`rfl`). It has `ty A` where it needs the type `A`. -/
def emitIRExpr (ty : IRTy → String) (depth : Nat) {Γ : List IRTy} {A : IRTy} (names : EnvNames Γ)
    (e : IRExpr Γ A) : String :=
  String.join (emitIRExprAcc ty depth names e [])

/-! ## 4. The Types of the Program, Each Written Once (`TypeNames.lean`) -/

/-- The types that `emitIRExprSpec` writes, and with `ast` also those that `emitIRExprASTSpec` writes. -/
def IRExpr.types (ast : Bool) {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → List IRTy → List IRTy
  | .var _, k | .unitLit, k | .bLit _, k | .nLit _, k => k
  | .succ e, k => e.types ast k
  | .natOp _ a b, k | .pair a b, k => a.types ast (b.types ast k)
  | .ite c t e, k => c.types ast (t.types ast (e.types ast k))
  | .natFoldStop z s n, k => z.types ast (s.types ast (n.types ast k))
  | @IRExpr.natCase _ A0 z s n, k | @IRExpr.natFold _ A0 z s n, k =>
      A0 :: z.types ast (s.types ast (n.types ast k))
  | @IRExpr.natFoldFun _ A0 B0 z s n, k => A0 :: B0 :: z.types ast (s.types ast (n.types ast k))
  | @IRExpr.fst _ A0 B0 p, k | @IRExpr.snd _ A0 B0 p, k =>
      if ast then A0 :: B0 :: p.types ast k else p.types ast k
  | @IRExpr.inl _ A0 B0 a, k | @IRExpr.inr _ A0 B0 a, k => A0 :: B0 :: a.types ast k
  | @IRExpr.sumCase _ A0 B0 C0 u v s, k => A0 :: B0 :: C0 :: u.types ast (v.types ast (s.types ast k))
  | @IRExpr.nil _ A0, k => A0 :: k
  | @IRExpr.cons _ A0 h t, k =>
      if ast then A0 :: h.types ast (t.types ast k) else h.types ast (t.types ast k)
  | @IRExpr.listCase _ A0 B0 z c xs, k | @IRExpr.listFold _ A0 B0 z c xs, k =>
      A0 :: B0 :: z.types ast (c.types ast (xs.types ast k))
  | @IRExpr.listFoldFun _ A0 B0 C0 z c xs, k => A0 :: B0 :: C0 :: z.types ast (c.types ast (xs.types ast k))
  | @IRExpr.listFoldStop _ A0 B0 z c xs, k =>
      if ast then A0 :: B0 :: z.types ast (c.types ast (xs.types ast k))
      else A0 :: z.types ast (c.types ast (xs.types ast k))
  | @IRExpr.lam _ A0 _ body, k => A0 :: body.types ast k
  | @IRExpr.app _ A0 B0 f u, k =>
      if ast then A0 :: B0 :: f.types ast (u.types ast k) else f.types ast (u.types ast k)
  | @IRExpr.letIn _ A0 B0 e body, k =>
      if ast then A0 :: B0 :: e.types ast (body.types ast k) else A0 :: e.types ast (body.types ast k)

/-- A type with names as a Lean type. The type with the name `n` is `T<n>`. -/
def emitTyRef : TyRef → String
  | .name n => s!"T{n}"
  | .unit => "Unit"
  | .bool => "Bool"
  | .nat => "Nat"
  | .pair A B => s!"({emitTyRef A} × {emitTyRef B})"
  | .sum A B => s!"(Sum {emitTyRef A} {emitTyRef B})"
  | .list A => s!"(List {emitTyRef A})"
  | .arr A B => s!"({emitTyRef A} → {emitTyRef B})"

/-- A type with names as a Lean term for the `IRTy`. The type with the name `n` is `T<n>.ir`. -/
def emitTyRefAST : TyRef → String
  | .name n => s!"T{n}.ir"
  | .unit => "Feijoa.Extract.IRTy.unit"
  | .bool => "Feijoa.Extract.IRTy.bool"
  | .nat => "Feijoa.Extract.IRTy.nat"
  | .pair A B => s!"(Feijoa.Extract.IRTy.pair {emitTyRefAST A} {emitTyRefAST B})"
  | .sum A B => s!"(Feijoa.Extract.IRTy.sum {emitTyRefAST A} {emitTyRefAST B})"
  | .list A => s!"(Feijoa.Extract.IRTy.list {emitTyRefAST A})"
  | .arr A B => s!"(Feijoa.Extract.IRTy.arr {emitTyRefAST A} {emitTyRefAST B})"

/-- The definitions of the names `n - 1`, …, `1`, `0`, which stand in the list in this order, before the text `k`. Lean's
    code generator puts the body of an `abbrev` in its place, with those of the names in it, and gives up at a depth of about
    30 names. So `T<n>.ir`, which is a value, is a `@[reducible] def`. -/
def emitTypeDefsAcc (ast : Bool) : (n : Nat) → List TyRef → List String → List String
  | n + 1, r :: rs, k =>
      emitTypeDefsAcc ast n rs (s!"abbrev T{n} : Type := {emitTyRef r}\n" ::
        if ast then s!"@[reducible] def T{n}.ir : Feijoa.Extract.IRTy := {emitTyRefAST r}\n" :: k else k)
  | _, _, k => k

/-- The types that `emitExported` writes, and with `ast` also those that `emitExportedIR` writes. -/
def ExtractedProg.types (ast : Bool) (prog : ExtractedProg) : List IRTy :=
  prog.sig.toIRTy :: prog.ir.types ast []

/-- The program as Lean code, after the definitions of its types. `t` has `prog.types ast`. -/
def emitExported (ast : Bool) (t : TyTable) (prog : ExtractedProg) : String :=
  let ty := fun A => emitTyRef (t.ref A)
  String.join (emitTypeDefsAcc ast t.named t.defs
    ["def exported : ", ty prog.sig.toIRTy, " :=\n  ", emitIRExpr ty 0 .nil prog.ir, "\n"])

/-- The program as a Lean term for its `IRExpr`, for `--verify`. `t` has `prog.types true`. -/
def emitExportedIR (t : TyTable) (prog : ExtractedProg) : String :=
  let ty := fun A => emitTyRefAST (t.ref A)
  s!"def exportedIR : Feijoa.Extract.IRExpr [] {ty prog.sig.toIRTy} :=\n  {emitIRExprAST ty prog.ir}\n"

/-! ## 5. Standalone Runtime Prelude (Zero Imports, Verbatim from `Runtime.lean`) -/

/-- Exact source text of `Feijoa/Extract/Runtime.lean` embedded verbatim at compile time. -/
def standaloneRuntimePrelude : String :=
  (include_str "../Runtime.lean") ++ "\n"

/-! ## 6. Export Metadata & Complete Module Emitter (Standalone or Verification Mode) -/

/-- Provenance and erasure metadata rendered in the emitted Lean module header. -/
structure EmitMeta where
  entry : String
  assumptions : List String := []
  hasErasedInputPreconds : Bool := false
  deriving Repr

/-- Emit a complete Lean 4 module with provenance metadata, `exported`, optional
    `--verify` printed-form check (`exportedIR` + `theorem exported_matches_ir`, closed by
    `kernel_rfl` so only the kernel checks the `Eq.refl`, issue #261),
    and a JSON CLI `main` entry point. `main` is one call to `exportedMain` (`Runtime.lean`),
    whose pure step `runExportedChars` is the function `feijoa extract --run` calls (#411). -/
def emitLeanModuleWith (info : EmitMeta) (verify : Bool) (prog : ExtractedProg) : String :=
  let types := TyTable.addAll (prog.types verify) {}
  let preamble :=
    if verify then
      "import Feijoa.Extract.CoreIR\n" ++
      "import Feijoa.Extract.Codec\n" ++
      "import Feijoa.Extract.KernelRfl\n\n"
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
      "verify (Lean kernel checks printed `exported = IRExpr.eval exportedIR ()` by Eq.refl, via kernel_rfl)"
    else
      "standalone (zero-import; embeds verified Feijoa/Extract/Runtime.lean verbatim; printer, lean -c/leanc, and OS runtime in TCB)"
  -- To see that two types are equal, Lean goes through the chain of names, and then through the type.
  -- The check by the kernel keeps Lean's default limits: where it doesn't stop soon, it takes gigabytes (#739).
  let (limits, defaults) := if types.named = 0 then ("", "") else
    ("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n",
     "  set_option maxRecDepth 512 in\n  set_option maxHeartbeats 200000 in\n")
  let header :=
    preamble ++
    "/-!\n" ++
    "Generated by Feijoa extractor:\n" ++
    s!"- entry: `{info.entry}`\n" ++
    s!"- assumptions: `{assumpsStr}`\n" ++
    s!"- erased-input-preconditions: {precondStr}\n" ++
    s!"- mode: {modeStr}\n" ++
    "-/\n\n" ++
    limits ++
    emitExported verify types prog
  let verifyBlock :=
    if verify then
      "\n" ++
      emitExportedIR types prog ++ "\n" ++
      "theorem exported_matches_ir :\n" ++
      "    exported = Feijoa.Extract.IRExpr.eval exportedIR () := by\n" ++
      defaults ++
      "  kernel_rfl\n"
    else
      ""
  let sigBlock :=
    "\n" ++
    "def exportSig : Feijoa.Extract.ExportSig :=\n" ++
    s!"  \{ inputs := {emitDataTyListAST prog.sig.inputs}, output := {emitDataTyAST prog.sig.output} }\n\n" ++
    "def main (args : List String) : IO UInt32 :=\n" ++
    "  Feijoa.Extract.exportedMain exportSig exported args\n"
  header ++ verifyBlock ++ sigBlock

end Feijoa.Extract

import Feijoa.Extract.Runtime
import Feijoa.Extract.CoreIR.Defs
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

/-- Reference specification for native Lean host types corresponding to `IRTy`. -/
def emitIRTySpec : IRTy → String
  | .unit => "Unit"
  | .bool => "Bool"
  | .nat => "Nat"
  | .pair A B => s!"({emitIRTySpec A} × {emitIRTySpec B})"
  | .sum A B => s!"(Sum {emitIRTySpec A} {emitIRTySpec B})"
  | .list A => s!"(List {emitIRTySpec A})"
  | .arr A B => s!"({emitIRTySpec A} → {emitIRTySpec B})"

/-- Difference-list accumulator for `emitIRTy`. -/
def emitIRTyAcc : IRTy → List String → List String
  | .unit, k => "Unit" :: k
  | .bool, k => "Bool" :: k
  | .nat, k => "Nat" :: k
  | .pair A B, k => "(" :: emitIRTyAcc A (" × " :: emitIRTyAcc B (")" :: k))
  | .sum A B, k => "(Sum " :: emitIRTyAcc A (" " :: emitIRTyAcc B (")" :: k))
  | .list A, k => "(List " :: emitIRTyAcc A (")" :: k)
  | .arr A B, k => "(" :: emitIRTyAcc A (" → " :: emitIRTyAcc B (")" :: k))

/-- Emit the native Lean host type corresponding to an `IRTy`. -/
def emitIRTy (A : IRTy) : String :=
  String.join (emitIRTyAcc A [])

/-- Reference specification for Lean terms representing `IRTy` values. -/
def emitIRTyASTSpec : IRTy → String
  | .unit => "Feijoa.Extract.IRTy.unit"
  | .bool => "Feijoa.Extract.IRTy.bool"
  | .nat => "Feijoa.Extract.IRTy.nat"
  | .pair A B => s!"(Feijoa.Extract.IRTy.pair {emitIRTyASTSpec A} {emitIRTyASTSpec B})"
  | .sum A B => s!"(Feijoa.Extract.IRTy.sum {emitIRTyASTSpec A} {emitIRTyASTSpec B})"
  | .list A => s!"(Feijoa.Extract.IRTy.list {emitIRTyASTSpec A})"
  | .arr A B => s!"(Feijoa.Extract.IRTy.arr {emitIRTyASTSpec A} {emitIRTyASTSpec B})"

/-- Difference-list accumulator for `emitIRTyAST`. -/
def emitIRTyASTAcc : IRTy → List String → List String
  | .unit, k => "Feijoa.Extract.IRTy.unit" :: k
  | .bool, k => "Feijoa.Extract.IRTy.bool" :: k
  | .nat, k => "Feijoa.Extract.IRTy.nat" :: k
  | .pair A B, k => "(Feijoa.Extract.IRTy.pair " :: emitIRTyASTAcc A (" " :: emitIRTyASTAcc B (")" :: k))
  | .sum A B, k => "(Feijoa.Extract.IRTy.sum " :: emitIRTyASTAcc A (" " :: emitIRTyASTAcc B (")" :: k))
  | .list A, k => "(Feijoa.Extract.IRTy.list " :: emitIRTyASTAcc A (")" :: k)
  | .arr A B, k => "(Feijoa.Extract.IRTy.arr " :: emitIRTyASTAcc A (" " :: emitIRTyASTAcc B (")" :: k))

/-- Emit the Lean term representing an `IRTy` value. -/
def emitIRTyAST (A : IRTy) : String :=
  String.join (emitIRTyASTAcc A [])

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
def emitIRExprASTSpec {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → String
  | .var m => s!"(Feijoa.Extract.IRExpr.var {emitIRMemASTSpec m})"
  | .unitLit => "Feijoa.Extract.IRExpr.unitLit"
  | .bLit true => "(Feijoa.Extract.IRExpr.bLit true)"
  | .bLit false => "(Feijoa.Extract.IRExpr.bLit false)"
  | .nLit n => s!"(Feijoa.Extract.IRExpr.nLit {n})"
  | .succ e => s!"(Feijoa.Extract.IRExpr.succ {emitIRExprASTSpec e})"
  | .natOp o a b =>
      s!"(Feijoa.Extract.IRExpr.natOp {emitNatOpAST o} {emitIRExprASTSpec a} {emitIRExprASTSpec b})"
  | .ite c t e =>
      s!"(Feijoa.Extract.IRExpr.ite {emitIRExprASTSpec c} {emitIRExprASTSpec t} {emitIRExprASTSpec e})"
  | .natCase z s n =>
      s!"(Feijoa.Extract.IRExpr.natCase {emitIRExprASTSpec z} {emitIRExprASTSpec s} {emitIRExprASTSpec n})"
  | .natFold z s n =>
      s!"(Feijoa.Extract.IRExpr.natFold {emitIRExprASTSpec z} {emitIRExprASTSpec s} {emitIRExprASTSpec n})"
  | .natFoldFun z s n =>
      s!"(Feijoa.Extract.IRExpr.natFoldFun {emitIRExprASTSpec z} {emitIRExprASTSpec s} {emitIRExprASTSpec n})"
  | .pair a b =>
      s!"(Feijoa.Extract.IRExpr.pair {emitIRExprASTSpec a} {emitIRExprASTSpec b})"
  | @IRExpr.fst _ A0 B0 p =>
      s!"(@Feijoa.Extract.IRExpr.fst _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRExprASTSpec p})"
  | @IRExpr.snd _ A0 B0 p =>
      s!"(@Feijoa.Extract.IRExpr.snd _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRExprASTSpec p})"
  | @IRExpr.inl _ A0 B0 a =>
      s!"(@Feijoa.Extract.IRExpr.inl _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRExprASTSpec a})"
  | @IRExpr.inr _ A0 B0 b =>
      s!"(@Feijoa.Extract.IRExpr.inr _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRExprASTSpec b})"
  | @IRExpr.sumCase _ A0 B0 C0 u v s =>
      s!"(@Feijoa.Extract.IRExpr.sumCase _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRTyASTSpec C0} {emitIRExprASTSpec u} {emitIRExprASTSpec v} {emitIRExprASTSpec s})"
  | @IRExpr.nil _ A0 =>
      s!"(@Feijoa.Extract.IRExpr.nil _ {emitIRTyASTSpec A0})"
  | @IRExpr.cons _ A0 h t =>
      s!"(@Feijoa.Extract.IRExpr.cons _ {emitIRTyASTSpec A0} {emitIRExprASTSpec h} {emitIRExprASTSpec t})"
  | @IRExpr.listCase _ A0 B0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listCase _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRExprASTSpec z} {emitIRExprASTSpec c} {emitIRExprASTSpec xs})"
  | @IRExpr.listFold _ A0 B0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listFold _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRExprASTSpec z} {emitIRExprASTSpec c} {emitIRExprASTSpec xs})"
  | @IRExpr.listFoldFun _ A0 B0 C0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listFoldFun _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRTyASTSpec C0} {emitIRExprASTSpec z} {emitIRExprASTSpec c} {emitIRExprASTSpec xs})"
  | .natFoldStop z s n =>
      s!"(Feijoa.Extract.IRExpr.natFoldStop {emitIRExprASTSpec z} {emitIRExprASTSpec s} {emitIRExprASTSpec n})"
  | @IRExpr.listFoldStop _ A0 B0 z c xs =>
      s!"(@Feijoa.Extract.IRExpr.listFoldStop _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRExprASTSpec z} {emitIRExprASTSpec c} {emitIRExprASTSpec xs})"
  | .lam body =>
      s!"(Feijoa.Extract.IRExpr.lam {emitIRExprASTSpec body})"
  | @IRExpr.app _ A0 B0 f u =>
      s!"(@Feijoa.Extract.IRExpr.app _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRExprASTSpec f} {emitIRExprASTSpec u})"
  | @IRExpr.letIn _ A0 B0 e body =>
      s!"(@Feijoa.Extract.IRExpr.letIn _ {emitIRTyASTSpec A0} {emitIRTyASTSpec B0} {emitIRExprASTSpec e} {emitIRExprASTSpec body})"

/-- Linear difference-list accumulator for `emitIRExprAST` (#151). -/
def emitIRExprASTAcc {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → List String → List String
  | .var m, k => "(Feijoa.Extract.IRExpr.var " :: emitIRMemASTAcc m (")" :: k)
  | .unitLit, k => "Feijoa.Extract.IRExpr.unitLit" :: k
  | .bLit true, k => "(Feijoa.Extract.IRExpr.bLit true)" :: k
  | .bLit false, k => "(Feijoa.Extract.IRExpr.bLit false)" :: k
  | .nLit n, k => "(Feijoa.Extract.IRExpr.nLit " :: toString n :: ")" :: k
  | .succ e, k => "(Feijoa.Extract.IRExpr.succ " :: emitIRExprASTAcc e (")" :: k)
  | .natOp o a b, k =>
      "(Feijoa.Extract.IRExpr.natOp " :: emitNatOpAST o :: " " ::
        emitIRExprASTAcc a (" " :: emitIRExprASTAcc b (")" :: k))
  | .ite c t e, k =>
      "(Feijoa.Extract.IRExpr.ite " ::
        emitIRExprASTAcc c (" " :: emitIRExprASTAcc t (" " :: emitIRExprASTAcc e (")" :: k)))
  | .natCase z s n, k =>
      "(Feijoa.Extract.IRExpr.natCase " ::
        emitIRExprASTAcc z (" " :: emitIRExprASTAcc s (" " :: emitIRExprASTAcc n (")" :: k)))
  | .natFold z s n, k =>
      "(Feijoa.Extract.IRExpr.natFold " ::
        emitIRExprASTAcc z (" " :: emitIRExprASTAcc s (" " :: emitIRExprASTAcc n (")" :: k)))
  | .natFoldFun z s n, k =>
      "(Feijoa.Extract.IRExpr.natFoldFun " ::
        emitIRExprASTAcc z (" " :: emitIRExprASTAcc s (" " :: emitIRExprASTAcc n (")" :: k)))
  | .pair a b, k =>
      "(Feijoa.Extract.IRExpr.pair " :: emitIRExprASTAcc a (" " :: emitIRExprASTAcc b (")" :: k))
  | @IRExpr.fst _ A0 B0 p, k =>
      "(@Feijoa.Extract.IRExpr.fst _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " :: emitIRExprASTAcc p (")" :: k)))
  | @IRExpr.snd _ A0 B0 p, k =>
      "(@Feijoa.Extract.IRExpr.snd _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " :: emitIRExprASTAcc p (")" :: k)))
  | @IRExpr.inl _ A0 B0 a, k =>
      "(@Feijoa.Extract.IRExpr.inl _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " :: emitIRExprASTAcc a (")" :: k)))
  | @IRExpr.inr _ A0 B0 b, k =>
      "(@Feijoa.Extract.IRExpr.inr _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " :: emitIRExprASTAcc b (")" :: k)))
  | @IRExpr.sumCase _ A0 B0 C0 u v s, k =>
      "(@Feijoa.Extract.IRExpr.sumCase _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " :: emitIRTyASTAcc C0 (" " ::
          emitIRExprASTAcc u (" " :: emitIRExprASTAcc v (" " :: emitIRExprASTAcc s (")" :: k))))))
  | @IRExpr.nil _ A0, k =>
      "(@Feijoa.Extract.IRExpr.nil _ " :: emitIRTyASTAcc A0 (")" :: k)
  | @IRExpr.cons _ A0 h t, k =>
      "(@Feijoa.Extract.IRExpr.cons _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRExprASTAcc h (" " :: emitIRExprASTAcc t (")" :: k)))
  | @IRExpr.listCase _ A0 B0 z c xs, k =>
      "(@Feijoa.Extract.IRExpr.listCase _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " ::
          emitIRExprASTAcc z (" " :: emitIRExprASTAcc c (" " :: emitIRExprASTAcc xs (")" :: k)))))
  | @IRExpr.listFold _ A0 B0 z c xs, k =>
      "(@Feijoa.Extract.IRExpr.listFold _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " ::
          emitIRExprASTAcc z (" " :: emitIRExprASTAcc c (" " :: emitIRExprASTAcc xs (")" :: k)))))
  | @IRExpr.listFoldFun _ A0 B0 C0 z c xs, k =>
      "(@Feijoa.Extract.IRExpr.listFoldFun _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " :: emitIRTyASTAcc C0 (" " ::
          emitIRExprASTAcc z (" " :: emitIRExprASTAcc c (" " :: emitIRExprASTAcc xs (")" :: k))))))
  | .natFoldStop z s n, k =>
      "(Feijoa.Extract.IRExpr.natFoldStop " ::
        emitIRExprASTAcc z (" " :: emitIRExprASTAcc s (" " :: emitIRExprASTAcc n (")" :: k)))
  | @IRExpr.listFoldStop _ A0 B0 z c xs, k =>
      "(@Feijoa.Extract.IRExpr.listFoldStop _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " ::
          emitIRExprASTAcc z (" " :: emitIRExprASTAcc c (" " :: emitIRExprASTAcc xs (")" :: k)))))
  | .lam body, k =>
      "(Feijoa.Extract.IRExpr.lam " :: emitIRExprASTAcc body (")" :: k)
  | @IRExpr.app _ A0 B0 f u, k =>
      "(@Feijoa.Extract.IRExpr.app _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " ::
          emitIRExprASTAcc f (" " :: emitIRExprASTAcc u (")" :: k))))
  | @IRExpr.letIn _ A0 B0 e body, k =>
      "(@Feijoa.Extract.IRExpr.letIn _ " ::
        emitIRTyASTAcc A0 (" " :: emitIRTyASTAcc B0 (" " ::
          emitIRExprASTAcc e (" " :: emitIRExprASTAcc body (")" :: k))))

/-- Emit the exact `IRExpr` AST as a Lean term in linear time (#151). -/
def emitIRExprAST {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : String :=
  String.join (emitIRExprASTAcc e [])

/-! ## 3. Native Lean 4 Code Emitter (`emitIRExprSpec`, `emitIRExprAcc`, `emitIRExpr`) -/

/-- Reference specification for native Lean 4 code emission over typed `EnvNames Γ` (#151). -/
def emitIRExprSpec (depth : Nat) {Γ : List IRTy} {A : IRTy} (names : EnvNames Γ) :
    IRExpr Γ A → String
  | .var m => lookupVarName names m
  | .unitLit => "()"
  | .bLit true => "true"
  | .bLit false => "false"
  | .nLit n => s!"({n} : Nat)"
  | .succ e => s!"(Nat.succ {emitIRExprSpec depth names e})"
  | .natOp o a b =>
      s!"({emitNatOp o} {emitIRExprSpec depth names a} {emitIRExprSpec depth names b})"
  | .ite c t e =>
      s!"(if (id {emitIRExprSpec depth names c} : Bool) then {emitIRExprSpec depth names t} else {emitIRExprSpec depth names e})"
  | @IRExpr.natCase _ A0 z s n =>
      let vk := freshVarName depth
      let ez := emitIRExprSpec depth names z
      let es := emitIRExprSpec (depth + 1) (.cons vk names) s
      let en := emitIRExprSpec depth names n
      s!"(Nat.casesOn {en} {ez} (fun ({vk} : Nat) => {es}) : {emitIRTySpec A0})"
  | @IRExpr.natFold _ A0 z s n =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      let ez := emitIRExprSpec depth names z
      let es := emitIRExprSpec (depth + 2) (.cons vih (.cons vk names)) s
      let en := emitIRExprSpec depth names n
      s!"(Feijoa.Extract.natFoldHost {ez} (fun ({vk} : Nat) ({vih} : {emitIRTySpec A0}) => {es}) {en})"
  | @IRExpr.natFoldFun _ A0 B0 z s n =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      let va := freshVarName (depth + 2)
      let ez := emitIRExprSpec depth names z
      let es := emitIRExprSpec (depth + 3) (.cons va (.cons vih (.cons vk names))) s
      let en := emitIRExprSpec depth names n
      s!"(Feijoa.Extract.natFoldFunHost {ez} (fun ({vk} : Nat) ({vih} : ({emitIRTySpec A0} → {emitIRTySpec B0})) ({va} : {emitIRTySpec A0}) => {es}) {en})"
  | .pair a b =>
      s!"({emitIRExprSpec depth names a}, {emitIRExprSpec depth names b})"
  | .fst p => s!"({emitIRExprSpec depth names p}.1)"
  | .snd p => s!"({emitIRExprSpec depth names p}.2)"
  | @IRExpr.inl _ A0 B0 a =>
      s!"((Sum.inl {emitIRExprSpec depth names a}) : Sum {emitIRTySpec A0} {emitIRTySpec B0})"
  | @IRExpr.inr _ A0 B0 b =>
      s!"((Sum.inr {emitIRExprSpec depth names b}) : Sum {emitIRTySpec A0} {emitIRTySpec B0})"
  | @IRExpr.sumCase _ A0 B0 C0 u v s =>
      let vx := freshVarName depth
      let es := emitIRExprSpec depth names s
      let eu := emitIRExprSpec (depth + 1) (.cons vx names) u
      let ev := emitIRExprSpec (depth + 1) (.cons vx names) v
      s!"(Sum.casesOn {es} (fun ({vx} : {emitIRTySpec A0}) => {eu}) (fun ({vx} : {emitIRTySpec B0}) => {ev}) : {emitIRTySpec C0})"
  | @IRExpr.nil _ A0 =>
      s!"(([] : List {emitIRTySpec A0}))"
  | .cons h t =>
      s!"(({emitIRExprSpec depth names h} :: {emitIRExprSpec depth names t}))"
  | @IRExpr.listCase _ A0 B0 z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let ez := emitIRExprSpec depth names z
      let ec := emitIRExprSpec (depth + 2) (.cons vt (.cons vh names)) c
      let exs := emitIRExprSpec depth names xs
      s!"(List.casesOn {exs} {ez} (fun ({vh} : {emitIRTySpec A0}) ({vt} : List {emitIRTySpec A0}) => {ec}) : {emitIRTySpec B0})"
  | @IRExpr.listFold _ A0 B0 z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      let ez := emitIRExprSpec depth names z
      let ec := emitIRExprSpec (depth + 3) (.cons vih (.cons vt (.cons vh names))) c
      let exs := emitIRExprSpec depth names xs
      s!"(Feijoa.Extract.listFoldHost {ez} (fun ({vh} : {emitIRTySpec A0}) ({vt} : List {emitIRTySpec A0}) ({vih} : {emitIRTySpec B0}) => {ec}) {exs})"
  | @IRExpr.listFoldFun _ A0 B0 C0 z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      let vb := freshVarName (depth + 3)
      let ez := emitIRExprSpec depth names z
      let ec := emitIRExprSpec (depth + 4) (.cons vb (.cons vih (.cons vt (.cons vh names)))) c
      let exs := emitIRExprSpec depth names xs
      s!"(Feijoa.Extract.listFoldFunHost {ez} (fun ({vh} : {emitIRTySpec A0}) ({vt} : List {emitIRTySpec A0}) ({vih} : ({emitIRTySpec B0} → {emitIRTySpec C0})) ({vb} : {emitIRTySpec B0}) => {ec}) {exs})"
  | .natFoldStop z s n =>
      let vk := freshVarName depth
      let ez := emitIRExprSpec depth names z
      let es := emitIRExprSpec (depth + 1) (.cons vk names) s
      let en := emitIRExprSpec depth names n
      s!"(Feijoa.Extract.natFoldStopHost (fun (_ : Unit) => {ez}) (fun ({vk} : Nat) => {es}) {en})"
  | @IRExpr.listFoldStop _ A0 _ z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let ez := emitIRExprSpec depth names z
      let ec := emitIRExprSpec (depth + 2) (.cons vt (.cons vh names)) c
      let exs := emitIRExprSpec depth names xs
      s!"(Feijoa.Extract.listFoldStopHost (fun (_ : Unit) => {ez}) (fun ({vh} : {emitIRTySpec A0}) ({vt} : List {emitIRTySpec A0}) => {ec}) {exs})"
  | @IRExpr.lam _ A0 _ body =>
      let vx := freshVarName depth
      let eb := emitIRExprSpec (depth + 1) (.cons vx names) body
      s!"(fun ({vx} : {emitIRTySpec A0}) => {eb})"
  | .app f u =>
      s!"({emitIRExprSpec depth names f} {emitIRExprSpec depth names u})"
  | @IRExpr.letIn _ A0 _ e body =>
      let vx := freshVarName depth
      let ee := emitIRExprSpec depth names e
      let eb := emitIRExprSpec (depth + 1) (.cons vx names) body
      s!"(let {vx} : {emitIRTySpec A0} := {ee}; {eb})"

/-- Linear-time difference-list accumulator for `emitIRExpr` (#151). Every `casesOn` carries its type,
    because Lean refuses one whose type the context does not give, as under a projection (#591). The
    condition of an `if` carries its type because Lean would elaborate it as a proposition (#562), and stands
    under `id` because Lean finds no decision procedure for a condition that begins with a `let`. -/
def emitIRExprAcc (depth : Nat) {Γ : List IRTy} {A : IRTy} (names : EnvNames Γ) :
    IRExpr Γ A → List String → List String
  | .var m, k => lookupVarName names m :: k
  | .unitLit, k => "()" :: k
  | .bLit true, k => "true" :: k
  | .bLit false, k => "false" :: k
  | .nLit n, k => "(" :: toString n :: " : Nat)" :: k
  | .succ e, k => "(Nat.succ " :: emitIRExprAcc depth names e (")" :: k)
  | .natOp o a b, k =>
      "(" :: emitNatOp o :: " " :: emitIRExprAcc depth names a
        (" " :: emitIRExprAcc depth names b (")" :: k))
  | .ite c t e, k =>
      "(if (id " :: emitIRExprAcc depth names c
        (" : Bool) then " :: emitIRExprAcc depth names t
          (" else " :: emitIRExprAcc depth names e (")" :: k)))
  | @IRExpr.natCase _ A0 z s n, k =>
      let vk := freshVarName depth
      "(Nat.casesOn " :: emitIRExprAcc depth names n
        (" " :: emitIRExprAcc depth names z
          (" (fun (" :: vk :: " : Nat) => " ::
            emitIRExprAcc (depth + 1) (.cons vk names) s (") : " :: emitIRTyAcc A0 (")" :: k))))
  | @IRExpr.natFold _ A0 z s n, k =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      "(Feijoa.Extract.natFoldHost " :: emitIRExprAcc depth names z
        (" (fun (" :: vk :: " : Nat) (" :: vih :: " : " ::
          emitIRTyAcc A0 (") => " ::
            emitIRExprAcc (depth + 2) (.cons vih (.cons vk names)) s
              (") " :: emitIRExprAcc depth names n (")" :: k))))
  | @IRExpr.natFoldFun _ A0 B0 z s n, k =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      let va := freshVarName (depth + 2)
      "(Feijoa.Extract.natFoldFunHost " :: emitIRExprAcc depth names z
        (" (fun (" :: vk :: " : Nat) (" :: vih :: " : (" ::
          emitIRTyAcc A0 (" → " :: emitIRTyAcc B0 (")) (" :: va :: " : " ::
            emitIRTyAcc A0 (") => " ::
              emitIRExprAcc (depth + 3) (.cons va (.cons vih (.cons vk names))) s
                (") " :: emitIRExprAcc depth names n (")" :: k))))))
  | .pair a b, k =>
      "(" :: emitIRExprAcc depth names a (", " :: emitIRExprAcc depth names b (")" :: k))
  | .fst p, k => "(" :: emitIRExprAcc depth names p (".1)" :: k)
  | .snd p, k => "(" :: emitIRExprAcc depth names p (".2)" :: k)
  | @IRExpr.inl _ A0 B0 a, k =>
      "((Sum.inl " :: emitIRExprAcc depth names a
        (") : Sum " :: emitIRTyAcc A0 (" " :: emitIRTyAcc B0 (")" :: k)))
  | @IRExpr.inr _ A0 B0 b, k =>
      "((Sum.inr " :: emitIRExprAcc depth names b
        (") : Sum " :: emitIRTyAcc A0 (" " :: emitIRTyAcc B0 (")" :: k)))
  | @IRExpr.sumCase _ A0 B0 C0 u v s, k =>
      let vx := freshVarName depth
      "(Sum.casesOn " :: emitIRExprAcc depth names s
        (" (fun (" :: vx :: " : " :: emitIRTyAcc A0 (") => " ::
          emitIRExprAcc (depth + 1) (.cons vx names) u
            (") (fun (" :: vx :: " : " :: emitIRTyAcc B0 (") => " ::
              emitIRExprAcc (depth + 1) (.cons vx names) v
                (") : " :: emitIRTyAcc C0 (")" :: k))))))
  | @IRExpr.nil _ A0, k =>
      "(([] : List " :: emitIRTyAcc A0 ("))" :: k)
  | .cons h t, k =>
      "((" :: emitIRExprAcc depth names h (" :: " :: emitIRExprAcc depth names t ("))" :: k))
  | @IRExpr.listCase _ A0 B0 z c xs, k =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      "(List.casesOn " :: emitIRExprAcc depth names xs
        (" " :: emitIRExprAcc depth names z
          (" (fun (" :: vh :: " : " :: emitIRTyAcc A0 (") (" :: vt :: " : List " ::
            emitIRTyAcc A0 (") => " ::
              emitIRExprAcc (depth + 2) (.cons vt (.cons vh names)) c
                (") : " :: emitIRTyAcc B0 (")" :: k))))))
  | @IRExpr.listFold _ A0 B0 z c xs, k =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      "(Feijoa.Extract.listFoldHost " :: emitIRExprAcc depth names z
        (" (fun (" :: vh :: " : " :: emitIRTyAcc A0 (") (" :: vt :: " : List " ::
          emitIRTyAcc A0 (") (" :: vih :: " : " :: emitIRTyAcc B0 (") => " ::
            emitIRExprAcc (depth + 3) (.cons vih (.cons vt (.cons vh names))) c
              (") " :: emitIRExprAcc depth names xs (")" :: k))))))
  | @IRExpr.listFoldFun _ A0 B0 C0 z c xs, k =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      let vb := freshVarName (depth + 3)
      "(Feijoa.Extract.listFoldFunHost " :: emitIRExprAcc depth names z
        (" (fun (" :: vh :: " : " :: emitIRTyAcc A0 (") (" :: vt :: " : List " ::
          emitIRTyAcc A0 (") (" :: vih :: " : (" :: emitIRTyAcc B0 (" → " :: emitIRTyAcc C0 (")) (" ::
            vb :: " : " :: emitIRTyAcc B0 (") => " ::
              emitIRExprAcc (depth + 4) (.cons vb (.cons vih (.cons vt (.cons vh names)))) c
                (") " :: emitIRExprAcc depth names xs (")" :: k))))))))
  | .natFoldStop z s n, k =>
      let vk := freshVarName depth
      "(Feijoa.Extract.natFoldStopHost (fun (_ : Unit) => " :: emitIRExprAcc depth names z
        (") (fun (" :: vk :: " : Nat) => " ::
          emitIRExprAcc (depth + 1) (.cons vk names) s
            (") " :: emitIRExprAcc depth names n (")" :: k)))
  | @IRExpr.listFoldStop _ A0 _ z c xs, k =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      "(Feijoa.Extract.listFoldStopHost (fun (_ : Unit) => " :: emitIRExprAcc depth names z
        (") (fun (" :: vh :: " : " :: emitIRTyAcc A0 (") (" :: vt :: " : List " ::
          emitIRTyAcc A0 (") => " ::
            emitIRExprAcc (depth + 2) (.cons vt (.cons vh names)) c
              (") " :: emitIRExprAcc depth names xs (")" :: k)))))
  | @IRExpr.lam _ A0 _ body, k =>
      let vx := freshVarName depth
      "(fun (" :: vx :: " : " :: emitIRTyAcc A0 (") => " ::
        emitIRExprAcc (depth + 1) (.cons vx names) body (")" :: k))
  | .app f u, k =>
      "(" :: emitIRExprAcc depth names f (" " :: emitIRExprAcc depth names u (")" :: k))
  | @IRExpr.letIn _ A0 _ e body, k =>
      let vx := freshVarName depth
      "(let " :: vx :: " : " :: emitIRTyAcc A0 (" := " ::
        emitIRExprAcc depth names e ("; " ::
          emitIRExprAcc (depth + 1) (.cons vx names) body (")" :: k)))

/-- Emit native Lean 4 code for a `CoreIR` expression in linear time (#151),
    matching `IRExpr.eval` definitionally (`rfl`). -/
def emitIRExpr (depth : Nat) {Γ : List IRTy} {A : IRTy} (names : EnvNames Γ) (e : IRExpr Γ A) :
    String :=
  String.join (emitIRExprAcc depth names e [])

/-! ## 4. Standalone Runtime Prelude (Zero Imports, Verbatim from `Runtime.lean`) -/

/-- Exact source text of `Feijoa/Extract/Runtime.lean` embedded verbatim at compile time. -/
def standaloneRuntimePrelude : String :=
  (include_str "../Runtime.lean") ++ "\n"

/-! ## 5. Export Metadata & Complete Module Emitter (Standalone or Verification Mode) -/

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
  let irTyStr := emitIRTy prog.sig.toIRTy
  let bodyStr := emitIRExpr 0 .nil prog.ir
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
      "    exported = Feijoa.Extract.IRExpr.eval exportedIR () := by\n" ++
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

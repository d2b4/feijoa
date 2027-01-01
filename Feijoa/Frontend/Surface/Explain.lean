import Feijoa.Frontend.Surface.Elab
import Feijoa.Frontend.Resolve.Check.Defs

/-! # Where a declaration that the kernel refused is wrong

The elaborator does not compare two types that have no metavariables. It takes them to be equal and
leaves the comparison to the kernel, which sees core without positions and can only name the
declaration (#630). So once the kernel has refused a declaration, it is elaborated
again from its located copy, which records each equation that the elaborator relied on with its
place (`ElabEq`). The kernel's own conversion test then goes through them in order, and the first
one that is false says what is wrong and where.

This only explains a refusal. Nothing here can accept a declaration or change the kernel's error. -/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Kernel

/-- Whether the kernel means that two types or terms differ, or that a type has the wrong form. Then a
    false equation says the same with more detail. Its other errors, such as two branches of a `split`
    that disagree, have a cause of their own, which an equation would hide. -/
def isMismatch : KernelError → Bool
  | .typeMismatch | .termMismatch | .leftBoundaryMismatch | .rightBoundaryMismatch | .levelMismatch
  | .notPi | .notSigma | .notPathP | .notSum | .notList | .notTrunc | .notId | .notQuot
  | .notPushout | .notBool | .notNat | .notEmpty | .notUniverse => true
  | _ => false

/-- A false equation that a refused declaration relied on, for its error message. -/
structure FalseEq where
  span : Span
  found : CoreExpr
  expected : CoreExpr
  /-- Whether `found` and `expected` are types. -/
  isType : Bool
  subject : EqSubject
  /-- What was found for the omitted argument, if `subject` is one. -/
  arg? : Option CoreExpr := none
  deriving Repr

/-- The two sides of an equation with every variable of `lctx`, innermost first, taken away or bound:
    a `let` variable is replaced by its value, one that neither side uses is dropped, and any other
    is bound by `bind`. The equation then needs no context. Most equations use few variables, and the
    others can be `let`s with large proofs, so dropping them first is what keeps this fast. -/
def closeOver (zk : ETm → ETm) (bind : Name → ETm → ETm → ETm) : List LocalEntry → ETm × ETm → ETm × ETm
  | [], ab => ab
  | e :: rest, (a, b) =>
      if a.countVar 0 == 0 && b.countVar 0 == 0 then
        closeOver zk bind rest (a.tsubst1 0 (.leaf .tt), b.tsubst1 0 (.leaf .tt))
      else match e.val? with
        | some v => let v := zk v; closeOver zk bind rest (a.tsubst1 0 v, b.tsubst1 0 v)
        | none => let A := zk e.ty; closeOver zk bind rest (bind e.name A a, bind e.name A b)

/-- Test one equation in the kernel: whether it holds, and whether it is between types. `none` if that
    can't be told. -/
def ElabEq.holds? (fuel : Nat) (st : CheckState) (syms : List SymEntry) (mod : ModName)
    (impMods : List ModName) (levelParams : List Name) (zk : ETm → ETm) (e : ElabEq) :
    Option (Bool × Bool) :=
  letI : GlueCmp := .evaluated
  let zk (t : ETm) := (zk t).closeLets
  let found := zk e.found
  let expected := zk e.expected
  if found == expected then some (true, true)
  else do
    let d := e.dctx.length
    let Φ ← e.Φ.mapM fun φ => (elabCof d e.span φ).toOption
    let ty (t : ETm) := (elabTy syms mod impMods levelParams e.span d 0 t).toOption
    let tm (t : ETm) := (elabTm syms mod impMods levelParams e.span d 0 t).toOption
    let (A, B) := closeOver zk (.pi .explicit) e.lctx (found, expected)
    match ty A, ty B with
    | some A, some B =>
        match convTy fuel st.sig Φ .nil A B with
        | .ok r => some (r, true)
        | _ => none
    | _, _ => do
        let (a, b) := closeOver zk .lam e.lctx (found, expected)
        let a ← tm a
        let b ← tm b
        let A ← match inferType fuel st.sig Φ .nil b, inferType fuel st.sig Φ .nil a with
          | .ok A, _ | _, .ok A => some A
          | _, _ => none
        match convTm fuel st.sig Φ .nil a b A with
        | .ok r => some (r, false)
        | _ => none

/-- The type `El c`, written without codes as far as `c` shows: `Nat` for `El (cNat 0)`. -/
def decodeForDisplay : ETm → ETm
  | .leaf (.cEmpty _) => .leaf .empty
  | .leaf (.cUnit _) => .leaf .unit
  | .leaf (.cBool _) => .leaf .bool
  | .leaf (.cNat _) => .leaf .nat
  | .leaf (.cS1 _) => .leaf .s1
  | .leaf (.cU _ l) => .leaf (.u l)
  | .unOp .cList a => .unOp .list (decodeForDisplay a)
  | .unOp .cTrunc a => .unOp .trunc (decodeForDisplay a)
  | .unOp .lift a => decodeForDisplay a
  | .binOp .cSum a b => .binOp .sum (decodeForDisplay a) (decodeForDisplay b)
  | .cPi x a b => .pi .explicit x (decodeForDisplay a) (decodeForDisplay b)
  | .cSigma x a b => .sigma x (decodeForDisplay a) (decodeForDisplay b)
  | .cPathP i a a0 a1 => .pathP i (decodeForDisplay a) a0 a1
  | c => .unOp .el c

/-- `t` with the types in it that are given by codes written without them, so that a message does not
    show `El (cNat 0)` where `Nat` is meant and the two are equal. A term that is no type stays. -/
def typeForDisplay : ETm → ETm
  | .unOp .el c => decodeForDisplay c
  | .unOp .list A => .unOp .list (typeForDisplay A)
  | .unOp .trunc A => .unOp .trunc (typeForDisplay A)
  | .binOp .sum A B => .binOp .sum (typeForDisplay A) (typeForDisplay B)
  | .pi m x A B => .pi m x (typeForDisplay A) (typeForDisplay B)
  | .sigma x A B => .sigma x (typeForDisplay A) (typeForDisplay B)
  | .pathP i A a0 a1 => .pathP i (typeForDisplay A) a0 a1
  | t => t

/-- The first of `eqs` that is false. -/
def firstFalseEq (fuel : Nat) (globals : List GlobalInfo) (st : CheckState) (syms : List SymEntry)
    (mod : ModName) (impMods : List ModName) (levelParams : List Name) (est : ElabState) :
    List ElabEq → Option FalseEq
  | [] => none
  | e :: es =>
      let show_ (t : ETm) :=
        etmToCoreExprDisplay est e.dctx (e.lctx.map (·.name)) (typeForDisplay ((zonk fuel est t).getD t))
      -- The type of an omitted argument is only known now that the argument is.
      let (e?, arg?) := match e.subject with
        | .omitted .. =>
            match inferETmType? fuel globals mod impMods est e.lctx e.found with
            | .ok (some A) => (some { e with found := A }, some (show_ e.found))
            | _ => (none, none)
        | _ => (some e, none)
      let false? := e?.bind fun e =>
        match e.holds? fuel st syms mod impMods levelParams (fun t => (zonk fuel est t).getD t) with
        | some (false, isType) =>
            some { span := e.span, isType, subject := e.subject, arg?
                   found := show_ e.found, expected := show_ e.expected }
        | _ => none
      match false? with
      | some r => some r
      | none => firstFalseEq fuel globals st syms mod impMods levelParams est es

/-- Why the kernel refused `d`, with `globals` and `st` what the elaborator and the kernel know of
    the declarations before it. -/
def explainDecl (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec)
    (globals : List GlobalInfo) (st : CheckState) (d : SurfaceDecl) : Option FalseEq := do
  let l ← d.located ()
  let d' := { d with params := l.params, retTy := l.retTy, body := l.body }
  let r ← (elabWithSameHeadFallback fun eager =>
    elabSurfaceDeclDrained fuel mod impSpecs globals d' false eager).toOption
  let p ← r.st.places?
  let impMods := impSpecs.map (·.mod)
  -- A wrong expression often makes an omitted argument wrong too, and then the expression says more.
  let (omitted, others) := p.eqs.reverse.partition fun e => e.subject matches .omitted ..
  firstFalseEq fuel globals st st.syms mod impMods d.levelParams r.st (others ++ omitted)

/-- `st` with `d` added as it is, without a check. -/
private def assumeDecl (mod : ModName) (impMods : List ModName) (st : CheckState) (d : CoreDecl) :
    Option CheckState := do
  let c ← (elabDecl (namedSyms st.tables d) mod impMods d).toOption
  let entry := { mod, name := d.name, declId := st.sig.len, kind := d.kind }
  some { st with
    syms := entry :: st.syms
    sig := st.sig.snoc c
    tables := st.tables.pushName entry }

/-- Why the kernel refused the declaration `decl` of the module `mod`, one of `mods`, whose core is in
    `cores`. The declarations before it have passed, so they are only added to the kernel's
    signature and not checked again. -/
def explainKernelErr (fuel : Nat) (mods : List SurfaceModule) (cores : List CoreModule) (mod : ModName)
    (decl : Name) : Option FalseEq :=
  go [] initCheckState (mods.zip cores)
where
  go (blocks : List ElabBlock) (st : CheckState) : List (SurfaceModule × CoreModule) → Option FalseEq
    | [] => none
    | (m, c) :: rest => do
        let impMods := m.imports.map Prod.snd
        let imports := importClosure blocks impMods
        let globals := globalsAt blocks imports
        if modNameEq m.name mod then
          let n := (m.decls.takeWhile fun d => !nameEq d.name decl).length
          let d ← m.decls[n]?
          let before ← globalInfosOfHint { m with decls := m.decls.take n } { c with decls := c.decls.take n } globals
          let before := qualifyHintEntries mod impMods globals (before.take n)
          let st ← (c.decls.take n).foldlM (assumeDecl mod impMods) st
          explainDecl fuel mod m.effectiveImportSpecs before st d
        else
          let k := m.decls.length
          let entries ← globalInfosOfHint m c globals
          let st ← c.decls.foldlM (assumeDecl m.name impMods) st
          go ({ name := m.name, imports, globals := (qualifyHintEntries m.name impMods globals (entries.take k)).take k } :: blocks) st rest

end Feijoa.Frontend.Surface

import Lean

/-!
# Feijoa Compiled-Environment & Kernel-Replay Audit (`feijoa-audit`, Issue #28)

Inspects the compiled `.olean` environment of mainline `Feijoa`, `Feijoa.Audit`, and `Main`, and of every module of
the `FeijoaCost` library under `Feijoa/Cost` (`costModulesOnDisk`), directly through Lean's `Environment` API rather than relying solely on
source-text scanning:

1. Checks **every** constant from audited modules (including `private` and
   compiler-generated declarations) for `sorryAx`, `lcProof`, `unsafeCast`, `axiom` (an axiom
   from native evaluation, whose name has a `_native` component, is named as such), `extern`,
   `csimp`, `implemented_by`, `unsafe`, `partial`, and `opaque`; and the compiled code (`Lean.IR`)
   of every audited module for a call to a panicking function (`isPanickingCallee`, issue #202).
   The compiled code of a Lean 4.36.0 `module` file is read from its `.ir` data (`moduleIrDecls`,
   issue #332).
   The compiled code is checked, not the elaborated terms, because types and proofs never run.
2. Exempts only:
   - `<ind>.ctorIdx` / `<ind>.ctorIdx._impl` generated for inductive types;
   - `<parent>._unsafe_rec` generated for total `.defnInfo` declarations (`0`
     allowlisted `partial`/`unsafe` exceptions, issue #137).
3. With `--replay`, replays every audited constant through
   `Lean.Kernel.Environment.replay` starting from `Init`, re-checking stored
   terms inside the Lean kernel regardless of how source files were compiled.
4. Runs the **cost audit** (issue #100, Stage 1 Tier 3). Proofs are skipped throughout: they
   never run.
   - **Strict roots:** the transitive closure of each root over audited constants must not
     reference a constant in `forbiddenCostConsts`. The compiled code it reaches (`Lean.IR`,
     helpers included) must not contain a partial application (`pap`, which allocates a closure).
     It may contain an application of an unknown function (`ap`, a call through a closure) only
     in the declarations pinned in `strictIrAllow`, each with its exact number of `ap` nodes. The
     IR walk follows calls within the audited modules only (including call-site specializations of
     `Init` or `Std` functions compiled into an audited module, such as `List.find?._at_…`);
     compiled code living in `Init` or `Std` (such as `List.findRev?TR._redArg`) is not entered.
   - **Kernel roots:** the constants in their transitive closure over audited constants that use
     `wellFoundedConsts` must be exactly the pinned `kernelWfAllow`, which may only shrink. As for
     the other checks, the closure is not followed into `Init` or `Std`.
   - **Ratchets:** the closure's constants that reference a forbidden constant must be exactly
     the pinned allowlist, each with exactly the forbidden constants it references (issue #120). A
     new one fails the audit, and so do a changed set and a stale entry, so the list only shrinks.
     The closure is a set of constants, not of call sites: a new call to a pinned constant from
     another constant of the closure is not seen. A pinned constant's uses are a set, so a further
     use of a forbidden constant it is already pinned for is not seen either.
   - **Counted functions** (issue #124, ADR-22): the `MonadTick` sources found in scope must be
     exactly the pinned `countedFunctions`. Each may reach only counted functions, flat helpers and
     the `Init` constants on `countedConstantTime`, and no `MonadTick` instance. A flat helper does
     not recurse and meets the same conditions. Both lists are pinned: a missing or stale entry
     fails. See "Counted functions" below for what the check reads and what it cannot see.
   - **One definition per counted function** (issue #357, ADR-22 rule (a)): no definition other
     than `Id.run (fM …)` may carry a counted function's production name or be bridged to its `Id`
     run by a theorem, apart from the pinned `countedTwins` (which only shrinks) and
     `countedSpecs`. See "One definition per counted function" below.
5. With `--cbv-probe`, runs only the call-by-value trap gate (issues #366, #388): recursive work
   computed before a branch that ignores it. In the default mode the findings, counted per
   declaration, must be exactly the pinned `cbvProbeAllow`, which only shrinks. With
   `--cbv-all-closures` it reports and never fails. See "Call-by-value trap probe".
-/

open Lean

private def isIndCtorIdx (env : Environment) (n : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" =>
      match env.find? ind with
      | some (.inductInfo _) => true
      | _ => false
  | _ => false

private def isAllowedCtorIdxImpl (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "_impl" =>
      isIndCtorIdx env p && Compiler.getImplementedBy? env p == some n
  | _ => false

private def isAllowedUnsafeRec (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "_unsafe_rec" =>
      match env.find? p with
      | some (.defnInfo _) => true
      | _ => false
  | _ => false

/-- Core constants whose use in compiled code has hidden a cost that `=`-level proofs cannot see
    (issue #100): `Fin.cases`-based substitution (`D17`), `decide` lowered to boxed calls
    (Phase 11.3a), and well-founded recursion compiled with boxing (`M10.0d`). -/
def forbiddenCostConsts : List Name :=
  [``WellFounded.fix, ``WellFounded.Nat.fix, ``Fin.cases, ``Fin.induction, ``Decidable.decide,
   -- `Init` wrappers with the same cost. The closure is not followed into `Init`, so they are
   -- named here: `Init` recursion helpers on `Fin` (`Fin.lastCases` is built on
   -- `Fin.reverseInduction`, `Fin.inductionOn` on `Fin.induction`), and `==` through
   -- `instBEqOfDecidableEq`, which is `decide`.
   ``Fin.lastCases, ``Fin.inductionOn, ``Fin.reverseInduction, ``Fin.succRec, ``Fin.succRecOn,
   ``Fin.addCases, ``instBEqOfDecidableEq]

/-- The well-founded recursion combinators that no Feijoa constant in the closure of the kernel
    roots may use, outside `kernelWfAllow`. Compiled `termination_by` definitions go through one of
    them, in the definition or its `_unary`/`_mutual` helper. -/
def wellFoundedConsts : List Name := [``WellFounded.fix, ``WellFounded.Nat.fix]

/-- Hot substitution, cofibration-entailment, name-comparison, V2 application-spine, structural
    equality and reduct roots that must stay free of every forbidden constant and of closure
    allocation in compiled IR. -/
def strictCostRoots : List Name := [
  `Feijoa.Syntax.Tm.shiftDT, `Feijoa.Syntax.Ty.shiftDT,
  `Feijoa.Syntax.Tm.tsubstFastAt, `Feijoa.Syntax.Ty.tsubstFastAt,
  `Feijoa.Syntax.FastTSub.applyVar, `Feijoa.Syntax.Ctx.lookupFast,
  `Feijoa.Syntax.Tm.dsubstFastAt, `Feijoa.Syntax.Ty.dsubstFastAt, `Feijoa.Syntax.Ctx.dsubstFast,
  `Feijoa.Rules.cofSolveFast, `Feijoa.Rules.entailsFast, `Feijoa.Rules.entailsDec, `Feijoa.Rules.cofEqDec,
  `Feijoa.Extract.extCofSatIdBool,
  -- The extraction reducer's helpers, structural equality, level instantiation and the HIT and
  -- cubical reducts, plain code since #363 (they were counted sources before).
  `Feijoa.Syntax.Cof.beqFast, `Feijoa.Syntax.Ty.beqFast, `Feijoa.Syntax.Tm.beqFast,
  `Feijoa.Syntax.Tm.lsubstFast, `Feijoa.Syntax.Tm.closedShiftFast, `Feijoa.Syntax.Sig.lookup,
  `Feijoa.Syntax.peelApps, `Feijoa.Syntax.mkApps, `Feijoa.Syntax.betaSpineStep,
  `Feijoa.Syntax.Tm.hcomFast, `Feijoa.Syntax.comPiReductFast, `Feijoa.Syntax.comSigmaReductFast,
  `Feijoa.Syntax.comPathPReductFast, `Feijoa.Syntax.fhcomFillFast,
  `Feijoa.Syntax.s1RecFhcomReductFast, `Feijoa.Syntax.suspRecFhcomReductFast,
  `Feijoa.Syntax.comSuspReductFast, `Feijoa.Syntax.coeSuspFhcomReductFast,
  `Feijoa.Syntax.truncSqTyFast, `Feijoa.Syntax.truncRecFhcomReductFast,
  `Feijoa.Syntax.comTruncReductFast, `Feijoa.Syntax.coeTruncFhcomReductFast,
  `Feijoa.Syntax.comIdReductFast, `Feijoa.Syntax.coeIdIdInReductFast,
  `Feijoa.Syntax.coeIdFhcomReductFast, `Feijoa.Syntax.idRecIdInReductFast,
  `Feijoa.Syntax.idRecFhcomReductFast, `Feijoa.Syntax.Tm.reflIdFast, `Feijoa.Syntax.hfiberFast,
  `Feijoa.Syntax.isContrFast, `Feijoa.Syntax.isEquivTyFast, `Feijoa.Syntax.equivTyFast,
  `Feijoa.Syntax.idEquivFast, `Feijoa.Syntax.glueToFiberFast, `Feijoa.Syntax.contrExtendFast,
  `Feijoa.Syntax.wglueFast, `Feijoa.Syntax.icomGlueFast, `Feijoa.Syntax.comGlueReductFast,
  `Feijoa.Syntax.comUReductFast, `Feijoa.Syntax.quotEqTyFast, `Feijoa.Syntax.quotSetTyFast,
  `Feijoa.Syntax.quotRecTruncReductFast, `Feijoa.Syntax.quotRecFhcomReductFast,
  `Feijoa.Syntax.coeQuotEqRLineFast, `Feijoa.Syntax.coeQuotEqReductFast,
  `Feijoa.Syntax.coeQuotTruncReductFast, `Feijoa.Syntax.comQuotReductFast,
  `Feijoa.Syntax.coeQuotFhcomReductFast, `Feijoa.Syntax.pushoutRecFhcomReductFast,
  `Feijoa.Syntax.coePushoutGlueReductFast, `Feijoa.Syntax.comPushoutReductFast,
  `Feijoa.Syntax.coePushoutFhcomReductFast,
  `Feijoa.Frontend.nameEq, `Feijoa.Frontend.modNameEq,
  `Feijoa.Frontend.V2.memName, `Feijoa.Frontend.V2.allowsImportName,
  `Feijoa.Frontend.V2.collectV2App, `Feijoa.Frontend.V2.recLvlsMatch,
  `Feijoa.Frontend.V2.matchRecArgs, `Feijoa.Frontend.V2.lookupLet,
  `Feijoa.Frontend.V2.collectSApp, `Feijoa.Frontend.V2.lvlsMatch,
  `Feijoa.Frontend.V2.implicitGlobalHead
]

/-- Compiled declarations reached from `strictCostRoots` that may call through a closure (`ap`),
    each with its exact number of `ap` nodes, pinned as for the ratchets below: a new declaration,
    a different count and a stale entry each fail (issue #117). No declaration may build a closure
    (`pap`), so `pap` has no allowlist.
    - `FastDSub.applyDim._redArg`: the `.fn σ` case applies a general `DSub`, which is a function
      `Fin d → Dim k`. That is one call through a closure (`ap`), and it allocates nothing.
      Removing it would mean defunctionalizing `DSub`. -/
def strictIrAllow : List (String × Nat) := [("Feijoa.Syntax.FastDSub.applyDim._redArg", 1)]

/-- Kernel entry points whose closure must not use well-founded recursion (`WellFounded.fix`,
    `WellFounded.Nat.fix`) outside `kernelWfAllow`. Most are thin wrappers (`convTy` forwards to
    `convTyWith`, `inferType` to `bidir`), so the check follows the whole closure (issue #116). -/
def kernelCostRoots : List Name := [
  `Feijoa.Kernel.convTy, `Feijoa.Kernel.convTm, `Feijoa.Kernel.convNeut,
  `Feijoa.Kernel.whnfTy, `Feijoa.Kernel.whnfTm, `Feijoa.Kernel.checkTyWf,
  `Feijoa.Kernel.inferType, `Feijoa.Kernel.checkType
]

/-- The constants in the closure of `kernelCostRoots` that use well-founded recursion, pinned as
    for the ratchets below (a new one fails, a stale entry fails). None is left: the last two,
    the helpers of `cofDownAt` and `tyDownAt` in `Kernel/Eval/Base.lean`, went when `tyDown0`
    became a substitution and a comparison (issue #327). -/
def kernelWfAllow : List String := []

/-- A closure whose uses of forbidden constants are pinned and may only shrink. -/
structure CostRatchet where
  label : String
  roots : List Name
  /-- Each constant in the closure that uses a forbidden constant, with the forbidden constants it
      uses (issue #120). Names as `Name.toString` prints them, so private names
      (`_private.….0.…`) fit. -/
  allow : List (String × List String)

/-- The forbidden-constant uses known on `main` when the audit was added (issue #100):
    - the `Fin.cases` entries were substitution helpers that the HIT and cubical reducts called
      from `Whnf`/`Conv` instead of `FastSubst`; the reducts now go through
      `Feijoa.Syntax.FastSubst.Reducts` (issue #125), and none is left;
    - the `decide` entries are boxed comparisons; `Conv`'s four (`convNatLit`, `convNeutStep`,
      `sameFastHead`, `Lvl.leDec`) now compare with `Nat.beq`/`Nat.ble` (issue #124, row 3);
    - `cofDownAt` and `tyDownAt` in `Kernel/Eval/Base.lean` recursed well-foundedly; `tyDown0` no
      longer uses them, and both are gone (issue #327).
    Each entry lists the forbidden constants that constant references. Removing a use means
    removing it there, and the entry once its list is empty. -/
def costRatchets : List CostRatchet := [
  { label := "Conv"
    roots := [`Feijoa.Kernel.convTy, `Feijoa.Kernel.convTm, `Feijoa.Kernel.convNeut]
    allow := [] },
  { label := "Whnf"
    roots := [`Feijoa.Kernel.whnfTm, `Feijoa.Kernel.whnfTy]
    allow := [] },
  { label := "ValidateApp"
    roots := [`Feijoa.Frontend.V2.checkV2AppSpine]
    allow := [] },
  -- The extraction reducer (issue #124): no forbidden constant is left. The `coe*`/`com`/`fhcom`
  -- endpoint checks and the cofibration evaluator compare dimensions with the flat `Dim.beq`, the
  -- `unglue` check compares with the structural equality `{Cof,Ty,Tm}.beqFast`, and no
  -- `Fin.cases` helper remains (issue #125).
  { label := "ExtractReduce"
    roots := [`Feijoa.Extract.extWhnfTm, `Feijoa.Extract.extNormTy]
    allow := [] }
]

/-- The partial applications (`pap`, each allocating a closure) and the applications of unknown
    functions (`ap`, calls through a closure) in an IR body, counted separately. -/
partial def irClosureApps : IR.FnBody → Nat × Nat
  | .vdecl _ _ e b =>
      let (p, a) := irClosureApps b
      match e with
      | .pap .. => (p + 1, a)
      | .ap .. => (p, a + 1)
      | _ => (p, a)
  | .jdecl _ _ v b =>
      let (p₁, a₁) := irClosureApps v
      let (p₂, a₂) := irClosureApps b
      (p₁ + p₂, a₁ + a₂)
  | .case _ _ _ alts =>
      alts.foldl (fun (p, a) alt => let (p', a') := irClosureApps alt.body; (p + p', a + a')) (0, 0)
  | .ret _ | .jmp .. | .unreachable => (0, 0)
  | b => irClosureApps b.body

/-- The non-proof constants reachable from `roots` through constants that `inScope` accepts. -/
partial def costClosure (env : Environment) (inScope : Name → Bool) (roots : List Name) :
    List Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut stack := roots
  repeat
    match stack with
    | [] => break
    | n :: rest =>
        stack := rest
        if seen.contains n then continue
        seen := seen.insert n
        match env.find? n with
        | some (.thmInfo _) => pure ()
        | some ci =>
            out := out.push n
            for u in ci.getUsedConstantsAsSet do
              if inScope u && !seen.contains u then stack := u :: stack
        | none => pure ()
  return out.toList

/-- The functions an IR body calls (`fap`) or partially applies (`pap`). -/
partial def irCallees : IR.FnBody → List Name
  | .vdecl _ _ e b =>
      (match e with | .fap c _ | .pap c _ => [c] | _ => []) ++ irCallees b
  | .jdecl _ _ v b => irCallees v ++ irCallees b
  | .case _ _ _ alts => alts.toList.flatMap (fun a => irCallees a.body)
  | .ret _ | .jmp .. | .unreachable => []
  | b => irCallees b.body

/-- The compiled code (`Lean.IR`) of module `i`, for a legacy file and a `module` file alike
    (issue #332). The `.olean` of a Lean 4.36.0 `module` file keeps only `extern` stubs for its
    non-`meta` declarations (`IR.declMapExt` exports full bodies to the separate `.ir` file), so
    `getModuleEntries` alone would show a compiled public function that calls `List.head!` as a
    body-less stub. `getModuleIREntries` reads the `.ir` data, which `importModules` loads at the
    default `.private` level; for a legacy file it is the `.olean`'s own entries. A declaration the
    `.ir` data lacks is still taken from the `.olean`, so nothing either holds is dropped. -/
def moduleIrDecls (env : Environment) (i : ModuleIdx) : Array IR.Decl := Id.run do
  let full := IR.declMapExt.getModuleIREntries env i
  let mut seen : NameSet := {}
  for d in full do
    seen := seen.insert d.name
  let mut out := full
  for d in IR.declMapExt.getModuleEntries env i do
    unless seen.contains d.name do
      out := out.push d
  return out

/-- The IR declarations compiled in the modules `selected` accepts, by name. -/
def auditedIrDecls (env : Environment) (selected : Name → Bool) : Std.HashMap Name IR.Decl := Id.run do
  let mut m : Std.HashMap Name IR.Decl := {}
  for h : i in [0:env.header.moduleNames.size] do
    if selected env.header.moduleNames[i] then
      for d in moduleIrDecls env i do
        m := m.insert d.name d
  return m

/-- The IR declarations the compiled code of `roots` can reach: each root's own declaration and
    the helpers whose names extend it (`r._redArg`, `r._lam_0`, …, where the compiler often moves
    the body), then every audited function they call or partially apply, transitively. -/
partial def irReach (decls : Std.HashMap Name IR.Decl) (roots : List Name) : List IR.Decl := Id.run do
  let start := decls.fold (fun acc n _ => if roots.any (·.isPrefixOf n) then n :: acc else acc) []
  let mut seen : NameSet := {}
  let mut out : Array IR.Decl := #[]
  let mut stack := start
  repeat
    match stack with
    | [] => break
    | n :: rest =>
        stack := rest
        if seen.contains n then continue
        seen := seen.insert n
        if let some d := decls.get? n then
          out := out.push d
          if let .fdecl (body := b) .. := d then
            for c in irCallees b do
              if !seen.contains c then stack := c :: stack
  return out.toList

/-- The forbidden constants that `n`'s own Core value uses. -/
def forbiddenUses (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | some ci => forbiddenCostConsts.filter ci.getUsedConstantsAsSet.contains
  | none => []

/-! ### Counted functions (issue #124, ADR-22)

A counted function is a `MonadTick` source: its type has a binder that provides `Feijoa.MonadTick`
(the class itself, or a class extending it). Its `_cost` theorems count only its own ticks, so what
it calls must be counted too or take constant time. The audit reads the Core *value* of each
counted function (not its type), following matchers, the structural-recursion body `f._f` and the
well-founded helpers `f._unary`/`f._mutual`. It skips constant-time case splits: `casesOn`,
compiler-generated sparse case splits (`getSparseCasesOnInfoCore`, together with their `<Ind>.ctorIdx`
and erased `Nat.hasNotBit` fallback-binder guards), `noConfusion`, `Eq.ndrec`/`Eq.mpr`/`Eq.mp`, and
the recursor of a non-recursive inductive (`Eq.rec`, `False.rec`). Branch bodies of a sparse match
are passed as arguments to the outer `match_<k>` helper (which is followed), never hidden inside
`_sparseCasesOn_<k>`. Each constant it reaches must be:
- another counted function, or `MonadTick.tick`;
- a flat helper from the audited modules;
- or, outside them (`Init`, `Std`), a constant on `countedConstantTime`.
It rejects a `MonadTick` instance and the constructor `MonadTick.mk`, since `Id.run (g x)` and
`@g _ _ ⟨pure ()⟩ x` run the counted `g` and drop its ticks; and a recursor used directly, since a
counted function recurses structurally (`brecOn`) or by well-founded recursion.

A flat helper does not recurse (no recursor of a recursive inductive, `brecOn`, `below` or
well-founded helper in its reach) and is not opaque; it reaches no counted function, no
`MonadTick` instance and no `MonadTick.mk`; its audited constants are flat in turn; and its other
constants are on `countedConstantTime`.

The audit does not see a function or a class instance passed as an argument (a method call through
an instance binder is checked only as the projection), and it does not check where ticks are
placed. `implemented_by` is left to the hygiene audit, which rejects it. -/

/-- The counted functions on `main`, pinned: the default run fails when the counted functions it
    finds differ from this list, so a source that stops being detected is noticed. -/
def countedFunctions : List Name := [
  `Feijoa.Syntax.Ty.shiftDTM, `Feijoa.Syntax.Tm.shiftDTM, `Feijoa.Syntax.Cof.dshiftAtM,
  `Feijoa.Syntax.Cof.dsubstFastAtM, `Feijoa.Syntax.Ty.dsubstFastAtM,
  `Feijoa.Syntax.Tm.dsubstFastAtM, `Feijoa.Syntax.shiftTermM, `Feijoa.Syntax.FastTSub.applyVarM,
  `Feijoa.Syntax.Ty.tsubstFastAtM, `Feijoa.Syntax.Tm.tsubstFastAtM]

/-- `Init` constants that a counted function or a flat helper may use, each constant-time by
    inspection: `Nat` arithmetic, equality, and comparison (constant in the cost model, as in
    issue #100), the `Monad` plumbing that `do` notation produces, `Fin.val` and `dite`; and, for
    `FastTSub.applyVarM`'s `.spine` case, `Array.size` (a field read) and bounds-proved `Array`
    indexing `args[i]'h` (`GetElem.getElem` through `Array.instGetElemNatLtSize`, one load with
    no bounds check or panic). The cofibration solver's entries (`Array.mkEmpty`, `Array.push`,
    `Array.set`, `Prod.fst`, `Prod.snd`, `Subtype.val`, `ite`) went when it became plain code
    (#364). Pinned: in the default run an entry that no counted function or flat helper uses
    fails. A new entry needs a review that it takes constant time. -/
def countedConstantTime : List Name := [
  ``Applicative.toPure, ``Array.instGetElemNatLtSize, ``Array.size, ``Bind.bind,
  ``Fin.val, ``GetElem.getElem, ``HAdd.hAdd, ``HSub.hSub, ``LE.le, ``LT.lt,
  ``Monad.toApplicative, ``Monad.toBind, ``Nat.decLe, ``Nat.decLt, ``Not, ``OfNat.ofNat,
  ``Pure.pure, ``Unit, ``Unit.unit, ``dite, ``instAddNat,
  ``instDecidableEqNat, ``instHAdd, ``instHSub, ``instLENat, ``instLTNat, ``instOfNatNat,
  ``instSubNat]

/-! ### One definition per counted function (issue #357, ADR-22 rule (a))

A counted function `p.fM` is the one definition of what it computes: production and proofs use its
`Id` run. The check finds a second definition in two ways:
- by name: a definition `p.f` (the source's name without its final `M`) whose value is not
  `Id.run (p.fM …)` under its binders;
- by a bridge: a theorem in scope stating `Id.run (p.fM …) = g …` (either way round) where `g` is
  a definition in scope, not a matcher, whose value is not `Id.run (p.fM …)`, and the other side
  does not mention `p.fM` (a `_val` theorem relates the source run in `Feijoa.Cost` to its `Id`
  run). A reference twin is useful to the proofs only through such a theorem.

A declarative specification that a production name is proved equal to, such as `Tm.tsubst`
(`Feijoa/Syntax/Subst.lean`) or `entailsSpec`, is stated about the `Id` run's name, not about
`Id.run` of the source, so the bridge check does not read it. A specification whose equality is
stated with `Id.run` of a source is pinned in `countedSpecs`.

The check does not see a twin under an unrelated name that no theorem bridges, nor one bridged
through a projection or a library function (`(Id.run (fM …)).1 = g …`, `… = List.map g …`). -/

/-- Second definitions of counted functions on `main`, as `(definition, counted source)`, pinned
    so that the list only shrinks: a new one fails the audit, and so does a stale entry. Each
    breaks rule (a) of ADR-22. None is left: the cofibration solver's went when it became plain
    code (#364). -/
def countedTwins : List (Name × Name) := []

/-- Declarative specifications that the check would read as second definitions, as
    `(specification, counted source)`: a specification whose equality is stated with `Id.run` of a
    source is what the counted function is proved to compute, not another implementation of it.
    None is left: the three level substitutions went when `Tm.lsubstFast` became plain code (#363).
    Pinned: a stale entry fails. -/
def countedSpecs : List (Name × Name) := []

/-- The body of `e` under its `fun` binders. -/
partial def stripLams : Expr → Expr
  | .lam _ _ b _ => stripLams b
  | .mdata _ e => stripLams e
  | e => e

/-- The statement of a theorem under its `∀` binders. -/
partial def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | .mdata _ e => stripForalls e
  | e => e

/-- The function `e` runs in `Id`, when `e` is `Id.run (f …)` under its `fun` binders. -/
def idRunOf? (e : Expr) : Option Name :=
  let e := stripLams e
  if e.isAppOfArity ``Id.run 2 then
    match (e.getArg! 1).getAppFn with
    | .const f _ => some f
    | _ => none
  else none

/-- The production name of the counted function `p.fM`: `p.f`. -/
def countedBaseName? : Name → Option Name
  | .str p s =>
      if s.length > 1 && s.endsWith "M" then some (.str p (String.ofList s.toList.dropLast)) else none
  | _ => none

private def monadTickClass : Name := `Feijoa.MonadTick
private def monadTickTick : Name := `Feijoa.MonadTick.tick
private def monadTickMk : Name := `Feijoa.MonadTick.mk

/-- Whether the class `c` is `MonadTick` or extends it. -/
partial def extendsMonadTick (env : Environment) (c : Name) (fuel : Nat := 32) : Bool :=
  c == monadTickClass ||
    (fuel > 0 && match getStructureInfo? env c with
      | some info => info.parentInfo.any fun p => extendsMonadTick env p.structName (fuel - 1)
      | none => false)

/-- Whether a binder type provides `MonadTick`: it mentions the class, or its head extends it. -/
def providesMonadTick (env : Environment) (d : Expr) : Bool :=
  d.getUsedConstants.contains monadTickClass ||
    match d.getAppFn with
    | .const c _ => extendsMonadTick env c
    | _ => false

/-- Whether a type has a binder that provides `MonadTick`. -/
partial def hasMonadTickBinder (env : Environment) : Expr → Bool
  | .forallE _ d b _ => providesMonadTick env d || hasMonadTickBinder env b
  | .mdata _ e => hasMonadTickBinder env e
  | _ => false

/-- Whether a type, after its binders, is a `MonadTick` instance. -/
partial def isMonadTickInstanceType (env : Environment) : Expr → Bool
  | .forallE _ _ b _ => isMonadTickInstanceType env b
  | .mdata _ e => isMonadTickInstanceType env e
  | e => match e.getAppFn with
    | .const c _ => extendsMonadTick env c
    | _ => false

/-- Whether `u` is the structural-recursion body `p._f` of a definition `p` that uses it. -/
def isStructBody (env : Environment) (u : Name) : Bool :=
  match u with
  | .str p "_f" =>
      match env.find? p with
      | some (.defnInfo d) => d.value.getUsedConstants.contains u
      | _ => false
  | _ => false

/-- Whether `u` is a well-founded helper (`_unary`, `_mutual`). -/
def isWfHelper (u : Name) : Bool :=
  match u with
  | .str _ s => s == "_unary" || s == "_mutual"
  | _ => false

/-- Whether `n` is the recursor of an inductive that is not recursive (`Eq.rec`, `False.rec`). -/
def isNonRecursiveRecursor (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.recInfo r) =>
      r.all.all fun i => match env.find? i with
        | some (.inductInfo iv) => !iv.isRec
        | _ => false
  | _ => false

/-- Constants that take constant time and are not followed. -/
def isCountedSkip (env : Environment) (n : Name) : Bool :=
  isCasesOnRecursor env n || (Lean.Meta.getSparseCasesOnInfoCore env n).isSome ||
    isIndCtorIdx env n || n == ``Nat.hasNotBit || isNoConfusion env n ||
    n == ``Eq.ndrec || n == ``Eq.mpr || n == ``Eq.mp || isNonRecursiveRecursor env n

/-- Whether `n` is recursion: a recursor, a `brecOn`/`binductionOn`/`below`/`recOn` auxiliary
    recursor (including mutual/nested `_1`, `_2`, … siblings and `brecOn.go`), or a well-founded
    combinator or helper. -/
def isRecursionConst (env : Environment) (n : Name) : Bool :=
  (match env.find? n with | some (.recInfo _) => true | _ => false) ||
  (isAuxRecursor env n && !isCasesOnRecursor env n) ||
  wellFoundedConsts.contains n || isWfHelper n ||
  match n with
  | .str p "go" => isBRecOnRecursor env p
  | _ => false

/-- A counted function: a definition with a binder that provides `MonadTick`, other than the
    class's own constants (`MonadTick.tick`, its recursors) and the compiler's copies (`_sunfold`,
    `_unsafe_rec`, `_f`, matchers, `noConfusion`). -/
def isCountedFn (env : Environment) (n : Name) : Bool :=
  !monadTickClass.isPrefixOf n && !Lean.Meta.isMatcherCore env n && !isAuxRecursor env n &&
  !isNoConfusion env n &&
  (match n with | .str _ s => !s.startsWith "_" | _ => true) &&
  match env.find? n with
  | some (.defnInfo d) => hasMonadTickBinder env d.type
  | _ => false

/-- Whether `n` is a `MonadTick` instance: a definition whose type is one, or `MonadTick.mk`. -/
def isMonadTickInstance (env : Environment) (n : Name) : Bool :=
  n == monadTickMk ||
    match env.find? n with
    | some (.defnInfo d) => isMonadTickInstanceType env d.type
    | _ => false

/-- The second definitions of the counted functions `counted`, as `(definition, source, why)`. -/
def countedSecondDefs (env : Environment) (inScope : Name → Bool) (counted : List Name) :
    List (Name × Name × String) := Id.run do
  let isOther (f g : Name) : Bool :=
    inScope g && !Lean.Meta.isMatcherCore env g && !isCountedFn env g &&
      match env.find? g with
      | some (.defnInfo d) => idRunOf? d.value != some f
      | _ => false
  let mut out : Array (Name × Name × String) := #[]
  for f in counted do
    if let some g := countedBaseName? f then
      if isOther f g then out := out.push (g, f, "by name")
  for (t, ci) in env.constants.map₁.toList do
    let .thmInfo tv := ci | continue
    unless inScope t do continue
    let ty := stripForalls tv.type
    unless ty.isAppOfArity ``Eq 3 do continue
    for (a, b) in [(ty.getArg! 1, ty.getArg! 2), (ty.getArg! 2, ty.getArg! 1)] do
      unless a.isAppOfArity ``Id.run 2 do continue
      let .const f _ := (a.getArg! 1).getAppFn | continue
      unless counted.contains f do continue
      -- `(fM …).val = Id.run (fM …)` relates the source run in two monads, not two definitions.
      if b.getUsedConstants.contains f then continue
      let .const g _ := b.getAppFn | continue
      if isOther f g && !out.any (fun (g', f', _) => g' == g && f' == f) then
        out := out.push (g, f, s!"bridged by {t}")
  return out.toList.mergeSort (fun x y => x.1.toString < y.1.toString)

/-- What `root`'s Core value reaches, following matchers, `_f` bodies and well-founded helpers:
    the definitions it uses (`leaves`, with `MonadTick.mk`), the recursion it uses and its opaque
    constants. Proofs, constructors, types and the constants `isCountedSkip` names are skipped. -/
partial def countedReach (env : Environment) (root : Name) :
    List Name × List Name × List Name := Id.run do
  let mut seen : NameSet := {}
  let mut leaves : NameSet := {}
  let mut recursion : NameSet := {}
  let mut opaques : NameSet := {}
  let mut stack := [root]
  repeat
    match stack with
    | [] => break
    | n :: rest =>
        stack := rest
        if seen.contains n then continue
        seen := seen.insert n
        let some v := (env.find? n).bind (·.value?) | continue
        for u in v.getUsedConstantsAsSet do
          if u == n || u == root || isCountedSkip env u then continue
          if u == monadTickMk then leaves := leaves.insert u
          else if isRecursionConst env u then
            recursion := recursion.insert u
            if isWfHelper u then stack := u :: stack
          else if Lean.Meta.isMatcherCore env u || isStructBody env u then stack := u :: stack
          else match env.find? u with
            | some (.defnInfo _) => leaves := leaves.insert u
            | some (.opaqueInfo _) => opaques := opaques.insert u
            | _ => pure ()
  let sorted (s : NameSet) := s.toList.mergeSort (·.toString < ·.toString)
  return (sorted leaves, sorted recursion, sorted opaques)

/-- Why the definition `c` is not a flat helper, or `none` when it is. `visiting` guards against a
    cycle, which only `unsafe` definitions could form. -/
partial def flatReason (env : Environment) (inScope : Name → Bool) (visiting : List Name)
    (c : Name) : Option String :=
  if visiting.contains c then some s!"{c} is recursive" else
  let (leaves, recursion, opaques) := countedReach env c
  if let r :: _ := recursion then some s!"{c} recurses ({r})" else
  if let o :: _ := opaques then some s!"{c} uses the opaque {o}" else
  leaves.findSome? fun l =>
    if l == monadTickTick || isCountedFn env l then some s!"{c} runs the counted function {l}"
    else if isMonadTickInstance env l then some s!"{c} uses the MonadTick instance {l}"
    else if inScope l then (flatReason env inScope (c :: visiting) l).map (s!"{c} calls {l}; " ++ ·)
    else if countedConstantTime.contains l then none
    else some s!"{c} uses {l}, which is not on the counted constant-time list"

/-- The `countedConstantTime` entries that `roots` and the flat helpers they reach use. -/
partial def countedInitUses (env : Environment) (inScope : Name → Bool) (roots : List Name) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut uses : NameSet := {}
  let mut stack := roots
  repeat
    match stack with
    | [] => break
    | n :: rest =>
        stack := rest
        if seen.contains n then continue
        seen := seen.insert n
        let (leaves, _, _) := countedReach env n
        for l in leaves do
          if countedConstantTime.contains l then uses := uses.insert l
          else if inScope l && !isCountedFn env l && !isMonadTickInstance env l then
            stack := l :: stack
  return uses

private def parseModuleName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str .anonymous

private structure AuditConfig where
  modules : Array Name := #[]
  prefixes : Array Name := #[]
  replay : Bool := false
  /-- Run only the cost audit (used by the negative controls on `FeijoaTests.AuditFixtures`). -/
  costOnly : Bool := false
  /-- When any of these are given, they replace the default cost configuration. -/
  strictRoots : Array Name := #[]
  kernelRoots : Array Name := #[]
  ratchetRoots : Array Name := #[]
  /-- Counted functions to check (issue #124); by default, every counted function in scope. -/
  countedRoots : Array Name := #[]
  /-- `NAME=CONST[,CONST...]`, kept as written: compared with `Name.toString`, so private names
      (`….0.…`) match. -/
  ratchetAllow : Array (String × List String) := #[]
  /-- Replaces `strictIrAllow` (custom configurations only): `NAME=COUNT`, the name kept as written. -/
  strictIrAllow : Array (String × Nat) := #[]
  /-- Replaces `kernelWfAllow` (custom configurations only), kept as written. -/
  kernelWfAllow : Array String := #[]
  /-- Run only the call-by-value trap probe (issue #366), gated by its pins in the default mode (#388). -/
  cbvProbe : Bool := false
  /-- The probe's roots; by default, `cbvProbeRoots`. -/
  cbvRoots : Array Name := #[]
  /-- Count every call through a closure as expensive, not only recursive callbacks. -/
  cbvAllClosures : Bool := false
  /-- Replaces `cbvProbeAllow` (with `--cbv-root` only): `NAME=COUNT`, the name kept as written. -/
  cbvAllow : Array (String × Nat) := #[]

/-- A usage error of `feijoa-audit` (issue #203). `main` prints `error[<code>]: <message>` and exits
    `2`. The self-tests in `scripts/test-verify-gates.sh` match the stable code, not the wording. -/
private inductive UsageError where
  | unknownArgument (arg : String)
  | badRatchetAllow (arg : String)
  | badStrictIrAllow (arg : String)
  | ratchetAllowNeedsRoot
  | strictIrAllowNeedsRoot
  | kernelWfAllowNeedsRoot
  | costOnlyWithReplay
  | costOnlyNothingToCheck
  | cbvProbeWithOther
  | badCbvAllow (arg : String)
  | cbvAllowNeedsRoot
  | cbvAllowWithAllClosures
  deriving DecidableEq, Repr

private def UsageError.code : UsageError → String
  | .unknownArgument _ => "UNKNOWN_ARGUMENT"
  | .badRatchetAllow _ => "BAD_RATCHET_ALLOW"
  | .badStrictIrAllow _ => "BAD_STRICT_IR_ALLOW"
  | .ratchetAllowNeedsRoot => "RATCHET_ALLOW_NEEDS_ROOT"
  | .strictIrAllowNeedsRoot => "STRICT_IR_ALLOW_NEEDS_ROOT"
  | .kernelWfAllowNeedsRoot => "KERNEL_WF_ALLOW_NEEDS_ROOT"
  | .costOnlyWithReplay => "COST_ONLY_WITH_REPLAY"
  | .costOnlyNothingToCheck => "COST_ONLY_NOTHING_TO_CHECK"
  | .cbvProbeWithOther => "CBV_PROBE_WITH_OTHER"
  | .badCbvAllow _ => "BAD_CBV_ALLOW"
  | .cbvAllowNeedsRoot => "CBV_ALLOW_NEEDS_ROOT"
  | .cbvAllowWithAllClosures => "CBV_ALLOW_WITH_ALL_CLOSURES"

private def UsageError.message : UsageError → String
  | .unknownArgument arg =>
      s!"unknown or incomplete argument: {arg}\nusage: feijoa-audit [--module M ...] [--prefix P ...] [--replay] [--cost-only] [--strict-root N ... [--strict-ir-allow N=COUNT ...]] [--kernel-root N ... [--kernel-wf-allow N ...]] [--ratchet-root N ... [--ratchet-allow N=CONST[,CONST...] ...]] [--counted-root N ...] [--cbv-probe [--cbv-root N ... [--cbv-allow N=COUNT ...]] [--cbv-all-closures]]"
  | .badRatchetAllow arg => s!"--ratchet-allow takes NAME=CONST[,CONST...], got: {arg}"
  | .badStrictIrAllow arg => s!"--strict-ir-allow takes NAME=COUNT with COUNT a positive number, got: {arg}"
  | .ratchetAllowNeedsRoot => "--ratchet-allow needs at least one --ratchet-root"
  | .strictIrAllowNeedsRoot => "--strict-ir-allow needs at least one --strict-root"
  | .kernelWfAllowNeedsRoot => "--kernel-wf-allow needs at least one --kernel-root"
  -- `--cost-only` skips the hygiene checks and the replay, so it must not silently drop checks
  -- asked for, nor report OK when it has nothing to check.
  | .costOnlyWithReplay => "--cost-only skips the hygiene audit and cannot be combined with --replay"
  | .costOnlyNothingToCheck =>
      "--cost-only with --module/--prefix needs --strict-root, --kernel-root, --ratchet-root or --counted-root"
  | .cbvProbeWithOther =>
      "--cbv-probe runs only the probe and cannot be combined with --replay, --cost-only or cost roots"
  | .badCbvAllow arg => s!"--cbv-allow takes NAME=COUNT with COUNT a positive number, got: {arg}"
  | .cbvAllowNeedsRoot => "--cbv-allow needs at least one --cbv-root (the default roots use cbvProbeAllow)"
  -- The broad mode reports and never fails, so a pin given to it would be dropped silently.
  | .cbvAllowWithAllClosures => "--cbv-allow pins the default mode and cannot be combined with --cbv-all-closures"

/-- The line `main` prints for a usage error. -/
private def UsageError.render (e : UsageError) : String :=
  s!"error[{e.code}]: {e.message}"

/-- `NAME=COUNT` with a nonempty name and a positive decimal count, as `--strict-ir-allow` and
    `--cbv-allow` take it. -/
private def parseNameCount (n : String) : Option (String × Nat) :=
  match n.splitOn "=" with
  | [nm, k] =>
      match (if k.all Char.isDigit then k.toNat? else none) with
      | some count => if !nm.isEmpty && count > 0 then some (nm, count) else none
      | none => none
  | _ => none

private def parseArgs : List String → AuditConfig → Except UsageError AuditConfig
  | [], cfg => .ok cfg
  | "--module" :: m :: rest, cfg =>
      parseArgs rest { cfg with modules := cfg.modules.push (parseModuleName m) }
  | "--prefix" :: p :: rest, cfg =>
      parseArgs rest { cfg with prefixes := cfg.prefixes.push (parseModuleName p) }
  | "--replay" :: rest, cfg =>
      parseArgs rest { cfg with replay := true }
  | "--cost-only" :: rest, cfg =>
      parseArgs rest { cfg with costOnly := true }
  | "--strict-root" :: n :: rest, cfg =>
      parseArgs rest { cfg with strictRoots := cfg.strictRoots.push (parseModuleName n) }
  | "--kernel-root" :: n :: rest, cfg =>
      parseArgs rest { cfg with kernelRoots := cfg.kernelRoots.push (parseModuleName n) }
  | "--ratchet-root" :: n :: rest, cfg =>
      parseArgs rest { cfg with ratchetRoots := cfg.ratchetRoots.push (parseModuleName n) }
  | "--ratchet-allow" :: n :: rest, cfg =>
      match n.splitOn "=" with
      | [nm, cs] =>
          let consts := cs.splitOn ","
          let clean (x : String) : Bool := !x.isEmpty && x.toList.all (!·.isWhitespace)
          if clean nm && consts.all clean then
            parseArgs rest { cfg with ratchetAllow := cfg.ratchetAllow.push (nm, consts) }
          else .error (.badRatchetAllow n)
      | _ => .error (.badRatchetAllow n)
  | "--strict-ir-allow" :: n :: rest, cfg =>
      match parseNameCount n with
      | some p => parseArgs rest { cfg with strictIrAllow := cfg.strictIrAllow.push p }
      | none => .error (.badStrictIrAllow n)
  | "--counted-root" :: n :: rest, cfg =>
      parseArgs rest { cfg with countedRoots := cfg.countedRoots.push (parseModuleName n) }
  | "--kernel-wf-allow" :: n :: rest, cfg =>
      parseArgs rest { cfg with kernelWfAllow := cfg.kernelWfAllow.push n }
  | "--cbv-probe" :: rest, cfg =>
      parseArgs rest { cfg with cbvProbe := true }
  | "--cbv-all-closures" :: rest, cfg =>
      parseArgs rest { cfg with cbvProbe := true, cbvAllClosures := true }
  | "--cbv-root" :: n :: rest, cfg =>
      parseArgs rest { cfg with cbvProbe := true, cbvRoots := cfg.cbvRoots.push (parseModuleName n) }
  | "--cbv-allow" :: n :: rest, cfg =>
      match parseNameCount n with
      | some p => parseArgs rest { cfg with cbvProbe := true, cbvAllow := cfg.cbvAllow.push p }
      | none => .error (.badCbvAllow n)
  | arg :: _, _ => .error (.unknownArgument arg)

/-! The cross-flag rules, each as a named precondition, applied by `validateConfig` in this
    order (issue #203). -/

private def needsRatchetRoot (c : AuditConfig) : Bool :=
  !c.ratchetAllow.isEmpty && c.ratchetRoots.isEmpty
private def needsStrictRoot (c : AuditConfig) : Bool :=
  !c.strictIrAllow.isEmpty && c.strictRoots.isEmpty
private def needsKernelRoot (c : AuditConfig) : Bool :=
  !c.kernelWfAllow.isEmpty && c.kernelRoots.isEmpty
private def costOnlyReplays (c : AuditConfig) : Bool :=
  c.costOnly && c.replay
private def costOnlyHasNothing (c : AuditConfig) : Bool :=
  c.costOnly && !(c.modules.isEmpty && c.prefixes.isEmpty) &&
    c.strictRoots.isEmpty && c.kernelRoots.isEmpty && c.ratchetRoots.isEmpty && c.countedRoots.isEmpty
/-- The probe runs alone, so a check asked for beside it would be dropped silently. -/
private def cbvProbeWithOther (c : AuditConfig) : Bool :=
  c.cbvProbe && (c.replay || c.costOnly || !(c.strictRoots.isEmpty && c.kernelRoots.isEmpty &&
    c.ratchetRoots.isEmpty && c.countedRoots.isEmpty))
/-- The default roots are gated by `cbvProbeAllow`, so a pin is for custom roots only. -/
private def needsCbvRoot (c : AuditConfig) : Bool :=
  !c.cbvAllow.isEmpty && c.cbvRoots.isEmpty
private def cbvAllowAllClosures (c : AuditConfig) : Bool :=
  !c.cbvAllow.isEmpty && c.cbvAllClosures

private def validateConfig (c : AuditConfig) : Except UsageError AuditConfig :=
  if needsRatchetRoot c then .error .ratchetAllowNeedsRoot
  else if needsStrictRoot c then .error .strictIrAllowNeedsRoot
  else if needsKernelRoot c then .error .kernelWfAllowNeedsRoot
  else if costOnlyReplays c then .error .costOnlyWithReplay
  else if costOnlyHasNothing c then .error .costOnlyNothingToCheck
  else if cbvProbeWithOther c then .error .cbvProbeWithOther
  else if needsCbvRoot c then .error .cbvAllowNeedsRoot
  else if cbvAllowAllClosures c then .error .cbvAllowWithAllClosures
  else .ok c

/-! Each rule fires on every configuration that meets its precondition and none of the earlier
    ones, not only on the self-tests' fixtures; and a configuration that meets none passes
    unchanged (issue #203). -/

private theorem validateConfig_ratchetAllowNeedsRoot {c : AuditConfig}
    (h : needsRatchetRoot c = true) : validateConfig c = .error .ratchetAllowNeedsRoot := by
  simp [validateConfig, h]

private theorem validateConfig_strictIrAllowNeedsRoot {c : AuditConfig}
    (h₁ : needsRatchetRoot c = false) (h : needsStrictRoot c = true) :
    validateConfig c = .error .strictIrAllowNeedsRoot := by
  simp [validateConfig, h₁, h]

private theorem validateConfig_kernelWfAllowNeedsRoot {c : AuditConfig}
    (h₁ : needsRatchetRoot c = false) (h₂ : needsStrictRoot c = false)
    (h : needsKernelRoot c = true) : validateConfig c = .error .kernelWfAllowNeedsRoot := by
  simp [validateConfig, h₁, h₂, h]

private theorem validateConfig_costOnlyWithReplay {c : AuditConfig}
    (h₁ : needsRatchetRoot c = false) (h₂ : needsStrictRoot c = false)
    (h₃ : needsKernelRoot c = false) (h : costOnlyReplays c = true) :
    validateConfig c = .error .costOnlyWithReplay := by
  simp [validateConfig, h₁, h₂, h₃, h]

private theorem validateConfig_costOnlyNothingToCheck {c : AuditConfig}
    (h₁ : needsRatchetRoot c = false) (h₂ : needsStrictRoot c = false)
    (h₃ : needsKernelRoot c = false) (h₄ : costOnlyReplays c = false)
    (h : costOnlyHasNothing c = true) : validateConfig c = .error .costOnlyNothingToCheck := by
  simp [validateConfig, h₁, h₂, h₃, h₄, h]

private theorem validateConfig_cbvProbeWithOther {c : AuditConfig}
    (h₁ : needsRatchetRoot c = false) (h₂ : needsStrictRoot c = false)
    (h₃ : needsKernelRoot c = false) (h₄ : costOnlyReplays c = false)
    (h₅ : costOnlyHasNothing c = false) (h : cbvProbeWithOther c = true) :
    validateConfig c = .error .cbvProbeWithOther := by
  simp [validateConfig, h₁, h₂, h₃, h₄, h₅, h]

private theorem validateConfig_cbvAllowNeedsRoot {c : AuditConfig}
    (h₁ : needsRatchetRoot c = false) (h₂ : needsStrictRoot c = false)
    (h₃ : needsKernelRoot c = false) (h₄ : costOnlyReplays c = false)
    (h₅ : costOnlyHasNothing c = false) (h₆ : cbvProbeWithOther c = false)
    (h : needsCbvRoot c = true) : validateConfig c = .error .cbvAllowNeedsRoot := by
  simp [validateConfig, h₁, h₂, h₃, h₄, h₅, h₆, h]

private theorem validateConfig_cbvAllowWithAllClosures {c : AuditConfig}
    (h₁ : needsRatchetRoot c = false) (h₂ : needsStrictRoot c = false)
    (h₃ : needsKernelRoot c = false) (h₄ : costOnlyReplays c = false)
    (h₅ : costOnlyHasNothing c = false) (h₆ : cbvProbeWithOther c = false)
    (h₇ : needsCbvRoot c = false) (h : cbvAllowAllClosures c = true) :
    validateConfig c = .error .cbvAllowWithAllClosures := by
  simp [validateConfig, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h]

private theorem validateConfig_ok {c : AuditConfig}
    (h₁ : needsRatchetRoot c = false) (h₂ : needsStrictRoot c = false)
    (h₃ : needsKernelRoot c = false) (h₄ : costOnlyReplays c = false)
    (h₅ : costOnlyHasNothing c = false) (h₆ : cbvProbeWithOther c = false)
    (h₇ : needsCbvRoot c = false) (h₈ : cbvAllowAllClosures c = false) :
    validateConfig c = .ok c := by
  simp [validateConfig, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

private def moduleSelected (cfg : AuditConfig) (m : Name) : Bool :=
  if cfg.prefixes.isEmpty then
    ((`Feijoa).isPrefixOf m && !(`Feijoa.Experiments).isPrefixOf m) || m == `Main
  else
    cfg.prefixes.any fun p => p.isPrefixOf m

/-- The cost audit (issue #100). Returns the violations and a one-line summary. -/
private def costAudit (env : Environment) (cfg : AuditConfig) (inScope : Name → Bool)
    (selected : Name → Bool) : Array String × String := Id.run do
  let custom := !(cfg.strictRoots.isEmpty && cfg.kernelRoots.isEmpty && cfg.ratchetRoots.isEmpty &&
    cfg.countedRoots.isEmpty)
  -- The default roots live in the mainline modules: with other modules and no roots, skip.
  if !custom && !(cfg.modules.isEmpty && cfg.prefixes.isEmpty) then
    return (#[], "skipped (custom modules, no cost roots given)")
  let strict := if custom then cfg.strictRoots.toList else strictCostRoots
  let kernel := if custom then cfg.kernelRoots.toList else kernelCostRoots
  let ratchets : List CostRatchet :=
    if custom then
      if cfg.ratchetRoots.isEmpty then []
      else [{ label := "custom", roots := cfg.ratchetRoots.toList,
                 allow := cfg.ratchetAllow.toList }]
    else costRatchets
  let mut errs : Array String := #[]
  for r in strict ++ kernel ++ ratchets.flatMap (·.roots) do
    unless env.contains r do errs := errs.push s!"cost root {r} is not in the environment"
  -- Strict roots: no forbidden constant anywhere in the closure, and no closure allocation in IR.
  let strictCl := costClosure env inScope strict
  for n in strictCl do
    for f in forbiddenUses env n do
      errs := errs.push s!"{f} in {n} (strict cost closure)"
  -- Closure allocation is a property of the compiled code, so follow what it actually calls.
  -- A `pap` allocates a closure and is never allowed. An `ap` calls through an existing closure,
  -- and its count is pinned per declaration (issue #117).
  let irAllow := if custom then cfg.strictIrAllow.toList else strictIrAllow
  for a in (irAllow.map (·.1)).eraseDups do
    if (irAllow.filter (·.1 == a)).length > 1 then
      errs := errs.push s!"strict IR allowlist: {a} is pinned more than once"
  let strictIr := irReach (auditedIrDecls env selected) strict
  let mut apHits : Array (String × Nat) := #[]
  for d in strictIr do
    if let .fdecl (body := b) .. := d then
      let (paps, aps) := irClosureApps b
      if paps > 0 then
        errs := errs.push s!"{paps} IR closure allocation(s) (pap) in {d.name} (strict compiled code)"
      if aps > 0 then
        apHits := apHits.push (d.name.toString, aps)
        match irAllow.lookup d.name.toString with
        | some n =>
            if n != aps then
              errs := errs.push s!"{aps} IR call(s) through a closure (ap) in {d.name}, pinned at {n} (strict compiled code)"
        | none =>
            errs := errs.push s!"{aps} IR call(s) through a closure (ap) in {d.name} (strict compiled code)"
  for (a, n) in irAllow do
    unless apHits.any (·.1 == a) do
      errs := errs.push s!"strict IR allowlist: stale entry {a}={n} (no ap reached; remove it)"
  -- Kernel roots: the well-founded recursion anywhere in their closure is exactly the pinned list.
  -- The closure includes the `_unary`/`_mutual` helper the compiler moves a root's recursion into,
  -- and the bodies behind wrappers such as `inferType` (issue #116).
  let kernelAllow := if custom then cfg.kernelWfAllow.toList else kernelWfAllow
  let kernelCl := costClosure env inScope kernel
  let wfUses (n : Name) : List Name :=
    match env.find? n with
    | some ci => wellFoundedConsts.filter ci.getUsedConstantsAsSet.contains
    | none => []
  let kernelHits := kernelCl.filter (fun n => !(wfUses n).isEmpty)
  for n in kernelHits do
    unless kernelAllow.contains n.toString do
      errs := errs.push s!"{wfUses n} in {n} (kernel cost closure)"
  for a in kernelAllow do
    unless kernelHits.any (·.toString == a) do
      errs := errs.push s!"kernel well-founded allowlist: stale entry {a} (no well-founded recursion left; remove it)"
  -- Ratchets: the forbidden uses in the closure are exactly the pinned allowlist.
  let mut ratchetSummary : Array String := #[]
  for rt in ratchets do
    let hits := (costClosure env inScope rt.roots).filter (fun n => !(forbiddenUses env n).isEmpty)
    for a in (rt.allow.map (·.1)).eraseDups do
      if (rt.allow.filter (·.1 == a)).length > 1 then
        errs := errs.push s!"{rt.label} ratchet: {a} is pinned more than once"
    for (a, pinned) in rt.allow do
      if pinned.eraseDups.length != pinned.length then
        errs := errs.push s!"{rt.label} ratchet: the pin of {a} lists a forbidden constant more than once"
    -- Each hit's forbidden uses must be exactly the pinned ones, so a pinned constant cannot start
    -- using another forbidden constant unnoticed (issue #120).
    for n in hits do
      let uses := (forbiddenUses env n).map toString
      match rt.allow.lookup n.toString with
      | none => errs := errs.push s!"{rt.label} ratchet: new forbidden use {forbiddenUses env n} in {n}"
      | some pinned =>
          unless uses.all pinned.contains && pinned.all uses.contains do
            errs := errs.push s!"{rt.label} ratchet: forbidden uses of {n} are {uses}, pinned {pinned}"
    for (a, _) in rt.allow do
      unless hits.any (·.toString == a) do
        errs := errs.push s!"{rt.label} ratchet: stale allowlist entry {a} (no forbidden use left; remove it)"
    ratchetSummary := ratchetSummary.push s!"{rt.label} {hits.length}"
  -- Counted functions: what they reach is counted, flat or constant-time (issue #124).
  let counted : List Name :=
    if custom then cfg.countedRoots.toList
    else (env.constants.map₁.toList.filterMap fun (n, _) =>
      if inScope n && isCountedFn env n then some n else none).mergeSort (·.toString < ·.toString)
  if !custom then
    for f in counted do
      unless countedFunctions.contains f do
        errs := errs.push s!"counted function {f} is not pinned in countedFunctions (add it)"
    for f in countedFunctions do
      unless counted.contains f do
        errs := errs.push s!"countedFunctions: stale entry {f} (not found as a counted function; remove it)"
  let mut countedLeaves := 0
  for f in counted do
    unless env.contains f do
      errs := errs.push s!"cost root {f} is not in the environment"
      continue
    unless isCountedFn env f do
      errs := errs.push s!"counted root {f} has no MonadTick binder"
    let (leaves, recursion, opaques) := countedReach env f
    countedLeaves := countedLeaves + leaves.length
    for r in recursion do
      if match env.find? r with | some (.recInfo _) => true | _ => false then
        errs := errs.push s!"{r} in counted function {f} is a recursor used directly (recurse structurally or by well-founded recursion)"
    for o in opaques do
      errs := errs.push s!"{o} in counted function {f} is opaque"
    for l in leaves do
      if l == monadTickTick || isCountedFn env l then continue
      if isMonadTickInstance env l then
        errs := errs.push s!"{l} in counted function {f} runs a counted function at a fixed instance, dropping its ticks"
      else if inScope l then
        if let some why := flatReason env inScope [f] l then
          errs := errs.push s!"{l} in counted function {f} is neither counted nor flat: {why} (count it, or make it flat)"
      else unless countedConstantTime.contains l do
        errs := errs.push s!"{l} in counted function {f} is not on the counted constant-time list (count it, or add it after checking it takes constant time)"
  -- One definition per counted function (issue #357): a second one must be pinned, and a
  -- specification pinned as such; custom runs pin none.
  let twins := if custom then [] else countedTwins
  let specs := if custom then [] else countedSpecs
  let second := countedSecondDefs env inScope counted
  for (g, f, why) in second do
    unless twins.contains (g, f) || specs.contains (g, f) do
      errs := errs.push s!"{g} is a second definition of the counted function {f} ({why}): production and proofs must use Id.run ({f} …) as its one definition (ADR-22 rule (a))"
  for (label, pinned) in [("countedTwins", twins), ("countedSpecs", specs)] do
    for (g, f) in pinned do
      unless second.any (fun (g', f', _) => g' == g && f' == f) do
        errs := errs.push s!"{label}: stale entry {g} (no longer read as a second definition of {f}; remove it)"
  if !custom then
    let used := countedInitUses env inScope counted
    for c in countedConstantTime do
      unless used.contains c do
        errs := errs.push s!"counted constant-time list: stale entry {c} (no counted function or flat helper uses it; remove it)"
  let summary := s!"strict {strict.length} roots ({strictCl.length} constants, 0 forbidden; {strictIr.length} IR declarations, 0 pap, {apHits.foldl (· + ·.2) 0} pinned ap), " ++
    s!"kernel {kernel.length} roots ({kernelCl.length} constants, {kernelHits.length} pinned well-founded), " ++
    s!"ratchets [{", ".intercalate ratchetSummary.toList}] pinned, " ++
    s!"counted {counted.length} functions ({countedLeaves} callees checked; {twins.length} pinned second definitions, {specs.length} specifications)"
  return (errs, summary)

/-! ## Call-by-value trap probe (issue #366)

A gate since #388: `verify.sh` runs `--cbv-probe` in its default mode, where the findings must
match `cbvProbeAllow` (see `cbvGateErrors`); `--cbv-all-closures` reports and exits `0`.
Lean evaluates a `let` and a function argument before the call that may not need them. #249
(`withLamExpected` took its synthesis result by value) was exponential this way, and no tick
count or closure count sees it. The probe reads the compiled code (`Lean.IR`, after the compiler
has floated what it can into branches) and flags a variable bound by an *expensive call* whose
value matters on some path to a `ret` and not on another:

- an expensive call is a call into the caller's own recursive group (its strongly connected
  component of the IR call graph, helpers such as `_redArg` and `_lam_0` included), or a call
  through a recursive callback (`recCallbacks`); with `--cbv-all-closures`, through any closure;
- a value matters on a path if it, or a value computed from it, is returned, is a `case`
  scrutinee, or is written into an object. `inc`/`dec`/`del` and `reset` handle the cell, not the
  value, and do not count. A `jmp` carries the value into the join point's parameters;
- one level across calls (the shape of #249): a parameter is *conditionally dead* if it matters on
  some path of its function's body and not on another. A value passed only into conditionally
  dead parameters is taken not to matter on the path where the callee ignores it.

What it misses: a parameter ignored only two or more calls deep, and a callback that a function
received and passes on. What it over-reports: a path the inputs never take (correlated branches),
and work that is wasted once rather than redone on the other path. The research-log entry
`docs/research-log/2026-12-19-ir-cbv-probe.md` measures both. -/

namespace CbvProbe
open Lean.IR

/-- The variables an argument list passes. -/
def argVars (ys : Array Arg) : List VarId :=
  ys.toList.filterMap fun | .var x => some x | .erased => none

/-- The variables whose value an expression reads. `reset` looks at the cell only, and `reuse`'s
    first argument is the reset cell, so neither counts. `isShared x` does count: the compiler's
    reset/reuse expansion branches on it after reading `x`'s fields, and the branch that skips the
    fields is the one the flag rules out, which the walk cannot tell. -/
def exprReads : IR.Expr → List VarId
  | .ctor _ ys | .fap _ ys | .pap _ ys | .reuse _ _ _ ys => argVars ys
  | .ap x ys => x :: argVars ys
  | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x => [x]
  | .reset .. | .lit _ => []

/-- What the paths from a point to a `ret` do with a tracked value. -/
structure Walk where
  /-- Some path reaches a `ret` without the value mattering. -/
  dead : Bool := false
  /-- Some path uses the value. -/
  used : Bool := false
  /-- Some path passes the value only into a conditionally dead parameter of this callee. -/
  condArg : Option (Name × Nat) := none
  deriving Inhabited

def Walk.join (a b : Walk) : Walk :=
  { dead := a.dead || b.dead, used := a.used || b.used, condArg := a.condArg <|> b.condArg }

/-- The join points in scope, with their parameters and bodies. -/
abbrev Jps := Std.HashMap Nat (Array Param × FnBody)

/-- Walks already made from a join point, by the join point and the tracked variables. Each
    `jmp` would otherwise walk its join point's body again, which is exponential in the nesting
    of join points in the elaborator's larger functions. -/
abbrev WalkMemo := Std.HashMap (Nat × List Nat) Walk

/-- The paths of `b` for the values in `S` (the tracked variable and the variables computed from
    it). `condDead c i` says parameter `i` of `c` is conditionally dead. Join points are not
    recursive in `Lean.IR`, so the walk ends. -/
partial def walk (condDead : Name → Nat → Bool) (jps : Jps) (S : List VarId) :
    FnBody → StateM WalkMemo Walk
  | .vdecl y _ e b =>
      if (exprReads e).any S.contains then
        match e with
        | .fap c ys =>
            let pos := (List.range ys.size).filter fun i =>
              match ys[i]? with | some (Arg.var v) => S.contains v | _ => false
            if pos.all (condDead c) then do
              let r ← walk condDead jps S b
              return { r with used := true, condArg := r.condArg <|> some (c, pos.headD 0) }
            else walk condDead jps (y :: S) b
        | _ => walk condDead jps (y :: S) b
      else walk condDead jps S b
  | .jdecl j ps v b => walk condDead (jps.insert j.idx (ps, v)) S b
  | .set x _ a b =>
      if S.contains x || (match a with | .var v => S.contains v | _ => false) then
        pure { used := true }
      else walk condDead jps S b
  | .uset x _ y b | .sset x _ _ y _ b =>
      if S.contains x || S.contains y then pure { used := true } else walk condDead jps S b
  | .case _ x _ alts =>
      if S.contains x then pure { used := true }
      else alts.foldlM (fun acc alt => return acc.join (← walk condDead jps S alt.body)) {}
  | .ret (.var x) => pure (if S.contains x then { used := true } else { dead := true })
  | .ret .erased => pure { dead := true }
  | .jmp j ys =>
      match jps.get? j.idx with
      | some (ps, v) => do
          let S' := (List.range (min ps.size ys.size)).foldl (fun acc i =>
            match ys[i]?, ps[i]? with
            | some (.var a), some p => if S.contains a then p.x :: acc else acc
            | _, _ => acc) S
          let key := (j.idx, (S'.map (·.idx)).mergeSort (· ≤ ·) |>.eraseDups)
          if let some w := (← get).get? key then return w
          let w ← walk condDead jps S' v
          modify (·.insert key w)
          return w
      | none => pure { used := true }
  | .unreachable => pure {}
  | b => walk condDead jps S b.body

/-- Tarjan's strongly connected components of the call graph `adj`, as a component number for
    each node. -/
structure Tarjan where
  index : Std.HashMap Name Nat := {}
  low : Std.HashMap Name Nat := {}
  onStack : NameSet := {}
  stack : List Name := []
  counter : Nat := 0
  comp : Std.HashMap Name Nat := {}
  ncomp : Nat := 0

partial def strongConnect (adj : Std.HashMap Name (Array Name)) (v : Name) : StateM Tarjan Unit := do
  modify fun s =>
    { s with
      index := s.index.insert v s.counter
      low := s.low.insert v s.counter
      counter := s.counter + 1
      stack := v :: s.stack
      onStack := s.onStack.insert v }
  for w in adj.getD v #[] do
    if !(← get).index.contains w then
      strongConnect adj w
      modify fun s => { s with low := s.low.insert v (min (s.low.getD v 0) (s.low.getD w 0)) }
    else if (← get).onStack.contains w then
      modify fun s => { s with low := s.low.insert v (min (s.low.getD v 0) (s.index.getD w 0)) }
  let s ← get
  if s.low.getD v 0 == s.index.getD v 0 then
    let rec pop : List Name → List Name → List Name × List Name
      | [], acc => (acc, [])
      | x :: rest, acc => if x == v then (x :: acc, rest) else pop rest (x :: acc)
    let (members, rest) := pop s.stack []
    set { s with
      stack := rest
      onStack := members.foldl (fun o m => o.erase m) s.onStack
      comp := members.foldl (fun c m => c.insert m s.ncomp) s.comp
      ncomp := s.ncomp + 1 }

/-- The component number of each declaration in `decls`, over the calls among them. -/
def components (decls : List Decl) : Std.HashMap Name Nat := Id.run do
  let names : NameSet := decls.foldl (fun s d => s.insert d.name) {}
  let mut adj : Std.HashMap Name (Array Name) := {}
  for d in decls do
    if let .fdecl (body := b) .. := d then
      adj := adj.insert d.name ((irCallees b).filter names.contains).eraseDups.toArray
  let act : StateM Tarjan Unit := do
    for d in decls do
      unless (← get).index.contains d.name do strongConnect adj d.name
  return (act.run {}).2.comp

/-- One finding: in `decl`, `var` is bound by the expensive call to `callee` and does not matter on
    some path; `via` is the callee and parameter it is passed into, for the interprocedural case. -/
structure Finding where
  decl : Name
  var : Nat
  callee : String
  via : Option (Name × Nat)

def Finding.render (f : Finding) : String :=
  let tail := match f.via with
    | some (c, i) => s!"; passed into parameter {i + 1} of {c}, which ignores it on a path"
    | none => ""
  s!"{f.decl}: x_{f.var} := {f.callee} is unused on a path to a return{tail}"

/-- The findings in `decl`'s body: every `let` bound by an expensive call, anywhere in the body,
    whose value does not matter on some path. -/
partial def declFindings (comp : Std.HashMap Name Nat) (condDead : Name → Nat → Bool)
    (recClosure : VarId → Bool) (decl : Name) : Jps → FnBody → Array Finding → Array Finding
  | jps, .vdecl x _ e b, acc =>
      let callee? : Option String :=
        match e with
        | .fap c _ =>
            match comp.get? c, comp.get? decl with
            | some i, some j => if i == j then some s!"{c} (recursive call)" else none
            | _, _ => none
        | .ap f _ => if recClosure f then some s!"x_{f.idx} (call through a closure)" else none
        | _ => none
      let acc := match callee? with
        | some callee =>
            let w := (walk condDead jps [x] b).run' {}
            if w.dead && (w.used || w.condArg.isSome) then
              acc.push { decl, var := x.idx, callee, via := w.condArg }
            else acc
        | none => acc
      declFindings comp condDead recClosure decl jps b acc
  | jps, .jdecl j ps v b, acc =>
      let acc := declFindings comp condDead recClosure decl jps v acc
      declFindings comp condDead recClosure decl (jps.insert j.idx (ps, v)) b acc
  | jps, .case _ _ _ alts, acc =>
      alts.foldl (fun acc alt => declFindings comp condDead recClosure decl jps alt.body acc) acc
  | _, .ret _, acc | _, .jmp .., acc | _, .unreachable, acc => acc
  | jps, b, acc => declFindings comp condDead recClosure decl jps b.body acc

/-- The variables bound in `b` to a partial application, with the function and its arguments. -/
partial def papBindings : FnBody → List (VarId × Name × Array Arg)
  | .vdecl x _ (.pap c ys) b => (x, c, ys) :: papBindings b
  | .jdecl _ _ v b => papBindings v ++ papBindings b
  | .case _ _ _ alts => alts.toList.flatMap (papBindings ·.body)
  | .ret _ | .jmp .. | .unreachable => []
  | b => papBindings b.body

/-- The variables bound in `b` to a call, with the function called. -/
partial def callBindings : FnBody → List (VarId × Name)
  | .vdecl x _ (.fap c _) b => (x, c) :: callBindings b
  | .jdecl _ _ v b => callBindings v ++ callBindings b
  | .case _ _ _ alts => alts.toList.flatMap (callBindings ·.body)
  | .ret _ | .jmp .. | .unreachable => []
  | b => callBindings b.body

/-- The calls and partial applications `(function, arguments)` in `b`. -/
partial def irApplications : FnBody → List (Name × Array Arg)
  | .vdecl _ _ (.fap c ys) b | .vdecl _ _ (.pap c ys) b => (c, ys) :: irApplications b
  | .jdecl _ _ v b => irApplications v ++ irApplications b
  | .case _ _ _ alts => alts.toList.flatMap (irApplications ·.body)
  | .ret _ | .jmp .. | .unreachable => []
  | b => irApplications b.body

/-- *Recursive callbacks*: parameter `i` of `c` is one when some function `d` passes there, in a
    call or a partial application, a closure that recurses back into `d`'s recursive group. A
    closure is taken to recurse back when it partially applies a function of that group (as a
    function that passes itself as `recTm` would), or captures the result of a call into it (as
    `checkAll` builds `bidirStep`'s `recTy` and `recTm` from its own result for one size less). A
    call through such a parameter is a recursive call. A closure that `d` received and passes on
    is not seen. A callback given to a compiler-generated wrapper `c._boxed` (which a partial
    application of a function with a scalar or borrowed parameter goes through) is recorded on
    `c` as well: the wrapper only forwards its parameters, in order, to `c`. -/
def recCallbacks (comp : Std.HashMap Name Nat) (decls : List Decl) : Std.HashMap Name (List Nat) :=
  Id.run do
  let mut out : Std.HashMap Name (List Nat) := {}
  for d in decls do
    if let .fdecl (body := b) .. := d then
      let some k := comp.get? d.name | continue
      let inGroup (g : Name) : Bool := comp.get? g == some k
      let recResults := (callBindings b).filterMap fun (x, g) => if inGroup g then some x else none
      let recClosures := (papBindings b).filterMap fun (x, g, ys) =>
        if inGroup g || (argVars ys).any recResults.contains then some x else none
      for (c, ys) in irApplications b do
        for i in List.range ys.size do
          if let some (.var v) := ys[i]? then
            if recClosures.contains v then
              out := out.insert c (i :: out.getD c [])
              if let .str c' "_boxed" := c then
                out := out.insert c' (i :: out.getD c' [])
  return out

/-- The probe over the IR declarations `decls`: the conditionally dead parameters of each, then
    the findings. A call through a closure counts as expensive when the closure is a recursive
    callback parameter, or always when `allClosures` is set. -/
def run (decls : List Decl) (allClosures : Bool := false) : Array Finding := Id.run do
  let comp := components decls
  let callbacks := recCallbacks comp decls
  let mut cond : Std.HashMap Name (Array Bool) := {}
  for d in decls do
    if let .fdecl (xs := ps) (body := b) .. := d then
      cond := cond.insert d.name (ps.map fun p =>
        let w := (walk (fun _ _ => false) {} [p.x] b).run' {}
        w.dead && w.used)
  let condDead (c : Name) (i : Nat) : Bool := ((cond.getD c #[])[i]?).getD false
  let mut out : Array Finding := #[]
  for d in decls do
    if let .fdecl (xs := ps) (body := b) .. := d then
      let cbs := callbacks.getD d.name []
      let recClosure (f : VarId) : Bool :=
        allClosures || (List.range ps.size).any fun i =>
          cbs.contains i && (ps[i]?.map (·.x == f)).getD false
      out := declFindings comp condDead recClosure d.name {} b out
  return out.qsort (fun a b => a.decl.toString < b.decl.toString ||
    (a.decl == b.decl && a.var < b.var))

end CbvProbe

/-- The default roots of `--cbv-probe`: the kernel's, the V2 validator's and the V2 elaborator's
    entry points. -/
def cbvProbeRoots : List Name :=
  kernelCostRoots ++ [`Feijoa.Frontend.V2.checkV2ValidatedModules, `Feijoa.Frontend.V2.elabV2Modules]

/-- The default mode's findings from `cbvProbeRoots` on `main`, each declaration with its exact
    number of findings (issue #388). Pinned like the cost ratchets: a finding in another
    declaration, a different count and a stale entry each fail, so the list only shrinks.
    `docs/research-log/2026-12-19-ir-cbv-probe.md` examines both.
    - `Linarith.polyOf`: `polyScale (-1) (polyOf a)`. `polyScale` ignores its polynomial only when
      the factor is zero, and it is `-1` here: a path the inputs never take.
    - `Rules.cofNf`: `productNf (cofNf a) (cofNf b)` normalizes `b` even when `cofNf a = []`. One
      normal form that no other path redoes, so the waste is additive, not exponential. -/
def cbvProbeAllow : List (String × Nat) :=
  [("Feijoa.Frontend.V2.Linarith.polyOf", 1), ("Feijoa.Rules.cofNf", 1)]

/-- What the call-by-value gate rejects in the default mode's findings `found`, given the pins
    `allow`: a pin given twice, findings in a declaration without a pin (each listed with its
    reason), a declaration whose number of findings differs from its pin, and a stale pin. Findings
    are counted per declaration rather than matched by variable, because the compiler renumbers
    variables when unrelated code changes. -/
def cbvGateErrors (found : Array CbvProbe.Finding) (allow : List (String × Nat)) : Array String :=
  Id.run do
  let mut errs : Array String := #[]
  for a in (allow.map (·.1)).eraseDups do
    if (allow.filter (·.1 == a)).length > 1 then
      errs := errs.push s!"cbv allowlist: {a} is pinned more than once"
  let decls := (found.toList.map (·.decl.toString)).eraseDups
  for d in decls do
    let here := found.filter (·.decl.toString == d)
    match allow.lookup d with
    | some n =>
        if n != here.size then
          errs := errs.push s!"{here.size} call-by-value finding(s) in {d}, pinned at {n}"
    | none =>
        for f in here do
          errs := errs.push s!"call-by-value trap (not pinned): {f.render}"
  for (a, n) in allow do
    unless decls.contains a do
      errs := errs.push s!"cbv allowlist: stale entry {a}={n} (no finding left; remove it)"
  return errs

/-- The modules of the `FeijoaCost` library, which `Feijoa` and `Main` do not import: every `.lean`
    file under `Feijoa/Cost`, in subdirectories too, which is what `lakefile.toml`'s
    `globs = ["Feijoa.Cost.+"]` builds (`Feijoa/Cost.lean` itself is not built). They are read from
    the source tree in the working directory, so a new module is audited without being listed
    (issue #118). `none` when there is no `Feijoa/Cost` directory there. -/
def costModulesOnDisk : IO (Option (Array Name)) := do
  let dir : System.FilePath := "Feijoa" / "Cost"
  if !(← dir.isDir) then return none
  let mut mods : Array Name := #[]
  for f in ← dir.walkDir do
    if f.extension == some "lean" && !(← f.isDir) then
      mods := mods.push ((f.withExtension "").components.foldl Name.str .anonymous)
  return some (mods.qsort (·.toString < ·.toString))

/-- Whether a compiled callee may panic: a name component contains `!` (Lean's convention for
    functions that panic on failure; `xs[i]!` compiles to `Array.get!InternalBorrowed`, and
    `ByteArray.get!`, `List.head!`, `String.Slice.toNat!` keep their names), contains `panic` in
    any case (`panic!`, `assert!` and `Option.get!` compile to a `panic` call and a
    `mkPanicMessageWithDecl` term; `String.Pos.sliceOrPanic`), or starts with `outOfBounds`. A
    Lean panic prints a message and returns `default` without stopping, so a reachable one turns
    a bad index into a wrong value (issue #202). The test is by name, so any callee whose name
    contains `panic` or `!` counts as one that may panic. -/
def isPanickingCallee (n : Name) : Bool :=
  n.components.any fun
    | .str _ s => s.contains '!' || (s.toLower.splitOn "panic").length > 1 || s.startsWith "outOfBounds"
    | _ => false

/-- Whether an axiom was generated by native evaluation (`native_decide`, `decide +native`). Since
    Lean 4.35, each such computation adds its own axiom with a `_native` name component, such as
    `nd._native.native_decide.ax_1_1`, in place of the removed `Lean.ofReduceBool` and
    `Lean.trustCompiler` (issue #202). -/
def isNativeEvalAxiom (n : Name) : Bool :=
  n.components.any (· == `_native)

unsafe def main (args : List String) : IO UInt32 := do
  let cfg ←
    match parseArgs args {} >>= validateConfig with
    | .ok c => pure c
    | .error e =>
        IO.eprintln e.render
        return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let mut mods : Array Name := cfg.modules
  if mods.isEmpty then
    let some cost ← costModulesOnDisk
      | do
          IO.eprintln "error: no Feijoa/Cost directory here; run feijoa-audit from the repository root, or pass --module"
          return 2
    -- The list comes from the sources here, so the build being loaded must be this directory's.
    let some feijoaOlean ← (← searchPathRef.get).findWithExt "olean" `Feijoa
      | do
          IO.eprintln "error: module Feijoa is not on the search path; run feijoa-audit through `lake exe`"
          return 2
    let loaded ← IO.FS.realPath (feijoaOlean.parent.getD ".")
    let here ← try IO.FS.realPath (".lake" / "build" / "lib" / "lean") catch _ => pure ""
    if loaded != here then
      IO.eprintln s!"error: the Feijoa build on the search path ({loaded}) is not this directory's .lake/build/lib/lean; run feijoa-audit from the repository root, or pass --module"
      return 2
    mods := #[`Feijoa, `Feijoa.Audit, `Main] ++ cost
  let imports : Array Import := mods.map fun m => { module := m }
  let env ← importModules imports {} (loadExts := true)
  if cfg.prefixes.isEmpty then
    for m in mods do
      unless moduleSelected cfg m do
        IO.eprintln s!"ENV AUDIT FAILED: default root module {m} is excluded by moduleSelected"
        return 1
    for m in env.header.moduleNames do
      if m == `Feijoa.Experiments || (`Feijoa.Experiments).isPrefixOf m then
        IO.eprintln s!"ENV AUDIT FAILED: compiled mainline graph imports forbidden module {m}"
        return 1
  if cfg.cbvProbe then
    let roots := if cfg.cbvRoots.isEmpty then cbvProbeRoots else cfg.cbvRoots.toList
    let missing := roots.filter (!env.contains ·)
    unless missing.isEmpty do
      IO.eprintln s!"CBV PROBE: root(s) not in the environment: {missing}"
      return 2
    let decls := irReach (auditedIrDecls env (moduleSelected cfg)) roots
    let found := CbvProbe.run decls cfg.cbvAllClosures
    let mode := if cfg.cbvAllClosures then "all closures; reports, never fails" else "gated by the pinned list"
    IO.println s!"CBV probe (issues #366, #388; {mode}): {roots.length} roots, {decls.length} IR declarations, {found.size} finding(s)"
    for f in found do
      IO.println s!"  - {f.render}"
    if cfg.cbvAllClosures then return 0
    let allow := if cfg.cbvRoots.isEmpty then cbvProbeAllow else cfg.cbvAllow.toList
    let errs := cbvGateErrors found allow
    unless errs.isEmpty do
      IO.eprintln s!"CBV GATE FAILED ({errs.size} violation(s)):"
      for e in errs.toList.mergeSort (· < ·) do
        IO.eprintln s!"  - {e}"
      return 1
    IO.println s!"    OK: CBV gate: {found.size} finding(s), all pinned ({allow.length} pinned declaration(s))"
    return 0
  let mut consts : Std.HashMap Name ConstantInfo := {}
  let mut flags : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless moduleSelected cfg m do continue
    consts := consts.insert n ci
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then
      flags := flags.push s!"sorryAx in {n} ({m})"
    if used.contains `lcProof then
      flags := flags.push s!"lcProof in {n} ({m})"
    if used.contains `unsafeCast then
      flags := flags.push s!"unsafeCast in {n} ({m})"
    if let .axiomInfo _ := ci then
      if isNativeEvalAxiom n then
        flags := flags.push s!"axiom {n} ({m}): native evaluation, which trusts the Lean compiler"
      else
        flags := flags.push s!"axiom {n} ({m})"
    if isExtern env n then
      flags := flags.push s!"extern {n} ({m})"
    if Compiler.hasCSimpAttribute env n then
      flags := flags.push s!"csimp {n} ({m})"
    if let some impl := Compiler.getImplementedBy? env n then
      unless isIndCtorIdx env n && impl == n ++ `_impl do
        flags := flags.push s!"implemented_by {n} -> {impl} ({m})"
    if ci.isUnsafe then
      unless isAllowedCtorIdxImpl env n do
        flags := flags.push s!"unsafe {n} ({m})"
    if ci.isPartial then
      unless isAllowedUnsafeRec env n do
        flags := flags.push s!"partial {n} ({m})"
    if let .opaqueInfo _ := ci then
      let kind := if env.contains (n ++ `_unsafe_rec) then "partial" else "opaque"
      flags := flags.push s!"{kind} {n} ({m})"
  -- No compiled declaration may call a panicking function (issue #202). This includes the
  -- helpers and call-site specializations the compiler places in an audited module.
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless moduleSelected cfg m do continue
    for d in moduleIrDecls env i do
      if let .fdecl (body := b) .. := d then
        let panics := (irCallees b).filter isPanickingCallee |>.eraseDups
        unless panics.isEmpty do
          flags := flags.push s!"panicking call {panics} in compiled {d.name} ({m})"
  if consts.isEmpty then
    IO.eprintln "ENV AUDIT FAILED: 0 constants matched the audited module prefix"
    return 1
  let inScope (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => moduleSelected cfg env.header.moduleNames[idx.toNat]!
    | none => false
  let (costErrs, costSummary) := costAudit env cfg inScope (moduleSelected cfg)
  -- Report both kinds of violation before failing, so one does not hide the other.
  let hygieneFailed := !cfg.costOnly && !flags.isEmpty
  if hygieneFailed then
    IO.eprintln s!"ENV AUDIT FAILED ({flags.size} violation(s) across {consts.size} constants):"
    for f in flags.toList.mergeSort (· < ·) do
      IO.eprintln s!"  - {f}"
  if !costErrs.isEmpty then
    IO.eprintln s!"COST AUDIT FAILED ({costErrs.size} violation(s)):"
    for e in costErrs.toList.mergeSort (· < ·) do
      IO.eprintln s!"  - {e}"
  if hygieneFailed || !costErrs.isEmpty then
    return 1
  if cfg.costOnly then
    IO.println s!"    OK: Cost audit: {costSummary}"
    return 0
  if cfg.replay then
    let base ← importModules #[{ module := `Init }] {}
    let t0 ← IO.monoMsNow
    try
      let _ ← base.toKernelEnv.replay consts
      let dt := (← IO.monoMsNow) - t0
      IO.println s!"    OK: Kernel replay verified {consts.size} constants in {dt} ms"
    catch ex =>
      IO.eprintln s!"KERNEL REPLAY FAILED: {ex}"
      return 1
  IO.println s!"    OK: Audited {consts.size} compiled constants in {", ".intercalate (mods.toList.map toString)} (0 violations)"
  IO.println s!"    OK: Cost audit: {costSummary}"
  return 0

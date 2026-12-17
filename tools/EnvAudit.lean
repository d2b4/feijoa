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
   - **Proof-only twins** (issue #349): neither the compiled code that `productionRoots` reach nor
     the Core values of their closure may use a definition on `proofOnlyTwins`, which the proofs
     reason about beside the counted source production runs. Both lists, `proofOnlyTwins` and
     `sharedTwinDefinitions`, are pinned.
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

/-- Hot substitution, cofibration-entailment, name-comparison, and V2 application-spine roots that
    must stay free of every forbidden constant and of closure allocation in compiled IR. -/
def strictCostRoots : List Name := [
  `Feijoa.Syntax.Tm.shiftDT, `Feijoa.Syntax.Ty.shiftDT,
  `Feijoa.Syntax.Tm.tsubstFastAt, `Feijoa.Syntax.Ty.tsubstFastAt,
  `Feijoa.Syntax.FastTSub.applyVar, `Feijoa.Syntax.Ctx.lookupFast,
  `Feijoa.Syntax.Tm.dsubstFastAt, `Feijoa.Syntax.Ty.dsubstFastAt, `Feijoa.Syntax.Ctx.dsubstFast,
  `Feijoa.Rules.cofSolveFast, `Feijoa.Rules.entailsFast, `Feijoa.Rules.entailsDec, `Feijoa.Rules.cofEqDec,
  `Feijoa.Extract.extCofSatIdBool,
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
  `Feijoa.Kernel.whnfTyFast, `Feijoa.Kernel.whnfTmFast, `Feijoa.Kernel.checkTyWf,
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
  -- The kernel reducer production runs (issue #327): the `Id` runs of the counted sources.
  { label := "Whnf"
    roots := [`Feijoa.Kernel.whnfTmFast, `Feijoa.Kernel.whnfTyFast]
    allow := [] },
  { label := "ValidateApp"
    roots := [`Feijoa.Frontend.V2.checkV2AppSpine]
    allow := [] },
  -- The extraction reducer (issue #124): no forbidden constant is left. Production runs the
  -- counted sources in `Id` (`extWhnfTmFast`, `extNormTyFast`); the `coe*`/`com`/`fhcom` endpoint
  -- checks and the cofibration evaluator compare dimensions with the flat `Dim.beq`, the `unglue`
  -- check compares with the counted structural equality `{Cof,Ty,Tm}.beqM`, and no `Fin.cases`
  -- helper remains (issue #125).
  { label := "ExtractReduce"
    roots := [`Feijoa.Extract.extWhnfTmFast, `Feijoa.Extract.extNormTyFast]
    allow := [] }
]

/-- What production runs: the entry point of the `feijoa` executable (`Main.lean`), which reaches
    the batch checker, extraction and the LSP server. -/
def productionRoots : List Name := [`main]

/-- The proof-only twins (issue #349): definitions the proofs reason about, each kept beside the
    counted source (ADR-22) whose `Id` run production calls instead, with a theorem that the run
    equals the twin (`Eval/Run.lean`, `Conv/Run.lean`, `Conv/HelpersRun.lean`,
    `Extract/Reduce/Run.lean`). The cost theorems describe the counted sources, so a production
    call to a twin would be sound and pass every other gate while the cost theorems described code
    that no longer runs. Nothing that `productionRoots` reaches may use one: not the compiled code
    (`Lean.IR`, which may not call a twin or a helper the compiler derives from it, such as
    `whnfTm._redArg`), and not the Core values of the closure, which also show a twin the compiler
    inlined into its caller. The list covers the kernel reducer (`Eval/Base.lean`,
    `Eval/LitBase.lean`), conversion (`Conv/Core.lean`), the extraction reducer
    (`Extract/Reduce/Defs.lean`) and the twins of the `Conv/Helpers.lean` sources that are not in
    `sharedTwinDefinitions`. `sameFastHead` is not a twin: it is the `Id` run of `sameFastHeadM`.
    Pinned: in the default run an entry missing from the environment fails. -/
def proofOnlyTwins : List Name := [
  -- The kernel reducer and its helpers (`Eval/Base.lean`, `Eval/LitBase.lean`).
  `Feijoa.Kernel.whnfTy, `Feijoa.Kernel.whnfTm, `Feijoa.Kernel.synthNeutralTyWith,
  `Feijoa.Kernel.decodeIfF3Ty, `Feijoa.Kernel.tyDown0, `Feijoa.Kernel.hasLitArg,
  `Feijoa.Kernel.evalNatLit, `Feijoa.Kernel.litAll, `Feijoa.Kernel.litStep, `Feijoa.Kernel.litHead,
  `Feijoa.Kernel.litRec, `Feijoa.Kernel.litRecIter, `Feijoa.Kernel.litIter, `Feijoa.Kernel.peelSucc,
  -- Conversion (`Conv/Core.lean`).
  `Feijoa.Kernel.convTyWith, `Feijoa.Kernel.convTmWith, `Feijoa.Kernel.convNeutWith,
  `Feijoa.Kernel.convTyStep, `Feijoa.Kernel.convTmStep, `Feijoa.Kernel.convNeutStep,
  `Feijoa.Kernel.convNeutCoeHitStep, `Feijoa.Kernel.convTyDirect, `Feijoa.Kernel.convTyDirectCore,
  `Feijoa.Kernel.convTmDirect, `Feijoa.Kernel.convTmDirectCore, `Feijoa.Kernel.convTmCanon,
  `Feijoa.Kernel.convTmCanonCore, `Feijoa.Kernel.convTmLazy, `Feijoa.Kernel.convNatLit,
  `Feijoa.Kernel.convAnd, `Feijoa.Kernel.convBranches, `Feijoa.Kernel.convNeutBool,
  `Feijoa.Kernel.applyBetaSpine, `Feijoa.Kernel.stripLazyApp, `Feijoa.Kernel.stripLazyHead,
  `Feijoa.Kernel.unfoldConstHeadOnce, `Feijoa.Kernel.inferCodeLvl, `Feijoa.Kernel.inferCodeLvlExact,
  `Feijoa.Kernel.inferCodeLvlExactStep,
  -- The extraction reducer (`Extract/Reduce/Defs.lean`).
  `Feijoa.Extract.extWhnfTy, `Feijoa.Extract.extWhnfTm, `Feijoa.Extract.extNormTyAux,
  `Feijoa.Extract.extNormTy,
  -- The remaining twins of the `Conv/Helpers.lean` sources.
  `Feijoa.Syntax.Lvl.listEqDec, `Feijoa.Syntax.Ctx.dsubstFast, `Feijoa.Syntax.Tm.reflIdFast,
  `Feijoa.Syntax.truncSqTyFast, `Feijoa.Syntax.quotEqTyFast, `Feijoa.Syntax.quotSetTyFast
]

/-- Definitions that a `Conv/Helpers.lean` source mirrors but that production also calls for its
    own purpose, outside the counted reducers, each with the reason. They are not proof-only, so
    they are not twins. Pinned: in the default run an entry that production no longer reaches
    fails, and it then belongs on `proofOnlyTwins`; an entry also on `proofOnlyTwins` fails. -/
def sharedTwinDefinitions : List (Name × String) := [
  (`Feijoa.Syntax.Lvl.eqDec,
    "level equivalence of the V2 elaborator (`elvlEqv`, `Frontend/V2/Unify.lean`)"),
  (`Feijoa.Syntax.Lvl.leDec,
    "called by `Lvl.eqDec` and `Lvl.ltDec`, the checker's universe check (`Kernel/Check/Defs.lean`)"),
  (`Feijoa.Syntax.Lvl.nf, "normal form under `Lvl.leDec`"),
  (`Feijoa.Syntax.Lvl.floorVars, "variable floors under `Lvl.leDec`"),
  (`Feijoa.Syntax.Ty.listMotiveFast,
    "the list eliminator's motive in the checker (`bidirStep`, `Kernel/Check/Defs.lean`)")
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
placed. It does not check that an array passed to `Array.push` or `Array.set` is unshared: a
write to an array that something else still references copies it, so each use of either in a
counted function needs a review that the array is used linearly or that the copy is paid for. `implemented_by` is left to the hygiene audit,
which rejects it. -/

/-- The counted functions on `main`, pinned: the default run fails when the counted functions it
    finds differ from this list, so a source that stops being detected is noticed. -/
def countedFunctions : List Name := [
  `Feijoa.Syntax.Ty.shiftDTM, `Feijoa.Syntax.Tm.shiftDTM, `Feijoa.Syntax.Cof.dshiftAtM,
  `Feijoa.Syntax.Cof.dsubstFastAtM, `Feijoa.Syntax.Ty.dsubstFastAtM, `Feijoa.Syntax.Tm.dsubstFastAtM,
  `Feijoa.Syntax.shiftTermM, `Feijoa.Syntax.FastTSub.applyVarM,
  `Feijoa.Syntax.Ty.tsubstFastAtM, `Feijoa.Syntax.Tm.tsubstFastAtM,
  `Feijoa.Syntax.Ty.tshiftFastM, `Feijoa.Syntax.Tm.tshiftFastM,
  `Feijoa.Syntax.Ty.dshiftFastM, `Feijoa.Syntax.Tm.dshiftFastM,
  `Feijoa.Syntax.Ty.dsubstFastM, `Feijoa.Syntax.Tm.dsubstFastM,
  `Feijoa.Syntax.Ty.tsubstFastM, `Feijoa.Syntax.Tm.tsubstFastM,
  `Feijoa.Syntax.Cof.dshiftFastM, `Feijoa.Syntax.Cof.dsubst1FastM, `Feijoa.Syntax.comPiReductFastM,
  `Feijoa.Syntax.comSigmaReductFastM, `Feijoa.Syntax.fhcomFillFastM,
  `Feijoa.Syntax.s1RecFhcomReductFastM, `Feijoa.Syntax.suspRecFhcomReductFastM,
  `Feijoa.Syntax.comSuspReductFastM, `Feijoa.Syntax.coeSuspFhcomReductFastM,
  `Feijoa.Syntax.truncRecFhcomReductFastM, `Feijoa.Syntax.comTruncReductFastM,
  `Feijoa.Syntax.coeTruncFhcomReductFastM, `Feijoa.Syntax.comIdReductFastM,
  `Feijoa.Syntax.coeIdIdInReductFastM, `Feijoa.Syntax.coeIdFhcomReductFastM,
  `Feijoa.Syntax.idRecIdInReductFastM, `Feijoa.Syntax.idRecFhcomReductFastM,
  `Feijoa.Syntax.quotRecTruncReductFastM, `Feijoa.Syntax.quotRecFhcomReductFastM,
  `Feijoa.Syntax.coeQuotEqRLineFastM, `Feijoa.Syntax.coeQuotEqReductFastM,
  `Feijoa.Syntax.coeQuotTruncReductFastM, `Feijoa.Syntax.comQuotReductFastM,
  `Feijoa.Syntax.coeQuotFhcomReductFastM, `Feijoa.Syntax.pushoutRecFhcomReductFastM,
  `Feijoa.Syntax.coePushoutGlueReductFastM, `Feijoa.Syntax.comPushoutReductFastM,
  `Feijoa.Syntax.coePushoutFhcomReductFastM,
  `Feijoa.Syntax.Tm.hcomFastM, `Feijoa.Syntax.hfiberFastM, `Feijoa.Syntax.isContrFastM,
  `Feijoa.Syntax.isEquivTyFastM, `Feijoa.Syntax.equivTyFastM, `Feijoa.Syntax.idEquivFastM,
  `Feijoa.Syntax.glueToFiberFastM, `Feijoa.Syntax.contrExtendFastM, `Feijoa.Syntax.wglueFastM,
  `Feijoa.Syntax.icomGlueFastM, `Feijoa.Syntax.comGlueReductFastM, `Feijoa.Syntax.comUReductFastM,
  `Feijoa.Extract.extCofSatIdBoolM,
  `Feijoa.Rules.listAppendM, `Feijoa.Rules.listAllM, `Feijoa.Rules.listAnyM,
  `Feijoa.Rules.keep0M, `Feijoa.Rules.down0M, `Feijoa.Rules.keepDown0M,
  `Feijoa.Rules.prefixOntoM, `Feijoa.Rules.productM, `Feijoa.Rules.cofNfM,
  `Feijoa.Rules.assignUnifierLoopM, `Feijoa.Rules.DimUnifier.assignM, `Feijoa.Rules.cofSolveFastM,
  `Feijoa.Rules.goalSatisfiedM, `Feijoa.Rules.entailsDfsM, `Feijoa.Rules.cofNfListM,
  `Feijoa.Rules.mkUnifierIdLoopM, `Feijoa.Rules.DimUnifier.idM, `Feijoa.Rules.entailsFastM,
  `Feijoa.Rules.entailsDecM, `Feijoa.Rules.cofEqDecM, `Feijoa.Rules.listFoldrM,
  `Feijoa.Rules.consistentSubstsM, `Feijoa.Rules.faceSubstsM,
  `Feijoa.Syntax.Tm.closedShiftFastM, `Feijoa.Syntax.Sig.lookupM, `Feijoa.Syntax.peelAppsM,
  `Feijoa.Syntax.mkAppsM, `Feijoa.Syntax.betaSpineStepM, `Feijoa.Syntax.Tm.tsubst1FastM,
  `Feijoa.Syntax.Tm.tsubst2FastM, `Feijoa.Syntax.Tm.tsubst3FastM, `Feijoa.Syntax.Tm.dsubst1FastM,
  `Feijoa.Syntax.lvlGetDM, `Feijoa.Syntax.Lvl.lsubstM, `Feijoa.Syntax.Lvl.listLsubstM,
  `Feijoa.Syntax.TyLeaf.lsubstM, `Feijoa.Syntax.TmLeaf.lsubstM, `Feijoa.Syntax.Ty.lsubstM,
  `Feijoa.Syntax.Tm.lsubstM, `Feijoa.Syntax.Lvl.beqM, `Feijoa.Syntax.Lvl.listBeqM,
  `Feijoa.Syntax.Cof.beqM, `Feijoa.Syntax.TyLeaf.beqM, `Feijoa.Syntax.TmLeaf.beqM,
  `Feijoa.Syntax.Ty.beqM, `Feijoa.Syntax.Tm.beqM,
  `Feijoa.Syntax.Lvl.listLenEqM, `Feijoa.Syntax.Ty.isF2SkeletonM, `Feijoa.Extract.extWhnfTyM,
  `Feijoa.Extract.extWhnfTmM, `Feijoa.Extract.extNormTyAuxM, `Feijoa.Extract.extNormTyM,
  `Feijoa.Syntax.FaceCtx.dshiftFastM, `Feijoa.Syntax.Ctx.dshiftFastM,
  `Feijoa.Syntax.Ctx.lookupFastAuxM, `Feijoa.Syntax.Ctx.lookupFastM,
  `Feijoa.Syntax.Ty.closedShiftFastM, `Feijoa.Syntax.Ty.tsubst1FastM,
  `Feijoa.Syntax.Ty.tsubst2FastM, `Feijoa.Syntax.Ty.dsubst1FastM,
  `Feijoa.Syntax.comPathPReductFastM, `Feijoa.Kernel.lvlListLenEqM, `Feijoa.Kernel.tyDown0M,
  `Feijoa.Kernel.decodeIfF3TyM, `Feijoa.Kernel.synthNeutralTyWithM, `Feijoa.Kernel.whnfTyM,
  `Feijoa.Kernel.whnfTmM,
  `Feijoa.Syntax.Lvl.varsSuccM, `Feijoa.Syntax.Lvl.nfM, `Feijoa.Syntax.Lvl.floorVarsM,
  `Feijoa.Syntax.Lvl.leDecM, `Feijoa.Syntax.Lvl.eqDecM, `Feijoa.Syntax.Lvl.listEqDecM,
  `Feijoa.Syntax.Ctx.dsubstFastM, `Feijoa.Syntax.Ty.listMotiveFastM, `Feijoa.Syntax.Tm.reflIdFastM,
  `Feijoa.Syntax.truncSqTyFastM, `Feijoa.Syntax.quotEqTyFastM, `Feijoa.Syntax.quotSetTyFastM,
  `Feijoa.Kernel.hasLitArgM, `Feijoa.Kernel.peelSuccM, `Feijoa.Kernel.litIterM,
  `Feijoa.Kernel.litRecIterM, `Feijoa.Kernel.litRecM, `Feijoa.Kernel.litHeadM,
  `Feijoa.Kernel.litStepM, `Feijoa.Kernel.litAllM, `Feijoa.Kernel.evalNatLitM,
  `Feijoa.Kernel.applyBetaSpineM, `Feijoa.Kernel.stripLazyAppM, `Feijoa.Kernel.stripLazyHeadM,
  `Feijoa.Kernel.unfoldConstHeadOnceM, `Feijoa.Kernel.sameCoeHitHeadM,
  `Feijoa.Kernel.sameFastHeadM, `Feijoa.Kernel.inferCodeLvlExactStepM,
  `Feijoa.Kernel.inferCodeLvlExactM, `Feijoa.Kernel.inferCodeLvlM, `Feijoa.Kernel.convAndM,
  `Feijoa.Kernel.convBranchesM, `Feijoa.Kernel.convNeutBoolM, `Feijoa.Kernel.convTyDirectCoreM,
  `Feijoa.Kernel.convTyDirectM, `Feijoa.Kernel.convTyStepM, `Feijoa.Kernel.convNeutResM,
  `Feijoa.Kernel.convNeutCoeHitStepM, `Feijoa.Kernel.convNeutMotiveM, `Feijoa.Kernel.convNeutStepM,
  `Feijoa.Kernel.convCode2M, `Feijoa.Kernel.convTmCanonCoreM, `Feijoa.Kernel.convTmCanonM,
  `Feijoa.Kernel.convTmLazyM, `Feijoa.Kernel.convNatLitEvalM, `Feijoa.Kernel.convNatLitM,
  `Feijoa.Kernel.convTmDirectCoreM, `Feijoa.Kernel.convTmUnfoldM, `Feijoa.Kernel.convTmDirectM,
  `Feijoa.Kernel.convTmStepM, `Feijoa.Kernel.convTyWithM, `Feijoa.Kernel.convTmWithM,
  `Feijoa.Kernel.convNeutWithM,
  `Feijoa.Frontend.nameEqM, `Feijoa.Frontend.modNameEqM,
  `Feijoa.Frontend.V2.memNameM, `Feijoa.Frontend.V2.V2ImportFilter.allowsM,
  `Feijoa.Frontend.V2.allowsImportNameM, `Feijoa.Frontend.V2.collectV2AppAuxM,
  `Feijoa.Frontend.V2.collectV2AppM, `Feijoa.Frontend.V2.sLvlEqM,
  `Feijoa.Frontend.V2.sLvlListEqM, `Feijoa.Frontend.V2.sLvlListLenEqM,
  `Feijoa.Frontend.V2.sLvlVarsEqM, `Feijoa.Frontend.V2.recLvlsMatchM,
  `Feijoa.Frontend.V2.matchRecArgsM, `Feijoa.Frontend.V2.findEntryModNameM,
  `Feijoa.Frontend.V2.findUniqueImportByM, `Feijoa.Frontend.V2.resolveUnqualByM,
  `Feijoa.Frontend.V2.resolveVisibleUnqualM, `Feijoa.Frontend.V2.lookupLetM,
  `Feijoa.Frontend.V2.collectSAppAuxM, `Feijoa.Frontend.V2.collectSAppM,
  `Feijoa.Frontend.V2.lvlsMatchM, `Feijoa.Frontend.V2.letNameMatchableM,
  `Feijoa.Frontend.V2.hasImplicitModeM, `Feijoa.Frontend.V2.implicitGlobalHeadFromM,
  `Feijoa.Frontend.V2.implicitGlobalHeadM, `Feijoa.Frontend.V2.checkV2ArgsM,
  `Feijoa.Frontend.V2.checkV2GlobalSpineM, `Feijoa.Frontend.V2.checkV2RecSelfSpineM,
  `Feijoa.Frontend.V2.checkV2AppSpineM]

/-- `Init` constants that a counted function or a flat helper may use, each constant-time by
    inspection: `Nat` arithmetic, equality, and comparison (constant in the cost model, as in
    issue #100), 32-bit `Char` scalar construction and equality (`Char.ofNat`,
    `instDecidableEqChar` → `UInt32.decEq`), the `Monad` plumbing that `do` notation produces,
    `Fin.val`, `ite`, and `dite`; and, for `FastTSub.applyVarM`'s `.spine` case, `Array.size` (a
    field read) and bounds-proved `Array` indexing `args[i]'h` (`GetElem.getElem` through
    `Array.instGetElemNatLtSize`, one load with no bounds check or panic); and, for the reducts'
    variable literals such as `.var 0 : Dim (d + 1)`, `Fin.instOfNat` (a `Fin` literal, one `Nat`
    `%`, issue #124 row 2); and, for `betaSpineStepM`, `Nat.add` (the index `k + 1` of its
    recursive call) and `Array.push` on the argument accumulator, which writes in place in
    amortized constant time because each call passes on its only reference to the array; and, for
    the cofibration solver (issue #321), the field reads `Prod.fst`, `Prod.snd` and `Subtype.val`,
    `Array.mkEmpty` (one allocation of the given capacity, with no slot written), and `Array.set`
    with a bounds proof, which writes in place when the array is unshared and otherwise copies it
    once: `assignUnifierLoopM`, its one user, takes a step per slot it visits, and its one caller
    `DimUnifier.assignM` starts it at `k = d`, so it visits all `d` slots and the copy stays
    within a constant factor of its count; and `False.elim`, whose argument is a proof of `False`,
    so the branch that calls it never runs (the audit already skips `False.rec`;
    `Ctx.lookupFastAuxM`'s empty-context case, issue #327); and `Nat` multiplication (`HMul.hMul`
    through `instHMul` and `instMulNat`), constant in the cost model like the `Nat` addition and
    subtraction above, for the literal evaluator: `litRecM`'s closed form `c * cnt` of a step that
    adds `c` per iteration, and `litBudget`'s `fuel * 1024` (issue #340). Pinned: in the default
    run an entry that no counted function or flat helper uses fails. A new entry needs a review
    that it takes constant time. -/
def countedConstantTime : List Name := [
  ``Applicative.toPure, ``Array.instGetElemNatLtSize, ``False.elim, ``Array.mkEmpty, ``Array.push, ``Array.set,
  ``Array.size, ``Bind.bind, ``Char.ofNat,
  ``Fin.instOfNat, ``Fin.val, ``GetElem.getElem, ``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``LE.le,
  ``LT.lt,
  ``Monad.toApplicative, ``Monad.toBind, ``Nat.add, ``Nat.decLe, ``Nat.decLt, ``Not, ``OfNat.ofNat,
  ``Prod.fst, ``Prod.snd, ``Pure.pure, ``Subtype.val, ``Unit, ``Unit.unit, ``dite, ``instAddNat,
  ``instDecidableEqChar,
  ``instDecidableEqNat, ``instHAdd, ``instHMul, ``instHSub, ``instLENat, ``instLTNat,
  ``instMulNat, ``instOfNatNat,
  ``instSubNat, ``ite]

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
  /-- Production roots whose compiled closure may not call a proof-only twin (issue #349); by
      default, `productionRoots`. The twins are always `proofOnlyTwins`. -/
  productionRoots : Array Name := #[]
  /-- `NAME=CONST[,CONST...]`, kept as written: compared with `Name.toString`, so private names
      (`….0.…`) match. -/
  ratchetAllow : Array (String × List String) := #[]
  /-- Replaces `strictIrAllow` (custom configurations only): `NAME=COUNT`, the name kept as written. -/
  strictIrAllow : Array (String × Nat) := #[]
  /-- Replaces `kernelWfAllow` (custom configurations only), kept as written. -/
  kernelWfAllow : Array String := #[]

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

private def UsageError.message : UsageError → String
  | .unknownArgument arg =>
      s!"unknown or incomplete argument: {arg}\nusage: feijoa-audit [--module M ...] [--prefix P ...] [--replay] [--cost-only] [--strict-root N ... [--strict-ir-allow N=COUNT ...]] [--kernel-root N ... [--kernel-wf-allow N ...]] [--ratchet-root N ... [--ratchet-allow N=CONST[,CONST...] ...]] [--counted-root N ...] [--production-root N ...]"
  | .badRatchetAllow arg => s!"--ratchet-allow takes NAME=CONST[,CONST...], got: {arg}"
  | .badStrictIrAllow arg => s!"--strict-ir-allow takes NAME=COUNT with COUNT a positive number, got: {arg}"
  | .ratchetAllowNeedsRoot => "--ratchet-allow needs at least one --ratchet-root"
  | .strictIrAllowNeedsRoot => "--strict-ir-allow needs at least one --strict-root"
  | .kernelWfAllowNeedsRoot => "--kernel-wf-allow needs at least one --kernel-root"
  -- `--cost-only` skips the hygiene checks and the replay, so it must not silently drop checks
  -- asked for, nor report OK when it has nothing to check.
  | .costOnlyWithReplay => "--cost-only skips the hygiene audit and cannot be combined with --replay"
  | .costOnlyNothingToCheck =>
      "--cost-only with --module/--prefix needs --strict-root, --kernel-root, --ratchet-root, --counted-root or --production-root"

/-- The line `main` prints for a usage error. -/
private def UsageError.render (e : UsageError) : String :=
  s!"error[{e.code}]: {e.message}"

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
      match n.splitOn "=" with
      | [nm, k] =>
          match (if k.all Char.isDigit then k.toNat? else none) with
          | some count =>
              if !nm.isEmpty && count > 0 then
                parseArgs rest { cfg with strictIrAllow := cfg.strictIrAllow.push (nm, count) }
              else .error (.badStrictIrAllow n)
          | none => .error (.badStrictIrAllow n)
      | _ => .error (.badStrictIrAllow n)
  | "--counted-root" :: n :: rest, cfg =>
      parseArgs rest { cfg with countedRoots := cfg.countedRoots.push (parseModuleName n) }
  | "--production-root" :: n :: rest, cfg =>
      parseArgs rest { cfg with productionRoots := cfg.productionRoots.push (parseModuleName n) }
  | "--kernel-wf-allow" :: n :: rest, cfg =>
      parseArgs rest { cfg with kernelWfAllow := cfg.kernelWfAllow.push n }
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
    c.strictRoots.isEmpty && c.kernelRoots.isEmpty && c.ratchetRoots.isEmpty && c.countedRoots.isEmpty &&
    c.productionRoots.isEmpty

private def validateConfig (c : AuditConfig) : Except UsageError AuditConfig :=
  if needsRatchetRoot c then .error .ratchetAllowNeedsRoot
  else if needsStrictRoot c then .error .strictIrAllowNeedsRoot
  else if needsKernelRoot c then .error .kernelWfAllowNeedsRoot
  else if costOnlyReplays c then .error .costOnlyWithReplay
  else if costOnlyHasNothing c then .error .costOnlyNothingToCheck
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

private theorem validateConfig_ok {c : AuditConfig}
    (h₁ : needsRatchetRoot c = false) (h₂ : needsStrictRoot c = false)
    (h₃ : needsKernelRoot c = false) (h₄ : costOnlyReplays c = false)
    (h₅ : costOnlyHasNothing c = false) : validateConfig c = .ok c := by
  simp [validateConfig, h₁, h₂, h₃, h₄, h₅]

private def moduleSelected (cfg : AuditConfig) (m : Name) : Bool :=
  if cfg.prefixes.isEmpty then
    ((`Feijoa).isPrefixOf m && !(`Feijoa.Experiments).isPrefixOf m) || m == `Main
  else
    cfg.prefixes.any fun p => p.isPrefixOf m

/-- The cost audit (issue #100). Returns the violations and a one-line summary. -/
private def costAudit (env : Environment) (cfg : AuditConfig) (inScope : Name → Bool)
    (selected : Name → Bool) : Array String × String := Id.run do
  let custom := !(cfg.strictRoots.isEmpty && cfg.kernelRoots.isEmpty && cfg.ratchetRoots.isEmpty &&
    cfg.countedRoots.isEmpty && cfg.productionRoots.isEmpty)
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
  let production := if custom then cfg.productionRoots.toList else productionRoots
  for r in strict ++ kernel ++ ratchets.flatMap (·.roots) ++ production do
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
  if !custom then
    let used := countedInitUses env inScope counted
    for c in countedConstantTime do
      unless used.contains c do
        errs := errs.push s!"counted constant-time list: stale entry {c} (no counted function or flat helper uses it; remove it)"
  -- Proof-only twins (issue #349): production runs the counted sources, never the definitions
  -- the proofs reason about. The compiled code names the call; the Core closure also shows a twin
  -- the compiler inlined into its caller. Only the entries into a twin are reported, not the calls
  -- among twins and their helpers (`whnfTm._f`, `whnfTm._lam_5`) that follow from them.
  let twinOf (c : Name) : Option Name := proofOnlyTwins.find? (·.isPrefixOf c)
  for r in production do
    if let some t := twinOf r then
      errs := errs.push s!"proof-only twin {t} reached from production: {r} is a production root"
  let prodIr := irReach (auditedIrDecls env selected) production
  for d in prodIr do
    if (twinOf d.name).isSome then continue
    if let .fdecl (body := b) .. := d then
      for c in (irCallees b).eraseDups do
        if let some t := twinOf c then
          errs := errs.push s!"proof-only twin {t} reached from production: compiled {d.name} calls {c} (call the Id run of its counted source)"
  let prodCl := costClosure env inScope production
  for n in prodCl do
    if (twinOf n).isSome then continue
    if let some ci := env.find? n then
      let used := ci.getUsedConstantsAsSet
      for t in proofOnlyTwins do
        if used.contains t then
          errs := errs.push s!"proof-only twin {t} reached from production: {n} uses it in its Core value or type"
  if !custom then
    for t in proofOnlyTwins do
      unless env.contains t do
        errs := errs.push s!"proofOnlyTwins: stale entry {t} (not in the environment; remove it)"
    for t in proofOnlyTwins.eraseDups do
      if (proofOnlyTwins.filter (· == t)).length > 1 then
        errs := errs.push s!"proofOnlyTwins: {t} is pinned more than once"
    for (t, _) in sharedTwinDefinitions do
      if proofOnlyTwins.contains t then
        errs := errs.push s!"sharedTwinDefinitions: {t} is also on proofOnlyTwins"
      unless prodCl.contains t do
        errs := errs.push s!"sharedTwinDefinitions: stale entry {t} (production no longer reaches it; move it to proofOnlyTwins)"
  let summary := s!"strict {strict.length} roots ({strictCl.length} constants, 0 forbidden; {strictIr.length} IR declarations, 0 pap, {apHits.foldl (· + ·.2) 0} pinned ap), " ++
    s!"kernel {kernel.length} roots ({kernelCl.length} constants, {kernelHits.length} pinned well-founded), " ++
    s!"ratchets [{", ".intercalate ratchetSummary.toList}] pinned, " ++
    s!"counted {counted.length} functions ({countedLeaves} callees checked), " ++
    s!"production {production.length} roots ({prodCl.length} constants, {prodIr.length} IR declarations, 0 of {proofOnlyTwins.length} proof-only twins reached)"
  return (errs, summary)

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

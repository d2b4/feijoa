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
   - **Counted functions** (issue #124, ADR-22): every `MonadTick` source in scope (found by its
     instance binder; at least one must exist) may reach only counted functions, flat helpers and
     the `Init` constants on `countedConstantTime`, and no `MonadTick` instance. A flat helper does
     not recurse and meets the same conditions. The list is pinned: a stale entry fails. See
     "Counted functions" below for what the check reads and what it cannot see.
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

/-- Hot substitution and name-comparison roots that must stay free of every forbidden constant
    and of closure allocation in compiled IR. -/
def strictCostRoots : List Name := [
  `Feijoa.Syntax.Tm.shiftDT, `Feijoa.Syntax.Ty.shiftDT,
  `Feijoa.Syntax.Tm.tsubstFastAt, `Feijoa.Syntax.Ty.tsubstFastAt,
  `Feijoa.Syntax.FastTSub.applyVar, `Feijoa.Syntax.Ctx.lookupFast,
  `Feijoa.Syntax.Tm.dsubstFastAt, `Feijoa.Syntax.Ty.dsubstFastAt, `Feijoa.Syntax.Ctx.dsubstFast,
  `Feijoa.Frontend.nameEq, `Feijoa.Frontend.modNameEq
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
    for the ratchets below (a new one fails, a stale entry fails): the compiler-generated helpers of
    `cofDownAt` and `tyDownAt` in `Kernel/Eval/Base.lean`, which the `Conv` and `Whnf` ratchets
    also pin. -/
def kernelWfAllow : List String := [
  "_private.Feijoa.Kernel.Eval.Base.0.Feijoa.Kernel.cofDownAt._unary",
  "_private.Feijoa.Kernel.Eval.Base.0.Feijoa.Kernel.tyDownAt._mutual"
]

/-- A closure whose uses of forbidden constants are pinned and may only shrink. -/
structure CostRatchet where
  label : String
  roots : List Name
  /-- Each constant in the closure that uses a forbidden constant, with the forbidden constants it
      uses (issue #120). Names as `Name.toString` prints them, so private names
      (`_private.….0.…`) fit. -/
  allow : List (String × List String)

/-- The forbidden-constant uses known on `main` when the audit was added (issue #100):
    - the `Fin.cases` entries are substitution helpers that the HIT and cubical reducts still call
      from `Whnf`/`Conv` instead of `FastSubst`;
    - the `decide` entries are boxed comparisons;
    - `cofDownAt` and `tyDownAt` in `Kernel/Eval/Base.lean` recurse well-foundedly.
    Each entry lists the forbidden constants that constant references. Removing a use means
    removing it there, and the entry once its list is empty. -/
def costRatchets : List CostRatchet := [
  { label := "Conv"
    roots := [`Feijoa.Kernel.convTy, `Feijoa.Kernel.convTm, `Feijoa.Kernel.convNeut]
    allow := [
      ("Feijoa.Rules.branchOk", ["Decidable.decide"]),
      ("Feijoa.Kernel.convNatLit", ["Decidable.decide"]),
      ("Feijoa.Kernel.convNeutStep", ["Decidable.decide"]),
      ("Feijoa.Kernel.sameFastHead._f", ["Decidable.decide"]),
      ("Feijoa.Syntax.Lvl.leDec", ["Decidable.decide"]),
      ("Feijoa.Syntax.DSub.lift", ["Fin.cases"]),
      ("Feijoa.Syntax.DSub.single", ["Fin.cases"]),
      ("Feijoa.Syntax.DSub.swap01", ["Fin.cases"]),
      ("Feijoa.Syntax.DSub.wk1", ["Fin.cases"]),
      ("Feijoa.Syntax.Dim.down0", ["Fin.cases"]),
      ("Feijoa.Syntax.Dim.isVar0", ["Fin.cases"]),
      ("Feijoa.Syntax.TRen.lift", ["Fin.cases"]),
      ("Feijoa.Syntax.TRen.quotEqL", ["Fin.cases"]),
      ("Feijoa.Syntax.TRen.quotEqR", ["Fin.cases"]),
      ("Feijoa.Syntax.TRen.quotSetX", ["Fin.cases"]),
      ("Feijoa.Syntax.TRen.quotSetY", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.lift", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.pair2", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.quotEqSub", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.quotSetP", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.quotSetQ", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.quotTruncSub", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.replace0", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.single", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.truncSquash", ["Fin.cases"]),
      ("_private.Feijoa.Kernel.Eval.Base.0.Feijoa.Kernel.dimDownAt._f", ["Fin.cases"]),
      ("_private.Feijoa.Kernel.Eval.Base.0.Feijoa.Kernel.cofDownAt._unary", ["WellFounded.Nat.fix"]),
      ("_private.Feijoa.Kernel.Eval.Base.0.Feijoa.Kernel.tyDownAt._mutual", ["WellFounded.Nat.fix"])
    ] },
  { label := "Whnf"
    roots := [`Feijoa.Kernel.whnfTm, `Feijoa.Kernel.whnfTy]
    allow := [
      ("Feijoa.Rules.branchOk", ["Decidable.decide"]),
      ("Feijoa.Syntax.DSub.lift", ["Fin.cases"]),
      ("Feijoa.Syntax.DSub.single", ["Fin.cases"]),
      ("Feijoa.Syntax.DSub.swap01", ["Fin.cases"]),
      ("Feijoa.Syntax.DSub.wk1", ["Fin.cases"]),
      ("Feijoa.Syntax.Dim.down0", ["Fin.cases"]),
      ("Feijoa.Syntax.Dim.isVar0", ["Fin.cases"]),
      ("Feijoa.Syntax.TRen.lift", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.lift", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.pair2", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.replace0", ["Fin.cases"]),
      ("Feijoa.Syntax.TSub.single", ["Fin.cases"]),
      ("_private.Feijoa.Kernel.Eval.Base.0.Feijoa.Kernel.dimDownAt._f", ["Fin.cases"]),
      ("_private.Feijoa.Kernel.Eval.Base.0.Feijoa.Kernel.cofDownAt._unary", ["WellFounded.Nat.fix"]),
      ("_private.Feijoa.Kernel.Eval.Base.0.Feijoa.Kernel.tyDownAt._mutual", ["WellFounded.Nat.fix"])
    ] },
  { label := "ValidateApp"
    roots := [`Feijoa.Frontend.V2.checkV2AppSpine]
    allow := [
      ("Feijoa.Frontend.V2.lvlsMatch", ["Decidable.decide"]),
      ("Feijoa.Frontend.V2.recLvlsMatch", ["Decidable.decide"])
    ] }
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

/-- The IR declarations compiled in the modules `selected` accepts, by name. -/
def auditedIrDecls (env : Environment) (selected : Name → Bool) : Std.HashMap Name IR.Decl := Id.run do
  let mut m : Std.HashMap Name IR.Decl := {}
  for h : i in [0:env.header.moduleNames.size] do
    if selected env.header.moduleNames[i] then
      for d in IR.declMapExt.getModuleEntries env i do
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

A counted function is a `MonadTick` source: its type has an instance binder of class
`Feijoa.MonadTick`. Its `_cost` theorems count only its own ticks, so what it calls must be counted
too or take constant time. The audit reads the generic source's Core value through the compiler's
auxiliaries (`_f`, matchers), skipping `casesOn`, `noConfusion` and casts, and checks each constant
it reaches:
- another counted function, or `MonadTick.tick`: allowed;
- a `MonadTick` instance: rejected, since `Id.run (g x)` runs the counted `g` and drops its ticks;
- a constant of the audited modules: it must be flat;
- any other constant (`Init`, `Std`): it must be on `countedConstantTime`.

A flat helper is a definition that does not recurse (no recursor, `brecOn`, `below` or
well-founded helper in its reach) and is not opaque. Its reach contains no counted function and no
`MonadTick` instance, its audited constants are flat in turn, and its other constants are on
`countedConstantTime`. The audit does not check where ticks are placed, and it does not see a
function passed as an argument. -/

/-- `Init` constants that a counted function or a flat helper may use, each constant-time by
    inspection: `Nat` arithmetic and comparison (constant in the cost model, as in issue #100),
    the `Monad` plumbing that `do` notation produces, `Fin.val` and `dite`. The list is pinned: in
    the default run an entry no counted function reaches fails, so it can only shrink unless a
    reviewed change adds to it. -/
def countedConstantTime : List Name := [
  ``Applicative.toPure, ``Bind.bind, ``Fin.val, ``HAdd.hAdd, ``LE.le, ``LT.lt,
  ``Monad.toApplicative, ``Monad.toBind, ``Nat.decLe, ``Nat.decLt, ``Not, ``OfNat.ofNat,
  ``Pure.pure, ``Unit, ``Unit.unit, ``dite, ``instAddNat, ``instHAdd, ``instLENat, ``instLTNat,
  ``instOfNatNat]

private def monadTickClass : Name := `Feijoa.MonadTick
private def monadTickTick : Name := `Feijoa.MonadTick.tick

/-- Whether a type has an instance binder of class `Feijoa.MonadTick`. -/
partial def hasMonadTickBinder : Expr → Bool
  | .forallE _ d b bi =>
      (bi.isInstImplicit && d.getAppFn.isConstOf monadTickClass) || hasMonadTickBinder b
  | .mdata _ e => hasMonadTickBinder e
  | _ => false

/-- Whether a type, after its binders, is a `MonadTick` instance. -/
partial def isMonadTickInstanceType : Expr → Bool
  | .forallE _ _ b _ => isMonadTickInstanceType b
  | .mdata _ e => isMonadTickInstanceType e
  | e => e.getAppFn.isConstOf monadTickClass

/-- Whether `n` is a compiler auxiliary that the counted audit reads through: a matcher or a
    structural-recursion body (`_f`). -/
def isCountedAux (env : Environment) (n : Name) : Bool :=
  Lean.Meta.isMatcherCore env n ||
    match n with
    | .str _ s => s == "_f" || s.startsWith "match_"
    | _ => false

/-- Constants that take constant time and are not followed: `casesOn` and `noConfusion` (one case
    split, though their values are built from the recursor) and the casts `Eq.ndrec`, `Eq.mpr`,
    `Eq.mp`. -/
def isCountedSkip (env : Environment) (n : Name) : Bool :=
  isCasesOnRecursor env n || isNoConfusion env n || n == ``Eq.ndrec || n == ``Eq.mpr || n == ``Eq.mp

/-- Whether `n` is recursion: a recursor, a `brecOn`/`binductionOn`/`below`/`recOn` helper (with the
    `go` helper `brecOn` compiles to), a well-founded combinator or helper (`_unary`, `_mutual`). -/
def isRecursionConst (env : Environment) (n : Name) : Bool :=
  (match env.find? n with | some (.recInfo _) => true | _ => false) ||
  wellFoundedConsts.contains n ||
  match n with
  | .str p s =>
      ["brecOn", "binductionOn", "below", "recOn", "_unary", "_mutual"].contains s ||
      (s == "go" && match p with | .str _ "brecOn" => true | _ => false)
  | _ => false

/-- A counted function: a definition with a `MonadTick` instance binder, other than
    `MonadTick.tick` and the compiler's copies (`_sunfold`, `_unsafe_rec`, `_f`, matchers). -/
def isCountedFn (env : Environment) (n : Name) : Bool :=
  n != monadTickTick && !isCountedAux env n &&
  (match n with | .str _ s => !s.startsWith "_" | _ => true) &&
  match env.find? n with
  | some (.defnInfo d) => hasMonadTickBinder d.type
  | _ => false

/-- Whether `n` is a `MonadTick` instance (a definition whose type is one). -/
def isMonadTickInstance (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo d) => isMonadTickInstanceType d.type
  | _ => false

/-- What `root`'s Core value reaches through `isCountedAux` auxiliaries: the definitions it uses
    (`leaves`), the recursion it uses (`recursion`) and its opaque constants (`opaques`). Proofs,
    constructors and types are skipped. -/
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
        let some ci := env.find? n | continue
        for u in ci.getUsedConstantsAsSet do
          if u == n || u == root || isCountedSkip env u then continue
          if isRecursionConst env u then recursion := recursion.insert u
          else if isCountedAux env u then stack := u :: stack
          else match env.find? u with
            | some (.defnInfo _) => leaves := leaves.insert u
            | some (.opaqueInfo _) => opaques := opaques.insert u
            | _ => pure ()
  let sorted (s : NameSet) := s.toList.mergeSort (·.toString < ·.toString)
  return (sorted leaves, sorted recursion, sorted opaques)

/-- Why `c` is not a flat helper, or `none` when it is. `visiting` guards against cycles. -/
partial def flatReason (env : Environment) (inScope : Name → Bool) (visiting : List Name)
    (c : Name) : Option String :=
  if visiting.contains c then some s!"{c} is recursive" else
  match env.find? c with
  | some (.opaqueInfo _) => some s!"{c} is opaque"
  | some (.defnInfo _) =>
      let (leaves, recursion, opaques) := countedReach env c
      if let r :: _ := recursion then some s!"{c} recurses ({r})" else
      if let o :: _ := opaques then some s!"{c} uses the opaque {o}" else
      leaves.findSome? fun l =>
        if l == monadTickTick || isCountedFn env l then some s!"{c} runs the counted function {l}"
        else if isMonadTickInstance env l then some s!"{c} uses the MonadTick instance {l}"
        else if inScope l then (flatReason env inScope (c :: visiting) l).map (s!"{c} calls {l}; " ++ ·)
        else if countedConstantTime.contains l then none
        else some s!"{c} uses {l}, which is not on the counted constant-time list"
  | _ => none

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
      s!"unknown or incomplete argument: {arg}\nusage: feijoa-audit [--module M ...] [--prefix P ...] [--replay] [--cost-only] [--strict-root N ... [--strict-ir-allow N=COUNT ...]] [--kernel-root N ... [--kernel-wf-allow N ...]] [--ratchet-root N ... [--ratchet-allow N=CONST[,CONST...] ...]] [--counted-root N ...]"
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
    c.strictRoots.isEmpty && c.kernelRoots.isEmpty && c.ratchetRoots.isEmpty && c.countedRoots.isEmpty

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
    else env.constants.map₁.toList.filterMap fun (n, _) =>
      if inScope n && isCountedFn env n then some n else none
  if !custom && counted.isEmpty then
    errs := errs.push "counted functions: none found in scope (expected the MonadTick sources)"
  let mut countedUsed : NameSet := {}
  let mut countedLeaves := 0
  for f in counted do
    unless env.contains f do
      errs := errs.push s!"cost root {f} is not in the environment"
      continue
    unless isCountedFn env f do
      errs := errs.push s!"counted root {f} has no MonadTick instance binder"
    let (leaves, _, opaques) := countedReach env f
    countedLeaves := countedLeaves + leaves.length
    for o in opaques do
      errs := errs.push s!"{o} in counted function {f} is opaque"
    for l in leaves do
      if l == monadTickTick || isCountedFn env l then continue
      if isMonadTickInstance env l then
        errs := errs.push s!"{l} in counted function {f} runs a counted function at a fixed monad, dropping its ticks"
      else if inScope l then
        if let some why := flatReason env inScope [f] l then
          errs := errs.push s!"{l} in counted function {f} is neither counted nor flat: {why}"
      else if countedConstantTime.contains l then
        countedUsed := countedUsed.insert l
      else
        errs := errs.push s!"{l} in counted function {f} is not on the counted constant-time list"
  if !custom then
    for c in countedConstantTime do
      unless countedUsed.contains c do
        errs := errs.push s!"counted constant-time list: stale entry {c} (no counted function uses it; remove it)"
  let summary := s!"strict {strict.length} roots ({strictCl.length} constants, 0 forbidden; {strictIr.length} IR declarations, 0 pap, {apHits.foldl (· + ·.2) 0} pinned ap), " ++
    s!"kernel {kernel.length} roots ({kernelCl.length} constants, {kernelHits.length} pinned well-founded), " ++
    s!"ratchets [{", ".intercalate ratchetSummary.toList}] pinned, " ++
    s!"counted {counted.length} functions ({countedLeaves} callees checked)"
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
    for d in IR.declMapExt.getModuleEntries env i do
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

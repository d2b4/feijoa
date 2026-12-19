import Feijoa.Syntax.Tick

/-!
# Planted violations for the `feijoa-audit` cost checks (issue #100)

`scripts/test-verify-gates.sh` runs `feijoa-audit --cost-only` on these definitions and checks that
each one is rejected for its stated reason, and that `cleanRoot` passes. `FeijoaTests.lean` imports
this module only so that `lake test` builds it; no test uses these definitions.
-/

namespace FeijoaTests.AuditFixtures

/-- References `Fin.cases` in its compiled Core value. -/
def finCasesHit (i : Fin 2) : Nat :=
  Fin.cases (motive := fun _ => Nat) 0 (fun _ => 1) i

/-- References `Decidable.decide` in its compiled Core value. -/
def decideHit (n : Nat) : Bool :=
  decide (n = 3)

/-- References `Fin.induction` in its compiled Core value. -/
def finInductionHit (i : Fin 3) : Nat :=
  Fin.induction (motive := fun _ => Nat) 0 (fun _ k => k + 1) i

/-- References `Fin.inductionOn`, an `Init` wrapper of `Fin.induction`. -/
def finInductionOnHit (i : Fin 3) : Nat :=
  Fin.inductionOn i (motive := fun _ => Nat) 0 (fun _ k => k + 1)

/-- References `Fin.lastCases`, an `Init` wrapper built on `Fin.reverseInduction`. -/
def finLastCasesHit (i : Fin 3) : Nat :=
  Fin.lastCases (motive := fun _ => Nat) 7 (fun _ => 1) i

/-- References `Fin.reverseInduction`. -/
def finReverseInductionHit (i : Fin 3) : Nat :=
  Fin.reverseInduction (motive := fun _ => Nat) 7 (fun _ k => k + 1) i

/-- References `Fin.succRec`. -/
def finSuccRecHit (i : Fin 3) : Nat :=
  Fin.succRec (motive := fun _ _ => Nat) (fun _ => 0) (fun _ _ k => k + 1) i

/-- References `Fin.succRecOn`. -/
def finSuccRecOnHit (i : Fin 3) : Nat :=
  Fin.succRecOn i (motive := fun _ _ => Nat) (fun _ => 0) (fun _ _ k => k + 1)

/-- References `Fin.addCases`. -/
def finAddCasesHit (i : Fin (2 + 1)) : Nat :=
  Fin.addCases (motive := fun _ => Nat) (fun _ => 0) (fun _ => 1) i

/-- A type with only `DecidableEq`, so `==` on it goes through `instBEqOfDecidableEq` (`decide`). -/
inductive Color where
  | red
  | blue
  deriving DecidableEq

/-- Compares with `==` through `instBEqOfDecidableEq`. -/
def beqViaDecideHit (a b : Color) : Bool :=
  a == b

/-- Well-founded recursion on a `Nat` measure: the Core value goes through `WellFounded.Nat.fix`. -/
def wfHit (n : Nat) : Nat :=
  if h : n = 0 then 0 else wfHit (n / 2)
termination_by n
decreasing_by omega

/-- Two varying arguments: the recursion moves to the compiler-generated `wfTwoArgs._unary`, and
    `wfTwoArgs` itself only calls it. -/
def wfTwoArgs (n m : Nat) : Nat :=
  if h : n = 0 then m else wfTwoArgs (n / 2) (m + 1)
termination_by n
decreasing_by omega

mutual
/-- Mutual well-founded recursion: both definitions call the block's `._mutual` helper. -/
def wfEven (n : Nat) : Bool :=
  if h : n = 0 then true else wfOdd (n - 1)
termination_by n
decreasing_by omega

/-- The second definition of the mutual block. -/
def wfOdd (n : Nat) : Bool :=
  if h : n = 0 then false else wfEven (n - 1)
termination_by n
decreasing_by omega
end

/-- A lexicographic measure: the recursion moves to `wfLex._unary`, whose Core value goes through
    `WellFounded.fix`, not `WellFounded.Nat.fix`. -/
def wfLex (n m : Nat) : Nat :=
  if h : n = 0 then m else if h' : m = 0 then wfLex (n - 1) n else wfLex n (m - 1)
termination_by (n, m)

/-- Calls `wfHit`, so it does not recurse itself but its closure does. -/
def viaWf (n : Nat) : Nat :=
  wfHit n + 1

/-- Calls `viaWf`, two calls away from the recursion in `wfHit`. -/
def viaViaWf (n : Nat) : Nat :=
  viaWf n + 1

/-- An unused implicit argument: the compiler moves the body, with its closure call, into
    `apHitRedArg._redArg` and leaves `apHitRedArg` a thin wrapper. -/
def apHitRedArg {k : Nat} (f : Fin k → Nat) (i : Fin k) : Nat :=
  f i + f i

/-- Applies a function argument, which the compiled IR represents as an `ap` node (a call
    through a closure). -/
def apHit (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

/-- Returns `Nat.add n` inside an `Option`, which the compiled IR builds as a closure (`pap`). -/
def papHit (n : Nat) : Option (Nat → Nat) :=
  some (Nat.add n)

/-- One call through `f` (`ap`) and one closure built from its result (`pap`), so pinning its
    `ap` count does not cover the `pap`. -/
def papApHit (f : Nat → Nat) (n : Nat) : Option (Nat → Nat) :=
  some (Nat.add (f n))

/-- References both `Fin.cases` and `Decidable.decide`, so a pin naming only one of them is
    wrong. -/
def twoHit (i : Fin 2) : Nat :=
  if decide (i.val = 1) then 7 else Fin.cases (motive := fun _ => Nat) 0 (fun _ => 1) i

/-- Calls `twoHit`, so it is clean itself but its closure is not. -/
def viaTwoHit (i : Fin 2) : Nat :=
  twoHit i + 1

/-- Calls `finCasesHit`, so it is clean itself but its closure is not. -/
def viaFinCases (i : Fin 2) : Nat :=
  finCasesHit i + 1

/-- No forbidden constant and no partial application, here or below. -/
def cleanRoot (x : Nat) : Nat :=
  x + 1

/-! ### Counted functions (issue #124)

A counted function is written over any monad with `Feijoa.MonadTick`. It may call counted functions
and flat helpers: non-recursive definitions that use only constant-time `Init` constants. -/

open Feijoa in
/-- Counted, recursive in itself, one tick per step: passes. -/
def countedClean {m : Type → Type} [Monad m] [MonadTick m] : Nat → m Nat
  | 0 => pure 0
  | n + 1 => do
      MonadTick.tick
      let r ← countedClean n
      pure (r + 1)

/-- Non-recursive and uses only `Nat` addition: a flat helper. -/
def flatHelper (n : Nat) : Nat := n + 1

open Feijoa in
/-- Counted, calls another counted function and a flat helper: passes. -/
def countedCallsFlat {m : Type → Type} [Monad m] [MonadTick m] (n : Nat) : m Nat := do
  MonadTick.tick
  let r ← countedClean n
  pure (flatHelper r)

/-- Recursive and uncounted, so linear in `n` at no cost in the model. -/
def linearHelper : Nat → Nat
  | 0 => 0
  | n + 1 => linearHelper n + 1

open Feijoa in
/-- Counted, but calls the recursive `linearHelper`. -/
def countedCallsLinear {m : Type → Type} [Monad m] [MonadTick m] (n : Nat) : m Nat := do
  MonadTick.tick
  pure (linearHelper n)

/-- Not recursive itself, but calls `linearHelper`. -/
def viaLinear (n : Nat) : Nat := linearHelper n + 1

open Feijoa in
/-- Counted, and the recursion is two calls away. -/
def countedCallsViaLinear {m : Type → Type} [Monad m] [MonadTick m] (n : Nat) : m Nat := do
  MonadTick.tick
  pure (viaLinear n)

/-- The `Id` wrapper of a counted function, as `Ty.shiftDT` is of `Ty.shiftDTM`: it has no
    recursion of its own, but runs a counted function and drops its ticks. -/
def idWrapper (n : Nat) : Nat := Id.run (countedClean n)

open Feijoa in
/-- Counted, but calls an `Id` wrapper of a counted function. -/
def countedCallsIdWrapper {m : Type → Type} [Monad m] [MonadTick m] (n : Nat) : m Nat := do
  MonadTick.tick
  pure (idWrapper n)

open Feijoa in
/-- Counted, but runs a counted function at `Id` inline, dropping its ticks. -/
def countedInlineId {m : Type → Type} [Monad m] [MonadTick m] (n : Nat) : m Nat := do
  MonadTick.tick
  pure (Id.run (countedClean n))

open Feijoa in
/-- Counted, but calls `List.length`, which is linear and not on the constant-time list. -/
def countedCallsInit {m : Type → Type} [Monad m] [MonadTick m] (xs : List Nat) : m Nat := do
  MonadTick.tick
  pure xs.length

open Feijoa in
/-- Counted with well-founded recursion on two arguments, so its body moves to `_unary`; it calls
    the recursive `linearHelper` there. -/
def countedWf {m : Type → Type} [Monad m] [MonadTick m] (n k : Nat) : m Nat := do
  MonadTick.tick
  if h : n = 0 then pure (linearHelper k)
  else countedWf (n - 1) (k + 1)
termination_by n
decreasing_by omega

open Feijoa in
/-- Counted, but runs `countedClean` with an anonymous `MonadTick` instance, dropping its ticks. -/
def countedAnonInstance {m : Type → Type} [Monad m] [MonadTick m] (n : Nat) : m Nat := do
  MonadTick.tick
  pure (Id.run (@countedClean Id _ ⟨pure ()⟩ n))

open Feijoa in
/-- Counted, but recurses with the recursor `Nat.rec` used directly. -/
def countedInlineRec {m : Type → Type} [Monad m] [MonadTick m] (n : Nat) : m Nat := do
  MonadTick.tick
  pure (Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r + 1) n)

/-- Not recursive in Feijoa terms, but calls `List.length`. -/
def lengthHelper (xs : List Nat) : Nat := xs.length + 1

open Feijoa in
/-- Counted, and the unlisted `Init` call is inside a helper. -/
def countedCallsLengthHelper {m : Type → Type} [Monad m] [MonadTick m] (xs : List Nat) : m Nat := do
  MonadTick.tick
  pure (lengthHelper xs)

open Feijoa in
/-- Counted, and indexes an `Array` with a bounds proof (`GetElem.getElem` through
    `Array.instGetElemNatLtSize`, both constant-time): passes. -/
def countedArrayIndex {m : Type → Type} [Monad m] [MonadTick m] (xs : Array Nat) (i : Nat)
    (h : i < xs.size) : m Nat := do
  MonadTick.tick
  pure (xs[i]'h + xs.size)

open Feijoa in
/-- Counted, and indexes a `List`: `GetElem.getElem` is allowed, but the `List` instance walks
    the list, so it is not. -/
def countedListIndex {m : Type → Type} [Monad m] [MonadTick m] (xs : List Nat) (i : Nat)
    (h : i < xs.length) : m Nat := do
  MonadTick.tick
  pure (xs[i]'h)

open Feijoa in
/-- Counted, and uses `arr[i]?`, which is not on the constant-time list. -/
def countedArrayGetOpt {m : Type → Type} [Monad m] [MonadTick m] (xs : Array Nat) (i : Nat) :
    m (Option Nat) := do
  MonadTick.tick
  pure xs[i]?

open Feijoa in
/-- Counted, and pushes onto an accumulator (`Array.push`), which left the constant-time list with
    the cofibration solver's counted sources (#364): fails. -/
def countedArrayPush {m : Type → Type} [Monad m] [MonadTick m] :
    List Nat → Nat → Array Nat → m (Array Nat)
  | [], _, acc => do MonadTick.tick; pure acc
  | u :: us, k, acc => do MonadTick.tick; countedArrayPush us (k + 1) (acc.push (u + k))

open Feijoa in
/-- Counted, and uses `Array.pop`, which is not on the constant-time list. -/
def countedArrayPop {m : Type → Type} [Monad m] [MonadTick m] (xs : Array Nat) :
    m (Array Nat) := do
  MonadTick.tick
  pure xs.pop

open Feijoa in
/-- Counted, and appends two arrays (`++`), which copies and is not on the constant-time list. -/
def countedArrayAppend {m : Type → Type} [Monad m] [MonadTick m] (xs ys : Array Nat) :
    m (Array Nat) := do
  MonadTick.tick
  pure (xs ++ ys)

open Feijoa in
/-- Counted, and uses the entries the cofibration solver's counted sources needed (`Prod.fst`,
    `Prod.snd`, `Subtype.val`, `Array.mkEmpty`, `Array.set` with a bounds proof), which left the
    constant-time list with them (#364): fails. -/
def countedSolverPrims {m : Type → Type} [Monad m] [MonadTick m] (p : Nat × Nat)
    (s : { xs : Array Nat // 0 < xs.size }) : m (Array Nat) := do
  MonadTick.tick
  let ys := (Array.mkEmpty (α := Nat) p.fst).push p.snd
  pure ((s.val.set 0 p.fst s.property).push ys.size)

open Feijoa in
/-- Counted, and writes through an array with all its slots filled (`Array.replicate`), which takes
    linear time and is not on the constant-time list. -/
def countedArrayReplicate {m : Type → Type} [Monad m] [MonadTick m] (n : Nat) :
    m (Array Nat) := do
  MonadTick.tick
  pure (Array.replicate n 0)

open Feijoa in
/-- Counted, and swaps two slots (`Array.swap`), which is not on the constant-time list. -/
def countedArraySwap {m : Type → Type} [Monad m] [MonadTick m] (xs : Array Nat)
    (h : 1 < xs.size) : m (Array Nat) := do
  MonadTick.tick
  pure (xs.swap 0 1 (by omega) h)

open Feijoa in
/-- Counted, and splits a list of pairs (`List.unzip`), which is linear and not on the
    constant-time list. -/
def countedUnzip {m : Type → Type} [Monad m] [MonadTick m] (ps : List (Nat × Nat)) :
    m (List Nat × List Nat) := do
  MonadTick.tick
  pure ps.unzip

/-- Five constructors so a two-arm match (`| .c0 => … | _ => …`) compiles through a
    compiler-generated `_sparseCasesOn` helper. -/
inductive SparseTag where
  | c0 | c1 | c2 | c3 | c4

open Feijoa in
/-- Counted with a sparse pattern match (`_sparseCasesOn`): passes. -/
def countedSparseClean {m : Type → Type} [Monad m] [MonadTick m] (t : SparseTag) : m Nat := do
  MonadTick.tick
  match t with
  | .c0 => pure 1
  | _ => pure 0

open Feijoa in
/-- Counted with a sparse pattern match whose catch-all branch calls `linearHelper`: must fail,
    verifying that skipping `_sparseCasesOn` does not hide calls inside sparse match arms. -/
def countedSparseCallsLinear {m : Type → Type} [Monad m] [MonadTick m]
    (t : SparseTag) (n : Nat) : m Nat := do
  MonadTick.tick
  match t with
  | .c0 => pure 0
  | _ => pure (linearHelper n)

mutual
/-- Mutual inductive so structural recursion on the second type (`MutB`) references `MutA.below_1` /
    `MutB.brecOn`. -/
inductive MutA where
  | leaf
  | fromB (b : MutB)

inductive MutB where
  | base
  | step (b : MutB) (a : MutA)
end

open Feijoa in
/-- Counted structural recursion on the second member of a mutual inductive (`below_1`): passes. -/
def countedMutualClean {m : Type → Type} [Monad m] [MonadTick m] : MutB → m Nat
  | .base => do MonadTick.tick; pure 0
  | .step b _ => do
      MonadTick.tick
      let r ← countedMutualClean b
      pure (r + 1)

open Feijoa in
/-- Counted structural recursion on a mutual inductive that calls `linearHelper`: must fail. -/
def countedMutualCallsLinear {m : Type → Type} [Monad m] [MonadTick m] : MutB → Nat → m Nat
  | .base, n => do MonadTick.tick; pure (linearHelper n)
  | .step b _, n => do
      MonadTick.tick
      countedMutualCallsLinear b n

/-! ### One definition per counted function (issue #357, ADR-22 rule (a))

A counted source `fM`'s production name `f` is its `Id` run. A second definition of the same
function, under the name `f` or bridged to the source by a theorem about `Id.run (fM …)`, fails. -/

open Feijoa in
/-- Counted, and its production name `wrapped` is its `Id` run: passes. -/
def wrappedM {m : Type → Type} [Monad m] [MonadTick m] : Nat → m Nat
  | 0 => pure 0
  | n + 1 => do
      MonadTick.tick
      let r ← wrappedM n
      pure (r + 1)

/-- `wrappedM` run in `Id`: the one definition production and proofs use. -/
def wrapped (n : Nat) : Nat := Id.run (wrappedM n)

/-- A declarative specification of `wrapped`, as `Tm.tsubst` is of `Tm.tsubstFast`. -/
def wrappedSpec (n : Nat) : Nat := n

/-- The specification is stated about the production name, so it is not a second definition. -/
theorem wrapped_eq_spec : (n : Nat) → wrapped n = wrappedSpec n
  | 0 => rfl
  | n + 1 => by
      have ih := wrapped_eq_spec n
      simp only [wrapped, wrappedSpec] at ih ⊢
      show Id.run (wrappedM n) + 1 = n + 1
      rw [ih]

open Feijoa in
/-- Counted, but its production name `twinName` is a second, pure definition: must fail. -/
def twinNameM {m : Type → Type} [Monad m] [MonadTick m] : Nat → m Nat
  | 0 => pure 0
  | n + 1 => do
      MonadTick.tick
      let r ← twinNameM n
      pure (r + 1)

/-- The same function as `twinNameM`, written again. -/
def twinName : Nat → Nat
  | 0 => 0
  | n + 1 => twinName n + 1

open Feijoa in
/-- Counted, with a reference twin under another name that a theorem bridges: must fail. -/
def twinBridgeM {m : Type → Type} [Monad m] [MonadTick m] : Nat → m Nat
  | 0 => pure 0
  | n + 1 => do
      MonadTick.tick
      let r ← twinBridgeM n
      pure (r + 1)

/-- The same function as `twinBridgeM`, written again for the proofs. -/
def twinBridgeRef : Nat → Nat
  | 0 => 0
  | n + 1 => twinBridgeRef n + 1

/-- The bridge that makes `twinBridgeRef` usable in place of `twinBridgeM`'s `Id` run. -/
theorem twinBridgeM_id : (n : Nat) → Id.run (twinBridgeM n) = twinBridgeRef n
  | 0 => rfl
  | n + 1 => by
      show Id.run (twinBridgeM n) + 1 = twinBridgeRef n + 1
      rw [twinBridgeM_id n]

open Feijoa in
/-- Counted, with a reference twin bridged the other way round: must fail. -/
def twinFlipM {m : Type → Type} [Monad m] [MonadTick m] : Nat → m Nat
  | 0 => pure 0
  | n + 1 => do
      MonadTick.tick
      let r ← twinFlipM n
      pure (r + 1)

/-- The same function as `twinFlipM`, written again for the proofs. -/
def twinFlipRef : Nat → Nat
  | 0 => 0
  | n + 1 => twinFlipRef n + 1

/-- The bridge, stated with the reference on the left. -/
theorem twinFlipRef_eq : (n : Nat) → twinFlipRef n = Id.run (twinFlipM n)
  | 0 => rfl
  | n + 1 => by
      show twinFlipRef n + 1 = Id.run (twinFlipM n) + 1
      rw [twinFlipRef_eq n]

/-! ### Call-by-value traps (issue #366)

`feijoa-audit --cbv-probe --cbv-root …` reads these. `scripts/test-verify-gates.sh` pins each
fixture's finding count in both modes, and checks that the default mode's gate (issue #388) rejects
each unpinned hit for its reason; the research-log entry of 2026-12-19 explains each row. -/

/-- `withLamExpected` before #249: the synthesis result `kNone` is taken by value. -/
def lamExpectedEager (expected : Option Nat) (kNone : Nat) (kSome : Nat → Nat) : Nat :=
  match expected with
  | none => kNone
  | some e => kSome e

/-- #249's shape: every level computes the `none` result and then discards it when an expected
    value is given, so `n` levels cost `2^n`. The waste is across a call (interprocedural). -/
def eagerParamHit : List Nat → Option Nat → Nat
  | [], _ => 0
  | x :: xs, expected =>
      lamExpectedEager expected (eagerParamHit xs none + x) (fun e => eagerParamHit xs (some e) + e)

/-- `withLamExpected` since #249: `kNone` is a thunk. -/
def lamExpectedThunk (expected : Option Nat) (kNone : Unit → Nat) (kSome : Nat → Nat) : Nat :=
  match expected with
  | none => kNone ()
  | some e => kSome e

/-- #249's fix: no call is made before it is needed. Clean. -/
def thunkParamClean : List Nat → Option Nat → Nat
  | [], _ => 0
  | x :: xs, expected =>
      lamExpectedThunk expected (fun () => thunkParamClean xs none + x)
        (fun e => thunkParamClean xs (some e) + e)

/-- Three tags, so a `match` has a branch that ignores a value the other two use. -/
inductive CbvTag where
  | keep
  | bump
  | stop

/-- A strict `let` the compiler cannot float into one branch, because two branches use it: the
    `stop` branch still pays for the recursive call. -/
def strictLetHit : List CbvTag → Nat
  | [] => 0
  | t :: ts =>
      let r := strictLetHit ts
      match t with
      | .keep => r
      | .bump => r + 1
      | .stop => 0

/-- A step function that recurses through its callback `go`, as `bidirStep` does through `recTm`,
    with the callback's result a strict `let` that the `stop` branch ignores. `noinline` stands for
    a step function too large to inline, as `bidirStep` is. -/
@[noinline] def strictLetStep (go : List CbvTag → Nat) : List CbvTag → Nat
  | [] => 0
  | t :: ts =>
      let r := go ts
      match t with
      | .keep => r
      | .bump => r + 1
      | .stop => 0

/-- Ties the knot as `bidir` does: passes itself to the step function, so `go` is a recursive
    callback and the strict `let` in `strictLetStep` is a recursive call. -/
def strictLetLoopHit : Nat → List CbvTag → Nat
  | 0, _ => 0
  | fuel + 1, ts => strictLetStep (strictLetLoopHit fuel) ts

/-- `strictLetStep` with a `Bool` parameter, so a partial application of it goes through the
    compiler's `strictLetBoxedStep._boxed` wrapper (#380 review). -/
@[noinline] def strictLetBoxedStep (go : List CbvTag → Nat) (flag : Bool) : List CbvTag → Nat
  | [] => 0
  | t :: ts =>
      let r := go ts
      match t with
      | .keep => r
      | .bump => if flag then r + 1 else r
      | .stop => 0

/-- Applies a function, so the step function below is passed partially applied. -/
@[noinline] def applyTo (f : List CbvTag → Nat) (ts : List CbvTag) : Nat := f ts

/-- Ties the knot through `pap strictLetBoxedStep._boxed`: the callback is recorded on the wrapper
    and must count for `strictLetBoxedStep` as well. -/
def strictLetBoxedLoopHit : Nat → Bool → List CbvTag → Nat
  | 0, _, _ => 0
  | fuel + 1, flag, ts => applyTo (strictLetBoxedStep (strictLetBoxedLoopHit fuel flag) flag) ts

/-- The same strict `let` through a callback that no caller in scope supplies, so the probe cannot
    tell it is recursive: reported only with `--cbv-all-closures`. -/
def strictLetOpenCallback (go : Nat → Nat) : List CbvTag → Nat
  | [] => 0
  | t :: ts =>
      let r := go ts.length
      match t with
      | .keep => r + strictLetOpenCallback go ts
      | .bump => r + 1
      | .stop => strictLetOpenCallback go ts

/-- `a || b` with `b` a strict `let`: the compiler floats `b` into the branch that needs it, so the
    compiled code is lazy. Clean. -/
def strictLetFloated (go : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs =>
      let a := go x
      let b := strictLetFloated go xs
      a || b

end FeijoaTests.AuditFixtures

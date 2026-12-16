import Feijoa.Kernel.Conv.Core

/-!
# Spike: `@[specialize]` through conversion's mutual fuel recursion (issue #124, row 3)

ADR-22's open question for `Kernel/Conv`: does Lean `4.36.0` specialize a `MonadTick` source
whose mutual structural recursion (`convTyWith`/`convTmWith`/`convNeutWith`) passes six recursive
callbacks (`tryFast` and `NoFast`) to step functions, so that the `Id` instance compiles with
`0` `pap`/`ap` closures? This file copies that shape with representative cases (Π/Σ/`El`
congruence, the `t = u` short circuit, Π/Σ η, `sameFastHead` + `NoFast` fallback, and the
`var`/`app`/`fst` neutral cases) and is compiled on its own with
`lake env lean Feijoa/Experiments/ConvTickProbe.lean`; the `trace.compiler.ir.result` output is
counted for `pap`/`ap`. Never imported by `Feijoa.lean` or `Main.lean`.
-/

namespace Feijoa.Experiments.ConvTickProbe

open Feijoa Feijoa.Syntax Feijoa.Kernel

abbrev TyFn (m : Type → Type) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Ty d n → m (CheckOutcome Bool)
abbrev TmFn (m : Type → Type) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → Ty d n → m (CheckOutcome Bool)
abbrev NeutFn (m : Type → Type) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → m (CheckOutcome (Option (Ty d n)))

@[specialize] def bindM {m : Type → Type} [Monad m] {α β : Type} (x : m (CheckOutcome α))
    (f : α → m (CheckOutcome β)) : m (CheckOutcome β) := do
  match ← x with
  | .ok a => f a
  | .error e => pure (.error e)
  | .outOfFuel s => pure (.outOfFuel s)

@[specialize] def convAndM {m : Type → Type} [Monad m] (a : m (CheckOutcome Bool))
    (b : Unit → m (CheckOutcome Bool)) : m (CheckOutcome Bool) :=
  bindM a fun ok => if ok then b () else pure (.ok false)

@[specialize] def convNeutBoolM {m : Type → Type} [Monad m] (cneut : NeutFn m) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : m (CheckOutcome Bool) :=
  bindM (cneut Φ Γ t u) fun
    | some _ => pure (.ok true)
    | none => pure (.ok false)

@[specialize] def convTyStepM {m : Type → Type} [Monad m] (fuel : Nat) (S : Sig)
    (cty : TyFn m) (ctm : TmFn m) (cneut : NeutFn m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : m (CheckOutcome Bool) :=
  if A = B then pure (.ok true) else
  bindM (pure (whnfTy fuel S Φ Γ A)) fun A' =>
    bindM (pure (whnfTy fuel S Φ Γ B)) fun B' =>
      match A', B' with
      | .pi A1 B1, .pi A2 B2 => convAndM (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
      | .sigma A1 B1, .sigma A2 B2 => convAndM (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
      | .pathP A1 a0 b0, .pathP A2 a1 b1 =>
          convAndM (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            convAndM (ctm Φ Γ a0 a1 (A1.dsubst1Fast .zero)) fun _ =>
              ctm Φ Γ b0 b1 (A1.dsubst1Fast .one)
      | .el a1, .el a2 => convNeutBoolM cneut Φ Γ a1 a2
      | _, _ => pure (.ok false)

@[specialize] def convTmStepM {m : Type → Type} [Monad m] (tryFast : Bool) (fuel : Nat) (S : Sig)
    (ctm ctmNoFast : TmFn m) (cneut cneutNoFast : NeutFn m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) :=
  if t = u then pure (.ok true)
  else if tryFast && sameFastHead t u then
    bindM (convNeutBoolM cneut Φ Γ t u) fun okFast =>
      if okFast then pure (.ok true) else convNeutBoolM cneutNoFast Φ Γ t u
  else
    bindM (pure (whnfTy fuel S Φ Γ A)) fun A' =>
      match A' with
      | .unit => pure (.ok true)
      | .pi Dom Cod =>
          ctm Φ (.snoc Γ Dom) (.app t.tshiftFast (.var 0)) (.app u.tshiftFast (.var 0)) Cod
      | .sigma Dom Cod =>
          convAndM (ctm Φ Γ (.fst t) (.fst u) Dom) fun _ =>
            ctmNoFast Φ Γ (.snd t) (.snd u) (Cod.tsubst1Fast (.fst t))
      | _ => convNeutBoolM cneut Φ Γ t u

@[specialize] def convNeutStepM {m : Type → Type} [Monad m] (fuel : Nat) (S : Sig)
    (ctm : TmFn m) (cneut : NeutFn m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : m (CheckOutcome (Option (Ty d n))) :=
  match t, u with
  | .var x, .var y => pure (if x = y then .ok (some (Γ.lookupFast x)) else .ok none)
  | .app f1 u1, .app f2 u2 =>
      bindM (cneut Φ Γ f1 f2) fun
        | some Tf =>
            bindM (pure (whnfTy fuel S Φ Γ Tf)) fun
              | .pi Dom Cod =>
                  bindM (ctm Φ Γ u1 u2 Dom) fun ok =>
                    pure (if ok then .ok (some (Cod.tsubst1Fast u1)) else .ok none)
              | _ => pure (.ok none)
        | none => pure (.ok none)
  | .fst p1, .fst p2 =>
      bindM (cneut Φ Γ p1 p2) fun
        | some Tp =>
            bindM (pure (whnfTy fuel S Φ Γ Tp)) fun
              | .sigma Dom _ => pure (.ok (some Dom))
              | _ => pure (.ok none)
        | none => pure (.ok none)
  | _, _ => pure (.ok none)

mutual
  @[specialize] def convTyWithM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
      (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
      m (CheckOutcome Bool) := do
    MonadTick.tick
    match fuel with
    | 0 => pure (.outOfFuel .conv)
    | fuel + 1 =>
        convTyStepM fuel S (convTyWithM tryFast fuel S) (convTmWithM tryFast fuel S)
          (convNeutWithM tryFast fuel S) Φ Γ A B
  termination_by structural fuel

  @[specialize] def convTmWithM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
      (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
      m (CheckOutcome Bool) := do
    MonadTick.tick
    match fuel with
    | 0 => pure (.outOfFuel .conv)
    | fuel + 1 =>
        convTmStepM tryFast fuel S (convTmWithM tryFast fuel S) (convTmWithM false fuel S)
          (convNeutWithM tryFast fuel S) (convNeutWithM false fuel S) Φ Γ t u A
  termination_by structural fuel

  @[specialize] def convNeutWithM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
      (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
      m (CheckOutcome (Option (Ty d n))) := do
    MonadTick.tick
    match fuel with
    | 0 => pure (.outOfFuel .conv)
    | fuel + 1 =>
        convNeutStepM fuel S (convTmWithM tryFast fuel S) (convNeutWithM tryFast fuel S) Φ Γ t u
  termination_by structural fuel
end

set_option trace.compiler.ir.result true in
/-- The production instance, as `Kernel/Conv` would call it. -/
def convTmProd (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  Id.run (convTmWithM (m := Id) true fuel S Φ Γ t u A)

set_option trace.compiler.ir.result true in
/-- The type-side production instance (reaches `cty`, `ctm` and `cneut` through `convTyStepM`). -/
def convTyProd (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A B : Ty d n) : CheckOutcome Bool :=
  Id.run (convTyWithM (m := Id) true fuel S Φ Γ A B)

end Feijoa.Experiments.ConvTickProbe

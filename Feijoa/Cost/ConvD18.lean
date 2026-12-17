import Feijoa.Cost.Tick
import Feijoa.Kernel.Conv.Source

/-!
# Conversion's count on the D18 family at fixed sizes (`Feijoa.Cost.ConvD18`, issue #342)

Before issue #3 was fixed, rejecting `wrap^k zero ≡ wrap^k (succ zero) : Nat`, with
`wrap x := succ x` transparent, took time exponential in `k` (issue #342). A count `c` that at least
doubles per level, `c (k + 1) ≥ 2 * c k`, reaches `19 * 2 ^ k` from the count `c 0 = 19` of the
pair at `k = 0` (`convTmWithM_d18_0`).

The theorems below have the kernel evaluate `convTmWithM true` in `Cost` on this pair at `k = 3`,
`6` and `12`, with the CLI's default fuel `1024`, and state the answer and the exact count. Each
doubling of `k` multiplies the count by less than `5`; a doubling recurrence would multiply it by
`2 ^ k` (by `8` from `3` to `6`, by `64` from `6` to `12`), and at `k = 12` it would exceed
`19 * 2 ^ 12 = 77,824`, seven times the count proved here.

These are counts at three sizes, not a bound for every `k`: issue #342 asked for that theorem
with a stop rule (about 300 lines, no production change), and it did not fit. Its value needs the
value of `whnfTmM` run in `Cost`, which #327 left unproved, and its count needs counts for
`stripLazyHeadM`, `sameFastHeadM`, `unfoldConstHeadOnceM`, `convNeutStepM` and
`convTmCanonCoreM` on this family, none of which has one
(`docs/research-log/2026-12-17-conversion-cost-theorems.md`).

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

/-- The signature of the D18 family: declaration `0` is the transparent
    `wrap : Nat → Nat := fun x => succ x`. -/
def d18Sig : Sig :=
  Sig.nil.snoc { ty := .pi .nat .nat, kind := .defDecl (.lam .nat (.succ (.var 0))) }

/-- `d18Wrap k t` is `wrap` applied `k` times to `t`, with `wrap` declaration `0` of `d18Sig`. -/
def d18Wrap : Nat → Tm 0 0 → Tm 0 0
  | 0, t => t
  | k + 1, t => .app (.const 0) (d18Wrap k t)

/-- Kernel-checked: at `k = 3` and fuel `1024`, conversion rejects the D18 pair in `599` steps.
    One size and one fuel; it does not bound other sizes, other signatures or contexts, or
    time beyond the ticks the counted sources take. -/
theorem convTmWithM_d18_3 :
    (convTmWithM (m := Cost) true 1024 d18Sig [] .nil (d18Wrap 3 .zero)
        (d18Wrap 3 (.succ .zero)) .nat).val = .ok false ∧
      (convTmWithM (m := Cost) true 1024 d18Sig [] .nil (d18Wrap 3 .zero)
        (d18Wrap 3 (.succ .zero)) .nat).cost = 599 := by
  decide +kernel

/-- Kernel-checked: at `k = 6` and fuel `1024`, conversion rejects the D18 pair in `2,322` steps,
    under `4` times the count at `k = 3` where a doubling recurrence needs `8` times. One size and
    one fuel; it does not bound other sizes, other signatures or contexts, or time beyond the
    ticks the counted sources take. -/
theorem convTmWithM_d18_6 :
    (convTmWithM (m := Cost) true 1024 d18Sig [] .nil (d18Wrap 6 .zero)
        (d18Wrap 6 (.succ .zero)) .nat).val = .ok false ∧
      (convTmWithM (m := Cost) true 1024 d18Sig [] .nil (d18Wrap 6 .zero)
        (d18Wrap 6 (.succ .zero)) .nat).cost = 2322 := by
  decide +kernel

/-- Kernel-checked: at `k = 12` and fuel `1024`, conversion rejects the D18 pair in `10,925`
    steps, under `5` times the count at `k = 6` and under `19 * 2 ^ 12 = 77,824`, which a
    doubling recurrence from the count `19` at `k = 0` reaches. One size and one fuel; it does
    not rule out faster growth beyond `k = 12`, and does not bound other signatures or contexts,
    or time beyond the ticks the counted sources take. -/
theorem convTmWithM_d18_12 :
    (convTmWithM (m := Cost) true 1024 d18Sig [] .nil (d18Wrap 12 .zero)
        (d18Wrap 12 (.succ .zero)) .nat).val = .ok false ∧
      (convTmWithM (m := Cost) true 1024 d18Sig [] .nil (d18Wrap 12 .zero)
        (d18Wrap 12 (.succ .zero)) .nat).cost = 10925 := by
  decide +kernel

/-- Kernel-checked: the count `19` at `k = 0` that the doubling comparison starts from. -/
theorem convTmWithM_d18_0 :
    (convTmWithM (m := Cost) true 1024 d18Sig [] .nil (d18Wrap 0 .zero)
        (d18Wrap 0 (.succ .zero)) .nat).val = .ok false ∧
      (convTmWithM (m := Cost) true 1024 d18Sig [] .nil (d18Wrap 0 .zero)
        (d18Wrap 0 (.succ .zero)) .nat).cost = 19 := by
  decide +kernel

/- Compiled sample, not kernel-checked: for `k ≤ 20` the count equals the cubic
   `(16 k³ + 237 k² + 305 k + 114) / 6` at fuel `1024` and at the least fuel that answers,
   `2 k + 2`. It trusts the compiler, like every `#guard` (docs/testing.md §6). -/
#guard (List.range 21).all fun k =>
  let run := fun fuel => convTmWithM (m := Cost) true fuel d18Sig [] .nil (d18Wrap k .zero)
    (d18Wrap k (.succ .zero)) .nat
  (run 1024).val == .ok false && (run (2 * k + 2)).val == .ok false &&
    (run (2 * k + 1)).val != .ok false &&
    6 * (run 1024).cost == 16 * k ^ 3 + 237 * k ^ 2 + 305 * k + 114 &&
    (run (2 * k + 2)).cost == (run 1024).cost

end Feijoa.Kernel

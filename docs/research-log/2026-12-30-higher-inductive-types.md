# 2026-12-30 — Which Equations Other Ways of Providing Higher Inductive Types Keep

- **Question:** The owner asked why a general way to declare higher inductive types would be a larger project for a system that is already cubical, and then for a design proposal. Two claims in it needed a test. Would a declared suspension keep the exact equation that the built-in one has? And what would one general type, the graph quotient, keep? The conclusions are in the [proposal](../design/higher-inductive-types.md).
- **Base:** `1e83720`, and Agda 2.6.3 from Ubuntu's packages, with no library.
- **Files:** [`docs/experiments/higher-inductive-types/`](../experiments/higher-inductive-types/run.sh). Nothing in Feijoa was changed.

| File | Claim, by reflexivity unless it says otherwise | Verdict |
| --- | --- | --- |
| [`SuspPole.agda`](../experiments/higher-inductive-types/SuspPole.agda) | For a suspension declared in Agda, coercion takes a pole to the pole | accepted |
| [`SuspMerid.agda`](../experiments/higher-inductive-types/SuspMerid.agda) | The same for a meridian | refused. The left side is a composition (`primHComp`) that corrects the ends. |
| [`GraphQuotient.agda`](../experiments/higher-inductive-types/GraphQuotient.agda) | The circle, suspensions and pushouts, defined as graph quotients, have eliminators that compute on every point and path | accepted |
| [`Circle.agda`](../experiments/higher-inductive-types/Circle.agda) | For a circle declared as its own type, coercion along a constant line fixes the loop | accepted |
| [`CircleLoop.agda`](../experiments/higher-inductive-types/CircleLoop.agda) | The same for the circle as a graph quotient | refused |
| [`CircleLoop.fj`](../experiments/higher-inductive-types/CircleLoop.fj) | In Feijoa, coercion along a constant line fixes the loop of the built-in circle | refused, `PATH_BOUNDARY_MISMATCH` |
| [`CircleBase.fj`](../experiments/higher-inductive-types/CircleBase.fj) | In Feijoa, the same for the base point, by a path and not by reflexivity | accepted |
| [`SuspCoe.fj`](../experiments/higher-inductive-types/SuspCoe.fj) | In Feijoa, the general `coe` and `coeSusp` agree on a meridian of the built-in suspension | refused, `PATH_BOUNDARY_MISMATCH` |
| [`SuspCoeNorth.fj`](../experiments/higher-inductive-types/SuspCoeNorth.fj), [`PushoutCoeNorth.fj`](../experiments/higher-inductive-types/PushoutCoeNorth.fj) | In Feijoa, the general `coe` takes a pole to the pole, for the built-in suspension and for the one defined from a pushout | both refused, `PATH_BOUNDARY_MISMATCH` |
| [`GraphQuotient.fj`](../experiments/higher-inductive-types/GraphQuotient.fj) | In Feijoa, a graph quotient defined from a pushout has a recursor that computes on points | accepted |
| [`GraphQuotientCell.fj`](../experiments/higher-inductive-types/GraphQuotientCell.fj) | The same on a path | refused, `PATH_BOUNDARY_MISMATCH` |

- **The five files of the [design review](2026-12-29-design-review.md)** about suspensions from pushouts give the same verdicts at this base as they did on 2026-12-29.
- **Agda's current source agrees with version 2.6.3.** At commit `153f16c`, [`Data.hs`](https://github.com/agda/agda/blob/153f16c/src/full/Agda/TypeChecking/Rules/Data.hs#L1249) returns the plain constructor if it has no boundary, and otherwise says "We have to correct the boundary for path constructors".
- **The use in Quince** was counted at `2646818` with `git grep -lE` over `theories/`. For suspensions, pushouts, the circle, coequalizers and the torus, it counts files with an `import` line that names the module. For truncations above sets, it counts files in which `Tr` is applied to a variable, to 1 or 2, or to an expression, so that figure is rough.
- **The circle differs between the two systems.** Agda's declared circle has the equation of `Circle.agda` and Feijoa's built-in one does not, because composition in it along a constant line stays an `fhcom` ([rule sheet](../design/rule-sheet.md)). So a circle defined from a graph quotient would lose no such equation in Feijoa. The first version of the proposal said that it would. Both reviews found the mistake.
- **The exact equation belongs to `coeSusp`,** not to the general `coe`, which leaves an `fhcom` around the result. The first version did not say so, and Antigravity's review pointed it out.
- **What this does not show:** Agda's cubes are not Feijoa's. Agda has reversals and connections, and its coercion takes a face on which it is constant. That a correction is also needed in the Cartesian case rests on Cavallo and Harper's §6.3 and on redtt's code, which we read and did not run.
- **Replay:** after `bash scripts/bazel.sh build //:feijoa`, with Agda installed:

  ```sh
  bash docs/experiments/higher-inductive-types/run.sh
  ```

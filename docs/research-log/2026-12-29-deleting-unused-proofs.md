# 2026-12-29 — Deleting Proofs That Nothing Uses, and Suspensions as Pushouts

- **Question:** Which of the deletions that the [design review](2026-12-29-design-review.md) recommended hold up, part by part?
- **Answer:** about 1,250 lines of `Feijoa/` and not 6,000. The two largest parts stay. One is protected by a decision of the owner that the review had missed, and the other by the guidelines for changed statements.
- **Base:** `9fb4007`, on a 4-core cloud worker.

## What was deleted

| Part | Lines | How we know that nothing needs it |
| --- | ---: | --- |
| `Feijoa/Cubical.lean`, the first prototype | 190 | Only its own tests and its three pinned theorems used it. The kernel, the extractor and their theorems took its place. |
| `Feijoa/Model/Presheaf.lean`, a first sketch of the model | 171 | One pinned theorem said that the sketch has lines with different ends. The model that the consistency proof uses is built in the other files of `Feijoa/Model/`. |
| Declarations in 33 other files | about 850 | See below |

The third row was found from the dependencies that [`Dump.lean`](../experiments/design-review/Dump.lean) writes. A declaration was deleted only if all of these hold:

- neither the program nor a pinned theorem reaches it
- no test, script or living document names it
- nothing that stays refers to it, reached or not
- it has five lines or more, or its file was being cleaned anyway

**The sketch was in use after all, in two definitions.** `EvalBool` and `EvalNat`, in which the adequacy theorems are stated, wrote the types `Bool` and `Nat` as `(Psh.bool).obj 0` and `(Psh.nat).obj 0`. They now say `Bool` and `Nat`. These are the same types by unfolding. Lean proves that the old and the new definitions are equal: by `rfl` for `EvalBool`, and by induction on the number for `EvalNat`. The proof is in the pull request.

**Two mistakes on the way**, both found by the build:

- The first cut deleted `lmap_eq_of_inScope` and `lmap_id`, which two short lemmas that stayed still used. The third condition above was added for this reason.
- The second cut deleted 19 lemmas proved by `rfl` in `Kernel/Conv/CodeComplete.lean` and `LSP/Sound.lean`. `simp` uses such a lemma without leaving its name in the finished proof, so dependencies read from `.olean` files do not show it. The lemmas are back. Whoever deletes by dependencies should also search the source for each name.

## What stays

| Part | Lines | Why |
| --- | ---: | --- |
| `Feijoa/Cost/` | 1,432 | [ADR-25](../decisions/adr-25-retire-monadtick.md) records the owner's decision that the proofs about the size of the elaborator's output stay |
| The theorems about `ElabIR` | about 3,100 | Their subject is still there. The [guidelines](../statement-review-guidelines.md#theorems-about-feijoa-itself) call the removal of such a theorem a weakening, and it would not pass their test: the theorems are neither false nor in the way. |
| `LSP/CompleteWarm.lean` | | Left unpinned on purpose |
| Theorems that nothing uses but that say something useful, such as `adequacy_unit` and `inferType_complete` | | They are short, and they say something about a whole judgment or a whole check: which values a type has, or that the checker finds every type that the rules of inference give. A fact about one inner function went if nothing used it, such as `whnfTyOk_det` or `lvlsMatch_true_iff`. This line is a judgment, and Git keeps what went. |

<a id="suspensions-as-pushouts"></a>

## Suspensions as pushouts

The design review had left this untried: can the examples about suspensions be rewritten over the definition of a suspension as a pushout?

```text
def Sus.{u} (A : U u) : U u := Pushout Unit Unit A (fun _ => tt) (fun _ => tt)
```

| Tried | Result |
| --- | --- |
| `examples/surface/Suspension.fj`, 37 declarations | all accepted. `coeSuspNegMerid` needed a longer proof, because it used the equation that a pushout has only up to a path. `match` does not cover pushouts, so the file uses `pushoutRec`. |
| `examples/surface/Hopf.fj`, 22 declarations, including `surfMerid_ne_refl` | all accepted after renaming only |
| Time to check, rewritten against original | `Suspension.fj` 0.035 s against 0.031 s, `Hopf.fj` 0.149 s against 0.134 s |
| Coercing along a meridian 0 to 8 times in a row, down to a `Bool` | the right answer each time. Eight coercions along a line that computes (`g` in the stored script) took 0.41 s against 0.03 s, and along a constant line (`c`) 0.29 s against 0.02 s. |

Each time is the median of 20 runs of `feijoa check --root lib <file>`, original and rewritten in turn, after one run that is not counted. An earlier version of this page gave one run each and showed a threefold difference for `Suspension.fj`, which was noise.

**Decided:** files in `lib/` define a suspension this way. Quince does the same (`theories/Hierarchy/Suspension.v`), so its statements carry over, and such files need no change if the built-in type goes. The [conventions of `lib/`](../../lib/README.md#layout-and-names) say so.

**Not decided:** whether to remove the built-in type. That changes which types are built in, which only the owner decides. In `Feijoa/` and `Main.lean`, 2,763 lines name it, and three theorems of the model are about it: `susp_empty_north_ne_south`, `susp_s1_surf_ne_refl` and `susp_s1_surf_refl_path_empty`. They would have to be proved again for pushouts, or go.

**Replay:** the files are in the owner's private store as `sha256:0a8928201d0bd96c8e5636b268dfd26818e775b92a8b20a51665d07635633695`, with a README that says how to check them.

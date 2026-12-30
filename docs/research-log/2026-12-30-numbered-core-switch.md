# 2026-12-30 — Core Has Numbered Variables: the Switch

- **Question:** [ADR-31](../decisions/adr-31-numbered-core-variables.md) replaces the names of core's bound variables by numbers. Its first step added the new rules beside the old ones. Can the elaborator, the resolver, the matcher, the object files, the printer and the server all move to numbers, without changing the core of any library declaration?
- **Answer:** yes. All 4,332 declarations of `lib/` and `examples/` print exactly the same core as before, with their proofs. `Feijoa/` loses about 2,150 lines. The old rules and their proofs are still there, unused, for the next step to remove.
- **Base:** `668602a`, on a 4-core cloud worker. The finished change is on `b813dc5`, which has the server's store of elaborations (#574). The times are from before that merge, which changes only the server. The library is that of `b813dc5`.

## What changed

- **One type.** Core is the elaborator's own term type `ETm` (`Feijoa/Frontend/Core.lean`). The elaborator no longer writes finished terms out with names. It puts levels in normal form and refuses a term that still has a hole.
- **The resolver** no longer looks up variables. It tests that a binder binds each one, and its relation (`ElabTy`, `ElabTm`) takes the numbers of binders where it took lists of names. Core with an unbound variable or a hole is refused. The first has a new code, `UNBOUND_VAR`, which no source should ever meet.
- **The matcher** is `Validate/Numbered.lean` from step 1, with `Validate/Decls.lean` for declarations and modules.
- **Object files** have one encoding of terms, where core files and interfaces had one each. The format version goes up by one, to 4 on a branch that has #579.
- **The server's proofs** lost about 400 lines. An edit that only moves text changes no core, so nothing has to be said about names there. `LSP/EntryEq.lean` is gone too. It proved, form by form, that two entries that compare equal are equal, and `ETm` has that proof in general (`LawfulBEq`).
- **The printer** chooses names (`ETm.show`), reads them back with `coreExprToETm`, and refuses to print if the result is another term. `prettyCoreModuleChecked_named` proves that whatever is shown passed this comparison.

Core with names (`CoreExpr`) is now only the tree that a reader sees.

## What was run

| Test | Result |
| --- | --- |
| `feijoa check --emit-core-dir` on the 190 modules of `lib/` and `examples/`, with the program before and after | The same 49 MB of core, byte for byte, and the same report of declarations and axioms |
| `compare_core.py` on the two | 4,332 declarations before and after, none changed |
| `tests/alpha_invariance.py`: 65 templates, 4,978 checks | A renamed binder never changes a meaning. Nine templates now accept a name that Feijoa refused before, and their false twins are still refused |
| The tests that hand the matcher a pair of text and core | The same verdicts, except the three pairs of step 1, where only the name beside a binder differs |
| Every statement and body, with every binder given one name, or `_`, or the name of a declaration of the module | Each reads back as the same term. `fj-goals` now tests this for each module that Bazel builds |

**The same text also means the same kernel terms.** The new printer shows a module only if its names read back as the core that the kernel checked. The old program had only the named tree, and its resolver read it by the same rule: a name means the nearest binder of that name. So equal text comes from equal core.

**Time and memory.** The new program is a little slower. We checked the library from its sources six times with each, in turn, on a machine with varying load: the median went from 62.3 s to 66.1 s. Counted in instructions on one module with its imports (`Numbers/OfQ.fj`, with callgrind), the difference is 1.4%:

| Stage, in millions of instructions | Before | After |
| --- | ---: | ---: |
| Elaborating, without writing out the result | 10,218 | 10,350 |
| Writing out the result | 475 | 422 |
| The matcher | 300 | 479 |
| Resolving and the kernel | 2,789 | 2,724 |
| The whole run | 14,237 | 14,431 |

The matcher takes 4% of the time that elaborating takes, where ADR-31 says to look again at a tenth. Peak memory went from 242 MB to 261 MB.

Where core is also printed, the difference is larger. In the review of the pull request the library gate, which prints each module, took 62.8 and 62.7 s before and 68.8 and 68.1 s after, which is 9%. We think that reading the names back costs the rest, but have not measured it.

## What Feijoa accepts now

Programs that it refused with `NAME_CAPTURE` only because core had names. Three examples:

```text
def f (a : Bool) : Bool -> Path Bool a a := let y := a in fun (a : Bool) => <i> y

def bad (a : Nat) : U 0 := let v := a in Quot Nat (x a. Path Nat x v)

def c (n : Nat) : Nat :=
  match n with | zero => 0 | succ k => add ((fun (k : Nat) => n) 7) (c k) end
```

In each the variable means its binder in the text. Two tests expected a refusal for text that is wrong for another reason. The kernel now refuses those with `TYPE_MISMATCH`.

`NAME_CAPTURE` is left for recursion and for instance arguments, where the elaborator itself reads the author's names ([list](../design/elaborator.md#binder-hygiene-defects-d4d5)).

## What this does not show

- That the rules in `Validate/Numbered.lean` refuse everything that they should. That rests on the wrong pairs in the tests and on review, as it did for the old rules.
- That the printed text means the tree with names. The step from that tree to text is unproved, as before.

## What was lost

- `checkSurfaceModsMatches_preserves_binding`, the theorem that names in accepted core keep their binders. Core has no names for it to speak of. Nine theorems say what is left of it: a name in the text is matched only by the variable or dimension of its binder (`var_only_binder`, `noImp_only_binder` for `@x`, `dim_only_binder`), by the value of its `let` (`let_reads_value`) or by the pattern of its branch (`case_reads_pattern`), a name that no binder has only by a reference to its declaration (`free_only_its_declaration`), and a recursive call only by the induction hypothesis (`self_only_hypothesis`). With levels, a name that a binder has matches nothing (`bound_no_levels`), and applied to an argument it matches only an application, part by part (`bound_applied`). The first version of this step proved only a weak form of the first. Three rounds of review found the rest. What ended them was a table of all cases: a binder has the name, it is the declaration's own, or it is any other, and it stands alone or is applied.
- `etmToCoreExpr_elabTy_binding` and `etmToCoreExpr_elabTm_binding`, about the step from numbers to names. The program no longer takes that step.

# 2026-12-31 — Four Checks That Took Quadratic or Cubic Time (#603, #620, #629, #660)

- **Finding:** in each case a list was scanned, or a term was read again, once for every item that came before.
- **Change:**
  - *Names (#620).* The checker looked up each name, and the axioms that a declaration rests on, in the list of all earlier declarations. It now keeps a tree beside the list (`Trie` in [`Resolve/Table.lean`](../../Feijoa/Frontend/Resolve/Table.lean)). The type of the tree says that it is the one built from the list, so the two can't disagree, and `checkOneDecl_eq` proves that the check gives the same result, errors included.
  - *Numerals (#629).* The lexer read a numeral of n digits with n multiplications of a growing number. It now joins the digits in pairs, then the pairs, and so on. `takeNatChars_eq` proves that the value is the same.
  - *Chains of `let` (#603).* The value of a `let` went into the context with its solved metavariables still in place, so each later `let` replaced them again.
  - *`linarith` below `let`s (#660).* Two causes. The certificate's proof term repeated the atoms and hypotheses at each use, and now binds each once. And `scanVarUsage`, which decides at each `let` whether to share its value, computed the type of every application in the body. It needs the type only of a function whose argument uses the variable. `scanVarUsage_depUse_eq_false` proves that an argument without the variable has no dependent use of it.
- **Run time,** processor time on a 4-core cloud container with Lean 4.36.0, before and after:

  | Input | Before | After |
  | --- | ---: | ---: |
  | A numeral of 200,000 digits | 4.87 s | 0.07 s |
  | 4,000 declarations that don't refer to each other | 0.38 s | 0.03 s |
  | 16,000 of them | 11.6 s | 0.13 s |
  | 4,000 declarations, each of which refers to the one halfway back | 0.51 s | 0.14 s |
  | 16,000 of them | 25.2 s | 5.0 s |
  | 200 `let`s with omitted arguments | 0.46 s | 0.19 s |
  | 400 of them | 3.16 s | 0.87 s |
  | 200 of them, all used in the last line | 3.5 s | 1.1 s |
  | 128 `let`s, each used twice by the next | 0.22 s | 0.10 s |
  | The example of #660, the proof of `R_complete` in `Analysis.CauchyComplete` as it was before that issue, with two `linarith` calls below 15 `let`s | 2.96 s | 0.56 s |

- **The library:** its 242 modules check from source in 70 s, and in 92 s before (one run of each, side by side). The proof terms that `linarith` writes changed in 115 theorems (#660). No type and no body of a `def` changed.
- **What tests cover:** `tests/boundaries.sh` limits the time for the numeral and for 16,000 declarations, and counts the allocations of the chain of `let`s at three sizes. `Feijoa/Cost/Tables.lean` bounds the steps of the tree's lookups, of reading the digits, and of collecting the names of an expression. The chain of `let`s and `linarith` have no bound yet.
- **Not done:** the elaborator still looks names up in lists, so the 16,000 take 5 s, and 14 s if each refers to the first ([#724](https://github.com/d2b4/feijoa/issues/724)).

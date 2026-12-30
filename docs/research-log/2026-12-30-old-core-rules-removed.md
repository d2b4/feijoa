# 2026-12-30 — The Rules for Core with Names Are Gone

- **Question:** since [core has numbers](2026-12-30-numbered-core-switch.md), nothing uses the rules that compared the author's text with core that has names. What goes with them, and what has to stay? This is step 3 of [ADR-31](../decisions/adr-31-numbered-core-variables.md).
- **Answer:** `Feijoa/` loses about 10,500 lines. No command changes what it does: the elaborator, the matcher, the resolver and the kernel run the same code as before.
- **Base:** the last commit of step 2.

## What went

| Part | What it was |
| --- | --- |
| `Validate/{Defs,Sound}.lean` | `SurfaceMatches` and its checker, the rules for core with names |
| `Binding.lean`, `Binding/` | The proof that core accepted by those rules keeps the author's binders |
| `etmToCoreExpr` and `ElabIR/HintSound.lean` | The step that wrote finished terms with names, and the proof that they read back |
| Nine helpers in `AST.lean`, and `ELvl.toSLvl` | Only the parts above used them |

## What stays, and where it is now

- **The comparison of universe levels by value** is `Validate/Levels.lean`. The matcher uses it.
- **`letBetaAnn_tmEq_zeta`**, that a shared `let` equals its expansion, is `LetShare.lean`. It is about the kernel's rules, not about names.
- **`lookupLocal_val_eq_lookupNameIdx`**, that the resolver and the reader of printed core look names up alike, is in `ElabIR/Sound.lean`. Both functions still exist.

## Theorems that went, and what says the same now

The names of the theorems on the right start with `Numbered.`, except `prettyCoreModuleChecked_named`.

**`surfaceMatches_preserves_binding`** said, for every form of the text, that the text and core mean the same binders. Its relation, `BindingPreserved`, has these cases:

| What the text has | What says it now |
| --- | --- |
| A name that a binder has: `x`, `@x` | `var_only_binder`, `noImp_only_binder` |
| The same, applied to arguments | `bound_applied`: core is an application too, and the two parts are compared one by one |
| The same, with levels | `bound_no_levels`: nothing matches |
| The name of a `let` that core replaced by its value | `let_reads_value`: the value, read where the `let` stands |
| The matched variable in a branch of a recursive `match` | `case_reads_pattern` |
| A dimension | `dim_only_binder` |
| A name that no binder has, a method, or a name with its module, bare or applied | `free_only_its_declaration` |
| A recursive call | `self_only_hypothesis` |
| A form with a binder, such as `Pi (x : A) -> B` | `check_sound`: the two bodies are compared with `x` as the newest binder |
| A form whose binder only core has, such as `A -> B` | `check_sound`: the body is compared after `Ctx.skip` or `Ctx.skipDim`, which count the binder and give it no name. So by the theorems above no name of the text can mean it |
| The other forms | `check_sound`: they are compared part by part |

**The other seven:**

| Pinned theorem | What it said | What says it now |
| --- | --- | --- |
| `checkSurfaceMatches_letBetaAnn_preserves_binding` | A `let` is accepted against a function applied to its value, if the parts are | `check_complete`: what the rules allow is accepted. The rule is the case `letIn` of `same` |
| | Its names keep their binders | The first table |
| `checkSurfaceMatches_letZeta_boundDim_preserves_binding` | A `let` whose value binds a dimension `i` is accepted under another `<i>` (#252) | `check_complete`, with the case `letIn` of `ways`. `FeijoaTests/Surface/Features.lean` §58 checks six such programs |
| | Its names keep their binders | The first table |
| `surfaceDimOccurs_bound_self` | How a guard finds the free dimensions of a `let` value | Nothing. The new rules have no such guard, because a value is read where its `let` stands |
| `checkSurfaceInstFill_sound` | An instance argument that the author left out holds a hypothesis, a projection of an admitted term, or a declared instance applied to admitted terms | `instOk_sound`, new here, with the same three cases in `InstFill` |
| `peelInstApp_sound` | That instance belongs to this module or an imported one, is declared an instance, and has the binder modes used | The case `inst` of `InstFill`, which asks for all three |
| `checkSurfaceMethodApp_sound` | An accepted method call follows the rule for methods | `check_sound`. A method call is one case of `call` |
| `coreExprToETm_etmToCoreExpr` | Core written with names reads back as the term that it was made from | `prettyCoreModuleChecked_named`, for whole declarations: core is shown only if its names read back as the core that was checked. The step that wrote part of a term with names for the matcher is gone |

Tests that proved facts about the old rules went with them. For two of them the property is still tested on pairs of text and core: a declaration's own name never means an import of that name (`i230` in `FeijoaTests/Surface/Recent.lean`), and an explicit argument never fills an implicit slot (`i231`).

## The cost audit

`tools/EnvAudit.lean` refuses slow comparisons (`decide`, `==` from a decidable equality) and well-founded recursion in chosen functions and all that they reach. It had two kinds of entries for the old matcher. Both now name the new one:

| Entry for the old matcher | Now |
| --- | --- |
| `ValidateApp`: the rule for applications, `checkSurfaceAppSpine`, with nothing pinned | `Matcher`: all of the matcher, `Numbered.check` and `Numbered.checkBody`, with 17 functions pinned that use one of these |
| Strict roots `lookupLet`, `collectSApp`, `lvlsMatch` and `implicitGlobalHead`, which must be free of them and must build no closure | `Numbered.find`, `Numbered.spine`, `Numbered.lvlsOk` and `Numbered.global`, which do the same four jobs |

`feijoa-audit --cost-only` with these two roots and no pins printed the 17: 14 from `Numbered.check` and 3 more from `Numbered.checkBody`. Most compare the numbers of binders. A new slow comparison in the matcher fails the gate from now on. We did not replace the 17, because matching takes 4% of the time that elaborating takes. Between step 2 and this change the audit still watched the old matcher, which no longer ran.

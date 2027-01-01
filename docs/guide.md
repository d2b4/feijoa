# Feijoa User & Agent Guide

This guide is a practical, example-driven handbook for writing, checking, proving, and extracting programs in **Feijoa** (`.fj` files, the surface language over the verified `F1`–`F6b` Cartesian cubical kernel).

For formal typing rules, grammar, metatheory, and trust boundaries, see the technical specs under [docs/design/README.md](design/README.md) ([surface grammar](design/surface-grammar.md), [rule sheet](design/rule-sheet.md), [elaborator](design/elaborator.md), [agent tooling & LSP](design/agent-tooling.md), [extraction](design/extraction.md)).

---

## 1. Building & Core CLI Commands

Build the compiled `feijoa` CLI binary once with the pinned Lean `4.36.0` toolchain, which Bazel downloads (Lean also checks the proofs about the checker first, so the first build takes a while; `//:feijoa-unproved` skips them):

```sh
bash scripts/bazel.sh build //:feijoa   # the program is .bazel/bin/bin/feijoa
```

`feijoa check` and `feijoa extract` accept `--root DIR`, repeatable (import roots: every root is asked, and the checked file's directory only for modules no root offers), `--fuel N` (kernel reduction budget, default `1024`), `--max-imports N` (import deduplication budget, default `4096`), and `--json` (RFC 8259 structured stdout/stderr):

`feijoa check` and `feijoa extract` also accept `--timeout-ms N`. `--fuel` bounds how *deep* the kernel recurses, not how long it runs: a function that uses its recursive result twice does exponential work inside a small depth. When you check a file you did not write, give a time budget; on expiry the command reports `TIMEOUT` and exits `3`. (`feijoa lsp` takes `--root`, `--fuel` and `--max-imports` only, and has no `--json`.)

Each import is looked up under every `--root DIR`, and beside the checked file only when no root offers it; flag order never decides between roots. The directory you run the command from is never searched, so the same command checks the same files from anywhere. If two roots offer different files for one module, the command refuses with `AMBIGUOUS_MODULE` (exit `1`) rather than pick one by flag order; a file whose header declares a different module (such as `Base.fj` declaring `module Other.Base` when `Lib.Base` is imported) is not an offer, but a file whose header cannot be read is. A root offers `Q.Dep` only at the paths an import of it is looked up at, `Q/Dep.fj`, then `Dep.fj`, then `Q.Dep.fj`; a copy elsewhere under the root (`archive/Old.fj`) is not an offer. Batch (`feijoa check`/`extract`), `feijoa lsp`, and `feijoa resolve` all share one verified pure resolver (`Feijoa.CLI.resolveImport`) and transitive loader (`Feijoa.CLI.loadTransitiveImportsFrom`): `feijoa lsp` resolves each open document's imports on demand against the roots plus that document's own parent directory (with a `realPath`-keyed overlay for open buffers, so unsaved edits to the resolved file reach its importers without stray copies or other opened documents' directories leaking across files), reporting `AMBIGUOUS_MODULE` only on documents whose imports reach an ambiguous module (matching batch, `#221`), and matching batch on unreadable/headerless candidates and wrong-header `MODULE_NAME_MISMATCH` diagnostics. With no `--root`, `tools/feijoa-lsp-ctl.py` and `tools/feijoa-mcp.py` query `feijoa resolve --defaults --json` so the repository's `lib/` is the root and the file's directory is the fallback, accepting exactly what `feijoa check --root lib <file>` accepts.

**Shadowing and `let`.** A name means its nearest binder in the text, and a `let` value keeps the meaning that it had where you wrote it: in `let y := a in fun (a : Bool) => y`, `y` is the outer `a`. Names such as `_ih2` or `_m3` are ordinary identifiers. When Feijoa prints core or a goal in which a name would mean the wrong binder, it adds a number to it.

**Import controls.** `import` lines support selective, excluding, qualified, and aliased forms (`qualified`, `as`, and `hiding` are contextual and remain ordinary identifiers elsewhere):
`import Mod`, `import Mod as Alias`, `import Mod (a, b)`, `import Mod as Alias (a, b)`, `import Mod hiding (a, b)`, `import Mod as Alias hiding (a, b)`, `import qualified Mod`, and `import qualified Mod as Alias`. Conflicting aliases are rejected at parse time, and misspelled names in `(a, b)` or `hiding (a, b)` are rejected statically with `UNKNOWN_IMPORT_NAME`.

```sh
# Check a module and all transitive imports (default pipeline)
.bazel/bin/bin/feijoa check --root lib examples/surface/LoopSpace.fj

# Inspect open ?holes and unfinished `by { ... }` tactic goals (human or --json). NatList has none, so this
# reports a successful check; §2 shows an unfinished proof and its completion
.bazel/bin/bin/feijoa check --root lib --goals examples/surface/NatList.fj

# Print the fully explicit core module that the kernel checked (for reading; Feijoa does not read it back)
.bazel/bin/bin/feijoa check --root lib --emit-core lib/Foundations/Prelude.fj

# Elaborate one module at a time and store the result, then check from the stored core. `elaborate`
# checks nothing. `check --core` runs the full check: matcher and kernel, on every module
mkdir -p /tmp/fj-objects
.bazel/bin/bin/feijoa elaborate lib/Foundations/Prelude.fj \
  --write-interface /tmp/fj-objects/Prelude.fji --write-core /tmp/fj-objects/Prelude.fjo
.bazel/bin/bin/feijoa elaborate lib/Foundations/Equiv.fj --interface /tmp/fj-objects/Prelude.fji \
  --write-interface /tmp/fj-objects/Equiv.fji --write-core /tmp/fj-objects/Equiv.fjo
.bazel/bin/bin/feijoa check --root lib --core /tmp/fj-objects/Prelude.fjo \
  --core /tmp/fj-objects/Equiv.fjo lib/Foundations/Equiv.fj
```

**Object files.** Give `elaborate` an `--interface` file for every module that is imported, directly or not, and give `check --core` a core file for each of them and for the module itself. The order does not matter. After an edit to a module, elaborate it again before you check. If the edit changed its interface file, elaborate the modules that import it again too. Feijoa refuses a core file that is out of date (`STALE_CORE_FILE`). A build system such as Bazel does this for you.

`elaborate --statements` writes the interface file without elaborating any proof, so that work on the modules that import it can start early. Then run `elaborate` with `--same-interface` and that file: it elaborates the proofs too, and fails if they change the interface (`INTERFACE_MISMATCH`). Under `--statements` a statement has to write out any argument that Feijoa can infer only from its proof. If one does not, the error is `UNSOLVED_META`. The Bazel build elaborates every module of `lib/` and `examples/` this way.

`feijoa check-module` checks one module over the checked interfaces of its imports (`--checked`), but not the imports themselves, so use `check` to find out whether a source is checked. `feijoa join` takes the files that such checks wrote for a module and its imports, tests that the checks fit together, and lists the declarations and axioms that `check` lists. The [design](design/object-files.md) explains the files, and [the specification](design/specification.md#generated-files) says what each one guarantees.

To extract a checked definition as a self-certifying `--verify` file and check it in Lean, or to compile it to a standalone native program, follow the [recipe in testing.md §3](testing.md#3-standalone-compilation--native-verification-recipe).

**Exit codes** (see [docs/testing.md](testing.md#2-cli-exit-codes--output-channels)): `0` accepted, `1` type/syntax/goal/validation/extraction error, `2` CLI usage or I/O error (for `check`, also an unexpected exception or output that could not be written), `3` resource budget reached (`OUT_OF_FUEL`, `IMPORT_LIMIT_EXCEEDED`, `TIMEOUT` or `EXTRACT_GAVE_UP`).

---

## 2. Interactive Proof Authoring (LSP, Warm CLI Daemon & MCP)

Cold batch checking re-verifies every imported module on each invocation (under a second for most example files, and about a minute and a half for the whole library). For interactive proof authoring by coding agents, `feijoa lsp` reuses verified in-memory module and declaration prefixes (`~7–10 ms` tail checks on small files, [30–103 ms on three large library files](research-log/2026-12-25-quality-audit.md)). It serves agents, not text editors: it answers no hover, go-to-definition, completion or document-symbol request ([ADR-26](decisions/adr-26-no-editor-features.md)).

### Persistent warm CLI daemon (`tools/feijoa-lsp-ctl.py`)

Zero external dependencies (Python 3 stdlib only); auto-starts one background daemon per workspace and reports **1-based** `line` and `column` coordinates:

```sh
# Check a file (auto-syncs any modified workspace imports from disk)
python3 tools/feijoa-lsp-ctl.py check examples/surface/Identity.fj

# Speculatively probe a new lemma in memory WITHOUT editing disk (~7-10 ms warm!)
python3 tools/feijoa-lsp-ctl.py try examples/surface/Identity.fj \
  --append 'theorem demo (b : Bool) : Id Bool (notBool (notBool b)) b := by { cases b }'

# -> try[goals] ... with two open goals, one per branch:
#      |- Id Bool (notBool (notBool true)) true
#      |- Id Bool (notBool (notBool false)) false

# Close both branches; the probe now reports try[ok]
python3 tools/feijoa-lsp-ctl.py try examples/surface/Identity.fj \
  --append 'theorem demo (b : Bool) : Id Bool (notBool (notBool b)) b := by { cases b; rfl; rfl }'

# Inspect live cubical goals (?holes and unfinished tactic states) of the file as saved
python3 tools/feijoa-lsp-ctl.py goals examples/surface/Identity.fj

# Stop the workspace daemon cleanly (or `--all` for every running daemon)
python3 tools/feijoa-lsp-ctl.py stop
```

`try` checks the file with the appended text in memory only and leaves the file on disk unchanged, so `goals` run after the first probe reports `no open goals`: it inspects the saved file, which has none. To keep a lemma, write it into the file and run `check` or `goals` on it.

### Zero-dependency MCP stdio server (`tools/feijoa-mcp.py`)

Register `python3 tools/feijoa-mcp.py --root <dir>` with any MCP-capable agent to expose 3 native tools backed by a persistent `feijoa lsp` worker: `feijoa_check`, `feijoa_goals`, and `feijoa_try_edit`. Both `tools/` bridges sit 100% outside Feijoa's soundness TCB ([docs/design/agent-tooling.md](design/agent-tooling.md#45-agent-usable-bridges-tools-milestone-m76)); always run batch `feijoa check` (or `bash scripts/verify.sh`) before committing.

---

## 3. Surface Language Essentials

### Modules, imports, and declarations

Every `.fj` file starts with a `module` header followed by acyclic `import` lines and top-level declarations:

```text
module MyProject.Demo

import Foundations.Prelude

def double (n : Nat) : Nat :=
  match n with
  | zero => zero
  | succ k => succ (succ (double k))
  end

theorem double_zero : double zero = zero := by { rfl }

opaque hidden : Nat := succ zero

axiom assumptionDemo : Nat
```

Declaration kinds carry strict semantic roles:

| Kind | Kernel δ-unfolding | Allowed in `feijoa extract`? | `by { ... }` tactics allowed? |
| --- | --- | --- | --- |
| `def` | Transparent (unfolds in conversion) | Yes (subject to export rules) | **No** (`TACTIC_IN_TRANSPARENT_DEF` — `Validate.lean` checks `def` body skeletons directly) |
| `theorem` | Opaque (hides body from kernel conversion) | Proof-only (erased when inside `Σ` certificates) | **Yes** |
| `opaque` | Opaque | Rejected if live in extracted runtime code | **Yes** |
| `axiom` | No body; tracked transitively in `assumptions` | Rejected by default (`ENTRY_HAS_ASSUMPTIONS`) | N/A |

### Telescopes, implicits, `@f`, `let`, and `El`/`lift` coercion

- **Binders & arrows:** `(x y : A)` declares explicit parameters; `{A : U u}` declares implicit parameters solved by face-monotonic Miller unification. Use `@name` to pass implicit arguments explicitly. Implicit and instance parameters are inserted wherever a call reaches them, also after its last explicit argument: with `def mk (n : Nat) {m : Nat} : m = m`, `mk zero` stands for `@mk zero _` (#408), unless the expected type is itself an implicit or instance `Pi`. An implicit that a hypothesis's type mentions inside a definition, such as `op` in `{op : Nat -> Nat -> Nat} (h : IsU op)`, is inferred from the argument written at that definition (`h : IsU add` gives `op := add`) when comparing the two unfoldings does not determine it. If the definition is not injective in that argument (two different arguments give equal unfoldings), a later argument may ask for a different value than the one inferred, and the kernel reports a type mismatch; pass the implicit with `@` in that case. An omitted type is filled in by its name, such as `Fin 3`, so its fields and instances are found, but only if the file imports the modules of all names in it. Otherwise it is filled in by what the name unfolds to, so if a field or an instance of an omitted type is not found, import the module that declares the type (#566).
- **Non-dependent shorthands:** `A -> B` (`Pi (_ : A) -> B`), `A * B` (`Sigma (_ : A) * B`), `Path A a b` (`PathP (_. A) a b`), `a =[A] b` (`Path A a b`), and `a = b` (inferred `Path _ a b`). The sides of `=` can be types, as in `Nat = A` and `(A -> B) = (A -> B)`; their type is then the universe that they need. This is found when both need the same one, or the left side the larger one: `U 1 = U 0` is accepted, and `U 0 = U 1` gives `NOT_UNIVERSE`. State it otherwise, as in `U 0 =[U 2] U 1`, and also where an equation between two equations of types is used as a term. When neither side has a type of its own, as in `nil = nil`, write `nil =[List Nat] nil`.
- **Universe polymorphism (`.{u, v}`):** Declare universe parameters on any `def`/`theorem`/`opaque`/`axiom` using `.{u, v}`. Level expressions support `0`, `1`, `u`, `succ l`, and `max l1 l2`. Level arguments are inferred automatically when constrained by context, or passed explicitly as `ua.{1}`, `Equiv.{u, v}`, `Lift.{0, 1}`.
- **Automatic `El`/`lift`/code coercion:** The elaborator automatically inserts `El`, `lift`, and universe code constructors (`cNat`, `cPi`, `cSigma`, `cPathP`, `cId`, `cTrunc`, `cQuot`, `cPushout`, etc.) when bridging between types (`Ty`) and universe codes (`U l`). Inside explicit code-level telescopes like `Equiv`, writing `cPi`/`cSigma`/`cPathP` stays explicit and unambiguous.
- **Local bindings:** `let x := e in body` or `let x : A := e in body` computes `e` once for all its non-dependent uses, also in the extracted program, and expands cleanly when `x` appears in dependent types.
- **Wildcards in `fun` and `intro`:** Unannotated and annotated lambdas accept wildcard `_` binders (`fun _ _ => <i> tt`, `fun x _ => emptyRec _ x`, `by { intro x _; ... }`), elaborated to binders that core shows as `_w<k>`. `_` in expression position remains a metavariable placeholder (`emptyRec _ e`).
- **Named structures (`structure ... extends ... where ... end`) and `.field` projections:** Declare records and inheritance hierarchies over right-nested dependent `Σ` types with zero kernel changes (see [`examples/surface/Algebra.fj`](../examples/surface/Algebra.fj)). Each `structure S ... where f1 : A1; ... end` generates `S`, constructor `S_mk`, and projections `S_<field>` (plus parent projections `S_toParent` for `extends`); postfix `e.field` resolves through unambiguous parent chains and lowers to qualified `M.S_<field>` calls.
- **Instance binders `[R : C ...]` (ADR-19 stage 1; [design note](design/instance-args.md)):** In a declaration's parameters or a section `variable` line, `[R : IsRing.{u} plus mult z o neg]` declares a parameter whose type is a structure (a class). A call leaves it out: `ring_mult_0_l x` for `ring_mult_0_l [R : IsRing ...] (x : A)`. Once the declaration is elaborated, the elaborator fills each such slot from the hypotheses in scope and their parent projections, that is, projections whose type is again a structure (`OR.ordered_ring_ring` for an `IsRing` slot under `[OR : IsOrderedRing ...]`), matching types up to conversion. It needs exactly one match, except that among candidates of one type whose class has an `ishprop_*` proof it takes a shortest path; two hypotheses that both match are never chosen between. The recursion hypothesis of a `match` step is not a candidate. A hypothesis that an inner binder of the same name shadows still is one, so renaming an inner binder never changes which candidates there are and which one fills the slot. Pass a slot yourself with `f {{e}}`, or with `@f` and every argument. A self-call in a structurally recursive declaration passes its own instance parameter. The validator admits a filled slot only when it holds a hypothesis or a structure projection of an admitted fill (`Numbered.instOk_sound`).
- **Declared instances (ADR-19 stage 3):** `instance def name {...} [P : C1 ...] : C ... := body` declares a candidate for the search. Its binders are implicit or instance ones and its type is a class; anything else is `INSTANCE_DECL_SHAPE`. `instance` is a keyword. The search takes the first tier with a match: tier 1 is the hypotheses and their parent projections above, tier 2 the declared instances without instance binders, and tier 3 those with, each premise filled from tier 1, one level deep; tiers 2 and 3 include the instances' parent projections. Within the tier the one-match rule above applies. Under `[C : IsCommutativeRing ...]`, `commonoid_interchange a b c d` takes `iscommutativemonoid_mult_iscommutativering C` from tier 3 ([`tests/instance-args/Hierarchy/Ring.fj`](../tests/instance-args/Hierarchy/Ring.fj)). The validator admits such a fill only as a global declared `instance def` in the current or an imported module, applied to admitted fills at its instance binders (`Numbered.InstFill.inst`). The `lib/` modules ported before `M12.4` (#405) take their structures explicitly, and [`tests/instance-args/`](../tests/instance-args/) holds seven of the `lib/Hierarchy` ones ported to instance arguments; `M12.4`'s modules use them, and [`lib/Numbers/RationalsMinMax.fj`](../lib/Numbers/RationalsMinMax.fj) declares instances that its lemmas find by search.
- **Methods (ADR-19 stage 2):** An unqualified field name of a structure is that field's projection with its structure argument an instance slot: under `[H : IsAbGroup.{u} op unit inv]`, `monoid_unit_l x` is `IsMonoid_monoid_unit_l H.toIsGroup.toIsMonoid x`, filled as any slot is, and `group_inv_l {{H.toIsGroup}} x` passes it. A local binder or a global of the same name comes first. When several structures in the current or an imported module declare the field, the name is no method (`METHOD_AMBIGUOUS`); write `e.f`. `@f` takes no method; write `@S_f` with every argument. The validator admits a method only as its one structure's projection, with the receiver an admitted fill or the `{{e}}` the author wrote (`call` in `Validate/Numbered.lean`).
- **Sections (`section [Name] ... end [Name]`):** Group shared `universe u`, `variable (x : A)`, and explicit `include h` hypotheses over declarations and nested `structure`s. Each declaration receives only the section variables and universes mentioned in its signature or explicitly `include`d (transitively closed under variable types, never inspecting proofs/bodies).

### Surface `match` & structural recursion

`match scrut (return (x. C))? with ... end` elaborates to primitive eliminators across the inductive and HIT types (`Empty`, `Bool`, `Nat`, `Sum`, `List`, `S1`, `Trunc`):

```text
def append.{u} {A : U u} (xs ys : List A) : List A :=
  match xs with
  | nil => ys
  | cons h t => cons h (append.{u} t ys)
  end
```

- **Structural recursion shape (`Nat` / `List`):** Self-recursive calls inside `Nat` (`| succ k => ...`) and `List` (`| cons h t => ...`) branches are compiled into primitive `natRec`/`listRec`. Trailing explicit parameters after the matched parameter may vary across recursive calls (e.g., `def accAdd (n m : Nat) : Nat := match n with | zero => m | succ k => accAdd k (succ m) end`, or `def revAcc.{u} {A : U u} (xs acc : List A) : List A := match xs with | nil => acc | cons h t => revAcc.{u} t (cons h acc) end`) and may depend on the matched variable; they are automatically generalized into the recursor motive as `Pi` binders and branch lambdas (fixed-parameter definitions such as `add` stay ungeneralized so the `Nat`-literal fast path continues to fire). Parameters before the matched variable must still be passed unchanged. To keep elaboration faithful to the definition:
  - The recursive `match` must be at the root of the definition body, optionally preceded (when trailing parameters are not generalized) by top-level `let` bindings whose names do not shadow the declaration or its parameters and whose definitions do not mention the matched variable free (`let z := zero in match n with | zero => z | succ k => q k end` is accepted; `succ (match n ...)` and `let z := n in match n ...` are refused with specific diagnostics).
  - Parameter names must be distinct and disjoint from the declaration name; pattern binders and inner binders around a recursive call must not shadow the declaration or any non-scrutinee parameter (`NAME_CAPTURE`).
  - When the matched parameter is implicit (`{n : Nat}`), write an explicit self-call `@f k ...` rather than unqualified `f ...`.
  - Inside a declaration its unqualified name means the declaration, unless a local binder has the name, even when an import exports the same name: `f k` in `def f` is a self-call, and `f` anywhere else in `f`'s parameters, type or body is refused with `NON_STRUCTURAL_RECURSION`, whose message names the qualified form. Write it (`LibF.f`) for the import's `f`. This includes the declarations a `structure` generates: in `structure S`, a field type that mentions an imported `S_y` while `S` has a field `y` needs `LibS.S_y`.
  - Explicit `return (x. C)` motives may not mention the matched variable free (use the motive binder `x`), and when trailing parameters are generalized `x` may not collide with a generalized trailing parameter name.
- **Scrutinee inside recursive branches:** Inside the branches of a recursive `match`, the matched variable stands for the branch's constructor form: in `def fact (n : Nat) : Nat := match n with | zero => 1 | succ k => mul n (fact k) end`, `n` is `zero` in the first branch and `succ k` in the second, so `fact 4 = 24` checks and `fact 4 = 256` does not. `xs` in `| cons h t => ...` is `cons h t`. A pattern binder with the same name (`| succ n => ...`) shadows it as usual. A self-call on the matched variable itself (`f n` for `f k`) is not structural, and in `fun (k : Nat) => n` under `succ k`, `n` is still `succ` of the outer `k`. A branch that uses the matched variable needs named, distinct pattern binders (`cons h t`, not `cons _ t` or `cons h h`), or it is refused with `SCRUTINEE_NEEDS_NAMED_BINDERS`. A `match` without a self-call reads the matched variable as the argument, which has the same value in each branch, so another parameter's type may mention it.
- Omit `return (x. C)` whenever the expected type determines the motive; supply `return (x. C)` when eliminating into a universe (`U l`) or dependent family whose dependence on `x` is ambiguous.

### Numeric literals

A decimal numeral in term position is a `Nat` literal: `nat_pow 2 10 = 1024 := <i> 1024` checks at the default fuel ([design/numerals.md](design/numerals.md)). A literal is one core node whatever its value, equal to `succ^k zero`, so `match` on it, `succ 1023 = 1024` and `5 = succ (succ (succ (succ (succ zero))))` all hold. When a literal occurs in an equation's sides, as an argument or the term itself, the kernel computes recursion with motive `Nat` (as in `add`, `mul` and `nat_pow` defined by `match`) on the values. A recursion whose step adds a constant to its result, as `add`'s does, has a closed form, so `add 1500000 1 = 1500001` is immediate. So do the library's `mul`, `nat_pow`, `sub`, `nat_div` and `nat_mod`, and other definitions with the same bodies, whatever their names: `nat_div 1000000007 9 = 111111111` is immediate too. A `match` whose branches do not recurse costs one step; other recursions into `Nat` take one iteration per unit (a factorial, for example), within a step budget of about `1024 × --fuel` iterations (less for an equation nested inside a larger comparison, such as a component of a pair). Past the budget the check stops with `OUT_OF_FUEL`, and more `--fuel` raises it. A comparison, such as `leq 5000 6000`, still takes a level of fuel for each unit ([#595](https://github.com/d2b4/feijoa/issues/595)). `coe (_. Nat) 0 1 2000` is `2000` at once. `p @ 0`, `U 0` and `.{0}` keep their meaning: digits in those slots are dimensions and levels. A numeral ends at a token boundary: `2n` is a lexical error, not `2 n`. There are no literal patterns (`| 3 => ...`) yet.

---

## 4. Cubical Primitives & HoTT Type Formers

### Paths, cofibrations, and Kan operations

- **Path introduction & elimination:** `<i> e` introduces a path (binding dimension `i`); `p @ r` applies a path to dimension `r` (`0`, `1`, or a dimension variable `i`).
- **Cofibrations & partial elements (`split`, `abort`):** Cofibrations combine `r = s`, `φ \/ ψ`, `φ /\ ψ`, and `forall i. φ`. Partial elements have the form `split [φ -> t | ψ -> u]` (branches must agree on overlaps `φ /\ ψ`); under an unsatisfiable face (such as `0 = 1`), `abort` inhabits any type.
- **Coercion & Kan composition:**
  - `coe (i. A) r r' b` transports `b : A[r/i]` to `A[r'/i]`.
  - `hcom A r r' [φ -> j. u] b` performs homogeneous composition in `A` from `r` to `r'` with tube `u` (matching `b` at `j = r` under `φ`).
  - `com (i. A) r r' [φ -> j. u] b` performs heterogeneous composition along line `i. A`.
  - `fhcom A r r' [φ -> j. u] b` is the formal homogeneous filler head on discrete types and HITs (`Bool`, `Nat`, `Sum`, `List`, `S1`, `Trunc`, `Id`, `Quot`, `Pushout`).

### `Glue` and computational univalence (`ua`)

`Glue [φ -> (T, e)] B`, `glue [φ -> (T, e, t)] B a`, and `unglue [φ -> e] B g` turn any contractible-fiber equivalence `e : Equiv.{u, u} A B` into a universe path `ua.{u} e : Path (U u) A B` (defined in `Foundations.Prelude`) that computes directly under `coe` with propositional β-law `uaBeta.{u}`.

### Higher Inductive Types (`S1`, `Trunc A`, `Quot A R`, `Pushout A B C f g`)

- **Circle (`S1`):** Constructors `base`, `loop r` (with `loop 0 ≡ base`, `loop 1 ≡ base`); eliminate via `match x with | base => ... | loop i => ... end` or `s1Rec (x. C) b (i. l) x`.
- **Suspension:** Not built in. `Surface.Suspension` defines `Sus A := Pushout Unit Unit A (fun _ => tt) (fun _ => tt)`, with poles `inlP tt` and `inrP tt` and the meridian `glueP a r`; eliminate via `pushoutRec` or the `cases x` tactic; transport across varying `A` uses `coePushout`.
- **Propositional truncation (`Trunc A`):** Constructors `inTrunc a`, `squash x y r` (`squash x y 0 ≡ x`, `squash x y 1 ≡ y`); eliminate via `match x with | inTrunc a => ... | squash => fun x0 y0 u v => ... end` or `truncRec`; transport uses `coeTrunc`.
- **Set Quotients (`Quot A (x y. R)`):** Constructors `quotIn a`, `quotEq a0 a1 rel r` (`quotEq a0 a1 rel 0 ≡ quotIn a0`, `1 ≡ quotIn a1`), `quotTrunc x y p q r s`; eliminate via `quotRec (z. C) (a. f) eq tr q` (or `quotRec _ ...` / `by { cases q; ... }`); transport uses `coeQuot (i. A, (x y. R)) r r' q`.
- **Homotopy Pushouts (`Pushout A B C f g`):** Constructors `inlP a`, `inrP b`, and `glueP c r` (short 2-arg form auto-filling `f, g` from the expected `Pushout` type, or explicit `glueP f g c r`; `glueP f g c 0 ≡ inlP (f c)`, `1 ≡ inrP (g c)`); eliminate via `pushoutRec (z. C) (a. fl) (b. fr) (c i. fg) x` (or `pushoutRec _ ...` / `by { cases x; ... }`); transport uses `coePushout (i. A, B, C, f, g) r r' x`.

### Swan's Identity Type (`Id A a0 a1`) with strict judgmental `J`

Feijoa provides Swan's cubical Martin-Löf identity type alongside `PathP`:

- **Formation & introduction:** `Id A a0 a1` (code `cId a a0 a1`), `idIn [φ] p` (where `p : Path A a0 a1` must be judgmentally constant under `φ`). Reflexivity is `reflId.{u} := idIn [0 = 0] (<i> x)` in [`examples/surface/Identity.fj`](../examples/surface/Identity.fj).
- **Elimination (`idRec` / `J`) & strict β:** `idRec (y q. C) A a0 d p` (wrapped as `J.{u, v}` in `Surface.Identity`) computes **strictly by `rfl`** on `reflId` even for non-regular motives (`S1`, `Trunc`, `U u`). `Id A a b` is equivalent to `Path A a b` (`Surface.Identity.idEquivPath`) and does **not** satisfy UIP (`Surface.Identity.loop_ne_refl_id`, plus semantic `Feijoa.Model.id_s1_not_uip`).

---

## 5. Batch Tactics (`by { ... }`) & HoTT-Respecting `rewrite`

Inside any `theorem` or `opaque` body, `by { t1; t2; ... }` runs a semicolon-separated sequence of tactics on an explicit goal stack (each goal tracks dimension context `d`, face context `Φ`, local variables `Γ`, and target type).

| Tactic | Effect |
| --- | --- |
| `intro x y ...` | Introduces one or more term binders (`Pi` / `->`) |
| `intro <i>` | Introduces a path dimension binder (`PathP` / `Path` / `=`) |
| `exact e` | Closes the current goal with term `e` |
| `refine e` | Closes the goal with `e`, turning the wildcards `_` that `e` leaves unsolved into new subgoals. `feijoa check` rejects a named hole `?h` here as anywhere else (`UNSOLVED_HOLE`); named holes mark open goals for `--goals` and the LSP |
| `apply f` | Applies `f` to fresh metavariables/subgoals matching the current target |
| `rfl` | Closes a reflexive `PathP`/`Path`/`=` goal with `<i> a` or a reflexive `Id` goal with `idIn [0 = 0] (<i> a)` |
| `sym` | Flips an equality goal `a = b` (or `Id A a b`) to `b = a` (or `Id A b a`) |
| `trans m` | Splits `a = c` (or `Id A a c`) into subgoals `a = m` and `m = c` |
| `ap f` / `cong f` | Reduces `f x = f y` (or `Id B (f x) (f y)`) to `x = y` (or `Id A x y`) |
| `split` | Splits a `Sigma` / `*` goal into two subgoals |
| `cases x` | Case-splits `x` on `Empty`, `Bool`, `Nat`, `Sum`, `List`, `S1`, `Trunc`, `Quot`, or `Pushout` |
| `induction x` | Like `cases x`, binding inductive hypothesis `ih` on recursive branches (`Nat`, `List`) |
| `rewrite p` / `rewrite <- p` | Rewrites occurrences of the LHS (or RHS with `<-`) of `p : a = b` (via cubical `coe`) or `p : Id A a b` (via `idRec`). A goal that a definition names is unfolded until they occur in it |
| `ring C` | Closes `x = y` when it is an identity of commutative rings, for `C : IsCommutativeRing plus mult z o neg` and the carrier of `=` the ring's. Any subterm that is not one of the five operations applied to its arguments is an atom; a `let`-bound name is read as its value. The module imports `Hierarchy.RingTactic`, whose lemmas the emitted proof applies; the kernel checks that proof ([design](design/ring-automation.md)). `ring F, h1, ..., hk` does the same in a field, for `F : IsDecField plus mult z o neg inv`, where each `hj : Path A t z -> Empty` lets `inv t` cancel against `t` (also when `t` is a sum or product written the same way on both sides); it also needs `import Hierarchy.FieldTactic`, and it does not clear denominators |
| `linarith OF` | Closes `lt t s`, `le t s`, `t = s` or `Empty` (or a goal that reduces to `Empty`, such as its code `El (cEmpty l)` under `truncRecProp isPropEmpty`) when it follows by linear arithmetic, for `OF : IsOrderedField plus mult z o neg inv le lt` and the carrier the field's. The goal and the hypotheses may also be given by a definition that unfolds to one of these. It uses every hypothesis in scope of type `lt a b`, `le a b` or `Path A a b` over the carrier; `linarith OF, e1, ..., ek` also uses the terms `ej`, which must have such a type. A product of atoms is one unknown, and `inv E` for a closed numeral `E ≥ 2` is cleared (`e / 2 + e / 2 = e` closes); any other subterm is an atom, a `let`-bound name is read as its value, and the tactic does no case analysis. An equation is proved as two inequalities. The module imports `Hierarchy.LinarithTactic` and `Hierarchy.RingTactic`, whose lemmas the emitted proof applies; the kernel checks that proof ([design](design/linarith.md)) |

### Example: proving commutativity of addition

```text
theorem add_comm (m n : Nat) : add m n = add n m := by {
  induction m;
  sym;
  exact add_zero_right n;
  rewrite add_succ_right n m;
  ap (fun (z : Nat) => succ z);
  exact ih
}
```

### Interactive hole & goal inspection

Insert `?name` inside a term or stop partway through a `by { ... }` block, then inspect live goals via `feijoa check --goals` or `tools/feijoa-lsp-ctl.py goals` / `try`. Batch `feijoa check` strictly rejects any remaining `?hole` (`UNSOLVED_HOLE`).

### Why `rewrite` respects HoTT (no UIP)

For `p : a = b`, `rewrite p` abstracts the rewritten subterm into a line `i. C[p @ i]` and emits explicit `coe`; for Swan `p : Id A a b`, it abstracts into an `idRec` motive `(y q. C[y])` (retaining strict judgmental reduction on `reflId`). If rewriting would require UIP/K (for instance, `theorem bad (p : Path S1 base base) : p = (<i> base) := by { rewrite p; rfl }`, or the analogous self-loop on `Id`), the abstracted motive is ill-typed and rejected cleanly with `REWRITE_MOTIVE_ILL_TYPED`.

---

## 6. Tour of the Unified `examples/surface/` Standard Library

All zero-assumption (`assumptions: []`) libraries form an acyclic graph rooted at one unified, universe-polymorphic **`Foundations.Prelude`**, which every file imports instead of redefining its contents (the examples may still repeat a small helper: `Surface.NatList.add` and `Surface.Quotient.add` have the same body). This section tours the examples; the ported library under `lib/` has its own guide, [lib/README.md](../lib/README.md), with its layout, naming conventions and gate. `Foundations.Prelude` and `Foundations.Equiv` live in [`lib/Foundations/`](../lib/Foundations/), the library's foundations (moved from `examples/surface/` in milestone `M12.1`), so a file in `examples/surface/` is checked with `--root lib`:

- **[`lib/Foundations/Prelude.fj`](../lib/Foundations/Prelude.fj) (`Foundations.Prelude`):**
  - Polymorphic path algebra & connections: `refl.{u}`, `sym.{u}`, `trans.{u}`, `ap.{u, v}`, `transport.{u, v}`, `funext.{u, v}`, `coeCancel.{u}`, `conn0.{u}`, `conn1.{u}`.
  - Homotopy levels, equivalences & univalence: `isProp.{u}`, `isSet.{u}`, `hfiber.{u, v}`, `isContr.{u}`, `Equiv.{u, v}`, `idEquiv.{u}`, `haEquiv.{u, v}`, `ua.{u}`, `uaBeta.{u}`.
  - Closure & dependent-pair lemmas: `Singleton.{u}`, `isContrSingleton.{u}`, `isPropOfIsContr.{u}`, `isPropEmpty`, `isPropUnit`, `isPropPi.{u, v}`, `isPropProd.{u, v}`, `sigmaPath.{u, v}`, `isPropSigma.{u, v}`, `isSetOfIsProp.{u}`, `propEquiv.{u, v}`.
  - Cross-level lifting: `Lift.{u, v}`, `liftIn.{u, v}`, `liftOut.{u, v}`, `liftEquiv.{u, v}`.
  - Booleans & Naturals: `notBool`, `notInvol`, `notCoh`, `negEquiv`, `uaNeg`, `boolDisc`, `true_ne_false`, `isSetBool`, and constructive `NatCode`/`isSetNat`.
- **[`examples/surface/NatList.fj`](../examples/surface/NatList.fj) (`Surface.NatList`):** Natural-number arithmetic (`add_comm`, certified `certAddComm`) and universe-polymorphic `List` functions/theorems (`length.{u}`, `append.{u}`, `map.{u, v}`, `reverse.{u}`, `flatten.{u}`, `append_nil_right.{u}`, `append_assoc.{u}`, `length_append.{u}`, `length_map.{u, v}`, certified `certAppend`).
- **[`examples/surface/LoopSpace.fj`](../examples/surface/LoopSpace.fj) (`Surface.LoopSpace`):** Complete zero-assumption proof of the fundamental group of the circle **`Ω¹(S¹) ≃ ℤ`** (`loopSpaceEquiv`), constructive `isSetInt`, object-language `¬ UIP` (`loop_ne_refl`), and extractable winding-number computations.
- **[`examples/surface/ClosedNumbers.fj`](../examples/surface/ClosedNumbers.fj) (`Surface.ClosedNumbers`):** Integers that the checker computes from loops of the circle, over the homotopy groups in `lib/`: winding numbers, what a map does to the fundamental group, and the first cohomology of the circle.
- **[`examples/surface/Suspension.fj`](../examples/surface/Suspension.fj) (`Surface.Suspension`):** The suspension `Sus A := Pushout Unit Unit A` ([ADR-32](decisions/adr-32-suspensions-from-pushouts.md)), `Sus Empty ≃ Bool`, `Sus Bool ≃ S¹`, 2-sphere `S² := Sus S¹` and `surf`, `coePushout` over `uaNeg`, and certified `certSuspEmptyBit`.
- **[`examples/surface/Truncation.fj`](../examples/surface/Truncation.fj) (`Surface.Truncation`):** `isPropTrunc`, `truncRecProp`, `truncInd`, `Trunc (Trunc A) ≃ Trunc A`, `Trunc Empty ≃ Empty`, `Trunc Unit ≃ Unit`, `Trunc (A * B) ≃ Trunc A * Trunc B`, `Exists`, `isSurj`/`surjComp`, `coeTrunc` over `uaNeg`, and certified Singleton extractions `certTruncBit`/`certTruncTwo`.
- **[`examples/surface/UniversePoly.fj`](../examples/surface/UniversePoly.fj) (`Surface.UniversePoly`):** Higher-universe univalence **`ua.{1}` on `U 0` (`uaLiftU0`) and `U 0 * U 0` (`uaSwapU0`)**, cross-level `isPropLiftUnit`/`liftUnitEquivUnit`, and certified native C `certPolyUA`/`certPolyLiftNat`.
- **[`examples/surface/Identity.fj`](../examples/surface/Identity.fj) (`Surface.Identity`):** Polymorphic Swan `reflId.{u}` & `J.{u, v}`, strict judgmental `J_beta` on non-regular motives (`S1`, a suspension, `Trunc`, `U u`), polymorphic `qinvToEquiv.{u, v}`, **`Id A a b ≃ PathP (_. A) a b` (`idEquivPath`)**, `funextId`, `uaId`/`uaId_beta`, object-language `¬ UIP` for `Id` (`loop_ne_refl_id`), and certified native C `certIdAdd`/`certIdNotByUA`.
- **[`lib/Foundations/Equiv.fj`](../lib/Foundations/Equiv.fj) (`Foundations.Equiv`):** Full equivalence algebra (`equivFun`/`equivInv`/`equivSec`/`equivRet`, `pathToEquiv.{u}`, `compEquiv.{u, v, w}`, `invEquiv.{u, v}`, `uaIdEquiv.{u}`), retract closure of h-levels (`Retract.{u, v}`, `retractIsContr`/`retractIsProp`/`retractIsSet`, `equivIsContr`/`equivIsProp`/`equivIsSet`), `isPropIsContr`, `isPropIsProp`, `isPropIsSet`, `isPropIsEquiv`, `equivPath`, **Propositional Univalence** (`HProp.{u}`, `HSet.{u}`, `propUnivalence.{u}`, `hpropPath.{u}`, `hsetPath.{u}`), and certified `certCompNeg`.
- **[`examples/surface/Conversion.fj`](../examples/surface/Conversion.fj) (`Surface.Conversion`):** One short theorem for each of 13 rules by which the checker finds two terms equal, such as two stuck recursions over the circle whose parts are equal.
- **[`examples/surface/Hedberg.fj`](../examples/surface/Hedberg.fj) (`Surface.Hedberg`):** Direct 1-`hcom` constant-endomap theorem (`isSetOfConstEndo.{u}`), `Dec.{u}`/`Discrete.{u}`, **polymorphic Hedberg's Theorem** (`hedberg.{u} : Discrete.{u} A -> isSet.{u} A`), decidable equality combinators (`decEmpty`, `decUnit`, `decBool`, `decNat`, `decSum.{u, v}`, `decProd.{u, v}`, `decList.{u}`), uniform `isSet` instances (`isSetList.{u}`, `isSetListNat`, `isSetIntHedberg`), and certified native C `certDecEqNat` / `certDecEqListNat`.
- **[`examples/surface/Hopf.fj`](../examples/surface/Hopf.fj) (`Surface.Hopf`):** Cartesian cubical circle multiplication `mulS1 : S1 -> S1 -> S1` & `rotEquiv : S1 -> Equiv.{0, 0} S1 S1`, the **Hopf fibration `Hopf : Sus S1 -> U 0`** (`S¹ → TotalHopf → S²`) via `ua.{0}`, meridian transport (`hopfTransportMerid`), clutching monodromy around `surfMerid`, internal zero-assumption proofs of **`π₂(S²) ≠ 0` (`surfMerid_ne_refl`)** and **non-triviality of `Hopf` (`hopf_not_const`)**, and certified `certHopfWinding` (`+1`).
- **[`examples/surface/Quotient.fj`](../examples/surface/Quotient.fj) (`Surface.Quotient`):** Set Quotients (`isSetQuot`, `quotRecSet`, `quotIndProp`, `quotMap`), `ParityQuot ≃ Bool`, quotient integers `ℤ := (Nat * Nat)/~` with abelian group laws, `zQuotEquivInt`, effectiveness `zQuot_effective`, and certified native C `certQuotParity`/`certZQuotDiff`.
- **[`examples/surface/Algebra.fj`](../examples/surface/Algebra.fj) (`Surface.Algebra`):** Named `structure`/`extends`/`.field` hierarchies (`IsPreorder → IsPoset → IsLattice`, `IsSemigroup → IsMonoid → IsGroup → IsAbGroup → IsRing`, data-carrying `Poset`/`Magma`, distinct `natAddMonoid`/`natMulMonoid` on `Nat`) and certified native C `certMonoidPow`/`certMonoidMul`.
- **[`examples/surface/Pushout.fj`](../examples/surface/Pushout.fj) (`Surface.Pushouts`):** Homotopy Pushouts (`Join`, `Wedge`, `Cofib`, `S³ := Join S¹ S¹`), `Pushout A B Empty ≃ Sum A B`, `coePushout` transport along `uaNeg`, and certified native C `certPushoutBit`.

---

## 7. Verified Program Extraction (`feijoa extract`)

`feijoa extract` checks your `.fj` program, statically residualizes all cubical operations (`com`, `coe`, `fhcom`, `Glue`, `ua`, `S1`, `Trunc`, `Id`/`J`, `Quot`, `Pushout`, monomorphized polymorphic helpers), erases `PathP`/`Id` proof fields, and emits either `--verify` Lean code or a zero-import standalone Lean/C executable.

### Exportability rules

1. **Monomorphic first-order observable signature:** Entry points must have zero free universe parameters (`levelParams = 0`; polymorphic entries are rejected with `NON_DATA_EXPORT_TYPE`, while internal calls to polymorphic helpers in `Foundations.Prelude` monomorphize automatically). Observable inputs and outputs range over arbitrarily nested `Unit`, `Bool`, `Nat`, `Pair` (`*` / `Sigma`), `Sum`, and `List`, with `PathP` and `Id` fields erased automatically.
2. **Assumptions guard:** Entries transitively depending on any `axiom` fail by default with `ENTRY_HAS_ASSUMPTIONS`. Pass `--allow-erased-assumptions` only when an axiom lives strictly in erased proof fields (live runtime axioms still fail with `DEPENDS_ON_AXIOM`).
3. **Static cubical elimination:** Any cubical operation or HIT eliminator stuck on a runtime argument is rejected with `LIVE_CUBICAL_OP`. Pass `--lift-bool` to hoist finite `Bool`-indexed type paths (`coe (i. if b then uaNeg @ i else ...)`) into runtime branches.
4. **Erased input preconditions:** Emitted files carry a certified header (`erased-input-preconditions: none` vs. `yes`). When `none`, `extractToIRWith_noPreconds_sound` certifies unconditional input validity for every JSON argument tuple; when `yes`, the caller is responsible for ensuring the erased source proof preconditions hold.

### Compiling and running a standalone native binary

Follow the [recipe in testing.md §3](testing.md#3-standalone-compilation--native-verification-recipe), which extracts `Surface.LoopSpace.windDecodePos3` and prints `{"inl":3}`. For the addition example, use `examples/surface/NatList.fj` with `--entry Surface.NatList.certAddComm` in the native extraction step, then run the binary on `'[500000, 1]'` to get `500001`.

### Running an entry without compiling it (`--run`)

`feijoa extract <file.fj> --entry <Mod.name> --run '<json-args>'` checks and extracts the entry, then evaluates it inside `feijoa` with the proved `CoreIR` evaluator and prints the result the native program would print; `--run -` reads the arguments from stdin. For example, `feijoa extract --root lib examples/surface/LoopSpace.fj --entry Surface.LoopSpace.windDecodePos3 --run '[]'` prints `{"inl":3}`. No Lean text is printed, elaborated or compiled, so the run does not trust the printer, Lean's elaborator, `lean -c` or `leanc` for this program ([native-tcb.md](design/native-tcb.md)). Arguments that do not decode as the entry's inputs report `INVALID_RUN_INPUT` and exit `1`, as the native program does. `--run` cannot be combined with `--output`, `--verify` or `--stats`.

A long recursion that passes on a changed argument can stop with `Stack overflow detected`. How far it gets depends on where the recursive call stands:

| A turn of the recursion | `--run` | `--run --steps` | Compiled |
| --- | --- | --- | --- |
| Passes every argument on as it is, as `succ k => sub 7 (f k a)` | constant stack | constant stack | constant stack |
| Changes an argument, and the call is the last thing that it does, as `succ k => f k (sub 7 a)` | constant stack | constant stack | constant stack |
| Changes an argument, and has work left after the call, as `succ k => succ (f k (sub 7 a))` | about 11 million turns | about 7 million | more than 30 million |

The numbers are from these three programs over `Nat`, and other programs differ. In the last row each turn needs stack in all three.

### Counting the steps of a run (`--steps`)

Add `--steps` to `--run` to see how much work the program does:

```sh
feijoa extract --root lib examples/surface/StepCounts.fj --entry Surface.StepCounts.merged --run '[[1,3],[2]]' --steps
# {"result":[1,2,3],"steps":86}   (another version of Feijoa may count fewer)
```

A step is one operation of the extracted program or one turn of a loop. The count is of the program after all of the extractor's improvements, so it can differ from what the source suggests. It is the same in every run and on every machine. To see how a program scales, run it on inputs of size `n`, `2n` and `4n`: the steps of a linear program double each time, and those of a quadratic one grow fourfold. The count leaves out the length of numbers, since adding two numbers is one step however long they are, and it is not time ([what a step is](design/program-cost.md#what-a-step-is)).

### Proving what a program costs

Feijoa can write a function that returns the steps of a program for each input, and you prove a bound on that function. [`examples/program_cost/`](../examples/program_cost/README.md) does this for a queue made of two lists:

1. **Write the counting module.** It goes into your project beside your proof, and nobody edits it:

   ```sh
   feijoa extract --root lib examples/program_cost/Queue.fj --entry CostExamples.Queue.answers_nat \
     --steps-module CostExamples.QueueSteps --output examples/program_cost/QueueSteps.fj
   # ok: wrote 'CostExamples.QueueSteps.answers_nat_steps', which counts the steps of 'CostExamples.Queue.answers_nat' -> ...
   ```

   The function returns the steps and the result. Each loop of the program is a definition before it, `answers_nat_steps_loop1` and so on.
2. **Decide what to prove,** from what is known about the algorithm. A queue made of two lists serves `n` requests in O(`n`) steps, although one request can take many. `Programs.StepBounds` has the statement, `GrowsLike`, where `fun n => n` stands for O(`n`) and `length` for the size of the input:

   ```text
   theorem answers_linear : GrowsLike (fun n => n) length (fun cs => fst (answers_nat_steps cs))
   ```
3. **Prove it,** with one lemma for each loop, by induction as for the program itself. For a loop with a few expensive turns, `pay` in the same module is one turn of a proof by the potential method. [QueueCost.fj](../examples/program_cost/QueueCost.fj) uses it. If your program uses the library's queue, a map that is a list, or `run` of a service, their costs are proved already, in `Programs.QueueCost`, `Programs.AssocListCost` and `Programs.ServiceCost`. If it takes its map as an argument, prove the bound for any `CountedMap` of `Programs.MapCost`, as `Programs.RefutationCost` does. `Programs.Credits` has rules that follow the generated function, and `sums` in `Programs.Sums` adds up the steps. If it stops with `OUT_OF_FUEL`, the constants add up to more than about 500: raise `--fuel`. [LimiterCost.fj](../examples/services/LimiterCost.fj) uses these for a whole service.
4. **Check that the bound is about your program:**

   ```sh
   feijoa extract --root lib examples/program_cost/QueueCost.fj --entry CostExamples.Queue.answers_nat \
     --counted-by CostExamples.QueueSteps.answers_nat_steps
   # ok: 'CostExamples.QueueSteps.answers_nat_steps' counts the steps of 'CostExamples.Queue.answers_nat'
   ```

   A success is [proved to mean](design/program-cost.md#what-ties-a-bound-to-the-program) that the function returns the steps of the extracted program for every input. Without this step your theorem is one about some function. After a change of the program, or of Feijoa, it says `NOT_COUNTED`: write the module again and look at the proof. In a Bazel build, `fj_counted_test` in [`bazel/feijoa.bzl`](../bazel/feijoa.bzl) runs it as a test.

Run the program at growing sizes with `--steps` first. That takes a second, and shows whether the bound that you have in mind is true.

**JSON wire format:** Arguments are passed as a JSON array in `argv[1]` or on stdin (`[]` for 0-arg entries): `Unit` ↔ `null`, `Bool` ↔ `true`/`false`, `Nat` ↔ strict RFC 8259 unsigned integer (no leading zeros like `03`), `Pair` ↔ `[a, b]`, `Sum` ↔ `{"inl": a}` / `{"inr": b}`, `List` ↔ `[x1, x2, ...]`.

See [docs/design/extraction.md](design/extraction.md) for the exact proof coverage and native TCB boundary (`EmitLean.lean` pretty-printer, standalone prelude, `lean -c`/`leanc`, and OS runtime).

---

## 8. Common Diagnostics & Quick Fixes

| Diagnostic code | Typical cause | Fix |
| --- | --- | --- |
| `UNSOLVED_META` | Nothing in the declaration determines a `_` or an omitted argument; the error names the argument and points at the function | Add a type annotation `(e : T)` or pass implicits explicitly with `@f` |
| `INSTANCE_NOT_FOUND` | No hypothesis in scope, no parent projection of one and no declared instance has the type of an instance slot `[R : C ...]` | Add an instance binder for the class, declare an `instance def`, or pass the instance with `f {{e}}` |
| `INSTANCE_AMBIGUOUS` | Several candidates of the first tier with a match fit an instance slot: their types differ, the class has no `ishprop_*` proof, or two hypotheses of the class are in scope | Pass the intended one with `f {{e}}` |
| `INSTANCE_DECL_SHAPE` | An `instance def` with an explicit binder, or whose type is not a structure | Make each premise an instance binder `[P : C ...]` and the type a class |
| `INSTANCE_NOT_HYPOTHESIS` | Unification fixed an instance slot to a term that is neither a hypothesis in scope nor a parent projection of one (`wit` in `get {{Box_mk ...}} = ... := wit`) | Pass the instance with `f {{e}}` |
| `METHOD_AMBIGUOUS` | An unqualified name that no binder or global claims is a field of several structures in scope, so it names no one method | Project it from an instance: `e.f` |
| `INSTANCE_BINDER_NOT_CLASS` / `MISPLACED_INSTANCE_ARG` | `[x : T]` where `T` is not a structure; `{{e}}` where the next binder is not an instance binder, or after `@f` | Use `(x : T)` / `{x : T}`; drop the braces or move `{{e}}` to the instance position; under `@f` pass the instance plainly |
| `NOT_COUNTED` | The function given to `--counted-by` is not the one that this version of Feijoa writes for the entry | Write its module again with `--steps-module`, and import `Programs.Steps` from the library of the same version |
| `UNSOLVED_LEVEL_META` | Polymorphic `.{u}` level argument not fixed by context (e.g. `ap` into a raw `Ty` path) | Supply explicit level arguments such as `ap.{0, 0}` or `ua.{1}` |
| `META_SCOPE_ESCAPE` / `META_FACE_ESCAPE` | Metavariable would depend on a later local variable or face hypothesis | Move the placeholder inside the binder/face or annotate the outer type explicitly |
| `REWRITE_MOTIVE_ILL_TYPED` | `rewrite p` attempted a UIP-dependent substitution | Reformulate using `PathP`/dependent transport or `J` (`Surface.Identity`) |
| `RING_FAILED` | `ring C` met a goal that is not an equation in `C`'s carrier, a `C` that is not an `IsCommutativeRing`, a missing `import Hierarchy.RingTactic` (or `Hierarchy.FieldTactic` on a field), a hypothesis not of the form `Path A t z -> Empty` for the field's carrier and zero, hypotheses with a commutative ring, or two sides with different normal forms; for the last it names an inverse whose argument has no non-zero hypothesis, or a compound denominator that would need clearing | Fix the named cause: pass the missing hypothesis, or rewrite the goal so the denominator cancels against itself |
| `LINARITH_FAILED` | `linarith OF` met a goal that is not `lt`, `le` or `=` in `OF`'s carrier nor `Empty`, an `OF` that is not an `IsOrderedField`, a missing `import Hierarchy.LinarithTactic` or `Hierarchy.RingTactic`, a passed term whose type is not an order or equation over the carrier, or a goal that does not follow linearly from the hypotheses; for a strict goal it says when only the non-strict one follows | Pass the missing hypothesis as a term (`linarith OF, h`), weaken `lt` to `le`, or split the cases the goal needs (`linarith` does none) |
| `TACTIC_IN_TRANSPARENT_DEF` | `by { ... }` used inside a transparent `def` | Change `def` to `theorem`/`opaque`, or write an explicit term/`match` body |
| `NAME_CAPTURE` | In a recursive definition, a pattern variable, a `let` or an inner binder hides the function or a parameter from a recursive call. | Rename the shadowing binder (pattern variable, `let` binding, or inner `fun` variable) |
| `SCRUTINEE_NEEDS_NAMED_BINDERS` | A recursive branch uses the matched variable, which there stands for `succ k` / `cons h t`, but a pattern binder is `_` or repeated | Name the pattern binders distinctly (`cons h t`) |
| `NON_STRUCTURAL_RECURSION` | Recursive call does not decrease on `k`/`t`, `match` is not at the body root (outside top-level `let`), an implicit scrutinee was called without `@f`, an outer `let`/explicit motive mentions the scrutinee, or the declaration's own name appears other than in a self-call | Recurse strictly on `k`/`t` with fixed outer parameters, move the `match` to the root, write `@f`, keep the scrutinee out of outer `let`s and `return` motives, or qualify an imported name that equals the declaration's (`LibF.f`) |
| `TYPE_MISMATCH` | An expression has another type than its context expects; the error is at the expression and shows both types. For an implicit argument it shows what was found for it | Correct the expression, or pass the implicit argument or universe level that is wrong explicitly |
| `PATH_BOUNDARY_MISMATCH` | An end of a path, or of a branch for `loop`, `glueP` or `squash`, is not the declared one. For a path `<i> t` the error shows the end that `t` has and the expected one | Compare the two at the end that the error names, or read the goal with `feijoa check --goals` |
| `LIVE_CUBICAL_OP` | Runtime-dependent `coe`/`com`/`hcom`/`s1Rec`/`truncRec`/`idRec` reached extraction | Keep HIT/cubical operations static, or pass `--lift-bool` for finite `Bool`-indexed type paths |
| `OUT_OF_FUEL` (exit `3`) | The elaborator, the kernel, or the comparison of the text with its core reached the depth that `--fuel` allows | Raise `--fuel N` (default `1024`), or simplify deeply nested unfolding |
| `EXTRACT_GAVE_UP` (exit `3`) | 1,000 attempts to translate a term failed and could not be remembered, so extraction could take very long. An attempt is not remembered if its term has 65,536 nodes or more, or if the same term already failed inside that attempt | Look for a part that cannot run, such as a path, inside a deeply nested program, and extract the inner functions first. Please report the program: none is known |

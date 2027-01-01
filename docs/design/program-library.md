# How The Library Of Programming Constructs Should Be Built

**Status:** accepted with the pull request that adds it, 2026-12-30. [ADR-34](../decisions/adr-34-program-library.md) records the decision. Its first two data structures, [finite maps](#what-the-first-entry-changed) and [maps in order](#what-maps-in-order-added), are in `lib/Programs/`, and so are the [parts of a small service](#what-the-small-service-added). The survey, the drafts and the trials it rests on are not public, so this page says what they showed.

**The decision.** The [vision](../vision.md#the-libraries) promises a library of reusable parts for people and agents who write their own certified programs. None existed when this was written. What should an entry look like, and which entries come first?

**The recommendation:**

1. **Give each data structure an interface:** a `structure` that holds its operations and one law for each. Programs and theorems that use the data structure take the interface as an argument.
2. **Test the laws as hard as the programs.** An interface enters the library with two implementations, a client written by someone else, a broken implementation that its laws reject, and a theorem that does not use the interface's own tests.
3. **Test how the running time of each entry grows,** because proofs of its results say nothing about it.
4. **Build first what stops the most programs:** fast division, then tables and maps, with maps that keep their keys in order next. Our judgment then puts checkers for answers that another program found, a queue, message formats and sorting.
5. **Keep univalence in statements and proofs.** Programs call an implementation's operations and never transport.

The order departs from our earlier goals for the first constructs, which put a queue first. The evidence is a survey of topics, with programs that were extracted, run and timed.

## The problem

**Ordinary programs lack two things.** The survey sorted 43 modules that a benchmark, [Vero](../bibliography.md#vero-2026), had taken from real repositories by the first thing that would stop each in Feijoa. Fast look-up stops 10 and fast division or work on bits stops 11. Trees that the author defines stop 4, and 14 need nothing new. A second agent sorted them without seeing this and counted 7, 10, 4 or 5, and 20. The two agree on 14 modules in the first two groups. Both worked from one-line descriptions, so the counts are rough, but both put the same two groups first.

**The drafts so far do not fit together.** A queue, a sorted map, message formats and two sorts are proved. Each states its theorem in its own form, so an author cannot tell from one how to use another.

**Proofs miss two kinds of fault.** Both turned up in the trials for this proposal:

- The first laws for a table mentioned a test for equal keys and did not say what it means. A table that ignores every change satisfied them all. Two clients were proved over them, because their theorems used the same test. The map, whose theorem compares keys in its own way, could not be proved, and that exposed the gap. The first map then had the same gap itself.
- A proved table took almost twice as long for each further change, because it read the old value in two places. The laws hold for it.

This serves the vision's goal of [certified programming constructs](../vision.md#the-libraries) and proposes an answer to its [first open question](../vision.md#open-questions).

## The design

### An entry

An entry is a folder with these parts. The library modules live in `lib/Programs/`, and the clients and the wrong implementations in a folder of `examples/`.

| Part | What it holds |
| --- | --- |
| Interface | One `structure`: a type for the data, its operations, and one law for each operation. Each law says what an observation returns after the operation |
| Simple implementation | The plainest one that satisfies the laws, such as a function for a table. It can be run, and other programs are tested against it |
| Fast implementation | One or more, each a value of the same structure |
| Facts | What follows from the laws alone, proved once for every implementation |
| Clients | At least two small programs with theorems, one of them written by someone who did not design the interface. They take the implementation as an argument |
| A test of the laws | An implementation that is wrong on purpose, and the law that rules it out. Also one theorem about reading back what was written that does not mention the interface's own tests |
| Timing | Each operation at two sizes or more, with the growth that is expected. For a map that includes the same key many times, large keys, and keys that all land in one place. [Pull request 596](https://github.com/d2b4/feijoa/pull/596) proposes how to state and prove a cost. Where an entry has such a proof, it replaces the timing |

This is the interface for a table from the trial:

```text
structure Table (K : U 0) : U 1 where
  F : U 0 -> U 0;                                        -- the type of a table that holds values of type V
  eq : K -> K -> Bool;
  eq_refl : Pi (k : K) -> eq k k = true;
  eq_path : Pi (j k : K) -> (eq j k = true) -> j = k;
  all : Pi (V : U 0) -> V -> F V;                         -- the same value everywhere
  get : Pi (V : U 0) -> F V -> K -> V;
  upd : Pi (V : U 0) -> K -> (V -> V) -> F V -> F V;      -- change the value at one key
  get_all : Pi (V : U 0) -> Pi (v : V) -> Pi (k : K) -> get V (all V v) k = v;
  get_upd : Pi (V : U 0) -> Pi (k : K) -> Pi (g : V -> V) -> Pi (m : F V) -> Pi (j : K) ->
    get V (upd V k g m) j = sel (eq j k) (g (get V m j)) (get V m j)
end
```

**What a client sees.** `hist (T : Table K) (xs : List K) : T.F Nat` counts how often each key occurs. Its theorem says that `T.get Nat (hist T xs) k` is the count of `k` in `xs`, for every `T`. Swapping the implementation changes the argument, and neither the client nor its proof.

**Building from parts.** `onPair S T` makes a table for pairs of keys from two tables, with its laws. A table for keys of eight bits is `onPair` applied to tables for one bit. The trial also has an interface `Dict` for maps, with find, put and delete. It makes one from a table and a list in each place, and its proof uses the table's laws and nothing about any one table. The other implementation is a function. One client of both interfaces was written by an agent that had designed neither.

**A stronger interface extends a weaker one.** Some tables are equivalent to functions from their keys, and a second interface, `TablePath`, asks for that separately. The first version put it into `Table`, which shut out a default value with a list of changes, although no client needed the equivalence.

### Rules for laws

- **Every operation is mentioned by a law, the tests included.** A law that uses `eq` needs laws that say what `eq` is.
- **A side condition that must always hold goes into the type,** as an equation to `true` that extraction erases. The sorted map in the drafts does this. A condition on one call, such as "enough steps were allowed", stays a hypothesis of the theorem.
- **Everything that has to agree is fixed once.** The first map took its bucket function again at each call. Writing with one and reading with another lost every entry.
- **Two implementations need not be equal types.** Where each is equivalent to the model, prove the equality once and use it in statements. Where they are not, as for a queue or a map made of lists, the laws relate observations only.

### Rules for programs that run

These follow from how extraction works at `1322fb8`, and each can go when its cause does.

- Name a slow value with `let` when you use it more than once. It is then [computed once](extraction.md#arguments-computed-once-593).
- Do not call a recursive result in a branch that may not need it without delaying it, by making it a function of a dummy argument.
- Do not use a recursive result under a condition inside another expression, such as `match (match b with | true => rec t | false => none end) with …` or `f (cond b (rec t) x)`. The compiled recursion then [visits the whole list](https://github.com/d2b4/feijoa/issues/684), also where the source stops early. Put the condition on the outside, or write a loop that carries its answer along. Time each operation on a large structure, because no proof shows this.
- Do not transport between implementations in a program. The extractor refuses most of these.

### What this does not promise

- **No bound on time.** A timing test catches growth that is far off, on the sizes it runs. It proves nothing. An entry that claims a cost says so and proves it.
- **No hiding.** A client can look inside `T.F` when it names one implementation. Only taking the interface as an argument stops it.
- **No warning about large keys.** The code for a table doubles with each bit of the key. Eight bits took 5 to 9 seconds to extract, and ten took 55. Nothing tells the author.
- **No list of keys.** A client cannot total a table or print it, because the laws do not say which keys there are. That needs a further interface with a list of keys and a law that it is complete.
- **No fast map for every set of keys.** The map in the trial is correct for all keys. It is fast only when its function spreads them: 16,000 keys took 0.10 s below 2<sup>30</sup>, and 11.2 s when all were multiples of 256.

## The order

The rule follows from the vision's description of the library: take next the part that would help the most users' programs. The sample of 43 modules supports the first three entries. The rest are our judgment.

| Order | Entry | Why here | State |
| ---: | --- | --- | --- |
| 1 | **Fast division,** with remainder and tests of single bits | It comes first for 11 of 43 modules in one sorting and 10 in the other. It is short and needs no interface | [Issue 586](https://github.com/d2b4/feijoa/issues/586), to be fixed in the extractor, see [below](#entry-1-is-the-extractors-to-fix). A library version is tried and proved. It divides numbers of 4,000 digits by numbers of 2,000 in 0.03 s |
| 2 | **Tables, and maps without order** | Look-up comes first for 10 modules in one sorting and 7 in the other. At most six of the ten could use such a map | **Done:** `Programs.FiniteMap` and its two implementations ([what changed](#what-the-first-entry-changed), [report](../experiments/m12-10-finite-maps.md)) |
| 3 | **Maps that keep keys in order** | Sorted containers, overlaps of intervals and longest prefixes need it. So trees come up here, as a means | **Done:** `Programs.OrderedMap` and its two implementations ([what they added](#what-maps-in-order-added), [report](../experiments/m12-12-ordered-maps.md)) |
| 4 | **Checkers of answers** from other programs, with one worked case | The shortest theorems, and slowness matters least | **Done** for SAT solvers and as an interface for others: `Programs.Checker` and `Programs.SatChecker` ([what they added](#what-checkers-added), [report](../experiments/m12-16-checkers.md)). The [backlog entry on protocols](https://github.com/d2b4/feijoa/issues/464) keeps its label and does not start because of this |
| 5 | **A queue, with clients written as machines** | It carries state, which every service needs. No module in the sample waits for it | **Done:** `Programs.Queue` and `Programs.Service` ([what they added](#what-the-small-service-added), [report](../experiments/m12-14-small-service.md)) |
| 6 | **Message formats** | Proof adds much, because someone else chooses the input. They want maps and numbers first | **Done** for formats with one encoding of each value: `Programs.Format`, `Programs.NumberFormat`, `Programs.LimitFormat` and `Programs.Wire` |
| 7 | **Sorting** | Tests already check a sort well | Drafted |

Trees that authors define stop 4 modules in both sortings, three of them syntax such as JSON. They can be built from lists now. Packaging that as an entry is worth doing when the first user needs it.

**A small service comes before entry 4:** one program that decodes a request and updates a map and a queue, each taken as an argument. It tests whether statements with several interfaces can be read and extracted, before more of them exist. It is [done](#what-the-small-service-added).

The queue moves from first to fifth. It was first because everything after it used machines. The trials for tables and checkers needed none, so that reason is gone.

### Entry 1 is the extractor's to fix

[Issue 586](https://github.com/d2b4/feijoa/issues/586) records that `nat_div`, and what uses it, takes one step for each unit of the number divided. There are three ways to cure it.

| Way | What it gives | What it costs |
| --- | --- | --- |
| **The extractor recognizes the loop,** as `optNat` does for addition, subtraction and comparison | `nat_div`, `nat_mod` and `nat_gcd` become fast as they stand, with the theorems that `lib/` already proves about them. Nobody states a number of steps | A division operation in `CoreIR`, and a proof that the loop computes it. Division written in another shape stays slow without a warning |
| A second function in the library, as in the trial | Works today, with no change to the extractor | Every program and theorem that uses `nat_div` is rewritten to gain from it, and the caller says how many steps to allow |
| A faster definition of `nat_div` in `lib/` | One function, fast however it is extracted | The theorems that rest on the present definition are proved again, and the file moves away from the Quince file it was ported from |

**We take the first.** Eight files of `lib/` use these functions, and the other two ways ask authors or old proofs to change. The extractor writes the loop as one `natFoldFun` whose step only counts down and starts again, which is the kind of shape that `optNat` already looks for. `Nat.div` and `Nat.mod` would join `Nat.add`, `Nat.sub` and `Nat.mul`, whose compiled form is trusted with the Lean compiler. Nobody has written this pass or its proof. If the proof turns out hard, the trial's function is the fallback.

**What entry 1 then adds to the library** is what programs need around division: tests of single bits, and operations that combine two numbers bit by bit. **What it leaves of issue 586** is powers, and reading and printing long numbers. RSA and elliptic curves need fast powers modulo a number too. Those can be library code that squares and halves, once halving is fast. Reading and printing belong to the program's runtime.

Each entry is its own pull request. Whoever takes the next one may change the order, if the reason is written there.

## What others do

| Library | How a client is written | How an implementation is swapped |
| --- | --- | --- |
| [Isabelle Collections Framework](../bibliography.md#lammich-and-lochbihler-2010) | Against an abstract type whose operations are specified by a function to a mathematical set or map. Further operations are derived once from a few basic ones | Prove the same laws for another structure. Clients keep their proofs |
| [EiffelBase2](../bibliography.md#polikarpova-et-al-2015) | Against class contracts that speak of a mathematical sequence, set or map | Through inheritance from an abstract class |
| [Rattle's collections](../bibliography.md#rattle-2026) | Against contracts on one concrete type, such as `HashMap`, stated in a cubical type theory | The client changes, because it names the type |
| [Lean's maps](../bibliography.md#lean-maps-and-sets) | Against one concrete type, with lemmas stated by simpler models | The client changes, because it names the type |
| [Rocq's `FMap`](../bibliography.md#rocq-finite-map-interface) | Against a module type: operations, and laws about which key has which value | Apply the client's functor to another module |
| [std++](../bibliography.md#std) | Against a class of operations and laws, `FinMap`. Its facts are proved once for every instance | Another instance of the class |
| [Agda's standard library](../bibliography.md#agda-standard-library-maps) | Against one concrete type, a balanced tree, with lemmas about membership and look-up | The client changes, because it names the type |
| [Cedar](../bibliography.md#disselkoen-et-al-2024) | Against an executable model in Lean | The fast program is separate, written in Rust, and compared with the model on random inputs |

**The systems differ on when two maps are equal.** If two maps answer every look-up alike, are they equal?

| System | Answer | What it costs |
| --- | --- | --- |
| std++ | Yes. `map_eq` is a law of `FinMap` | Each implementation has one form for each map. `gmap` is a tree whose shapes allow no second form, and keys need an encoding as binary numbers |
| Lean | No for `HashMap` and `TreeMap`. Yes for separate types such as `ExtHashMap`, which are quotients | The extensional types lose "the ability to iterate freely", because an iteration could tell equal maps apart. The manual advises them "only when needed for verification" |
| Rocq's `FMap` | No. `Equal` is a relation, defined by equal look-ups | Clients reason up to that relation |
| Agda's standard library | Not in the parts we read, which have look-up lemmas and no such law | |
| [Angiuli et al.](../bibliography.md#angiuli-cavallo-mörtberg-and-zeuner-2021), in Cubical Agda | Yes, after a quotient. Two implementations of multisets become equal types, and theorems move between them | Every operation has to respect the quotient |

**`Dict` answers no, like Rocq and Lean's plain maps.** A law like `map_eq` would shut out the map made of lists, where the order of insertion shows. A quotient would restore it, but the extractor refuses the programs that we tried over one. `Table` does not ask for it either, and `TablePath` offers it where the implementation has one form for each table. A client that needs equal maps takes that stronger interface.

std++ is the nearest in form: an interface of operations and laws as a value, in a type theory, with its facts proved once. We follow it there and not on `map_eq`.

**We adopt the Isabelle design:** an abstract type with a function to a model, one law for each operation, generic algorithms, and clients that see only the laws. We change four things.

- **Well-formedness goes into the type.** Isabelle's laws carry a side condition that the structure is well formed. In Feijoa it can be an equation inside the type, which extraction erases. The first drafts do this for a sorted map.
- **The interface is an ordinary argument.** Isabelle uses locales and code-generator settings. Feijoa's [structures](../guide.md) already are values, and [ADR-18](../decisions.md#adr-18-no-ml-style-modules-or-functors-for-now) decided against modules for that reason.
- **One structure holds all the operations.** Isabelle gives each operation its own locale, so an implementation may leave some out. We start with one structure because it is one argument, and split it when an implementation needs that.
- **The model is kept as a runnable implementation,** which is what Cedar gains from its Lean model.

**Rattle is the closest system.** Its proofs reach the executable, and Feijoa's stop at an intermediate program. It covers much that Feijoa's library could: hash maps, ordered maps, queues, files and threads, with contracts proved in Cartesian cubical type theory. Feijoa should not repeat its low-level parts or compete with its speed. Two things differ. A Rattle contract "cannot yet call Rattle functions directly", so a function that a specification needs is written a second time and proved equal, while a Feijoa function is its own specification. And the solvers in its library follow the same pattern as entry 4 in the order: an unproved search, and a proved test of what it found.

**What we did not find** is a comparison of the ways to state an interface that measures later cost. The survey says where we looked, and is not public.

## Alternatives

- **Do nothing, and add programs as they come.** This is what the drafts did, and each chose its own form of statement. It costs nothing now, and every user pays for it later.
- **One concrete type for each structure, with lemmas, as Lean's library does.** This is simpler to write and to read. A client that names the sorted-list map must be proved again when a tree replaces it. It is the better choice where only one implementation is ever expected, such as the operations on numbers, and we use it there.
- **ML-style modules,** as Rocq's `FMap` uses. [ADR-18](../decisions.md#adr-18-no-ml-style-modules-or-functors-for-now) names three findings that would reopen modules. The trial met none of them: tables for one bit, pairs and bytes are values, so nothing is copied or checked twice in source. Clients that take the interface as an argument cannot see the representation. The structure lives in `U 1`, and that got in the way nowhere.
- **Write clients against the model and move them to the fast version by transport.** The queue trial tried this. Fast structures are rarely equivalent to their models, and the extractor refuses many programs that transport.
- **A refinement tool,** which turns a program over sets into one over trees together with a proof that they agree, as Isabelle's [Autoref](../bibliography.md#lammich-2013) does. It saves most for large algorithms. The library has none yet, and the interface above does not get in its way.
- **Start with sorting or balanced trees,** as most collections of verified programs do. Testing already checks sorting well. A tree is worth a trial as an implementation of maps in order, and needs the interface first.
- **Follow the literature's favourite programs,** or the largest subjects in the Archive of Formal Proofs. Both show what authors liked to verify, and the archive's most used entries are plain ones such as list indexing, printing, matrices and collections.
- **Fix speed in the extractor first,** with arrays and shared values. That helps every program and costs far more than library code. The trials show that a first version of both missing abilities needs no such change. Division is the exception that we make, because it needs one more pass of a kind that exists, and `lib/` already depends on the slow function.

## Costs

- **More arguments.** Each client carries its interface, and laws name the implementation's type by a field. The trial's largest client uses two interfaces and has 33 lines with its proof. The [services](#what-the-small-service-added) use a map, a queue and a format. Nobody has tried more here. EiffelBase2's authors could verify 84% of over 200 client methods, and the failures were in classes that use up to seven structures at once.
- **Longer extraction.** Extraction writes out a copy of the implementation at each use. The survey's program with a map of 256 lists takes 5 to 9 seconds to extract. With 16 lists it takes under a second, so 16 is the better default.
- **An entry costs more to write than one implementation.** The plain implementation is about five lines for the table and for the map. The client written by another agent earned its cost: it exposed faults that we had missed.
- **Changing a law breaks every implementation.** Adding the two missing laws for `eq` meant editing four implementations.
- **An implementation must supply every operation.** One that cannot delete is no `Dict`. If such cases come up, split the interface as `TablePath` does.
- **Timing tests can be flaky.** They should compare growth between sizes and allow a wide margin. The one for maps is in `tests/extraction.sh`, with a limit of about a hundred times what it needs.

## What the first entry changed

Finite maps are the first entry that was built ([`M12.10`](../experiments/m12-10-finite-maps.md)). It keeps the form of an entry and the rules for laws, and changes the interfaces above:

- **One interface, `FiniteMap`, takes the place of `Table` and `Dict`.** One operation `alter` stands for every change at one key, and the operations to write and delete are derived from it.
- **It lists its entries,** with laws that the list is complete and has no key twice. A total over them is proved not to depend on the implementation.
- **The test for equal keys is a structure of its own, `KeyEq`,** so tests for pairs and lists are built from those for their parts.
- **The fast implementation is a tree over the digits of a hash.** Its code grows by the same amount with each level, where the code for a table doubled with each bit of the key. So the limits below on large keys and on lists of keys are gone for maps. Keys with the same hash still share one place.

Start the next entry from `lib/Programs/FiniteMap.fj` and not from the trial shown here.

## What maps in order added

Maps that keep their keys in order are the second data structure ([`M12.12`](../experiments/m12-12-ordered-maps.md)). They keep the form of an entry and add four things:

- **An interface can extend another.** `OrderedMap` extends `FiniteMap`, so every fact and every client of finite maps works for it. A program writes `D.toFiniteMap` where a finite map is asked for.
- **The laws compare each operation with the same operation on the sorted list of entries.** So the list of entries is the model, and two maps with the same look-ups answer every question alike.
- **The shape of a fast structure is part of its type.** The proof that the tree is balanced is stored with it, and extraction erases it. A bound on the number of comparisons then holds for every map that a program can build.
- **A tree can be fast without a type of trees.** A tree with a fixed number of levels is built by recursion on that number, over a structure that holds a type and its operations. With 8 to 16 subtrees in each row, six levels are enough for some ten millions of entries. Its rows are lists, so it takes 3 times as long as Lean's `Std.TreeMap` at 100,000 entries, and 9 times at a million.

**Timing found what the proofs could not.** The first version was proved right and balanced, and two of its operations read the whole map once they were extracted. The [rule above](#rules-for-programs-that-run) about conditions inside other expressions comes from it.

## What the small service added

Two services in [`examples/services/`](../../examples/services/README.md) take a map and a queue as arguments, and formats that turn requests into bytes ([`M12.14`](../experiments/m12-14-small-service.md)). Queues and formats keep the form of an entry. The rest is new:

- **A program that keeps a state is a `Service`:** a type of states, a first state and a step. Its specification is a second service that is easy to read. `InStep` relates the states of the two, and one theorem about a single step gives equal replies to all requests.
- **Statements with several interfaces stay readable.** Each theorem takes the map and the queue as ordinary arguments, and names no implementation. Nothing here calls for instance arguments.
- **A format is a value with laws, like a map.** `pair_of`, `either`, `list_of` and `as_type` build formats from formats, so the author of a service proves nothing about bytes. The laws give each value one encoding. That excludes many formats in use, such as Protocol Buffers ([comparison](../experiments/m12-14-small-service.md#how-others-do-it)). A format that others have fixed needs a weaker interface, without the law `enc_dec`. We add it when a program needs it.
- **An interface needs a way to look without taking.** A client that called `pop`, looked, and kept the old queue took quadratic time, because the fast queue is fast only when each queue is used once. `first` repairs it. Ask of each operation of a new interface what a client loses if it throws the result away.
- **The library's operations come with their cost.** `Programs.QueueCost` and `Programs.AssocListCost` have the steps of the queue and of the map that is a list, and `Programs.ServiceCost` adds up a whole run from one theorem about a step. [`LimiterCost.fj`](../../examples/services/LimiterCost.fj) uses them for a service, and its bound is about the program that runs. The tree on which the services run and the bytes have no such bounds yet.
- **Input that strangers send needs a limit on its numbers.** A message with one number of 65,000 digits took half a second to read (#716), and no law shows it. `number_upto` and `list_upto` in `Programs.LimitFormat` stop after some digits, and the limit is in the type of the values.
- **Keys that strangers choose need an ordered map.** A client can choose names that share a hash, and `HashMap` then takes quadratic time. The services first ran on it, and 20,000 such names took 8 s, against 0.2 s over `b_tree nat_order` ([times](../experiments/m12-14-small-service.md#names-that-share-a-hash)). The laws of a map say nothing about time, so no proof shows it. `for_keys` makes an ordered map fit a client that asks for a finite map with its own test for equal keys.

## What checkers added

`Checker Right` is a test of answers that other programs compute ([`M12.16`](../experiments/m12-16-checkers.md)). A SAT solver is the worked case, and [`examples/checkers/`](../../examples/checkers/README.md) has graph colouring and shortest paths.

- **The interface is a test with two proofs.** `sound` says that nothing wrong passes. `complete` says that each right answer has a reason that passes, and without it a test that refuses everything would do. The second proof can be the longer one, when the reason is what an algorithm computes.
- **A value of the interface is a whole program, and not a part of one.** So the table of [parts of an entry](#an-entry) reads differently: the implementations are checkers for different questions, and the simple one is `of_test`, for a claim that a program can test without help.
- **Questions are put in terms of other questions.** `through` takes a function that writes a question as a formula, and a proof that the formula means the same. The checker computes the formula itself, so whoever searches may have a wrong copy of it and is then refused.
- **A test serves in a proof too.** The theorem is `K.sound x w (<i> none)`, and Feijoa runs the test when it checks it. Take `list_map_of` there, because the hash map runs out of fuel.
- **A bound on the steps is proved once for all maps.** `CountedMap D` says what a look-up and a change in the map `D` cost, and `refute_bound` bounds the checker for SAT proofs by what it has to read times that cost. The list has its `CountedMap` in [`Programs.ListMapCost`](../../lib/Programs/ListMapCost.fj). The tree has none yet (#734).
- **One look-up in the source is one copy of the map's code.** The checker for SAT proofs reads and writes each of its two maps at one place. To get there, the changes that a step asks for wait in a list until the next step begins.

## Matrices are lists of rows

A program holds a matrix as the list of its rows, `List (List A)`, and [`rows_product`](../../lib/Programs/MatrixProduct.fj) multiplies two. This is one concrete type, and not an interface with laws as for maps.

**Why no interface yet.** An interface pays when a client may want another implementation. The extractor has lists and no arrays, and no other way that we timed is faster for large matrices ([below](#why-the-product-goes-by-rows)). So one implementation is expected for now, and then [one concrete type with lemmas](#alternatives) is the better choice. The model is there already: `rows_product_correct` says that the program computes `matrix_mult`, whose matrices are functions, so a client reasons with the laws of `Algebra.Matrix` and not about lists.

**What this gives up:**

- A client that names lists of rows must change if a later program holds matrices in arrays, or keeps only the entries that are not zero.
- The type does not say that all rows have the same length. `rows_product_correct` speaks of lists that come from a matrix. For others, the program stops at the end of the shorter list and says nothing.

**What would change it:** arrays in the extractor, or a client with sparse matrices. Then the operations and their laws become a structure, with matrices as functions for the model, and this program is its simplest implementation.

**What others do:**

- [LAProof](../bibliography.md#kellison-et-al-2023), a Rocq library about the rounding errors of linear algebra programs, holds a matrix as a list of rows too, and connects its operations to MathComp's matrices by proofs. It gives the reason that we have: lists stand between the concrete types that programs use and the abstract ones that suit proofs of general properties.
- [CoqEAL](../bibliography.md#cohen-dénès-and-mörtberg-2013) also holds a matrix as a list of rows. It multiplies by transposing the second matrix and folding each row with each column, and proves that this agrees with MathComp's product. [Coq-HoTT](../bibliography.md#coq-hott)'s matrices are lists whose length is part of the type, and its product looks each entry up. We know both from [a review of this change](https://github.com/d2b4/feijoa/pull/699#pullrequestreview-6573729859), which read their source files, and have not read them ourselves.

### Why the product goes by rows

CoqEAL's way is by columns, and so we timed it as well, extracted in the same way ([Columns.fj](../experiments/m12-13-modules-matrices/Columns.fj)). It is a little faster for small matrices and slower for large ones:

| Two matrices of | By rows | By columns |
| --- | ---: | ---: |
| 100 by 100 | 0.014 s | 0.012 s |
| 200 by 200 | 0.066 s | 0.057 s |
| 400 by 400 | 0.430 s | 0.507 s |
| 800 by 800 | 3.12 s | 4.38 s |

These are times of native programs compiled with `-O3`, reading the input included, the best of three runs on a cloud machine ([run.py](../experiments/m12-13-modules-matrices/run.py)). Two programs written by hand in Lean change places between 200 and 400 as well. We have not looked for the reason. Looking each entry up is far slower: 5.7 s at 200 by 200.

**Its cost is not proved.** [Program cost](program-cost.md#what-the-author-does) says how to prove how many steps it takes. `tests/steps.py` counts the steps of the product, about 25 for each multiplication at 20 by 20, and fails if they grow faster than the third power of the size. `tests/extraction.sh` puts a limit on its time.

## What is open

- **Does the order hold?** If authors of three real programs name other obstacles, follow them. A second reader who sorts the 43 modules differently would also change it.
- **Do programs with more than three interfaces stay readable?** The [first services](#what-the-small-service-added), with a map, a queue and a format, do. If the statements of a larger one cannot be read, try instance arguments ([ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower)) before modules.
- **Should maps be built in?** An array or a map in the extractor would be faster and would add to what has to be proved. Take it up when a real program is too slow with the maps above, which give the baseline. For maps in order an array would gain more: at a million entries they take 9 times as long as Lean's, and most of that is [reading memory](../experiments/m12-12-ordered-maps.md#where-the-factor-comes-from).
- **Should extraction name types?** It would remove a limit reported here, and change no promise.
- **What would undo the design:** an entry whose client needs to know the implementation. Then its interface is wrong, or this way of writing interfaces is.

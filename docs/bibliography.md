# Bibliography

This document lists the papers, theses, systems and standards that Feijoa's design draws on. Each entry gives the work's details, a stable link, and a line on what the work means for Feijoa, naming the decision, rule-sheet section or module it informs where there is one. Other documents cite a work by linking to its entry here, so a work's details live in one place. [Terminology](terminology.md) uses these works to choose Feijoa's names.

An entry added after 2026-12-12 says how much of the work was read. Where an entry gives a stored copy, the file is in the sponsor's private store under that digest. The digest lets anyone who has the work check that it is the same file. For each entry present on that date, we checked the bibliographic details against the work or its publisher's record and the description against the work's text and the Feijoa files it names.

Entries are grouped by topic and ordered by year within a group. To add one, check its link and its details against the work or its publisher's record rather than from memory, give a DOI or arXiv identifier where one exists, and mark preprints and theses as such.

## Cubical type theory

### Bezem, Coquand and Huber 2014

Marc Bezem, Thierry Coquand and Simon Huber. *A Model of Type Theory in Cubical Sets.* TYPES 2013, LIPIcs 26, pp. 107–128, 2014. [doi:10.4230/LIPIcs.TYPES.2013.107](https://doi.org/10.4230/LIPIcs.TYPES.2013.107)

A model of dependent type theory in cubical sets with a universe in which an equivalence between types gives an equality; it precedes the cubical type theories below.

### Buchholtz and Morehouse 2017

Ulrik Buchholtz and Edward Morehouse. *Varieties of Cubical Sets.* RAMiCS 2017, LNCS 10226, pp. 77–92, 2017. [doi:10.1007/978-3-319-57418-9_5](https://doi.org/10.1007/978-3-319-57418-9_5) · [arXiv:1701.08189](https://arxiv.org/abs/1701.08189)

Defines a family of cube categories that vary in their structural rules (contraction gives diagonals), connections and reversal, and proves which of them are test categories, whose cubical sets model classical homotopy theory.

### Cohen et al. 2018

Cyril Cohen, Thierry Coquand, Simon Huber and Anders Mörtberg. *Cubical Type Theory: A Constructive Interpretation of the Univalence Axiom.* TYPES 2015, LIPIcs 69, 5:1–5:34, 2018. [doi:10.4230/LIPIcs.TYPES.2015.5](https://doi.org/10.4230/LIPIcs.TYPES.2015.5) · [arXiv:1611.02108](https://arxiv.org/abs/1611.02108)

The De Morgan cubical type theory. Its §4.5 defines composition in the natural numbers by recursion on matching constructors (`0` with `0`, `s` with `s`); [Angiuli et al. 2021](#angiuli-et-al-2021) §2.13 adopts this for booleans as its second option, which Feijoa follows ([ADR-09](decisions.md#adr-09-discrete-type-com-rules-without-equality-reflection)).

### Orton and Pitts 2018

Ian Orton and Andrew M. Pitts. *Axioms for Modelling Cubical Type Theory in a Topos.* Logical Methods in Computer Science 14(4), 2018. [doi:10.23638/LMCS-14(4:23)2018](https://doi.org/10.23638/LMCS-14%284:23%292018) · [arXiv:1712.04864](https://arxiv.org/abs/1712.04864)

Expresses the cubical-sets model of [Cohen et al. 2018](#cohen-et-al-2018) in the internal type theory of a topos, using a few weak axioms on the interval object.

### Licata et al. 2018

Daniel R. Licata, Ian Orton, Andrew M. Pitts and Bas Spitters. *Internal Universes in Models of Homotopy Type Theory.* FSCD 2018, LIPIcs 108, 22:1–22:17, 2018. [doi:10.4230/LIPIcs.FSCD.2018.22](https://doi.org/10.4230/LIPIcs.FSCD.2018.22) · [arXiv:1801.07664](https://arxiv.org/abs/1801.07664)

Constructs a universe that classifies the fibrations of the [Cohen et al. 2018](#cohen-et-al-2018) model, working in an internal language extended with a modality and assuming the interval is tiny.

### Huber 2019

Simon Huber. *Canonicity for Cubical Type Theory.* Journal of Automated Reasoning 63(2), pp. 173–210, 2019. [doi:10.1007/s10817-018-9469-1](https://doi.org/10.1007/s10817-018-9469-1) · [arXiv:1607.04156](https://arxiv.org/abs/1607.04156)

Proves canonicity for cubical type theory: a natural number in a context of dimension variables only is judgmentally equal to a numeral.

### Angiuli 2019

Carlo Angiuli. *Computational Semantics of Cartesian Cubical Type Theory.* PhD thesis, Carnegie Mellon University, technical report CMU-CS-19-127, September 2019. [PDF](https://www.csd.cs.cmu.edu/sites/default/files/phd-thesis/CMU-CS-19-127.pdf)

Justifies Cartesian cubical type theory by a computational semantics that generalizes Allen's Nuprl semantics to Cartesian cubical sets, with types as partial equivalence relations (PERs) on terms, and proves canonicity. `Feijoa/Model` is also a cubical PER model ([model design](design/model.md)).

### Cavallo, Mörtberg and Swan 2020

Evan Cavallo, Anders Mörtberg and Andrew W. Swan. *Unifying Cubical Models of Univalent Type Theory.* CSL 2020, LIPIcs 152, 14:1–14:17, 2020. [doi:10.4230/LIPIcs.CSL.2020.14](https://doi.org/10.4230/LIPIcs.CSL.2020.14)

A cubical-set model of univalent type theory that needs neither diagonal cofibrations nor connections, and recovers the Cartesian and De Morgan models as special cases.

### Angiuli et al. 2021

Carlo Angiuli, Guillaume Brunerie, Thierry Coquand, Robert Harper, Kuen-Bang Hou (Favonia) and Daniel R. Licata. *Syntax and models of Cartesian cubical type theory.* Mathematical Structures in Computer Science 31(4), pp. 424–468, 2021. [doi:10.1017/S0960129521000347](https://doi.org/10.1017/S0960129521000347)

Feijoa's object theory ([ADR-02](decisions.md#adr-02-cartesian-cubical-type-theory-as-the-object-foundation)). The [rule sheet](design/rule-sheet.md) follows its dimension terms and cofibrations (§§2.3–2.4), Kan operations and path types (§§2.7–2.10), `Glue` types and universes (§§2.11–2.12), and identity types (§2.16); [rule sheet §9](design/rule-sheet.md#9-provenance-and-departures) records where Feijoa departs. For booleans, §2.13 offers three Kan operations: equality reflection, composition on matching constructors following [Cohen et al. 2018](#cohen-et-al-2018), and treating the type as a higher inductive type with formal compositions. Feijoa takes the second for `Bool`, applies the same rule to `Nat` and sums, and otherwise keeps a formal `fhcom` ([ADR-09](decisions.md#adr-09-discrete-type-com-rules-without-equality-reflection)).

### Sterling and Angiuli 2021

Jonathan Sterling and Carlo Angiuli. *Normalization for Cubical Type Theory.* LICS 2021, pp. 1–15, 2021. [doi:10.1109/LICS52264.2021.9470719](https://doi.org/10.1109/LICS52264.2021.9470719) · [arXiv:2101.11479](https://arxiv.org/abs/2101.11479)

Proves normalization for Cartesian cubical type theory with functions, pairs, paths, `Glue` and the circle, without universes. Its Theorem 43 shows that injectivity of function types is admissible: adding the rule proves no new equations. [Sterling 2021](#sterling-2021) extends both. The result is the reason [ADR-02](decisions.md#adr-02-cartesian-cubical-type-theory-as-the-object-foundation) gives for choosing it. Feijoa's circle rules follow the constructors and eliminator in its §2 and Figure 2 ([rule sheet §9](design/rule-sheet.md#9-provenance-and-departures)); the paper leaves the Kan operations' computation rules to [Angiuli et al. 2021](#angiuli-et-al-2021). The [kernel design](design/kernel.md) treats full conversion completeness for Feijoa's kernel as equivalent to this result and keeps it separate from what Feijoa proves. Read: the introduction and the statements about injectivity, in arXiv v2.

### Sterling 2021

Jonathan Sterling. *First Steps in Synthetic Tait Computability: The Objective Metatheory of Cubical Type Theory.* PhD thesis, Carnegie Mellon University, technical report CMU-CS-21-142, October 2021. [PDF](https://csd.cs.cmu.edu/sites/default/files/phd-thesis/CMU-CS-21-142.pdf)

Develops synthetic Tait computability and uses it to prove normalization of open terms for cubical type theory. Chapter 7 extends [Sterling and Angiuli 2021](#sterling-and-angiuli-2021) to univalent universes and to booleans with formal compositions, and §7.2.2 repeats the injectivity argument for function types. It does not cover Feijoa's numbers, sums, lists, `Id`, or higher inductive types other than the circle. [ADR-02](decisions.md#adr-02-cartesian-cubical-type-theory-as-the-object-foundation) cites it with [Sterling and Angiuli 2021](#sterling-and-angiuli-2021). Read: the openings of chapters 6 and 7, and §7.2.2.

### Coquand, Huber and Sattler 2022

Thierry Coquand, Simon Huber and Christian Sattler. *Canonicity and homotopy canonicity for cubical type theory.* Logical Methods in Computer Science 18(1), 2022. [doi:10.46298/lmcs-18(1:28)2022](https://doi.org/10.46298/lmcs-18%281:28%292022) · [arXiv:1902.06572](https://arxiv.org/abs/1902.06572)

Proves canonicity for cubical type theory, and homotopy canonicity (every natural number is path equal to a numeral) even without the equations that compute the path-lifting operation, both by sconing in a presheaf model.

### Cavallo and Sattler 2022

Evan Cavallo and Christian Sattler. *Relative elegance and cartesian cubes with one connection.* Canadian Journal of Mathematics (accepted; first posted 2022). [doi:10.4153/S0008414X25101466](https://doi.org/10.4153/S0008414X25101466) · [arXiv:2211.14801](https://arxiv.org/abs/2211.14801)

Takes the model construction of [Angiuli et al. 2021](#angiuli-et-al-2021) over cubes with one extra operation, the larger of two coordinates, and proves that the result presents ordinary spaces, by a classical argument (Theorem 7.8). Feijoa's composition rule needs no change, so this is the model that [the note on spaces](design/model.md#what-the-model-says-about-spaces) relies on. Read: §1, Remark 4.25 and the statements of Theorems 4.34 and 7.8, in arXiv v6.

### Awodey et al. 2026

Steve Awodey, Evan Cavallo, Thierry Coquand, Emily Riehl and Christian Sattler. *The equivariant model structure on cartesian cubical sets.* Advances in Mathematics 495, 110965, 2026. [doi:10.1016/j.aim.2026.110965](https://doi.org/10.1016/j.aim.2026.110965) · [arXiv:2406.18497](https://arxiv.org/abs/2406.18497)

Gives a model of Cartesian cubical type theory that presents ordinary spaces, which the original model does not (§1.7.4). It bears on whether a homotopy theorem proved in Feijoa holds of ordinary spaces. Feijoa cites the model of [Cavallo and Sattler 2022](#cavallo-and-sattler-2022) first, because this one adds a condition to the composition rule. The comparison linked from [What the model says about spaces](design/model.md#what-the-model-says-about-spaces) covers both. Read: §§1.1–1.7 and Appendix A, in arXiv v3.

### Cavallo and Sattler 2026

Evan Cavallo and Christian Sattler. *Eliminating reversals from cubical type theories.* LICS 2026. [arXiv:2605.15080](https://arxiv.org/abs/2605.15080)

Shows that a path-reversing operation proves nothing new, for cubical theories whose composition does not compute at each type. Feijoa has no reversal, and its composition does compute, so the theorem does not apply to it directly. Propositions 67 and 70 state the model of [Cavallo and Sattler 2022](#cavallo-and-sattler-2022) for the theory with computing composition. Read: abstract, §1.1 and those propositions.

## Higher inductive types, identity types and quotients

### Hedberg 1998

Michael Hedberg. *A coherence theorem for Martin-Löf's type theory.* Journal of Functional Programming 8(4), pp. 413–436, 1998. [doi:10.1017/S0956796898003153](https://doi.org/10.1017/S0956796898003153)

The source of Hedberg's theorem: a type with decidable equality is a set (stated as Theorem 7.2.5 of the [HoTT Book](#hott-book-2013)). [`examples/surface/Hedberg.fj`](../examples/surface/Hedberg.fj) proves it polymorphically, with decidable-equality combinators and extractable Boolean equality tests backed by its `Dec` proofs.

### HoTT Book 2013

The Univalent Foundations Program. *Homotopy Type Theory: Univalent Foundations of Mathematics.* Institute for Advanced Study, 2013. [Book page](https://homotopytypetheory.org/book/)

The standard account of homotopy type theory. It covers pushouts (§6.8) and set quotients (§6.10), which Feijoa has as type formers, and Hedberg's theorem (§7.2), the circle's fundamental group (§8.1) and the Hopf fibration (§8.5), which Feijoa's examples prove or build.

### Licata and Shulman 2013

Daniel R. Licata and Michael Shulman. *Calculating the Fundamental Group of the Circle in Homotopy Type Theory.* LICS 2013, pp. 223–232, 2013. [doi:10.1109/LICS.2013.28](https://doi.org/10.1109/LICS.2013.28) · [arXiv:1301.3443](https://arxiv.org/abs/1301.3443)

Formalizes in homotopy type theory the result that the fundamental group of the circle is the integers; [`examples/surface/LoopSpace.fj`](../examples/surface/LoopSpace.fj) proves both encode–decode round trips between `base = base` and the integers.

### Swan 2016

Andrew Swan. *An algebraic weak factorisation system on 01-substitution sets: a constructive proof.* Journal of Logic and Analysis 8, 2016. [doi:10.4115/jla.2016.8.1](https://doi.org/10.4115/jla.2016.8.1)

Constructs an algebraic weak factorisation system on 01-substitution sets whose algebras are Kan fibrations with a chosen filling operation, and uses it to explain why the original cubical-set model lacks a computation rule for `J` and to suggest a fix. [Rule sheet §9](design/rule-sheet.md#9-provenance-and-departures) cites it with [Swan 2018a](#swan-2018a) and [Swan 2018b](#swan-2018b) for Feijoa's `Id` with a strict `J` ([ADR-13](decisions.md#adr-13-pathp-first-swans-id-promoted-to-f5c)).

### Swan 2018a

Andrew W. Swan. *Identity Types in Algebraic Model Structures and Cubical Sets.* Preprint, 2018. [arXiv:1808.00915](https://arxiv.org/abs/1808.00915)

Constructs identity types from very good path objects, with a proof for the [Bezem, Coquand and Huber 2014](#bezem-coquand-and-huber-2014) model and later variants, and explains how the construction relates to the one in the [Cohen et al. 2018](#cohen-et-al-2018) model. [Angiuli et al. 2021](#angiuli-et-al-2021) §2.16 builds its identity types from Swan's idea, and Feijoa's `Id` follows ([ADR-13](decisions.md#adr-13-pathp-first-swans-id-promoted-to-f5c)).

### Swan 2018b

Andrew W. Swan. *Separating Path and Identity Types in Presheaf Models of Univalent Type Theory.* Mathematical Structures in Computer Science 36, e25, 2026. [doi:10.1017/S0960129526100656](https://doi.org/10.1017/S0960129526100656) · [arXiv:1808.00920](https://arxiv.org/abs/1808.00920) (preprint, 2018)

Gives counterexamples showing that in a range of presheaf models path types cannot also be identity types, and discusses the regularity condition on Kan operations that would make them so. Feijoa's rule sheet refers to "Swan's regularity collision" where it removes push-through rules for discrete types ([ADR-09](decisions.md#adr-09-discrete-type-com-rules-without-equality-reflection)).

### Rijke 2017

Egbert Rijke. *The join construction.* Preprint, 2017. [arXiv:1701.07538](https://arxiv.org/abs/1701.07538)

Defines truncation at every level (Theorem 7.1), and set quotients, in a univalent universe that has the natural numbers and is closed under homotopy coequalizers, without a type former for them. Feijoa has truncation only to propositions and to sets, so this is one way to the higher levels, which nobody has tried in it ([M12.8 report](experiments/m12-8-loop-spaces-homotopy-groups.md#5-what-the-stage-showed)). We read the abstract, and Theorem 7.1 with the start of its construction, in the arXiv version (v1). Stored copy: `sha256:f6d5c7327f4c21144e195cad9e769c0be3251624d652f05bc38fc4e390ad1fc1`.

### van Doorn, von Raumer and Buchholtz 2017

Floris van Doorn, Jakob von Raumer and Ulrik Buchholtz. *Homotopy Type Theory in Lean.* ITP 2017, LNCS 10499, 2017. [doi:10.1007/978-3-319-66107-0_30](https://doi.org/10.1007/978-3-319-66107-0_30) · [arXiv:1704.06781](https://arxiv.org/abs/1704.06781)

A homotopy type theory library for Lean 2, whose kernel has two higher inductive types, truncations and quotients. Pushouts are defined from quotients, and suspensions, the circle and spheres from pushouts (§5), which [How Feijoa works](design/how-it-works.md#suspensions-from-pushouts) compares with Feijoa. We read §2.1 and §5 of the arXiv version (v2). Stored copy: `sha256:b4e07f22c1643e40a278868f4185cc18fbc7810bd66583b930d4a7fd67fb8875`.

### Coquand, Huber and Mörtberg 2018

Thierry Coquand, Simon Huber and Anders Mörtberg. *On Higher Inductive Types in Cubical Type Theory.* LICS 2018, pp. 255–264, 2018. [doi:10.1145/3209108.3209197](https://doi.org/10.1145/3209108.3209197) · [arXiv:1802.01170](https://arxiv.org/abs/1802.01170)

Adds spheres, the torus, suspensions, truncations and pushouts to cubical type theory, with judgmental computation rules for every constructor and a constructive semantics. Feijoa has the circle, truncations and pushouts as built-in types, and defines suspensions from pushouts. Suspensions and pushouts are separate types there, and §§3.3.3–3.4 say why transport is less direct on a pushout ([comparison](design/how-it-works.md#suspensions-from-pushouts)). §3.2 and the end of §3.4 leave a general scheme to later work ([proposal](design/higher-inductive-types.md)). For that we read §§2.2–2.3, 3.2, 3.3.3–3.4 and 4. Stored copy: `sha256:00ee7520c832afe3430e472fd07925f7c042b7695c74649e57790d4f91b574e6`.

### Cavallo and Harper 2019

Evan Cavallo and Robert Harper. *Higher inductive types in cubical computational type theory.* Proceedings of the ACM on Programming Languages 3(POPL), pp. 1–27, 2019. [doi:10.1145/3290314](https://doi.org/10.1145/3290314) · [arXiv:1801.01568](https://arxiv.org/abs/1801.01568) (as *Computational Higher Type Theory IV: Inductive Types*)

A schema of cubical inductive types with parameters, covering pushouts and truncations among others. [Rule sheet §5](design/rule-sheet.md#5-fragment-f5-propositional-truncation-trunc-a) follows it, with [Angiuli et al. 2021](#angiuli-et-al-2021), for `Trunc A`, and [PoC 11](experiments/poc11-f6-quot-pushout.md) cites its §3.2 and §4.2 for coercion in a pushout whose span maps vary: §3.2 shows that `coe` does not commute with function application and repairs the boundary with an `fhcom`, and §4.2 gives the general Kan operations. In arXiv v3 the general rule for coercion is in §6.3, and §9 compares ways to reduce such types to simpler ones; the [proposal on higher inductive types](design/higher-inductive-types.md) uses both. Stored copy of v3: `sha256:08809f5ede67cde3f6ec4efd05646a8c6f3dc7fd32a319339b746dcbd342e41a`.

### van Doorn 2018

Floris van Doorn. *On the Formalization of Higher Inductive Types and Synthetic Homotopy Theory.* PhD thesis, Carnegie Mellon University, May 2018. [arXiv:1808.10690](https://arxiv.org/abs/1808.10690)

Shows that pushouts and graph quotients can each be defined from the other (Lemma 2.2.8), and builds types with squares, such as the torus, from graph quotients (§3.2). The [proposal on higher inductive types](design/higher-inductive-types.md) rests on both. Read: §2.2.6 from the interval to Lemma 2.2.9, the beginning and end of §3.2, and the beginning of §3.3, in arXiv v1. Stored copy: `sha256:58848d1089db961198391733f9c098df4b7dc21aecd5c735364e7cd3eb54ba01`.

### Escardó 2021

Martín Hötzel Escardó. *The Cantor–Schröder–Bernstein Theorem for ∞-groupoids.* Journal of Homotopy and Related Structures 16(3), pp. 363–366, 2021. [doi:10.1007/s40062-021-00284-6](https://doi.org/10.1007/s40062-021-00284-6) · [arXiv:2002.07079](https://arxiv.org/abs/2002.07079)

Proves, using classical logic, that two types each embedded in the other are equivalent; [`lib/Combinatorics/SchroederBernstein.fj`](../lib/Combinatorics/SchroederBernstein.fj) proves this form under excluded middle.

### Cavallo 2021

Evan Cavallo. *Higher Inductive Types and Internal Parametricity for Cubical Type Theory.* PhD thesis, Carnegie Mellon University, technical report CMU-CS-21-100, February 2021. [PDF](https://www.csd.cs.cmu.edu/sites/default/files/phd-thesis/CMU-CS-21-100.pdf)

Higher inductive types, as generalized quotients, and internal parametricity for cubical type theory; its higher inductive types extend the line of [Cavallo and Harper 2019](#cavallo-and-harper-2019).

### Ljungström and Mörtberg 2024

Axel Ljungström and Anders Mörtberg. *Computational Synthetic Cohomology Theory in Homotopy Type Theory.* Preprint, 2024. [arXiv:2401.16336](https://arxiv.org/abs/2401.16336)

Two pointed maps into a homogeneous type are equal as soon as the maps are equal (Lemma 26, which the paper attributes to Evan Cavallo). `path_pmap_loops` in [`lib/Foundations/Pointed.fj`](../lib/Foundations/Pointed.fj) is the case of loop spaces, and builds its loop from the same three paths. Table 1 lists small numbers that a cubical prover should compute from cohomology classes, and which of them Cubical Agda does; [`examples/surface/ClosedNumbers.fj`](../examples/surface/ClosedNumbers.fj) computes those of its first row, for the circle ([M12.8 report](experiments/m12-8-loop-spaces-homotopy-groups.md#4-closed-numbers)). The paper also says that the original Brunerie number, the `n` with `π₄(S³) ≅ ℤ/nℤ`, had not been computed in any proof assistant where univalence computes (§6.1). We read Lemma 26 with its proof and footnote, §6.1, and §6.2 with the table, in the arXiv version (v2). Stored copy: `sha256:e1abccacda36425d675fde078e6db1ac18eb93460b2a0af8500f2471d303bbf9`.

## Type theory foundations

### de Bruijn 1972

N. G. de Bruijn. *Lambda calculus notation with nameless dummies, a tool for automatic formula manipulation, with application to the Church-Rosser theorem.* Indagationes Mathematicae (Proceedings) 75(5), pp. 381–392, 1972. [doi:10.1016/1385-7258(72)90034-0](https://doi.org/10.1016/1385-7258%2872%2990034-0)

De Bruijn indices, which Feijoa's core syntax uses in well-scoped form ([ADR-06](decisions.md#adr-06-binder-representation-in-core-syntax)).

### Martin-Löf 1984

Per Martin-Löf. *Intuitionistic Type Theory.* Notes by Giovanni Sambin of lectures given in Padua, June 1980. Bibliopolis, Naples, 1984. [Retypeset edition](https://archive-pml.github.io/)

Martin-Löf type theory, which Feijoa's core extends; Feijoa's `Id` is Swan's version of its identity type.

### Hurkens 1995

Antonius J. C. Hurkens. *A simplification of Girard's paradox.* TLCA 1995, LNCS, pp. 266–278, 1995. [doi:10.1007/BFb0014058](https://doi.org/10.1007/BFb0014058)

Hurkens simplifies Girard's paradox. Feijoa's [negative tests](../FeijoaTests/Negative.lean) check that the kernel rejects a universe typed by itself and dependent products assigned too low a universe level; they do not encode the paradox itself.

### Krebbers and Spitters 2013

Robbert Krebbers and Bas Spitters. *Type Classes for Efficient Exact Real Arithmetic in Coq.* Logical Methods in Computer Science 9(1:01), pp. 1–27, 2013. [doi:10.2168/LMCS-9(1:01)2013](https://doi.org/10.2168/LMCS-9%281:01%292013) · [arXiv:1106.3448](https://arxiv.org/abs/1106.3448)

Exact real numbers in Coq over an interface for the rationals underneath, whose fast implementations made the basic operations 100 times faster than an earlier library's. A comparison for the [arithmetic of extracted programs](design/extraction.md#folds-over-nat-568). Read: the abstract, in arXiv version 3. Stored copy: `sha256:8b63d3112aab03642d5c514ae5147efc7f904f0fab511ccc40a5ab22873ccd85`.

### Booij 2021

Auke B. Booij. *Extensional Constructive Real Analysis via Locators.* Mathematical Structures in Computer Science 31, pp. 64–88, 2021. [doi:10.1017/S0960129520000171](https://doi.org/10.1017/S0960129520000171) · [arXiv:1805.06781](https://arxiv.org/abs/1805.06781)

A locator for a real number `x` chooses, for rationals `q < r`, one of `q < x` and `x < r`. A cut only says that one of them holds, so it gives no digits (§1, Definition 3.1.1). From a locator the proof of Theorem 3.9.5 computes a signed-digit representation, and [Digits.fj](../examples/surface/Digits.fj) follows it to print √2. We read §1, §3.1 and §3.9 of the arXiv version (v5). Stored copy: `sha256:eba767a4e7a6d86ee67c2d082746187665e4f8c1b9dc6b1ff14af353da6b66ff`.

### Kovács 2022

András Kovács. *Generalized Universe Hierarchies and First-Class Universe Levels.* CSL 2022, LIPIcs 216, 28:1–28:17, 2022. [doi:10.4230/LIPIcs.CSL.2022.28](https://doi.org/10.4230/LIPIcs.CSL.2022.28) · [arXiv:2103.00223](https://arxiv.org/abs/2103.00223)

Syntax and semantics for cumulative universe hierarchies over any well-founded order of levels, and a setting where levels are first-class types open to internal reasoning; background for Feijoa's universe levels ([ADR-10](decisions.md#adr-10-predicative-tarski-universes-with-level-indexed-codes-explicit-lifts--declaration-level-polymorphism)).

### Bezem et al. 2023

Marc Bezem, Thierry Coquand, Peter Dybjer and Martín Escardó. *Type Theory with Explicit Universe Polymorphism.* TYPES 2022, LIPIcs 269, 13:1–13:16, 2023. [doi:10.4230/LIPIcs.TYPES.2022.13](https://doi.org/10.4230/LIPIcs.TYPES.2022.13) · [arXiv:2212.03284](https://arxiv.org/abs/2212.03284)

Universe polymorphism with level expressions built from level variables by successor and supremum, constraints between levels, and products over levels and constraints; background for Feijoa's `.{u, v}` levels, which also use successor and maximum ([ADR-10](decisions.md#adr-10-predicative-tarski-universes-with-level-indexed-codes-explicit-lifts--declaration-level-polymorphism)).

## Checking, normalization and elaboration

### Huet 1973

Gérard P. Huet. *The undecidability of unification in third order logic.* Information and Control 22(3), pp. 257–267, 1973. [doi:10.1016/S0019-9958(73)90301-X](https://doi.org/10.1016/S0019-9958(73)90301-X)

Shows that unification in third-order logic is undecidable, so an elaborator's unifier solves a decidable fragment and postpones or guesses outside it ([same-head unification](design/same-head-unification.md) §2).

### Goldfarb 1981

Warren D. Goldfarb. *The undecidability of the second-order unification problem.* Theoretical Computer Science 13(2), pp. 225–230, 1981. [doi:10.1016/0304-3975(81)90040-2](https://doi.org/10.1016/0304-3975(81)90040-2)

Extends the undecidability of [Huet](#huet-1973) to second-order unification ([same-head unification](design/same-head-unification.md) §2).

### Miller 1991

Dale Miller. *A Logic Programming Language with Lambda-Abstraction, Function Variables, and Simple Unification.* Journal of Logic and Computation 1(4), pp. 497–536, 1991. [doi:10.1093/logcom/1.4.497](https://doi.org/10.1093/logcom/1.4.497)

Restricts the occurrences of function variables so that higher-order unification problems become decidable and have most general unifiers; this fragment is what the elaborator's face-monotonic Miller pattern unification ([elaborator](design/elaborator.md)) solves.

### Goguen, McBride and McKinna 2006

Healfdene Goguen, Conor McBride and James McKinna. *Eliminating Dependent Pattern Matching.* In *Algebra, Meaning, and Computation*, LNCS, pp. 521–540, 2006. [doi:10.1007/11780274_27](https://doi.org/10.1007/11780274_27)

Translates dependent pattern matching into a type theory whose datatypes have only elimination constants; Feijoa's elaborator likewise compiles `match` and structural recursion to the core eliminators ([elaborator](design/elaborator.md)).

### Norell 2007

Ulf Norell. *Towards a practical programming language based on dependent type theory.* PhD thesis, Chalmers University of Technology, 2007. [PDF](https://www.cse.chalmers.se/~ulfn/papers/thesis.pdf)

Gives type checking for definitions by pattern matching, and for a theory in which omitted terms become metavariables solved by unification, the mechanism behind the surface language's implicit arguments.

### Abel and Pientka 2011

Andreas Abel and Brigitte Pientka. *Higher-Order Dynamic Pattern Unification for Dependent Types and Records.* TLCA 2011, LNCS 6690, pp. 10–26, 2011. [doi:10.1007/978-3-642-21691-6_5](https://doi.org/10.1007/978-3-642-21691-6_5) · [author's errata](https://www.cse.chalmers.se/~abela/errata-tlca11.txt)

Dynamic pattern unification for dependent types: constraints outside Miller's fragment are postponed until other solutions bring them into it. The author's errata record that "pruning as described in the paper is overzealous and loses solutions". It is the model for the solution-preserving core in [same-head unification](design/same-head-unification.md) §2 and §4.

### Abel and Altenkirch 2011

Andreas Abel and Thorsten Altenkirch. *A Partial Type Checking Algorithm for Type : Type.* Electronic Notes in Theoretical Computer Science 229(5), pp. 3–17, 2011 (MSFP 2008). [doi:10.1016/j.entcs.2011.02.013](https://doi.org/10.1016/j.entcs.2011.02.013) · [author's copy](https://www.cse.chalmers.se/~abela/msfp08.pdf)

A checker for a theory in which evaluation need not end. It is complete in a partial sense (§5): on a well-typed term in normal form it may run forever, but it does not report an error, and it runs forever only if evaluating some type does not end. The proof compares terms by derivations that may be infinite. Feijoa's proposal for [comparison completeness](design/comparison-completeness.md#how-others-do-it) takes over the claim, with fuel in place of infinite derivations. Read: abstract, §1 and §5, in the author's copy. Stored copy: `sha256:e623ef95f741ffe7bae3a917f016dd7f95393bfae3283267fca08dd938614688`.

### Gundry and McBride 2012

Adam Gundry and Conor McBride. *A tutorial implementation of dynamic pattern unification.* Unpublished manuscript, July 2012. [Authors' page](https://adam.gundry.co.uk/pub/pattern-unify/)

An implementation of dynamic pattern unification with postponement, cited in [same-head unification](design/same-head-unification.md) §2. The authors' page notes an error in its description of pruning, shared with [Gundry 2013](#gundry-2013).

### Gundry 2013

Adam Michael Gundry. *Type inference, Haskell and dependent types.* PhD thesis, University of Strathclyde, 2013. [doi:10.48730/jt3g-ws74](https://doi.org/10.48730/jt3g-ws74) · [author's errata](https://adam.gundry.co.uk/pub/thesis/thesis-errata.txt)

Develops dynamic pattern unification for type inference with dependent types; its errata list "pruning is not most general". Cited in [same-head unification](design/same-head-unification.md) §2.

### Abel 2013

Andreas Abel. *Normalization by Evaluation: Dependent Types and Impredicativity.* Habilitation thesis, Ludwig-Maximilians-Universität München, 2013. [PDF](https://www.cse.chalmers.se/~abela/habil.pdf)

Normalization by evaluation for dependent types, the technique behind cubical normalizers such as [cooltt](#cooltt).

### Ziliani and Sozeau 2015

Beta Ziliani and Matthieu Sozeau. *A unification algorithm for Coq featuring universe polymorphism and overloading.* ICFP 2015, pp. 179–191, 2015. [doi:10.1145/2784731.2784751](https://doi.org/10.1145/2784731.2784751)

A unification algorithm for [Rocq](#rocq) (then Coq) with universe polymorphism and overloading, cited in [same-head unification](design/same-head-unification.md) §2 for Coq's first-order approximation.

### Ziliani and Sozeau 2017

Beta Ziliani and Matthieu Sozeau. *A comprehensible guide to a new unifier for CIC including universe polymorphism and overloading.* Journal of Functional Programming 27, e10, 2017. [doi:10.1017/S0956796817000028](https://doi.org/10.1017/S0956796817000028)

The journal version of [Ziliani and Sozeau 2015](#ziliani-and-sozeau-2015), cited with it in [same-head unification](design/same-head-unification.md) §2.

### Abel, Öhman and Vezzosi 2018

Andreas Abel, Joakim Öhman and Andrea Vezzosi. *Decidability of Conversion for Type Theory in Type Theory.* Proceedings of the ACM on Programming Languages 2(POPL), pp. 1–29, 2018. [doi:10.1145/3158111](https://doi.org/10.1145/3158111)

A conversion-checking algorithm for a dependent type theory with one universe, natural numbers and η for Π, formalized and proved correct in Agda; background for Feijoa's verified kernel ([kernel design](design/kernel.md)).

### Charguéraud 2012

Arthur Charguéraud. *The Locally Nameless Representation.* Journal of Automated Reasoning 49(3), pp. 363–408, 2012. [doi:10.1007/s10817-011-9225-2](https://doi.org/10.1007/s10817-011-9225-2)

Compares ways to represent bound variables: names, numbers, and numbers for bound variables with names for free ones. §8.1 says which provers use the last, and since when. [How Feijoa works](design/how-it-works.md#names-in-core) relies on it. We read §§1–2 and 8.1. Stored copy: `sha256:e8957e90e3e89c41663726dbd8262e82624098d2ad8db5464cc6f5b5c802313c`.

### Ferreira and Pientka 2014

Francisco Ferreira and Brigitte Pientka. *Bidirectional Elaboration of Dependently Typed Programs.* PPDP 2014, pp. 161–174, 2014. [doi:10.1145/2643135.2643153](https://doi.org/10.1145/2643135.2643153) · [preprint](https://www.cs.mcgill.ca/~fferre8/papers/BidirectionalElaboration.pdf)

Elaborates a source language with omitted arguments into a fully explicit core language, and proves the elaboration sound: when it succeeds, the result is well typed (§5). Relating the result to the source text is left for future work (§7). A source for the [names of the two languages](terminology.md#surface-language-and-core-language). Read: §§1–7, in the authors' preprint of 2014-08-08, without the appendix.

### de Moura et al. 2015

Leonardo de Moura, Jeremy Avigad, Soonho Kong and Cody Roux. *Elaboration in Dependent Type Theory.* Preprint, 2015. [arXiv:1505.04324](https://arxiv.org/abs/1505.04324)

Describes the elaborator of an earlier version of Lean. Its abstract calls elaboration the passage from a "partially-specified expression to a completely precise formal one", the sense in which Feijoa uses the word. Read: §§1–2.

### Dunfield and Krishnaswami 2022

Jana Dunfield and Neel Krishnaswami. *Bidirectional Typing.* ACM Computing Surveys 54(5), pp. 1–38, 2022. [doi:10.1145/3450952](https://doi.org/10.1145/3450952) · [arXiv:1908.05839](https://arxiv.org/abs/1908.05839)

A survey of bidirectional type checking, which Feijoa's kernel uses ([kernel design](design/kernel.md)).

### Gratzer et al. 2025

Daniel Gratzer, Jonathan Sterling, Carlo Angiuli, Thierry Coquand and Lars Birkedal. *Controlling unfolding in type theory.* Mathematical Structures in Computer Science 35, e38, 2025. [doi:10.1017/S0960129525100327](https://doi.org/10.1017/S0960129525100327) · [arXiv:2210.05420](https://arxiv.org/abs/2210.05420)

Lets an author choose where a definition unfolds, by elaborating a surface language into a core calculus with extension types. It is implemented in [cooltt](#cooltt), and is a source for Feijoa's [surface and core](terminology.md#surface-language-and-core-language) names. Read: §§1–5, in arXiv v2.

### Lennon-Bertrand 2025

Meven Lennon-Bertrand. *What Does It Take to Certify a Conversion Checker?* FSCD 2025, LIPIcs 337, 27, 2025. [doi:10.4230/LIPIcs.FSCD.2025.27](https://doi.org/10.4230/LIPIcs.FSCD.2025.27) · [arXiv:2502.15500](https://arxiv.org/abs/2502.15500)

Splits the correctness of a comparison of terms into three claims: that a yes is right, that a no is right, and that it ends. For a theory with functions, pairs, numbers, identity types and η, proved in Rocq, the first follows from the injectivity of type constructors. The second also needs the injectivity of term constructors and a property of stuck terms, and is proved directly, without the relation that the paper uses for the first (Proposition 15). Only the third needs normalization. It warns that a function which never answers meets the first two. Feijoa has proved the first, and the proposal for [comparison completeness](design/comparison-completeness.md#how-others-do-it) is about the second. Read: abstract, §1, §4.1 and the related work, in arXiv version 3. Stored copy: `sha256:fc69180d18484de6f71a93d1c689d9ee0632797ccaa0310ac06f7c498a46e161`.

### Felicissimo et al. 2026

Thiago Felicissimo, Meven Lennon-Bertrand and Yann Leray. *From Reduction-Free to Algorithmic Normalisation in Dependent Type Theory.* Preprint, 2026. [arXiv:2612.35042](https://arxiv.org/abs/2612.35042)

Assumes that equal type formers have equal parts and that different ones are not equal, in a theory with functions, pairs, numbers, universes and a unit type, with η and without paths. Proves from it that evaluation reaches the head of any term in head normal form that the given term equals, at a type without η (Lemma A), and that three kinds of checker are complete on terms with a normal form (§7). For checkers that use types, "a no is right" then needs no normalization (§8). The proposal for [comparison completeness](design/comparison-completeness.md#how-others-do-it) says what of this Feijoa can use. Read: Hypothesis 1 in §2, the statements in §4, §7 and §8, in arXiv version 1. Stored copy: `sha256:317c72f8cb9e6c0bfcfcd1cd84f69fdbced1f199c91ed40bb7a635047cb64f07`.

### Slattery and Sterling 2026

Andrew Slattery and Jonathan Sterling. *Bidirectional Elaborators à la Carte.* Preprint, 2026. [arXiv:2607.09564](https://arxiv.org/abs/2607.09564)

A domain-specific language for elaborators that always terminate and cannot produce ill-typed terms. Its introduction describes Rocq, Lean, Agda and Idris alike as translating surface syntax to core syntax, the main source for Feijoa's [surface and core](terminology.md#surface-language-and-core-language) names. Read: §1, in arXiv v4.

### Elaboration zoo

András Kovács. *elaboration-zoo.* Source repository. [GitHub](https://github.com/AndrasKovacs/elaboration-zoo)

A series of Haskell implementations of elaboration for dependently typed languages, focused on unification, inference and implicit arguments.

### Agda Glue primitives

The Agda team. *Agda.TypeChecking.Primitive.Cubical.Glue*, source of Agda 2.7.0.1. [GitHub](https://github.com/agda/agda/blob/v2.7.0.1/src/full/Agda/TypeChecking/Primitive/Cubical/Glue.hs)

Implements `Glue`, `glue` and `unglue`. Its `unglue` of a `glue` term returns the base without comparing the annotations of the two, which [the kernel design](design/kernel.md#when-unglue-computes-on-glue) contrasts with Feijoa's comparison. Read: `prim_unglue'`.

### Agda injectivity analysis

The Agda team. *Agda.TypeChecking.Injectivity*, API documentation for Agda 2.9.0. [Hackage](https://hackage.haskell.org/package/Agda-2.9.0/docs/Agda-TypeChecking-Injectivity.html)

Describes "constructor headedness", "a property of functions defined by pattern matching" whose right-hand sides are all headed by distinct constructors; Agda's type checker records it in its injectivity module. [same-head unification](design/same-head-unification.md) §2 contrasts it with Feijoa's same-head rule.

### Agda core language

The Agda team. *Core language*, in the Agda user manual, development version, accessed 2026-12-26. [Manual](https://agda.readthedocs.io/en/latest/language/core-language.html) · [source](https://github.com/agda/agda/blob/master/doc/user-manual/language/core-language.lagda.rst)

Names the stages of Agda's syntax: concrete (as the user wrote it), abstract (after scope analysis) and internal (after type checking). Read in full, in the manual's source.

### Agda interface files

The Agda team. *Interface files*, in the Agda user manual, and the modules `Agda.Interaction.Imports` and `Agda.TypeChecking.Serialise`, all at commit `153f16c`. [Manual source](https://github.com/agda/agda/blob/153f16c7496d2ea88f27288d1cb63a9c88b31ac3/doc/user-manual/tools/interface-files.rst) · [code](https://github.com/agda/agda/tree/153f16c7496d2ea88f27288d1cb63a9c88b31ac3/src/full/Agda)

What an `.agdai` file stores and the hashes that decide whether Agda checks a module again ([object files](design/object-files.md)). Read: the manual page in full, and the parts of the two modules that load, validate and decode an interface.

### Type Checking in Lean 4

Christopher A. Bailey, with contributions from the Lean community. *Type Checking in Lean 4.* Online book, undated, accessed 2026-12-12. [Book](https://ammkrn.github.io/type_checking_in_lean4/)

Its chapter on definitional equality describes the [Lean 4](#lean-4) kernel's "lazy delta reduction" and the congruence check it makes when both sides apply the same constant, the step [same-head unification](design/same-head-unification.md) §2 compares with the same-head rule.

## Type classes, structures and modules

### Wadler and Blott 1989

Philip Wadler and Stephen Blott. *How to make ad-hoc polymorphism less ad hoc.* POPL 1989, pp. 60–76, 1989. [doi:10.1145/75277.75283](https://doi.org/10.1145/75277.75283)

Introduces type classes, the mechanism [ADR-19](decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) defers in favour of explicit structures.

### Dreyer et al. 2007

Derek Dreyer, Robert Harper, Manuel M. T. Chakravarty and Gabriele Keller. *Modular type classes.* POPL 2007, pp. 63–70, 2007. [doi:10.1145/1190216.1190229](https://doi.org/10.1145/1190216.1190229)

Treats type classes as a particular mode of use of ML modules; background for the choice between modules ([ADR-18](decisions.md#adr-18-no-ml-style-modules-or-functors-for-now)) and classes (ADR-19).

### Sozeau and Oury 2008

Matthieu Sozeau and Nicolas Oury. *First-Class Type Classes.* TPHOLs 2008, LNCS 5170, pp. 278–293, 2008. [doi:10.1007/978-3-540-71067-7_23](https://doi.org/10.1007/978-3-540-71067-7_23)

An embedding of first-class type classes into dependent type theory, implemented in Coq (now Rocq); the mechanism behind alternative (a), Rocq-style classes, in [ADR-19](decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower).

### Garillot et al. 2009

François Garillot, Georges Gonthier, Assia Mahboubi and Laurence Rideau. *Packaging Mathematical Structures.* TPHOLs 2009, LNCS, pp. 327–342, 2009. [doi:10.1007/978-3-642-03359-9_23](https://doi.org/10.1007/978-3-642-03359-9_23)

Packed classes, records that bundle a structure's mixins, with instances found through canonical structures; the bundled style of alternative (b) in ADR-19.

### Devriese and Piessens 2011

Dominique Devriese and Frank Piessens. *On the bright side of type classes: instance arguments in Agda.* ICFP 2011, pp. 143–155, 2011. [doi:10.1145/2034773.2034796](https://doi.org/10.1145/2034773.2034796)

Agda's instance arguments, the model for the restricted instance search that [ADR-19](decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) would trial.

### Spitters and van der Weegen 2011

Bas Spitters and Eelis van der Weegen. *Type classes for mathematics in type theory.* Mathematical Structures in Computer Science 21(4), pp. 795–825, 2011. [doi:10.1017/S0960129511000119](https://doi.org/10.1017/S0960129511000119)

Builds an algebraic hierarchy from fully unbundled, predicate-style type classes, the unbundled style ADR-19 attributes to Quince's standard.

### Mahboubi and Tassi 2013

Assia Mahboubi and Enrico Tassi. *Canonical Structures for the Working Coq User.* ITP 2013, LNCS, pp. 19–34, 2013. [doi:10.1007/978-3-642-39634-2_5](https://doi.org/10.1007/978-3-642-39634-2_5)

A tutorial on canonical structures, the other instance mechanism ADR-19 compares.

### Selsam, Ullrich and de Moura 2020

Daniel Selsam, Sebastian Ullrich and Leonardo de Moura. *Tabled Typeclass Resolution.* Preprint, 2020. [arXiv:2001.04301](https://arxiv.org/abs/2001.04301)

A typeclass resolution procedure that keeps a table from each subgoal to its solutions, so that a subgoal is solved once. Without the table, failing subgoals take time that is exponential in the height of a tower of diamonds, and a cycle does not end. It is implemented for Lean 4. The [list of failures](design/finite-types-in-programs.md#remembering-what-failed) in the proposal for finite types uses the idea for failures only. Read: the abstract and sections 1 and 3. It is also the "tabled search" that [ADR-19](decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) would reconsider if one candidate per goal proves too weak.

## Verified checkers, extraction and compilation

### Pollack 1998

Robert Pollack. *How to Believe a Machine-Checked Proof.* In G. Sambin and J. Smith (eds.), Twenty-Five Years of Constructive Type Theory, Oxford University Press, 1998. Earlier version: [BRICS report RS-97-18](https://brics.dk/RS/97/18), 1997.

Splits believing a formal proof into two questions: is it a proof, and is the statement the one that was meant? The second needs a simple and explained relation between the text that people read and what the checker stores (§3.1), which is the reason for Feijoa's [validator](design/how-it-works.md#names-in-core). We read §§1.1 and 3.1–3.2, and the passage on representations of binding. Stored copy: `sha256:b6554925296b55b03ab465ba635e3c926416ceb3017734996a3f8fd70be097a8`.

### Pnueli, Siegel and Singerman 1998

Amir Pnueli, Michael Siegel and Eli Singerman. *Translation Validation.* TACAS 1998, LNCS 1384, pp. 151–166, 1998. [doi:10.1007/BFb0054170](https://doi.org/10.1007/BFb0054170)

Presents checking each run of a translator instead of proving the translator correct, the approach Feijoa takes to its elaborator ([translation validation](terminology.md#translation-validation-with-a-verified-validator)). Its example validates the C code that a compiler generates from the synchronous language Signal. Read: in full.

### Barendregt and Wiedijk 2005

Henk Barendregt and Freek Wiedijk. *The challenge of computer mathematics.* Philosophical Transactions of the Royal Society A 363(1835), pp. 2351–2375, 2005. [doi:10.1098/rsta.2005.1650](https://doi.org/10.1098/rsta.2005.1650) · [author's copy](https://cs.ru.nl/~freek/pubs/rspaper.pdf)

A survey of what formalised mathematics had achieved by 2005 and what it still needed. Its §3 says when a proof assistant satisfies the [de Bruijn criterion](terminology.md#de-bruijn-criterion). Read: in full, in the author's copy.

### Santos 1995

André Luís de Medeiros Santos. *Compilation by Transformation in Non-Strict Functional Languages.* PhD thesis, University of Glasgow, July 1995. [Copy at Microsoft](https://www.microsoft.com/en-us/research/wp-content/uploads/2017/03/santos-thesis.pdf)

Defines and measures the [static argument transformation](terminology.md#static-argument-transformation) (§7.1), one of the passes proposed for [programs over finite types](design/finite-types-in-programs.md). Read: §7.1. Stored copy: `sha256:c5b9fc1f88bc938796818bda0add351984de914bae2b4fe69849d018bc07b660`.

### Brent and Zimmermann 2010

Richard P. Brent and Paul Zimmermann. *Modern Computer Arithmetic.* Cambridge University Press, 2010. Read in the authors' version 0.5.1: [arXiv:1004.4710](https://arxiv.org/abs/1004.4710)

Its Algorithms 1.25 and 1.26 read and print a long number by halves, as extracted programs do ([reading and printing long numbers](design/extraction.md#reading-and-printing-long-numbers-586)). Read: §1.7. Stored copy: `sha256:2ef065f13156ec2c449f60bc9cd8eeaf22572c426825fda3d212c92c7f00e89b`.

### Harrison 2006

John Harrison. *Towards self-verification of HOL Light.* IJCAR 2006, LNCS 4130, pp. 177–191, 2006. [doi:10.1007/11814771_17](https://doi.org/10.1007/11814771_17) · [author's copy](https://www.cl.cam.ac.uk/~jrh13/papers/holhol.pdf)

HOL Light keeps names for bound variables in its kernel. §3 says that almost all implementation bugs in it and in other versions of HOL "have involved variable renaming". [How Feijoa works](design/how-it-works.md#names-in-core) uses it as the counterexample to numbers. We read §§1–3. Stored copy: `sha256:58fe5eff3d1bf5ac36f6c976e60183964c695016c7e61376e95ec15313928a9d`. The substitution code we read is `fusion.ml` at commit `c5a0d88` ([stored with the other sources](#sources-on-bound-variables-and-suspensions)).

### Leroy 2009

Xavier Leroy. *A formally verified compiler back-end.* Journal of Automated Reasoning 43(4), pp. 363–446, 2009. [doi:10.1007/s10817-009-9155-4](https://doi.org/10.1007/s10817-009-9155-4) · [arXiv:0902.2137](https://arxiv.org/abs/0902.2137)

Describes the verified back end of CompCert, from Cminor to PowerPC assembly. Its §2.2 defines and compares verified compilers, verified validators and certifying compilers, the distinctions behind Feijoa's use of [verified validator](terminology.md#translation-validation-with-a-verified-validator). Read: §§1–2, in arXiv v3.

### McConnell et al. 2011

Ross M. McConnell, Kurt Mehlhorn, Stefan Näher and Pascal Schweitzer. *Certifying Algorithms.* Computer Science Review 5(2), pp. 119–161, 2011. [doi:10.1016/j.cosrev.2010.09.009](https://doi.org/10.1016/j.cosrev.2010.09.009)

Surveys algorithms that give a witness with each answer, so that a simple checker can test the answer. `Programs.Checker` has this form, and its `through` is their reduction (section 8.1). Section 2.4 has the witness for shortest paths that `examples/checkers/ShortestPaths.fj` varies. Read: sections 1, 2.4 and 6, the start of 7, and 8.1 up to its first example, in the authors' version of 2010. Stored copy (SHA-256): `847e8cb6ff8d0cb9b80503a67da15de93a04e1e65a6af235432e806e60b412c3`.

### Tan et al. 2016

Yong Kiam Tan, Magnus O. Myreen, Ramana Kumar, Anthony Fox, Scott Owens and Michael Norrish. *A new verified compiler backend for CakeML.* ICFP 2016, pp. 60–73, 2016. [doi:10.1145/2951913.2951924](https://doi.org/10.1145/2951913.2951924)

CakeML's verified compiler backend; route C of the [native trusted base note](design/native-tcb.md#route-c-emit-code-for-a-verified-compiler-cakeml).

### Fox et al. 2017

Anthony Fox, Magnus O. Myreen, Yong Kiam Tan and Ramana Kumar. *Verified compilation of CakeML to multiple machine-code targets.* CPP 2017, pp. 125–137, 2017. [doi:10.1145/3018610.3018621](https://doi.org/10.1145/3018610.3018621)

CakeML's machine-code targets, also cited for route C of the [native trusted base note](design/native-tcb.md#route-c-emit-code-for-a-verified-compiler-cakeml).

### Cruz-Filipe et al. 2017

Luís Cruz-Filipe, Marijn J. H. Heule, Warren A. Hunt Jr., Matt Kaufmann and Peter Schneider-Kamp. *Efficient Certified RAT Verification.* CADE 2017, LNCS 10395, pp. 220–236, 2017. [doi:10.1007/978-3-319-63046-5_14](https://doi.org/10.1007/978-3-319-63046-5_14) · [arXiv:1612.02353](https://arxiv.org/abs/1612.02353)

Introduces LRAT, a format for proofs that a formula cannot be satisfied, in which each step names the clauses that it needs, and two checkers proved right, in Coq and ACL2. `Programs.Refutation` checks this format without its RAT steps. Read: the arXiv version 2 of 2016, whole except the code in section 4. Stored copy (SHA-256): `0ea584040fb4468cd1ae8112b2711aff2f6ba5e9c9fc11132afea3ac8d045787`.

### Tan, Heule and Myreen 2021

Yong Kiam Tan, Marijn J. H. Heule and Magnus O. Myreen. *cake_lpr: Verified Propagation Redundancy Checking in CakeML.* TACAS 2021, LNCS 12652, pp. 223–241, 2021. [doi:10.1007/978-3-030-72013-1_12](https://doi.org/10.1007/978-3-030-72013-1_12)

A checker for LRAT and a stronger format, proved right down to its machine code. It compares the speed of the checkers in ACL2, Coq, Isabelle/HOL and CakeML, and finds the one that was extracted from Coq much slower than the others. Read: abstract, section 1, and sections 5 to 7. Stored copy (SHA-256): `0db8f296d8e371562f4d85e383302f2030e4a41381ea4516719cfe65a05ba6ef`.

### Abel, Danielsson and Vezzosi 2021

Andreas Abel, Nils Anders Danielsson and Andrea Vezzosi. *Compiling Programs with Erased Univalence.* Draft, 2021. [Author's page](https://www.cse.chalmers.se/~nad/publications/abel-danielsson-vezzosi-erased-univalence.html)

A compiler for a variant of Cubical Agda in which univalence and path constructors may appear only in code that the author marks as erased. The correctness proof is on paper, for a small model, and assumes three facts about the theory. The nearest earlier work to Feijoa's extraction. Feijoa's extraction needs no marks and also accepts some programs that run a transport along univalence ([extraction](design/extraction.md)). The draft's §3 lists erasure rules that make programs return wrong answers. Read: §§1–3, 4.3 and 5–8, and part of §§4.1–4.2.

### Allais 2023

Guillaume Allais. *Builtin Types Viewed as Inductive Families.* ESOP 2023, LNCS 13990, pp. 113–139, 2023. [doi:10.1007/978-3-031-30044-8_5](https://doi.org/10.1007/978-3-031-30044-8_5) · [arXiv:2301.02194](https://arxiv.org/abs/2301.02194)

Defines types such as `Fin n` in Idris 2 as a number with an erased proof, and says how far the automatic analyses of Brady, McBride and McKinna and of Tejiščák go with the usual definition. We cite those two works through this one. Compared in [programs over finite types](design/finite-types-in-programs.md#what-other-systems-do). Read: §§1–3 and the related work, in arXiv v1. Stored copy: `sha256:cec1045b47f9e2c7c3bb662020bc2aacd29081cfa2a2a2d333cb22d48c1035c5`.

### Forster, Sozeau and Tabareau 2024

Yannick Forster, Matthieu Sozeau and Nicolas Tabareau. *Verified Extraction from Coq to OCaml.* Proceedings of the ACM on Programming Languages 8(PLDI), pp. 52–75, 2024. [doi:10.1145/3656379](https://doi.org/10.1145/3656379)

An extraction pipeline from Coq (now Rocq) to OCaml, implemented and verified in Coq and built on MetaCoq (now MetaRocq); a point of comparison for Feijoa's verified extraction to `CoreIR` ([ADR-11](decisions.md#adr-11-extraction-via-static-cubical-residualization-coreir-and-self-certifying-lean-emission)).

### Carneiro 2019, The Type Theory of Lean

Mario Carneiro. *The Type Theory of Lean.* Master's thesis, Carnegie Mellon University, April 2019. [PDF of release 1.0](https://github.com/digama0/lean-type-theory/releases/download/v1.0/main.pdf)

Writes out the type theory of Lean 3 with its axioms (quotients, propositional extensionality, choice), builds a model of it in sets, and concludes that Lean is consistent if ZFC with `n` inaccessible cardinals is, for every `n` (Corollary 6.8). The grounds that [ADR-05](decisions.md#adr-05-lean-axiom-policy) gives for `Classical.choice` beside the other two axioms. [Lean4Lean](#lean4lean) says that nested inductive types and eta for structures, new in Lean 4, keep the proof from applying directly. Read: the abstract, §1.2, the list of contents, and Corollary 6.8 with its proof. Stored copy: `sha256:cd631ba59850370692a13151b7c9f58d40f094ecbefb72cd1c7950486afea4ec`.

### Lean4Lean

Mario Carneiro. *Lean4Lean: Verifying a Typechecker for Lean, in Lean.* TYPES 2025, LIPIcs 384, pp. 2:1–2:23, 2026. [doi:10.4230/LIPIcs.TYPES.2025.2](https://doi.org/10.4230/LIPIcs.TYPES.2025.2) · [arXiv:2403.14064](https://arxiv.org/abs/2403.14064) (full version) · [GitHub](https://github.com/digama0/lean4lean)

A complete typechecker for Lean 4 written in Lean, with a proof of correctness for parts of the kernel; the partial verification [vision](vision.md) lists for Lean 4. For the [comparison](design/shared-evaluation.md#what-others-do) of how systems share work we read the tables of results in `Lean4Lean/TypeChecker.lean` at commit `d0d21c1`. Stored with [Lean's evaluator](#lean-4-kernel-evaluator).

### MetaRocq

Matthieu Sozeau, Yannick Forster, Meven Lennon-Bertrand, Jakob Botsch Nielsen, Nicolas Tabareau and Théo Winterhalter. *Correct and Complete Type Checking and Certified Erasure for Coq, in Coq.* Journal of the ACM 72(1), pp. 1–74, 2025. [doi:10.1145/3706056](https://doi.org/10.1145/3706056) · [GitHub](https://github.com/MetaRocq/metarocq)

A type checker and erasure for Coq (now Rocq) verified in Coq; its algorithm does not handle η-laws, the gap [vision](vision.md) notes for Rocq. The checker is sound and complete with respect to a specification, the precedent for a theorem that a checker accepts enough ([proof coverage](design/proof-coverage.md#how-others-do-it)). It assumes that the evaluation of a well-typed term ends (§5.5), and leaves out modules, template polymorphism and primitive types. §4.4 describes the fault that the proof found in Coq: when Coq checked a `match` on a cumulative inductive type, it asked that the type of the matched term be equal to the type that the return type expects, where a smaller type is enough. For that we read §1, §§4.2 to 4.4, §5.5, §§6.2.3 to 6.4.1 and the part of §8 on type checkers. Its erasure reduces types with the checker's verified reduction, a precedent for [ADR-30](decisions/adr-30-one-evaluator.md). For that we read sections 6.4 and 7 to 7.2 in the submitted version (stored copy: `sha256:d3c7dcb0096dfe85e463ad998c20019076512644a2a110231d206b573c9b2183`), and in the [source](https://github.com/MetaRocq/metarocq/tree/c8cd460) of the 9.1 branch at commit `c8cd460` the imports of the checker and erasure modules and the statements `erase_correct` and `erase_correct_strong` (stored copy: `sha256:b69dec80f664c0d83627d7c82a5d55cb624f0b68ceb6f2b4ec7a601d5cbb0a6b`). For the [comparison](design/shared-evaluation.md#what-others-do) of how systems share work we searched `safechecker/theories/PCUICSafeReduce.v` on the branch `coq-8.20`, at commit `0fae53f`, and read its reduction machine (stored with [Lean's evaluator](#lean-4-kernel-evaluator)).

### Agda compiler

The Agda team. The compiler of Agda 2.8.0, `Agda.Compiler`, with `Agda.TypeChecking.Conversion`. [Hackage](https://hackage.haskell.org/package/Agda-2.8.0)

The compiler and the conversion checker call the same evaluator, `Agda.TypeChecking.Reduce` ([ADR-30](decisions/adr-30-one-evaluator.md)). Read: the imports of these modules, their calls to the evaluator, and how the backends refuse `--cubical`. Stored copy: `sha256:86841907e78a5aafcf57b09edb7d50036f7de1b2217c8b58e2c57d6004969ba0`.

### Lean 4 compiler

The Lean developers. The compiler of Lean 4.36.0, `Lean.Compiler.LCNF`, with `Lean.Environment`. [Source](https://github.com/leanprover/lean4/tree/v4.36.0/src/Lean/Compiler/LCNF)

The compiler evaluates types with the elaborator's evaluator (`Meta.whnfD` and `Meta.whnf`), and the kernel has its own evaluator ([ADR-30](decisions/adr-30-one-evaluator.md)). Read: the calls to an evaluator in `ToLCNF.lean` and `Types.lean`, and the comments on the kernel's interface in `Environment.lean`. Stored copies: `sha256:361561e3430c1cff09ea14b089ec2bf6007c29ea0c1d3fc247d12c8853f4a96e`, `sha256:66faec7a6974d2ab29b302a06ceed44d5af1c40f009ac700a088eec6c1f8d0ae` and `sha256:e7b97a029388b84c3f69c58e8df9e30064415e34a863781e1843e8c6c15e0e8f`.

### Lean 4 structural recursion

The Lean developers. The elaborator of recursive definitions of Lean 4.36.0, `Lean.Elab.PreDefinition`. [Source](https://github.com/leanprover/lean4/tree/v4.36.0/src/Lean/Elab/PreDefinition)

`structuralRecursion` turns a definition into the recursor for the kernel, and hands the compiler the definition as written, with its recursive calls (`addAndCompilePartialRec`): what Feijoa's [folds that stop early](design/extraction.md#folds-that-stop-early-592-599) are compared with. Read: these two functions, in `Structural/Main.lean` and `Basic.lean`. Stored copies: `sha256:8a86ae2d1bae7f1b6c3e52a86f20e3460eecf0dbb7f7a891a16f89971d36be29` and `sha256:44501571eeb51e3104469864f568f7fad02f66a5fea9e1ae94b9500fc249cb74`.

### Berger, Lawrence, Nordvall Forsberg and Seisenberger 2015

Ulrich Berger, Andrew Lawrence, Fredrik Nordvall Forsberg and Monika Seisenberger. *Extracting verified decision procedures: DPLL and resolution.* Logical Methods in Computer Science 11(1:6), 2015. [arXiv:1502.02131](https://arxiv.org/abs/1502.02131)

Extracts a SAT solver with Minlog. Section 4 says that Minlog's eager evaluation computes a recursive call whether or not it is used, and that the translation to Haskell avoids this, the problem that Feijoa's [folds that stop early](design/extraction.md#folds-that-stop-early-592-599) solve in another way. Read: the abstract and section 4. Stored copy: `sha256:aded9ecd2d6d92b4004a8aabf05707371c002b2d04e713558c874d29b680f118`.

### Rocq extraction

The Rocq development team. The extraction plugin of Rocq 9.1.1, `plugins/extraction/extraction.ml`, with `pretyping/reductionops.ml` and `kernel/conversion.ml`. [Source pages](https://ocaml.org/p/rocq-runtime/9.1.1/doc/index.html)

Extraction evaluates types with `Reductionops`, the elaborator's evaluator, and the kernel has its own, `CClosure` ([ADR-30](decisions/adr-30-one-evaluator.md)). Read: the imports of the three files and their calls to an evaluator. Stored copies: `sha256:372fdc479de4459ffb20f3445f03781a7f4e98dc580735a76ed25e32412fcc19`, `sha256:f5ee7a3e886aed3f6480fbaacd96fcca27b5ad8e86d2883d28f647289deb1a07` and `sha256:8070a57fe05096e9ca306d0710ac74d8829d6c3af20b800c1246deb5810067ef`.

### Rocq extraction of stuck types

The Rocq development team. `extraction.ml` and `mlutil.ml` in `plugins/extraction` of Rocq 9.1.1. [Source](https://github.com/rocq-prover/rocq/blob/V9.1.1/plugins/extraction/extraction.ml)

A type that is a stuck case split or recursion becomes `Tunknown`, and terms get unchecked casts where types disagree ([comparison](design/finite-types-in-programs.md#what-other-systems-do)). Read: the function that extracts types, and the casts `MLmagic`. Stored copies: `sha256:58b74818fa1cbf0a445ed42d5421ee7fcb275556ff5073e6786437bfef326c4c` and `sha256:3cb6a4c815f87d5192cf5ece8529aed3ff2f607cb12c8abd4a5629275888939e`.

### Rocq extraction of nat

The Rocq development team. `ExtrOcamlNatInt.v` of the Rocq standard library 9.1.0. [Source](https://github.com/rocq-prover/stdlib/blob/V9.1.0/theories/extraction/ExtrOcamlNatInt.v)

Maps `nat` to OCaml's `int`, with uncertified replacements for named functions, and says that the mapping alone does not change the complexity of a function: the first of the ways that Feijoa's [folds over `Nat`](design/extraction.md#folds-over-nat-568) are compared with. Read: the file. Stored copy: `sha256:5f732282e25788f8786ae811980fcea4dbf964b60d217ba7b2f464eb97ecccaa`.

### Peyton Jones, Partain and Santos 1996

Simon Peyton Jones, Will Partain and André Santos. *Let-floating: moving bindings to give faster programs.* ICFP 1996. [doi:10.1145/232627.232630](https://doi.org/10.1145/232627.232630) · [Authors' copy](https://www.microsoft.com/en-us/research/wp-content/uploads/1996/05/float.pdf)

Moves a `let` inwards to the branch that uses it, and never into a function, in a compiler for a lazy language. Extracted programs do the same with a strict `let` ([folds that stop early](design/extraction.md#folds-that-stop-early-592-599)). Read: sections 1, 2 and 3.1. Stored copy: `sha256:1a514b986073e8c0544880e8b37702b8a6216fbb75c70dbf49453de2c659c052`.

### Peyton Jones and Marlow 1999

Simon Peyton Jones and Simon Marlow. *Secrets of the Glasgow Haskell Compiler Inliner.* Workshop on Implementing Declarative Languages, 1999. [authors' version](https://www.microsoft.com/en-us/research/wp-content/uploads/2002/07/inline.pdf) · journal version, 2002: [doi:10.1017/S0956796802004331](https://doi.org/10.1017/S0956796802004331)

Section 2.2 says why a value with a single use must not be moved into a function: it is then computed at each call, and the program can become slower without bound. The elaborator follows this for `let` ([sharing](design/elaborator.md#sharing-in-local-let)). [GHC 9.12.1](https://github.com/ghc/ghc/blob/ghc-9.12.1-release/compiler/GHC/Core/Opt/Simplify/Utils.hs#L1515) makes the exception for constants and functions that Feijoa makes (`canInlineInLam`). Read, in the workshop version: section 2.2 and the kinds of occurrence that the paper tells apart. Stored copy: `sha256:1aa0cd530e4ca6c220782b8b5fc603b95e1004cc0a25eef6f946adb1918211a5`.

### Rocq division of naturals

The Rocq development team. `Nat.v` of the core library of Rocq 9.1.1. [Source](https://github.com/rocq-prover/rocq/blob/V9.1.1/theories/Corelib/Init/Nat.v)

Defines division and remainder by `divmod`, one recursion on the dividend with two accumulators. Coq-HoTT's `nat_div_mod`, which `lib/` has ported, is the same recursion. The extractor recognizes its step ([folds over `Nat`](design/extraction.md#folds-over-nat-568)), and the checker the whole definition ([arithmetic on numerals](design/numerals.md#arithmetic-recognized-by-its-definition-594)). Read: `divmod`, `div`, `modulo` and the comments on them. Stored copy: `sha256:aa616444db20a48256223c0a065731883ba105947ff13f1e63d4e6fc9e397666`.

### Rocq primitive integers

The Rocq development team. *Primitive objects,* in the reference manual of Rocq 9.1.1. [Source](https://github.com/rocq-prover/rocq/blob/V9.1.1/doc/sphinx/language/core/primitive.rst)

63-bit machine integers are a type of their own, declared by axioms that `Print Assumptions` lists, and dedicated rules reduce their operations: the third way that Feijoa's [arithmetic on numerals](design/numerals.md#arithmetic-recognized-by-its-definition-594) is compared with. Read: the section on primitive integers. Stored copy: `sha256:f3f3230196defdea13b342a7e7a9da2ae68816980e93941346db87abf21f1cec`.

### Lean 4 kernel evaluator

The Lean developers. The kernel of Lean 4.36.0, `src/kernel/type_checker.cpp` and `instantiate.cpp`. [Source](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp)

Evaluates by substitution, and keeps a table from each term to its weak-head value ([comparison](design/shared-evaluation.md#what-others-do)). Read: `whnf_core`, `whnf` and the uses of their tables, and for [the cost of the checker](design/checker-cost.md#3-evaluation-and-the-comparison-of-terms) the fields of `type_checker.h`, among them the table of comparisons that succeeded and the one of pairs whose arguments did not match, which the kernel goes on to unfold. For [comparing each pair once](design/conversion-table.md#what-others-do): `is_def_eq_core`, `lazy_delta_reduction_step` and `cache_failure`. Each node of a term holds its hash, computed from those of its parts when the node is built, so finding a term in a table does not begin by reading it: `Expr.Data`, `Expr.mkData` and `Expr.hash` in [`src/Lean/Expr.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean), read for the same section and not stored. The other files of this entry and of the entries on Rocq's lazy reduction, Agda's fast reduction, cctt and smalltt are stored in one archive: `sha256:767e0de70e47da2c38f3bf86c4631cc4f409349a391dc91e032a3fe7fc5780bd`.

### Rocq shared terms

The Rocq development team. Hashes and sharing of terms in the kernel of Rocq 9.1.0, [`kernel/constr.ml`](https://github.com/rocq-prover/rocq/blob/V9.1.0/kernel/constr.ml) and [`kernel/hConstr.ml`](https://github.com/rocq-prover/rocq/blob/V9.1.0/kernel/hConstr.ml)

A comment in the first file says why Rocq computes the hash of a term together with its shared form, and neither stops at a depth nor stores a hash in each term. The second makes a table of a term for the type checker, where equal parts are shared and compared by address, and each variable stands with its type. [Work beside an evaluation](design/checker-cost.md#work-beside-an-evaluation) weighs these ways. Read: the comment "hash-consing" and the function `hash` in the first file; the comments and the types in the second, without the functions that fill the table. No copy is stored.

### Lean 4 auxiliary definitions

The Lean developers. [`Lean/Meta/Closure.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Closure.lean) and [`Lean/Meta/AbstractNestedProofs.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/AbstractNestedProofs.lean) in Lean 4.36.0

The first makes an auxiliary definition of an open term by abstracting its free variables, and explains when a variable with a value can be a parameter. The second does so for the proofs inside a definition. The model for [naming the value of a `let`](design/let-values.md#what-others-do). Read: the introduction of the first; `abstractProof` with its comments in the second. For the same comparison we read `infer_let` in the [kernel](#lean-4-kernel-evaluator). No copy is stored.

### Rocq typing of a let

The Rocq development team. The type checker of the kernel of Rocq 9.1.0, [`kernel/typeops.ml`](https://github.com/rocq-prover/rocq/blob/V9.1.0/kernel/typeops.ml)

For a `LetIn` it checks the body in a context that holds the variable with its value, and substitutes the value into the resulting type ([comparison](design/let-values.md#what-others-do)). Read: the case `LetIn` of `execute`. No copy is stored.

### Agda let and where

The Agda team. *Local Definitions: let and where,* in the user manual of Agda 2.8.0. [Source](https://github.com/agda/agda/blob/v2.8.0/doc/user-manual/language/let-and-where.lagda.rst)

Says that a `let` is substituted and "cannot be used to introduce sharing", and that a `where` can be attached to a clause ([comparison](design/let-values.md#what-others-do)). Read: the sections on `let` expressions, and those on `where` up to the examples. No copy is stored.

### Agda terms

The Agda team. The internal syntax of Agda 2.8.0, `Agda.Syntax.Internal`. [Source](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/Syntax/Internal.hs)

The type `Term` has no field for a hash or another stored result ([comparison](design/checker-cost.md#work-beside-an-evaluation)). Read: the declaration of `Term`. No copy is stored.

### Rocq lazy reduction

The Rocq development team. The kernel's lazy reduction in Rocq 9.1.1, `kernel/cClosure.ml`. [Source](https://github.com/rocq-prover/rocq/blob/V9.1.1/kernel/cClosure.ml)

Terms with delayed substitutions (`FCLOS`, `FLIFT`), which are overwritten with their result (`Zupdate`). The model for [ADR-36](decisions/adr-36-shared-evaluation.md), with Agda's. Read: the interface, and the parts of the code about sharing. Stored with [Lean's evaluator](#lean-4-kernel-evaluator).

### Agda fast reduction

The Agda team. `Agda.TypeChecking.Reduce.Fast` in Agda 2.8.0. [Source](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Reduce/Fast.hs)

A "call-by-need environment machine with an implicit heap", used for reduction during checking ([comparison](design/shared-evaluation.md#what-others-do)). Read: the introduction, and the comments on the machine and its closures. Stored with [Lean's evaluator](#lean-4-kernel-evaluator).

### Lean 4 natural numbers

The Lean developers. The type `Nat` of Lean 4.36.0, in `Init/Prelude.lean`. [Source](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean)

The kernel and the compiler treat `Nat` specially and use binary numbers for it, and an attribute on each arithmetic function names the C function that replaces it ([folds over `Nat`](design/extraction.md#folds-over-nat-568)). Read: the comment on `Nat` and the attributes on its functions; `lean_nat_pow` in [`runtime/object.cpp`](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/object.cpp), which refuses an exponent of 2³² or more for a base above 1; `Nat.repr` and `toDigits` in `Init/Data/Repr.lean`, which divide by ten once for each digit of a large number. Stored copies: `sha256:4e328f8f9ab8c511907489e361c418d0d0ea31759d33863f166536c4f827133e`, `sha256:8191f01219b25f6e5c2d31cec7484fb2af079376f2678f1ec9382760b10df2e7` and `sha256:d61665f84f97f41c7d49a6e7746621dd6842878b127306ea67a27d706187ec15`.

### Lean 4 expressions

The Lean developers. `Lean.Expr` in Lean 4.36.0. [Source](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean)

Each expression stores a 32-bit hash and its approximate depth, computed from those of its parts when it is built, so no comparison of hashes visits an expression ([comparison](design/extraction-search.md#the-alternatives)). Read: `Expr.Data`, `Expr.mkData` and the computed field `Expr.data`, in the Lean release that this repository pins.

### Lean 4 finite numbers

The Lean developers. The type `Fin` of Lean 4.36.0, in `Init/Prelude.lean` and `Init/Data/Fin/Basic.lean`, and the compiler's `LCNF/MonoTypes.lean`. [Source](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/MonoTypes.lean)

`Fin n` is a structure of a number and a proof. A structure with one field that is needed at run time is represented by that field, and a type that is not understood becomes `anyExpr`, an untyped value ([comparison](design/finite-types-in-programs.md#what-other-systems-do)). Read: the declaration of `Fin`, `castSucc` and `last`, and `toMonoType` with `hasTrivialStructure?`. Stored copies of the last two files: `sha256:bb3d4e46cb40a24f5a09e6e003c76f2b84140a598df81233f0bffe3afe08cbf4` and `sha256:0ba624d031b11e3e77eba21a31a59f373c756ee9ae67c3010b1d90b4fdf86fc3`. For `Init/Prelude.lean` see [Lean 4 natural numbers](#lean-4-natural-numbers).

### MathComp ordinals

The Mathematical Components team. `fintype.v` of MathComp 2.5.0. [Source](https://github.com/math-comp/math-comp/tree/mathcomp-2.5.0)

The type `'I_n` pairs a number with a proof that it is below `n` ([comparison](design/finite-types-in-programs.md#what-other-systems-do)). Read: the declaration of `ordinal`. Stored copy: `sha256:489e1f966045970d2b0bf8478c53dd36eef76bad74749b9093277be70d8f7eff`.

### Agda built-in naturals

The Agda team. *Built-ins,* in the user manual of Agda 2.8.0. [Source](https://github.com/agda/agda/blob/v2.8.0/doc/user-manual/language/built-ins.lagda.rst)

A pragma binds a user's definition to a primitive such as `NATPLUS`, and the primitive computes on closed terms ([folds over `Nat`](design/extraction.md#folds-over-nat-568)). Before it accepts a binding, Agda checks that the definition satisfies the equations of the operation, among them the ones for division and remainder. Read: the section on natural numbers; the checks for division and remainder in [`TypeChecking/Rules/Builtin.hs`](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Rules/Builtin.hs), and the formula that computes them in [`TypeChecking/Primitive.hs`](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Primitive.hs). Stored copies: `sha256:9a248fdfdb3160e9fc05a50bfd6ef03bbdcc0000c0d432163e5918b6472036f5`, `sha256:dc9f6915ca68764dcf1e5f87d6a07d2df224584e78a9a2542d7f2256d84b5637` and `sha256:72d52c8e8f820ec6d3a0b4b8ae7e00560b0e1fc645de0afccca60ae55768c9cd`.

### Agda finite types

The Agda team. `Agda/Compiler/Treeless/Builtin.hs` of Agda 2.8.0, and `Data/Fin/Base.agda` of the standard library 2.3. [Compiler source](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/Compiler/Treeless/Builtin.hs) · [Library source](https://github.com/agda/agda-stdlib/blob/v2.3/src/Data/Fin/Base.agda)

The compiler turns only the built-in natural numbers into integers. `Fin` stays a chain of constructors, with a recursion `toℕ` to its number ([comparison](design/finite-types-in-programs.md#what-other-systems-do)). Read: the first file, and the start of the second. Stored copies: `sha256:aa1ebac7674eeea0e85d14e7843862350d2db57cbcddc034feb039167988899b` and `sha256:4e120b3bfc615de4130b3183e42d9a36fb5ba2cf07c94deb1fb8de229b302b13`.

### Idris 2 naturals

The Idris developers. *Builtins,* in the documentation of Idris 2 0.8.0, and `Compiler/Opts/Constructor.idr` of the compiler. [Documentation source](https://github.com/idris-lang/Idris2/blob/v0.8.0/docs/source/reference/builtins.rst) · [Compiler source](https://github.com/idris-lang/Idris2/blob/v0.8.0/src/Compiler/Opts/Constructor.idr)

Types of the shape of the natural numbers become integers, conversions are recognized by the shape of their definition, and five arithmetic functions are replaced by name ([folds over `Nat`](design/extraction.md#folds-over-nat-568)). Read: the documentation page and the list `natHack`. Stored copies: `sha256:413f297e47db7e0812580752a0467d4d6054c6038cb080c6fbe7cc0be9c05613` and `sha256:542fc5a337fa63fd595c2ec80de2e715e5e20b985c2e6c0a5f37cc7270ddeb02`.

### Idris 2 finite types

The Idris developers. `TTImp/ProcessData.idr` of Idris 2 0.8.0. [Source](https://github.com/idris-lang/Idris2/blob/v0.8.0/src/TTImp/ProcessData.idr)

`calcNaty` marks a declared type for representation by an integer if it has two constructors, one without run-time arguments and one with a single argument of the type itself. `Fin` has that shape ([comparison](design/finite-types-in-programs.md#what-other-systems-do)). Read: `calcNaty` and the functions beside it. Stored copy: `sha256:7160c688a19994aeac3e8aa94e26e8dfd2850293433b156c278ef632e3664771`.

### McTT

Junyoung Jang, Antoine Gaulin, Jason Z. S. Hu and Brigitte Pientka. *McTT: A Verified Kernel for a Proof Assistant.* Proceedings of the ACM on Programming Languages 9(ICFP), pp. 190–221, 2025. [doi:10.1145/3747511](https://doi.org/10.1145/3747511)

A kernel for Martin-Löf type theory verified in Rocq with normalization by evaluation, from which an OCaml checker is extracted. For the [comparison](design/shared-evaluation.md#what-others-do) of how systems share work we read §§3.2–3.3 and §6, and the definition of evaluation in the source at commit `2643df3`. Stored copies: `sha256:de901c706df6cba12d165b000983ae0b65e793ca4ed8dc54a3ff8e0bd035a53b` (paper) and `sha256:74eda2254f8ee19a986428e37675cede6db32353a2f5dc3c219938949c6f3144` (source).

### Theocharis and Brady 2025

Constantine Theocharis and Edwin Brady. *Custom Representations of Inductive Families.* TFP 2025, LNCS 15652, pp. 302–328, 2025. [arXiv:2505.21225](https://arxiv.org/abs/2505.21225)

A language in which the author of a type declares how its values are represented, and proves that the representation fits. An alternative in [programs over finite types](design/finite-types-in-programs.md#the-alternatives). Read: the introduction, the examples and the passage on `Fin`, in arXiv v2. Stored copy: `sha256:fb9afd192c422c329ba8888eaa520bcfdd7dee6afdbce02c5bd27b1bce7e1c7b`.

### Pollitt et al. 2023

Florian Pollitt, Mathias Fleury and Armin Biere. *Faster LRAT Checking Than Solving with CaDiCaL.* SAT 2023, LIPIcs 271, 21:1–21:12, 2023. [doi:10.4230/LIPIcs.SAT.2023.21](https://doi.org/10.4230/LIPIcs.SAT.2023.21)

Has the SAT solver CaDiCaL write LRAT proofs itself, and says that neither it nor the best solvers of the two years before use RAT steps. That is why `Programs.Refutation` does without them. Read: abstract, section 1 and the results in section 5. Stored copy (SHA-256): `a79cdd66ad15dde27faec9e2dd9a0b25be33f795c6ef2ab3209e755432b531a8`.

### Philipp 2026

Tobias Philipp. *Zero-Trust Formal Methods: AI Agents Build Verified Checkers for Untrusted Solvers.* Preprint, 2026. [arXiv:2611.28704](https://arxiv.org/abs/2611.28704)

Agents build checkers for the answers of SAT, SMT and answer-set solvers, each proved right in Isabelle/HOL and again in Verus. It reports errors in three checkers and five solvers that accepted something wrong. Its checkers need not accept every right certificate, where `Programs.Checker` asks for a proof that each true claim has a witness. Of 492 random changes to the checkers and example programs, 96 still verified, and 32 of those only made the program refuse more (appendix E), the gap that [comparison completeness](design/comparison-completeness.md#how-others-do-it) is about. Read: abstract, sections 1 to 4, the start of 5, the speed of the checkers in section 8, the end of 9, the first part of 10, and appendix E. Stored copy (SHA-256): `abfda46e9c6333e503bc0a31c894ecf9b92f98c88d83d745cf20edccfd5bb170`.

### Khan et al. 2026

Jam Kabeer Ali Khan, Jinhao Tan and Bruno C. d. S. Oliveira. *Linking as Evaluation: Correct Separate Compilation via First-Class Environments.* Preprint, 2026. [arXiv:2611.04993](https://arxiv.org/abs/2611.04993)

Calls separate compilation correct when a linked program behaves like the program formed by merging its sources, and proves this for a simply typed calculus in Lean 4. The source for the condition that a module's elaboration must not depend on what else is loaded ([object files](design/object-files.md)). Read: abstract, §1 and §2.2, in arXiv v1.

### Danielsson 2026

Nils Anders Danielsson. *Erased Postulates, Identity Types and Quotients.* Preprint, 2026. [arXiv:2609.08578](https://arxiv.org/abs/2609.08578)

Proves in Agda that a program returning a number still computes the right one when it uses axioms, univalence among them, only in erased code, provided the axioms are consistent together. The theory has quotients in running code, which Feijoa's extraction refuses when a quotient value must survive a run-time branch or loop. Read: §§1–6, Theorems 11.2 and 11.3 and the conclusion, in arXiv v1.

### Theocharis and Brady 2026

Constantine Theocharis and Edwin Brady. *Type Theory With Erasure.* FSCD 2026, LIPIcs 378, 31:1–31:21, 2026. [doi:10.4230/LIPIcs.FSCD.2026.31](https://doi.org/10.4230/LIPIcs.FSCD.2026.31) · [arXiv:2605.00655](https://arxiv.org/abs/2605.00655)

A type theory in which the context says whether code is for run time or only for checking, with extraction to the untyped lambda calculus proved correct in Agda. A model for erasure marks, if Feijoa should ever need them. Read: §§1, 7 and 9 and part of §2, in arXiv v1.

### Peregrine

*Peregrine*, a shared middle end for code generation from Agda, Lean and Rocq. Project page, last updated 2026-11-23. [Project page](https://peregrine-project.github.io/)

Translates a proof assistant's programs through one intermediate language to C, WebAssembly, OCaml and other targets. The page calls the middle end verified in Rocq, the Rocq input side verified, the Lean input side partially verified, and the Agda one unverified. The partial proof that [vision](vision.md) lists for Lean 4. Read: the project page only, so "verified" is the project's own word.

### con-leche

*con-leche*, a verified checker for Lean. Source repository, commit `ee811ae`. [Overview](https://github.com/leanprover/con-leche/blob/ee811aeff335ada2bad4725111e9693034ed49d8/OVERVIEW.md)

Reads compiled Lean modules and checks them with a program proved correct in Lean. Its modular theorem combines runs on single modules, the model for the theorem that Feijoa needs in order to check each module only once ([object files](design/object-files.md)). For the checker's default mode, its main theorem gives every accepted file a model in set theory, so no accepted file declares a theorem of `False`; it does not show that an accepted proof has a derivation in Lean's rules. The verified checker that [vision](vision.md) lists for Lean 4. Read: the README and, in the overview, the start of §0, the parts of §1 on runs and on the modular theorem, and the part of §2 on reading `.olean` files.

### Che et al. 2026

Xujun Che, Depeng Xu, Jian Xiang and Taufiqua Khan. *ProofPatch: Reviewing Lean Statements and Keeping the Reviews Valid as Formalizations Evolve.* Preprint, version 1, 31 October 2026. [arXiv:2611.01357](https://arxiv.org/abs/2611.01357)

A tool that records a reviewer's decision about a Lean statement together with fingerprints of the statement and of the definitions it depends on, and asks for a new review when one of them changes. One of the [alternatives for catching changed statements](design/statement-change-checks.md), which also uses its measurements. Read: §§1–9, without the appendix.

## Cost of programs

### Burton 1982

F. Warren Burton. *An efficient functional implementation of FIFO queues.* Information Processing Letters 14(5), pp. 205–206, 1982. [doi:10.1016/0020-0190(82)90015-1](https://doi.org/10.1016/0020-0190(82)90015-1)

The usual source for a queue made of two lists, which [`examples/program_cost/`](../examples/program_cost/README.md) proves linear. Not read: the details and the description come from later papers and a library that cite it.

### Johnsson 1985

Thomas Johnsson. *Lambda lifting: Transforming programs to recursive equations.* FPCA 1985, LNCS 201, pp. 190–203, 1985. [doi:10.1007/3-540-15975-4_37](https://doi.org/10.1007/3-540-15975-4_37)

Turns local functions into global ones that take their free variables as arguments. `feijoa extract --steps-module` does this to each loop, so that a proof can speak about it ([program cost](design/program-cost.md#the-cost-of-counting)). Read: the abstract only.

### Tarjan 1985

Robert Endre Tarjan. *Amortized Computational Complexity.* SIAM Journal on Algebraic and Discrete Methods 6(2), pp. 306–318, 1985. [doi:10.1137/0606031](https://doi.org/10.1137/0606031)

The potential method, for bounding a sequence of operations of which a few are expensive. `pay` in [`Programs/StepBounds.fj`](../lib/Programs/StepBounds.fj) is one step of such a proof. Not read: the publisher's site could not be opened from the machine that wrote this, so the entry rests on a search engine's summary.

### Danvy 2003

Olivier Danvy. *A New One-Pass Transformation into Monadic Normal Form.* CC 2003, and BRICS report RS-02-52, 2002. [doi:10.7146/brics.v9i52.21767](https://doi.org/10.7146/brics.v9i52.21767)

A translation that visits a program once, copies no code, and names each intermediate computation. The pass that writes a program that counts its steps has this form ([`Counting/Defs.lean`](../Feijoa/Extract/Counting/Defs.lean)). Read: the abstract only.

### Danvy and Schultz 2004

Olivier Danvy and Ulrik P. Schultz. *Lambda-Lifting in Quadratic Time.* FLOPS 2002, LNCS 2441, pp. 134–151, 2002, and BRICS report RS-04-12, 2004. [doi:10.1007/3-540-45788-7_8](https://doi.org/10.1007/3-540-45788-7_8)

Brings lambda lifting from cubic to quadratic time in the size of the program, and says why no way is faster: the result can have quadratic size. It is what the bounds on our own pass are [compared with](design/program-cost.md#the-cost-of-counting). Read: the abstracts only.

### Danielsson 2008

Nils Anders Danielsson. *Lightweight Semiformal Time Complexity Analysis for Purely Functional Data Structures.* POPL 2008. [doi:10.1145/1328438.1328457](https://doi.org/10.1145/1328438.1328457)

An Agda library in which the author marks steps with ticks and a monad adds them up in the type. The [proposal on what programs cost](design/program-cost.md) compares it with counting the extracted program. Read: the author's copy, §§1, 3 and 4, and parts of §§12 and 13. Stored copy: `sha256:4f735b31434a976fde28c5834d63745888ede138842c7c663d3f061d01f9a779`.

### Amadio et al. 2010

Roberto M. Amadio, Nicolas Ayache, Yann Régis-Gianas and Ronan Saillard. *Certifying cost annotations in compilers.* Preprint, 2010. [arXiv:1010.1697](https://arxiv.org/abs/1010.1697)

The method of the Certified Complexity (CerCo) project: a compiler that writes the cost of the object code back into the source, so that the source can be reasoned about. [ADR-33](decisions/adr-33-program-cost.md) takes the cost from the compiler's output for the reason it gives. Read: §1, and parts of §§2 and 3. Stored copy: `sha256:0e4d9f5fa3db219b7accf9e44b2ec5bcda1bddf342ee9d226beceb13cf43278a`.

### Forster and Kunze 2019

Yannick Forster and Fabian Kunze. *A Certifying Extraction with Time Bounds from Coq to Call-By-Value λ-Calculus.* ITP 2019, LIPIcs 141, 17:1–17:19, 2019. [doi:10.4230/LIPIcs.ITP.2019.17](https://doi.org/10.4230/LIPIcs.ITP.2019.17)

Extracts Coq functions to a λ-calculus and proves for each a bound on the number of reductions, from recurrences that a tactic derives. The closest work to [ADR-33](decisions/adr-33-program-cost.md), whose counted functions have the same type as its cost functions. Read: §§1–5.4 and the future work. Stored copy: `sha256:f373bc3c1bfd614ce1519783980996c3501e34130fe0c9d6bfeb802ed013677a`.

### Danner and Licata 2022

Norman Danner and Daniel R. Licata. *Denotational semantics as a foundation for cost recurrence extraction for functional languages.* Journal of Functional Programming 32, 2022. [doi:10.1017/S095679682200003X](https://doi.org/10.1017/S095679682200003X) · [arXiv:2002.07262](https://arxiv.org/abs/2002.07262)

Translates a functional program into one that also computes its cost, and proves on paper that this bounds the cost of evaluating the source. Read: arXiv version 3, §1 and what §2 says about the unit of cost. Stored copy: `sha256:d8f54320b3ceed491ce915937b46a72b19e84e1eb4d89df032003892689e5fb8`.

### Niu et al. 2022

Yue Niu, Jonathan Sterling, Harrison Grodin and Robert Harper. *A cost-aware logical framework.* POPL 2022. [doi:10.1145/3498670](https://doi.org/10.1145/3498670) · [arXiv:2107.04663](https://arxiv.org/abs/2107.04663)

Calf, a type theory in which a program carries its cost and cannot inspect it. Its case studies include the two-list queue of our trial. Read: arXiv version 2, §§1.1, 1.7 and 7. Stored copy: `sha256:7c1769b4d2ffcae8cc35d467106fe6b49bfd0c7d59c5e6a5f55f529bfaff6776`.

### Grodin et al. 2026

Harrison Grodin, Ethan Chu, Runming Li, Jan Hoffmann and Robert Harper. *Potential Functions as Types: A Synthetic Modal Formulation of Amortized Cost.* Preprint, 2026. [arXiv:2607.08547](https://arxiv.org/abs/2607.08547)

Joins the two usual ways to give amortized bounds, a function that stores potential and credits in types. Our loop theorem is its equation (1), summed over a run. Read: version 2, most of §1. Stored copy: `sha256:7fe7a4dcfc5480666842f847365a256064149f9a67f1704c6e29397aa364b672`.

### Isabelle time functions

Tobias Nipkow. *Time_Manual.thy*, the manual of the commands `time_fun` and `time_definition` in Isabelle's library, as of commit `9dd3457` of the project's mirror, read 2026-12-30. [Source](https://github.com/isabelle-prover/mirror-isabelle/blob/9dd345750c0f63d0c65c65fcb124d56b0b636df8/src/HOL/Library/Time_Manual.thy)

Generates from a function another that counts its calls. The precedent for generating the counted function in [ADR-33](decisions/adr-33-program-cost.md). Read: all of it. Stored copy: `sha256:bf85609145abd450fbb7138be74817fe330e7284100a2cde9a5be625317291c2`.

### CSLib TimeM

The CSLib project. *TimeM: Time Complexity Monad*, a file of Lean's computer science library, as of commit `7bd014c`, read 2026-12-30. [Source](https://github.com/leanprover/cslib/blob/7bd014c3103a415f912e34115e3ca4faf79ba952/Cslib/Algorithms/Lean/TimeM.lean)

Counts ticks that the author places, and says that they are not checked against the program's real cost. Read: its introduction and first definitions. Stored copy: `sha256:613c50f077b31270dcb84d87051bee00b069fd8c3cfa6981bf2fd2e397cafc66`.

### Findler running-time monad

Robert Bruce Findler. *monad/monad.v*, course material of EECS 395 (2013), as of commit `afaeb6f`, read 2026-12-30. [Source](https://github.com/rfindler/395-2013/blob/afaeb6f4076a1330bbdeb4537417906bbfab5119/monad/monad.v)

A Coq monad whose type states a property of the result and its running time together. The paper on it (McCarthy, Fetscher, New, Feltey and Findler, FLOPS 2016, [doi:10.1007/978-3-319-29604-3_10](https://doi.org/10.1007/978-3-319-29604-3_10)) was not read, because its open copy is on a host that the network settings block. Read: all of the file. Stored copy: `sha256:8aeaad86b1a955fff6de6836332057b7dac30cd900f926059c609db324a56e03`.

### SPARK User's Guide

AdaCore. *SPARK User's Guide*, the sections "Choosing an Assurance Target" and "How to View GNATprove Output", as of commit `8c29838`, read 2026-12-30. [Targets](https://github.com/AdaCore/spark2014/blob/8c2983873a5d84865fcc7c95dd3f909e16f97be2/docs/ug/en/usage_scenarios.rst) · [output](https://github.com/AdaCore/spark2014/blob/8c2983873a5d84865fcc7c95dd3f909e16f97be2/docs/ug/en/source/how_to_view_gnatprove_output.rst)

Five levels of what is proved about a program, and a table that counts proved, justified and unproved checks. The table of claims in [ADR-33](decisions/adr-33-program-cost.md) takes up the second. Read: the first section, and the second up to the summary table. Stored copies: targets `sha256:a81f9329e574e6696adce7e935a646b51331195411d073f5263a3b330ced5173`, output `sha256:01ff9e5953cbf4873cca5d2c0cd57cf2a1c6aa86a645ba52879a6bdddb009ce1`.

### Ganzinger and McAllester 2002

Harald Ganzinger and David McAllester. *Logical Algorithms.* ICLP 2002, LNCS 2401, pp. 209–223. [doi:10.1007/3-540-45619-8_15](https://doi.org/10.1007/3-540-45619-8_15) · [authors' copy](https://people.mpi-inf.mpg.de/alumni/ag2/2011/hg/papers/conferences/_02ICLP.pdf)

Bounds the time of an algorithm written as inference rules by the number of facts it derives and of partial matches of its rules. [What a proof of speed has to say](design/checker-cost.md#2-functions-that-search) counts the different questions of a search, and what it takes to list the ways to answer each, for the same reason. Read: the introduction and Theorem 1. Stored copy: `sha256:bfffdadeb7149b65d3bbe3dbaec2ca78dce5493f5924e7aeca9930fc8a86d6d8`.

### Guéneau et al. 2018

Armaël Guéneau, Arthur Charguéraud and François Pottier. *A Fistful of Dollars: Formalizing Asymptotic Complexity Claims via Deductive Program Verification.* ESOP 2018. [doi:10.1007/978-3-319-89884-1_19](https://doi.org/10.1007/978-3-319-89884-1_19) · [authors' copy](https://hal.science/hal-01926485/document)

Shows how a proof with `O` can go wrong, and why a bound with exact constants makes callers' proofs break. [What a proof of speed has to say](design/checker-cost.md#what-others-do) keeps numbers and says when to change. Read: §§1 and 2. Stored copy: `sha256:090cb72e4418d7fbecfd36a278d93ce5c583fa21de1f7228cc24aade604934dc`.

### Condoluci et al. 2019

Andrea Condoluci, Beniamino Accattoli and Claudio Sacerdoti Coen. *Sharing Equality is Linear.* PPDP 2019. [arXiv:1907.06101](https://arxiv.org/abs/1907.06101)

Decides in linear time whether two λ-terms with shared parts are equal when written out. Cited in [what others do](design/checker-cost.md#what-others-do) for how a comparison can be bounded by the size with sharing. Read: the introduction. Stored copy: `sha256:a6e3bd27a78064fad96a30dc1ae06a9d2bbd2504385a0a1bfe98829205ad1528`.

### Lasser et al. 2019

Sam Lasser, Chris Casinghino, Kathleen Fisher and Cody Roux. *A Verified LL(1) Parser Generator.* ITP 2019, LIPIcs 141, article 24. [doi:10.4230/LIPIcs.ITP.2019.24](https://doi.org/10.4230/LIPIcs.ITP.2019.24)

Proves in Coq that generated parsers with one token of lookahead are sound, complete and terminating, and measures that they are linear. An earlier version was not, because it computed the length of the remaining input again and again, as Feijoa's JSON reader once did (#136). Cited in [the table of phases](design/checker-cost.md#the-phases). Read: the introduction and the section on performance. Stored copy: `sha256:0e80eca0a7835ccbcc488ec0176be4b692f49d7398992ecda8012e0ffe7c4c58`.

### Ford 2002

Bryan Ford. *Packrat Parsing: Simple, Powerful, Lazy, Linear Time.* ICFP 2002. [doi:10.1145/581478.581483](https://doi.org/10.1145/581478.581483) · [arXiv:cs/0603077](https://arxiv.org/abs/cs/0603077)

A parser that tries its choices in order, with unlimited lookahead, takes linear time if it keeps every answer. The model for [the extractor's search](design/extraction-search.md#the-algorithm), and in [the table of phases](design/checker-cost.md#the-phases) the reason why the cost of a search is the number of its different questions. Read: the abstract and §§1 and 2. Stored copy: `sha256:4fde97d8dd3815da2e17043aceac97e6a9e4bcec5efe4363cd8d04acbde77a3c`.

### Maziarz et al. 2021

Krzysztof Maziarz, Tom Ellis, Alan Lawrence, Andrew Fitzgibbon and Simon Peyton Jones. *Hashing Modulo Alpha-Equivalence.* PLDI 2021. [doi:10.1145/3453483.3454088](https://doi.org/10.1145/3453483.3454088) · [arXiv:2105.02856](https://arxiv.org/abs/2105.02856)

Computes a hash for every part of a term, equal for parts that differ in the names of bound variables, in `O(n (log n)²)`. One of the [alternatives](design/extraction-search.md#the-alternatives) for the extractor's table of failed terms, and cited in [the table of phases](design/checker-cost.md#the-phases) for looking up a term: de Bruijn indices alone don't give such a hash. Read: the abstract, the introduction and §2. Stored copy: `sha256:37cda15bd6ff8605da609667e1eb54d8bc407455d5a19ec509c3403c7f51008d`.

### Carneiro 2019

Mario Carneiro. *Metamath Zero: The Cartesian Theorem Prover.* Preprint, 2019. [arXiv:1910.10703](https://arxiv.org/abs/1910.10703)

A small verifier whose proof files hold every step, also the unfolding of definitions, so that checking takes time in the length of the proof times the longest statement. The precedent for [writing choices down](design/checker-cost.md#2-functions-that-search). Read: version 2, the abstract and the section on the proof format and its verification. Stored copy: `sha256:3f7a034ca6f024d5eaaae6f99dd6591624cd3599ea443fc7f887f8bd30b12f93`.

### Accattoli et al. 2021

Beniamino Accattoli, Andrea Condoluci and Claudio Sacerdoti Coen. *Strong Call-by-Value is Reasonable, Implosively.* LICS 2021. [doi:10.1109/LICS52264.2021.9470630](https://doi.org/10.1109/LICS52264.2021.9470630) · [arXiv:2102.06928](https://arxiv.org/abs/2102.06928)

An abstract machine that evaluates also below binders, in time bounded by the number of reductions and the size of the input. Cited with Condoluci et al. Read: the introduction. Stored copy: `sha256:cd09a81cc741b1e37128b8f842eee275d23960ee782b3de6142dfbef98ea1cee`.

### Ramalingam and Srinivasan 1997

G. Ramalingam and Harini Srinivasan. *A Member Lookup Algorithm for C++.* PLDI 1997, pp. 18–30. [doi:10.1145/258915.258919](https://doi.org/10.1145/258915.258919) · [abstract](https://www.microsoft.com/en-us/research/publication/member-lookup-algorithm-c/)

Finds the member that a name means in a class with several base classes, with an "efficient algorithm" from a formalism for multiple inheritance. The problem behind [the look-up of a field](research-log/2026-12-31-one-way-matcher.md) in a structure that extends others. Read: the abstract only.

### Courant and Leroy 2026

Nathanaëlle Courant and Xavier Leroy. *A Lazy, Concurrent Convertibility Checker.* POPL 2026. [arXiv:2510.18418](https://arxiv.org/abs/2510.18418)

A comparison of λ-terms, proved correct in Rocq, that works on several ways to answer at the same time. Its §9 says why a bound in the size of the terms is useless, and gives one in the size of the smallest proof. [What a proof of speed has to say](design/checker-cost.md#3-evaluation-and-the-comparison-of-terms) rests on that section. Read: version 2, the introduction, §§6.3 and 9, the related work and the conclusion. Stored copy: `sha256:6384b268fe53f3be3b069edab81dd91c90828ab9889484ce95676bae396eb18d`.

## Programs with input and output

These inform the proposal on [programs with input and output](design/programs-with-effects.md).

### Hancock and Setzer 2000

Peter Hancock and Anton Setzer. *Interactive Programs in Dependent Type Theory.* CSL 2000, LNCS 1862, pp. 317–331, 2000. [doi:10.1007/3-540-44622-2_21](https://doi.org/10.1007/3-540-44622-2_21) · [preprint](https://csetzer.github.io/articles/iopreprint.pdf)

A program is a possibly infinite tree of commands, with a branch for each response, and running it is an operation outside the type theory. The type of a response may depend on the command. Trees are compared by bisimulation. Read: most, in the preprint. Stored copy: `ca0f7a839aa38533204cb1213cbc53d4cbee19a26b15365ff934b92466c73d61`.

### Ahrens, Capriotti and Spadotti 2015

Benedikt Ahrens, Paolo Capriotti and Régis Spadotti. *Non-wellfounded Trees in Homotopy Type Theory.* TLCA 2015, LIPIcs 38, pp. 17–30, 2015. [doi:10.4230/LIPIcs.TLCA.2015.17](https://doi.org/10.4230/LIPIcs.TLCA.2015.17) · [arXiv:1504.02949](https://arxiv.org/abs/1504.02949)

Constructs coinductive types from natural numbers and univalence, so that Feijoa could have interaction trees as library code. Read: abstract and main theorem. Stored copy: `c0b45aac44de8e9e62429132fd5d3828fb248ee3012040cad14fa19d407808bf`.

### Hawblitzel et al. 2015

Chris Hawblitzel, Jon Howell, Manos Kapritsos, Jacob R. Lorch, Bryan Parno, Michael L. Roberts, Srinath Setty and Brian Zill. *IronFleet: Proving Practical Distributed Systems Correct.* SOSP 2015, pp. 1–17, 2015. [doi:10.1145/2815400.2815428](https://doi.org/10.1145/2815400.2815428) · [author's copy](https://www.andrew.cmu.edu/user/bparno/papers/ironfleet.pdf)

Two distributed systems proved in Dafny, with the code that turns messages into bytes. A short main loop and a description of the network calls are trusted. Read: §§2.5 and 3.7, part of §3.4, and what it says of messages and effort. Stored copy: `a780f9b0ac2676e0153952a96f8a5a2d9b1afd9b4386e802d3fc485f3f8d5fb9`.

### Fonseca et al. 2017

Pedro Fonseca, Kaiyuan Zhang, Xi Wang and Arvind Krishnamurthy. *An Empirical Study on the Correctness of Formally Verified Distributed Systems.* EuroSys 2017, pp. 328–343. [doi:10.1145/3064176.3064183](https://doi.org/10.1145/3064176.3064183) · [author's copy](https://www.cs.purdue.edu/homes/pfonseca/papers/eurosys2017-dsbugs.pdf)

Sixteen faults in three verified systems, IronFleet, Verdi and Chapar. None was in the proved protocols. Eleven were in the unproved code between the program and the operating system, three in the tools that run the verifier and two in specifications (Figure 3). Nine of the eleven made a server crash or hang, and none was in IronFleet, the system with the fewest unproved parts. Two of the faults in the tools reported success when the prover had crashed or been interrupted. The authors also change a program at random to find what its specification leaves out (§5.2). Cited in [proof coverage](design/proof-coverage.md#how-others-do-it), and in [programs with effects](design/programs-with-effects.md#the-problem) for the faults around the program. Read: §§1–8, in the revised version of 19 April 2017. Stored copy: `sha256:f296afc2f134fc30f3791340faac224b06f41e35517d2dea556304862c7d281b`.

### Férée et al. 2018

Hugo Férée, Johannes Åman Pohjola, Ramana Kumar, Scott Owens, Magnus O. Myreen and Son Ho. *Program Verification in the Presence of I/O: Semantics, Verified Library Routines, and Verified Applications.* VSTTE 2018. [author's copy](https://cakeml.org/vstte18.pdf)

CakeML's model of a file system, in which a read or a write may handle fewer characters than asked. The code behind each call is trusted and kept short. Read: most. Stored copy: `196ed5ba85fe2d14eace5ea1ef52ec790d152568f9034858b1ef15a04a1da3c9`.

### Goy 2018

Alexandre Goy. *Trace Semantics via Determinization for Probabilistic Transition Systems.* Master's report, 2018. [arXiv:1802.09084](https://arxiv.org/abs/1802.09084)

Its Proposition 10 proves the standard fact that the functions from lists of inputs to outputs are the final machine of the kind that the proposal uses. Read: the section with that proposition. Stored copy: `4febd2260bae29c640f906df2a6b885d5d45ce860a9b28c0d291ae88d754cf2e`.

### Delaware et al. 2019

Benjamin Delaware, Sorawit Suriyakarn, Clément Pit-Claudel, Qianchuan Ye and Adam Chlipala. *Narcissus: Correct-by-Construction Derivation of Decoders and Encoders from Binary Formats.* Proceedings of the ACM on Programming Languages 3 (ICFP), 2019. [arXiv:1803.04870](https://arxiv.org/abs/1803.04870)

Derives a reader and a writer of a format from one description in Rocq. Formats are relations, so a value may have several encodings, where [ours](experiments/m12-14-small-service.md#how-others-do-it) has one. Read, in version 3: the abstract, the start of section 1, the definitions of section 2 and the part of section 7 on network protocols. Stored copy: `sha256:ec89ae3a9d32b69e0704beaae85b8abecd1cee5071445020e3361d03c51c1f44`.

### Ramananandro et al. 2019

Tahina Ramananandro, Antoine Delignat-Lavaud, Cédric Fournet, Nikhil Swamy, Tej Chajed, Nadim Kobeissi and Jonathan Protzenko. *EverParse: Verified Secure Zero-Copy Parsers for Authenticated Message Formats.* USENIX Security 2019. [Page of the authors' institution](https://www.microsoft.com/en-us/research/publication/everparse/)

A library of combinators in F* for formats of messages, and a compiler to it from descriptions of formats. Reading is proved to be the inverse of writing, and each message has one representation, which are the two laws of [our formats](experiments/m12-14-small-service.md#how-others-do-it). Read: only the abstract, on that page. We could not obtain the paper.

### Koh et al. 2019

Nicolas Koh, Yao Li, Yishuai Li, Li-yao Xia, Lennart Beringer, Wolf Honoré, William Mansky, Benjamin C. Pierce and Steve Zdancewic. *From C to Interaction Trees: Specifying, Verifying, and Testing a Networked Server.* CPP 2019. [doi:10.1145/3293880.3294106](https://doi.org/10.1145/3293880.3294106) · [arXiv:1811.11911](https://arxiv.org/abs/1811.11911)

A server in C proved to follow an interaction tree, over a model of sockets. Read: most, in the arXiv version. Stored copy: `8c7d610f72255df0c60ad718cf14b958e8ae88b5ea3d6f286aa4272e5f4b652c`.

### Popescu, Lammich and Hou 2020

Andrei Popescu, Peter Lammich and Ping Hou. *CoCon: A Conference Management System with Formally Verified Document Confidentiality.* Journal of Automated Reasoning 65, pp. 321–356, 2021 (online 2020). [doi:10.1007/s10817-020-09566-9](https://doi.org/10.1007/s10817-020-09566-9)

A state machine extracted from Isabelle and used for two conferences. A data race in the unproved layer around it mixed up two users' tokens. Read: sections 1, 2 and 5. Stored copy: `1739a7c38df78b12d64b1ff768d3d863d7b14404bfc6fcbfc33235cfc8a6de89`.

### Erbsen et al. 2021

Andres Erbsen, Samuel Gruetter, Joonwon Choi, Clark Wood and Adam Chlipala. *Integration Verification across Software and Hardware for a Simple Embedded System.* PLDI 2021, pp. 604–619, 2021. [doi:10.1145/3453483.3454065](https://doi.org/10.1145/3453483.3454065) · [author's copy](https://adam.chlipala.net/papers/LightbulbPLDI21/LightbulbPLDI21.pdf)

A controller for a light bulb, proved in Rocq by one theorem from its program down to the processor. Read: §§3.1, 5.9 and 7, and parts of §§1 and 6. Stored copy: `1f75988c76c9d655de8a9cf83f434ade06574d3aab6bd9a63f6f6156252c43c5`.

### Zhang et al. 2021

Hengchu Zhang, Wolf Honoré, Nicolas Koh, Yao Li, Yishuai Li, Li-yao Xia, Lennart Beringer, William Mansky, Benjamin Pierce and Steve Zdancewic. *Verifying an HTTP Key-Value Server with Interaction Trees and VST.* ITP 2021, LIPIcs 193, 32:1–32:19, 2021. [doi:10.4230/LIPIcs.ITP.2021.32](https://doi.org/10.4230/LIPIcs.ITP.2021.32)

Testing found that some clients could hang, which the proof did not exclude. Read: most. Stored copy: `f159b5ea9b2cbde408d7fd37fbdde308a27d999431ecd4dd944d2c9a7e72b04c`.

### Andrici et al. 2024

Cezar-Constantin Andrici, Ștefan Ciobâcă, Cătălin Hrițcu, Guido Martínez, Exequiel Rivas, Éric Tanter and Théo Winterhalter. *Securing Verified IO Programs Against Unverified Code in F\*.* Proceedings of the ACM on Programming Languages 8(POPL), pp. 2226–2259, 2024. [doi:10.1145/3632916](https://doi.org/10.1145/3632916) · [arXiv:2303.01350](https://arxiv.org/abs/2303.01350)

Input and output as an effect in the types of a language, with contracts about the calls made so far. Read: abstract, and what it leaves out of scope, in the preprint's version 3. Stored copy: `98ed2ef8bdb718df24ef8a446310247c3cc2ecb9763124a96bbd9f31ef9a9478`.

### Moon and Varshney 2026

Royce Moon and Lav R. Varshney. *Containment Verification: AI Safety Guarantees Independent of Alignment.* Preprint, version 2, 2026. [arXiv:2605.09045](https://arxiv.org/abs/2605.09045)

Proves in Dafny that the program around an AI model keeps to a policy whatever the model answers. Read: most. Stored copy: `06e699209e2bd6ba5fe5d34160261c4e96c6bb1e61979818d6e19de95c0cb396`.

### Agda's interaction trees

*Cubical/Codata/M/itree.agda*, in the cubical library of Agda, at commit `374ed76`. [GitHub](https://github.com/agda/cubical/blob/374ed7622f9f22181c4dd7e4baa3cd0396d5c83e/Cubical/Codata/M/itree.agda)

Interaction trees in a cubical type theory, defined from a type of possibly infinite trees. Read: the definitions. Stored copy: `986dd8cc367e9bb96bf4de392a8485b78f81fcc4e48ed06881c2b6fe5607336e`.

### Sans-I/O

*Writing I/O-Free (Sans-I/O) Protocol Implementations*, documentation page as served on 2026-12-31. [sans-io.readthedocs.io](https://sans-io.readthedocs.io/how-to-sans-io.html)

Advice from ordinary software: write a protocol as code that takes bytes and returns bytes, and keep sockets out of it. Read: all. Stored copy: `04bffdee12afe9906cab8c61408f2ff3ec93751fa539990a5d346e410170f38a`.

## Proofs and the defects they leave

### Yang et al. 2011

Xuejun Yang, Yang Chen, Eric Eide and John Regehr. *Finding and Understanding Bugs in C Compilers.* PLDI 2011, pp. 283–294. [doi:10.1145/1993498.1993532](https://doi.org/10.1145/1993498.1993532) · [authors' version](https://web.stanford.edu/class/cs343/resources/finding-bugs-compilers.pdf)

Generates random C programs without undefined behaviour, and found more than 325 unknown bugs in eleven C compilers. §3.1 tells what it found in the verified CompCert: six bugs in the unproved front end, two where the model of the PowerPC lacked a limit on a number, which the assembler caught, and a handful of crashes. After about six CPU-years of tests, the version then in development was the only compiler left without a wrong-code error. Cited in [proof coverage](design/proof-coverage.md#how-others-do-it) for where the bugs of verified software are. Read: the abstract, §1, §3.1 on CompCert, and the discussion of testing and verification, in the authors' version. Stored copy: `sha256:4381d8634181d8da3818cd72c27687abdbe90d33468f56aad26a8b2211df0424`.

### Celik et al. 2019

Ahmet Celik, Karl Palmskog, Marinela Parovic, Emilio Jesús Gallego Arias and Milos Gligoric. *Mutation Analysis for Coq.* ASE 2019, pp. 539–551. [doi:10.1109/ASE.2019.00057](https://doi.org/10.1109/ASE.2019.00057) · [author's copy](https://users.ece.utexas.edu/~gligoric/papers/CelikETAL19mCoq.pdf)

The tool mCoq changes a definition and checks whether the proofs about it still pass. Of 74 changes that passed and that the authors inspected, 33 showed a definition with too few lemmas, 30 a definition with none, and 11 did not change the meaning. One of the methods behind the trial for [comparison completeness](design/comparison-completeness.md#how-others-do-it). Read: abstract, §§1–3, and the results for the inspected changes. Stored copy: `sha256:a5f6e83611e95b206b6bfb25f1c755a03c08e38c48158d44afb0da8658547450`.

### Ji 2023

Ru Ji. *Finding False Assurance in Formal Verification of Software Systems.* Master's thesis, University of Waterloo, 2023. [UWSpace](https://uwspace.uwaterloo.ca/handle/10012/20231)

The tool FAST changes a verified program, and runs the tests on each version that still verifies. A version that fails them shows a gap in the specification that is a mistake. One that passes both is left for a person. It found 13 and 21 gaps in two systems. The work first appeared as Ru Ji and Meng Xu, *Finding Specification Blind Spots via Fuzz Testing*, IEEE S&P 2023. The trial for [comparison completeness](design/comparison-completeness.md#how-others-do-it) asks the same two questions of each rule of our comparison. Read: abstract, and chapters 3 and 4 in part. Stored copy: `sha256:267d93e34383a1e5510de220345c67113dfcf518429ce2a7f9138876c05fea66`.

### Große et al. 2007

Daniel Große, Ulrich Kühne and Rolf Drechsler. *Estimating Functional Coverage in Bounded Model Checking.* DATE 2007. [doi:10.1109/DATE.2007.364454](https://doi.org/10.1109/DATE.2007.364454) · [authors' copy](https://agra.informatik.uni-bremen.de/doc/konf/07date_coverage.pdf)

Asks whether the proved properties of a circuit fix what it does. An output is sent through a switch that a new free input can set to invert it. If the properties alone do not force the switch, they leave the output open, and the tool shows a case. The trial for [comparison completeness](design/comparison-completeness.md#how-others-do-it) puts an unknown into a program in the same way. Read: abstract and §§1–3. Stored copy: `sha256:7daf9dd06ddcae6b01dea56a64bd441263bfad4562923b4f3d658dc58940a37e`.

## Temporal logic and fairness

### Ruíz Barradas and Bert 2005

Héctor Ruíz Barradas and Didier Bert. *A Fixpoint Semantics of Event Systems with and without Fairness Assumptions.* Research report RR 1081-I, LSR 21, LSR-IMAG, Grenoble, 2005. [arXiv:cs/0512082](https://arxiv.org/abs/cs/0512082)

Restates UNITY's *leads to* for event systems, with its rules for a basic step, transitivity and disjunction (BRL, TRA and DSJ), and restates, from an earlier paper by the same authors, conditions that suffice for a basic step under weak fairness (WF0 and WF1). [`Temporal.LeadsTo`](../lib/Temporal/LeadsTo.fj) and [`Temporal.Fairness`](../lib/Temporal/Fairness.fj) prove the same rules for runs, where a property is a family of types over time. Read: the abstract, §2 and the start of §3. Stored copy: `sha256:4a46a78db0960a408278a572b9c638e09bc43c7db91f562b2413a419c678ca4b`.

### van Glabbeek and Höfner 2019

Rob van Glabbeek and Peter Höfner. *Progress, Justness and Fairness.* ACM Computing Surveys 52(4), article 69, 2019. [doi:10.1145/3329125](https://doi.org/10.1145/3329125) · [arXiv:1810.07414](https://arxiv.org/abs/1810.07414)

Classifies the fairness assumptions of the literature. §4 defines weak fairness for a set of tasks: a task that stays enabled from some time on is performed again and again. [`Temporal.Fairness`](../lib/Temporal/Fairness.fj) takes one task for each participant. Read: §§3–4, the start of §13 and part of §16, in the arXiv version. Stored copy: `sha256:8f8f7a58ab446b9b2bf2183150c1a7358bb62a17d8a7cc2dad8fc78b326a154e`.

## Systems and libraries

### Lean 4

Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language.* CADE-28, LNCS, pp. 625–635, 2021. [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37) · [lean-lang.org](https://lean-lang.org/)

Feijoa's host and verification language ([ADR-01](decisions.md#adr-01-lean-4-as-host-and-verification-language)).

### Lean compiled modules

The Lean developers. Lean 4.36.0 source: `Lean/CompactedRegion.lean`, `Lean/Environment.lean`, `Lean/Replay.lean` and `LeanChecker.lean`. [GitHub](https://github.com/leanprover/lean4/tree/v4.36.0/src)

How Lean stores checked modules in `.olean` files and loads them, and how `leanchecker` checks them again ([object files](design/object-files.md)). Read: the first file in full, the parts of the second that write a module, the start of the third, and the last in full.

### Lean comparator

Henrik Böving and the Lean developers. *Comparator.* Source repository at commit `865edc1`, and the command `lake comparator` of Lean 4.36.0, into which it was merged. [GitHub](https://github.com/leanprover/comparator/tree/865edc14486c3388e9225daa971da8e157488c3e)

Judges a proof against a trusted statement: every declaration that the statement uses, directly or through others, must be the same in both versions ([catching changed statements](design/statement-change-checks.md)). Read: the README, the comparison code in `Comparator/Compare.lean`, and the help text of `lake comparator`.

### Mokhov, Mitchell and Peyton Jones 2020

Andrey Mokhov, Neil Mitchell and Simon Peyton Jones. *Build Systems à la Carte: Theory and Practice.* Journal of Functional Programming 30, e11, 2020. [doi:10.1017/S0956796820000088](https://doi.org/10.1017/S0956796820000088)

Takes build systems apart into a way to order the steps and a way to decide which to run again. The source for [early cutoff](terminology.md#early-cutoff) and for the comparison in the design of the [agent server](design/object-files.md#what-comparable-systems-do). Read: §2.3 and §5.1 to §5.4, in the authors' manuscript of 4 February 2020. Stored copy: `sha256:4e59a833a67ef51a6e8b8d1cc685e20cfdcd052ebcbae8dd421f82f49dd156eb`.

### Salsa

The Salsa developers. *The "red-green" algorithm*, in the Salsa book, at commit `004d04c`. [Source](https://github.com/salsa-rs/salsa/blob/004d04cc8b1639c89ce3ee3d1c5566b5d72c52d6/book/src/reference/algorithm.md)

How a Rust library for incremental computation decides which functions to run again ([agent server](design/object-files.md#what-comparable-systems-do)). Read: that chapter in full. Stored copy: `sha256:99e8587ebe96a813dd91c2be8420ca40b364aa3eea7a567ff58e38afab2403e0`.

### rocq-lsp

Emilio J. Gallego Arias and contributors. *rocq-lsp* (formerly coq-lsp), at commit `b98a091`. [README](https://github.com/ejgallego/coq-lsp/blob/b98a0916cef179589e6d327237bd636cb3c22f95/README.md) · [`fleche/memo.ml`](https://github.com/ejgallego/coq-lsp/blob/b98a0916cef179589e6d327237bd636cb3c22f95/fleche/memo.ml)

A language server for Rocq that keeps the result of each command ([agent server](design/object-files.md#what-comparable-systems-do)). Read: the README's section on incremental checking, and what `memo.ml` compares to find a stored result. Stored copies: README `sha256:fbd0bf2032e2d32cb09c7c795dddac0038cc204b15be0146c5df7d423b0aca82`, `memo.ml` `sha256:361c4ae3eba8498bdbe84bb3e52849d09988d747ff500224f528e0f83fbdc365`.

### Lean language server

The Lean developers. *Lean Language Server*, the README in `src/Lean/Server/` of Lean 4.36.0. [GitHub](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Server/README.md)

How the server treats a file whose import changes ([agent server](design/object-files.md#what-comparable-systems-do)). Read: from the description of the watchdog process to that of the worker processes. The file is part of the Lean release that the build pins.

### Mathlib

The mathlib Community. *The Lean Mathematical Library.* CPP 2020, pp. 367–381, 2020. [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824) · [GitHub](https://github.com/leanprover-community/mathlib4)

Lean's mathematics library, which Feijoa does not depend on ([ADR-12](decisions.md#adr-12-mathlib-dependency-policy)).

### Rocq

The Rocq Prover. [rocq-prover.org](https://rocq-prover.org/)

The proof assistant in which Loquat and Quince are written; `lib/`'s ports are of Quince's Rocq files.

### Rocq comparison of terms

The Rocq development team. The comparison of terms in the kernel of Rocq's development version, `kernel/conversion.ml`, read on 2026-12-31. [Source](https://github.com/rocq-prover/rocq/blob/master/kernel/conversion.ml)

It has an optional table of comparisons, which holds the two terms with their pending shifts and whether they were equal. Versions 9.0 to 9.3 do not have it ([comparison](design/conversion-table.md#what-others-do)). Read: the uses of `ConvCache`, and a search for it in the five earlier versions. No copy is stored. The link leads to the newest version, which can differ. The hash of the text that was read is `sha256:be29d6c14fea9e947788792e8bed6943d4b09af192198249a439b0ff530e8bdf`.

### Rocq compiled libraries

The Rocq Prover developers. *The Rocq Prover commands*, in the reference manual, and `vernac/library.ml`, both at commit `3e800ca`. [Manual source](https://github.com/rocq-prover/rocq/blob/3e800caf0b3145ea62d022de123cf5a8ecde45dc/doc/sphinx/practical-tools/coq-commands.rst) · [code](https://github.com/rocq-prover/rocq/blob/3e800caf0b3145ea62d022de123cf5a8ecde45dc/vernac/library.ml)

What `.vo`, `.vos` and `.vok` files hold, the digests that tie a library to those it was compiled against, and the separate checker `rocqchk` ([object files](design/object-files.md)). Read: the manual's sections on compiled interfaces and on `rocqchk`, and the parts of the code that save and load a library.

### Coq-HoTT

Andrej Bauer, Jason Gross, Peter LeFanu Lumsdaine, Michael Shulman, Matthieu Sozeau and Bas Spitters. *The HoTT library: a formalization of homotopy type theory in Coq.* CPP 2017, pp. 164–172, 2017. [doi:10.1145/3018610.3018615](https://doi.org/10.1145/3018610.3018615) · [arXiv:1610.04591](https://arxiv.org/abs/1610.04591) · [GitHub](https://github.com/HoTT/Coq-HoTT)

The Rocq homotopy type theory library that Quince builds on; many `lib/` modules port Quince files that come from it ([library ledger](../lib/LEDGER.md)). Its homotopy groups are the set truncations of iterated loop spaces ([`Pi`](https://github.com/HoTT/Coq-HoTT/blob/fd312335d7949eb2b29aa33ad8552d5f49018a32/theories/Homotopy/HomotopyGroup.v#L96) and [`ppi_ptr_iterated_loops`](https://github.com/HoTT/Coq-HoTT/blob/fd312335d7949eb2b29aa33ad8552d5f49018a32/theories/Homotopy/HomotopyGroup.v#L177), read at commit `fd312335`), and `lib/` defines them in the same way. The [comparison of matrices](design/program-library.md#matrices-are-lists-of-rows) describes its matrices from a review, and we have not read those files.

### UniMath

The UniMath library of univalent mathematics in Rocq. [GitHub](https://github.com/UniMath/UniMath)

The upstream source, through Quince, of `lib/`'s order theory modules, among others ([library ledger](../lib/LEDGER.md)).

### agda-unimath

The agda-unimath library of univalent mathematics in Agda. [GitHub](https://github.com/UniMath/agda-unimath)

The upstream source, through Quince, of `lib/`'s Cantor and Schröder–Bernstein modules ([library ledger](../lib/LEDGER.md)).

### Cubical Agda

Andrea Vezzosi, Anders Mörtberg and Andreas Abel. *Cubical Agda: A dependently typed programming language with univalence and higher inductive types.* Proceedings of the ACM on Programming Languages 3(ICFP), pp. 1–29, 2019. [doi:10.1145/3341691](https://doi.org/10.1145/3341691). Extended version: Journal of Functional Programming 31, e8, 2021. [doi:10.1017/S0956796821000034](https://doi.org/10.1017/S0956796821000034) · [agda/cubical](https://github.com/agda/cubical)

Extends Agda with univalence and higher inductive types. [Vision](vision.md) compares it with Feijoa: it computes with univalence, and its kernel and compiler are unverified. Its library also defines homotopy groups as set truncations of iterated loop spaces ([`π`](https://github.com/agda/cubical/blob/374ed76/Cubical/Homotopy/Group/Base.agda#L55-L56)), and has the lemma behind `path_pmap_loops` ([`→∙Homogeneous≡`](https://github.com/agda/cubical/blob/374ed76/Cubical/Foundations/Pointed/Homogeneous.agda#L41), used with [`isHomogeneousPath`](https://github.com/agda/cubical/blob/374ed76/Cubical/Foundations/Pointed/Homogeneous.agda#L169)). We read those definitions at commit `374ed76`.

### Idris 2

Edwin Brady. *Idris 2: Quantitative Type Theory in Practice.* ECOOP 2021, LIPIcs 194, 9:1–9:26, 2021. [doi:10.4230/LIPIcs.ECOOP.2021.9](https://doi.org/10.4230/LIPIcs.ECOOP.2021.9) · [GitHub](https://github.com/idris-lang/Idris2)

A dependently typed language written in itself. A bound variable in its core is a number with a proof of which name in scope it stands for ([comparison](design/how-it-works.md#names-in-core)). We read `src/Core/TT/Var.idr` and the declaration of terms in `Term.idr` at commit `8a3ddca`, and not the paper.

### cubicaltt

Cyril Cohen, Thierry Coquand, Simon Huber and Anders Mörtberg. *cubicaltt.* Source repository. [GitHub](https://github.com/mortberg/cubicaltt)

An experimental checker for a cubical type theory in which authors declare higher inductive types ([comparison](design/higher-inductive-types.md#what-other-systems-do)). We read the code for such types in `Eval.hs` at commit `9baa6f2`.

### redtt

RedPRL. *redtt.* Source repository. [GitHub](https://github.com/RedPRL/redtt)

A checker for Cartesian cubical type theory that implements [Cavallo and Harper's](#cavallo-and-harper-2019) scheme without indexes ([comparison](design/higher-inductive-types.md#what-other-systems-do)). We read the code for coercion of declared types in `src/core/Val.ml` at commit `ae76658`.

### cooltt

RedPRL. *cooltt.* Source repository. [GitHub](https://github.com/RedPRL/cooltt)

An implementation of normalization by evaluation and elaboration for Cartesian cubical type theory. For the [comparison](design/shared-evaluation.md#what-others-do) of how systems share work we read the parts of `src/core/Semantics.ml` about application and closures, at commit `b39bf29`. Stored with [Lean's evaluator](#lean-4-kernel-evaluator).

### cctt

András Kovács. *cctt.* Source repository, at commit `fa00f7d`. [README](https://github.com/AndrasKovacs/cctt/blob/fa00f7d6f743b4ec8d6bee57e83b2e95469c6694/README.md)

A checker for a Cartesian cubical type theory, built for speed. Its notes explain why substitution for interval variables cannot be avoided and destroys sharing, and where laziness is needed ([comparison](design/shared-evaluation.md#what-others-do)). Read: the README's parts on evaluation. Stored with [Lean's evaluator](#lean-4-kernel-evaluator).

### smalltt

András Kovács. *smalltt.* Source repository, at commit `ea99b0f`. [README](https://github.com/AndrasKovacs/smalltt/blob/ea99b0f478e50dcb81ea19e40bfb4262339b22aa/README.md)

A demonstration of fast elaboration with dependent types. Definitions are evaluated when needed and most arguments at once ([comparison](design/shared-evaluation.md#what-others-do)). The source of the name *glued evaluation* ([terminology](terminology.md#glued-evaluation)). Read: the sections on glued evaluation and on strict and lazy evaluation, and for [comparing each pair once](design/conversion-table.md#what-others-do) the part on conversion, where the arguments are tried at most once. Stored with [Lean's evaluator](#lean-4-kernel-evaluator).

### Loquat

Loquat. [GitHub](https://github.com/d2b4/loquat)

Feijoa's sibling: mechanized metatheory of Cartesian cubical type systems in Rocq. The rule sheet cites it at commit `32d2e5f8` ([rule sheet §9](design/rule-sheet.md#9-provenance-and-departures)).

### Quince

Quince. [GitHub](https://github.com/d2b4/quince)

Feijoa's sibling: a mathematics library in homotopy type theory in Rocq, the source of most `lib/` ports ([library ledger](../lib/LEDGER.md)).

### CPython parser

The CPython developers. *Guide to the parser*, `InternalDocs/parser.md`, at tag `v3.14.0`. [Source](https://github.com/python/cpython/blob/v3.14.0/InternalDocs/parser.md)

Describes a parser that looks for a precise error only in a second run, after the first has failed, so that correct programs do not pay for it. Feijoa finds the place of an elaboration error the same way ([where an error is](design/elaborator.md#where-an-error-is)). Read: the parts on `invalid_` rules and on syntax errors.

### Sources on error positions

How three provers record where an argument was left out, read on 2026-12-30 in the files named here only: [Lean 4](#lean-4) `v4.36.0`, [`TermElabM.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Term/TermElabM.lean) (`MVarErrorInfo`: the metavariable, the syntax and the kind of argument); [Rocq](#rocq) `V9.1.0`, [`evar_kinds.ml`](https://github.com/rocq-prover/rocq/blob/V9.1.0/engine/evar_kinds.ml) (`ImplicitArg`: the function and the parameter) and [`himsg.ml`](https://github.com/rocq-prover/rocq/blob/V9.1.0/vernac/himsg.ml), whose message, "the implicit parameter ... of ... whose type is ...", Feijoa's follows; Agda `v2.7.0.1`, [`MetaVars.hs`](https://github.com/agda/agda/blob/v2.7.0.1/src/full/Agda/TypeChecking/Monad/MetaVars.hs) (`createMetaInfo`: the source range). Stored copy, with CPython's file: `sha256:57d531b1eb49b1807d4ee1102db6f9b3b932d8221900d47081e91d0a4bcda7bf`.

How they report a type that differs from the expected one, in the same versions: Lean says "has type ... but is expected to have type ..." ([`Check.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Check.lean), `mkHasTypeButIsExpectedMsg`), after writing out what the notation hides where the two differ (`addPPExplicitToExposeDiff`); Rocq says "The term ... has type ... while it is expected to have type ..." (`himsg.ml`), and prints the two types again with implicit arguments, universes or coercions written out until the texts differ (`explicit_flags`, `pr_explicit`); Agda shows the two that differ and then "when checking that the expression ... has type ..." ([`Errors.hs`](https://github.com/agda/agda/blob/v2.7.0.1/src/full/Agda/TypeChecking/Errors.hs), [`Call.hs`](https://github.com/agda/agda/blob/v2.7.0.1/src/full/Agda/TypeChecking/Pretty/Call.hs)). Stored copy of the files not in the first: `sha256:57f92e460dc4d37f42f0aa62b8399b56f3f9264ad721e22395d5c424c5a6a60a`.

### Sources on bound variables and suspensions

The files that [How Feijoa works](design/how-it-works.md#names-in-core) compares were read on 2026-12-29, in the parts that its links point to: [Rocq](#rocq) `3e800ca`, [Lean 4](#lean-4) `54c9df4`, [Agda](#agda-core-language) `153f16c`, [Idris 2](#idris-2) `8a3ddca`, [cooltt](#cooltt) `b39bf29`, HOL Light `c5a0d88`, [MetaRocq](#metarocq) `2301883`, [Coq-HoTT](#coq-hott) `8716247`, [agda-unimath](#agda-unimath) `86c8c81`, Lean 2 `8072fdf` and [agda/cubical](#cubical-agda) `374ed76`. Stored copy of the files, except Lean's `TermElabM.lean`: `sha256:e9e7bf0fc9990eb759d8892af848c169bcd8365d42b1e15a3cee999f8f9b2cfe`.

### Okasaki 1998

Chris Okasaki. *Purely Functional Data Structures.* Cambridge University Press, 1998. [doi:10.1017/CBO9780511530104](https://doi.org/10.1017/CBO9780511530104)

The usual source for the queue with two lists and for its cost on average. By the abstract of its chapter 5, that account "breaks in the presence of persistence", that is, when an old queue is used again. [Our rate limiter](experiments/m12-14-small-service.md#looking-at-the-first-item-took-it-out) ran into this. Read: only the publisher's abstracts of the chapters. We could not obtain the book.

### Lammich and Lochbihler 2010

Peter Lammich and Andreas Lochbihler. *The Isabelle Collections Framework.* ITP 2010, LNCS 6172, pp. 339–354, 2010. [doi:10.1007/978-3-642-14052-5_24](https://doi.org/10.1007/978-3-642-14052-5_24) · [authors' copy](https://pp.ipd.kit.edu/uploads/publikationen/lammich10itp.pdf)

Verified sets and maps behind abstract types, with a function from each implementation to a mathematical set or map, and algorithms written once for all of them. The [library of programming constructs](design/program-library.md) takes its shape from this design. Read: the paper's design and evaluation. Stored: `sha256:97f169dfbbf032627c319e6161f6f22950ab3024c4a0eaf7d78dcde50e6b556d`.

### Andronick et al. 2012

June Andronick, Ross Jeffery, Gerwin Klein, Rafal Kolanski, Mark Staples, He Zhang and Liming Zhu. *Large-Scale Formal Verification in Practice: A Process Perspective.* ICSE 2012, pp. 1002–1011, 2012. [doi:10.1109/ICSE.2012.6227120](https://doi.org/10.1109/ICSE.2012.6227120) · [authors' copy](https://trustworthy.systems/publications/nicta_full_text/5396.pdf)

The seL4 team's experience with re-verification motivates the [vision's proposed comparison](vision.md#what-would-count-as-progress) between changes to an implementation and changes to its specification. Read the abstract and §IV.D. The authors' PDF has SHA-256 `5e01c2a1da7d67e32baf920d7a06e9bae7c9033b5ec056c9af47e6502991cb45`. The private store was unavailable for this addition.

### Polikarpova et al. 2015

Nadia Polikarpova, Julian Tschannen and Carlo A. Furia. *A Fully Verified Container Library.* FM 2015, LNCS 9109, pp. 414–434, 2015. [doi:10.1007/978-3-319-19249-9_26](https://doi.org/10.1007/978-3-319-19249-9_26)

EiffelBase2: 46 classes whose contracts speak of a mathematical model, and about 2,000 lines of client code, most of it verified, that tests the contracts. Compared in the [library of programming constructs](design/program-library.md#what-others-do). Read: the abstract, the design and the evaluation. Stored: `sha256:56c0416c28e6b8ce4becbbf233df9452c760b30a8211803544dea6ce0d00cdc2`.

### Disselkoen et al. 2024

Craig Disselkoen, Aaron Eline, Shaobo He, Kyle Headley, Michael Hicks, Kesha Hietala, John Kastner, Anwar Mamat, Matt McCutchen, Neha Rungta, Bhakti Shah, Emina Torlak and Andrew Wells. *How We Built Cedar: A Verification-Guided Approach.* FSE Companion 2024, pp. 351–357, 2024. [doi:10.1145/3663529.3663854](https://doi.org/10.1145/3663529.3663854) · [arXiv:2407.01688](https://arxiv.org/abs/2407.01688)

A Lean model with proofs, compared with the production program in Rust on random inputs. It is a reason to keep a simple implementation that runs ([library of programming constructs](design/program-library.md#what-others-do)). Read in full, except the lists of bugs. Stored: `sha256:6d5a07ad49be965efa9db56b35b045b21acadf3c85818f717ab9e729536cda27`.

### Vero 2026

Zhe Ye, Hantao Lou, Yuechun Sun, Peiyang Song, Zhengxu Yan, Timothe Kasriel, Qingyang Zhang, Kaiyu Yang, Soonho Kong, Jingxuan He and Dawn Song. *Vero: Can AI Agents Build Formally Verified Software Repositories?* [arXiv:2608.13522](https://arxiv.org/abs/2608.13522), version 2, 2026.

A benchmark of 43 multi-module tasks drawn from software repositories, with specifications in Lean. The task descriptions informed the [choice of library components](design/program-library.md#the-problem). The results on repeated calls motivate a [proposed test of proof reuse](vision.md#what-would-count-as-progress). Read the abstract, the introduction, the table of tasks and the discussion of Figure 7 in §4.2. Stored: `sha256:6499a6c1c9f7b8b8bd6559ed6a6857d05330610ee5ae6dc04ed7dc6c3e5aad83`.

### Lean maps and sets

The Lean developers. *Maps and Sets*, in the Lean Language Reference, accessed 2026-12-30, and `Std.Data.ExtHashMap.Basic` at commit `67213c7`. [Manual](https://lean-lang.org/doc/reference/latest/Basic-Types/Maps-and-Sets/) · [code](https://github.com/leanprover/lean4/blob/67213c7801874adb382e3bc79551f8fe7c1dad95/src/Std/Data/ExtHashMap/Basic.lean)

Verified hash and tree maps as concrete types, and extensional variants as quotients ([comparison](design/program-library.md#what-others-do)). Read: the chapter's introduction, and what it says of the extensional types. Stored: `sha256:2df9059597dc677c0d4d2dec7e5fa8ab57d18f4d580bfda030ef52bdd9c27ed4` (manual), `sha256:7fd6ba490503b0a8fdb9ffa202343ec0af14a03fe2760f026104a48b82a88966` (code).

### Lean tree map

The Lean developers. `Std.Data.TreeMap.Basic`, in Lean 4.36.0, commit `611c117`. [Code](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Std/Data/TreeMap/Basic.lean)

Maps in order as "size-bounded trees, a type of self-balancing binary search tree", with a proof of their shape inside the type ([comparison](experiments/m12-12-ordered-maps.md#how-others-offer-it)). The times of `Programs.BTree` are measured against it. Read: the introduction, the comment on the type, and the names and types of the operations. Stored copy: `sha256:01f0ba418712fa6d55dcbb709d9637f8ef2805ddc6377a07fcfa5a17aace1c02`.

### Lean queue

Daniel Selsam. `Init.Data.Queue`, in Lean 4.36.0, commit `611c117`. [Code](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Queue.lean)

The queue with two lists that `two_list_queue` in [`Programs.Queue`](../lib/Programs/Queue.fj) also is. Its comments give the cost of each operation, and it has no theorems. Read: all. Stored copy: `sha256:ef3bb25d6b151ae4b623980a77c7f1f80ecde26970437f294f15de8281043e78`.

### Lean persistent hash map

Leonardo de Moura. `Lean.Data.PersistentHashMap`, in Lean 4.36.0, commit `611c117`, 2019 and later. [Code](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Data/PersistentHashMap.lean)

A map as a hash trie (also called a hash array mapped trie), a tree over the digits of a hash, with 32 places in each node, at most seven levels, and a pair of arrays, of keys and of values, where hashes agree. `Programs.HashMap` has this shape with lists in place of the arrays. Read: the types and constants at the start of the file, which is in the Lean release that this repository pins. The idea is usually credited to Phil Bagwell's *Ideal Hash Trees*, EPFL, 2001 ([record](https://infoscience.epfl.ch/record/64398)), which we have not read.

### Rocq finite map interface

The Rocq developers. `FSets/FMapInterface.v`, in Rocq's Stdlib at commit `831c10c`. [Code](https://github.com/rocq-prover/stdlib/blob/831c10c485ec5f7c7ac12aeab35dc281733e75af/theories/FSets/FMapInterface.v)

Module types for finite maps, with and without ordered keys, and a note on three notions of equal maps ([comparison](design/program-library.md#what-others-do)). Read: the introduction, the signature without order and the part on equality. Stored: `sha256:e4565b3239a4dd7ddf5dc80faacbbcadde161dad8eafcd60bc333ae7ef28e93a`.

### std++

The std++ developers. `fin_maps.v` and `gmap.v`, in std++ at commit `eff4b49`. [Interface](https://gitlab.mpi-sws.org/iris/stdpp/-/blob/eff4b496d1348770770ff262b8a9dff3f89592b7/stdpp/fin_maps.v) · [implementation](https://gitlab.mpi-sws.org/iris/stdpp/-/blob/eff4b496d1348770770ff262b8a9dff3f89592b7/stdpp/gmap.v)

A Rocq library whose class `FinMap` states finite maps by operations and laws, one of them that maps with equal look-ups are equal ([comparison](design/program-library.md#what-others-do)). Read: the class, and the opening comment and type of `gmap.v`. Stored: `sha256:d51ae791679736197275e7c4f8d73d3a498eab9412722da1a2f0d190d4283afe` and `sha256:09b97b7f5b81aeb54c7adc01f3aa7187d5af02d9ebc815b1f8c8313a19d08565`.

### Agda standard library maps

The Agda community. `Data.Tree.AVL.Map` and its `Membership.Propositional.Properties`, in the Agda standard library at commit `131fe88`. [Map](https://github.com/agda/agda-stdlib/blob/131fe88672a38f3ec6157852856a6f02174a09b4/src/Data/Tree/AVL/Map.agda) · [lemmas](https://github.com/agda/agda-stdlib/blob/131fe88672a38f3ec6157852856a6f02174a09b4/src/Data/Tree/AVL/Map/Membership/Propositional/Properties.agda)

Maps as balanced trees, with lemmas about membership after insertion and about look-up ([comparison](design/program-library.md#what-others-do)). Read: the types in both files. Stored: `sha256:ad274362f487ab94bca6e9e640a85b8e44f36b9890375c500055415dde7050fd` and `sha256:778a1634fb6c31ead7e3fc48b5704db7952205ea6013f9cd58627427f4f54ba3`.

### Angiuli, Cavallo, Mörtberg and Zeuner 2021

Carlo Angiuli, Evan Cavallo, Anders Mörtberg and Max Zeuner. *Internalizing Representation Independence with Univalence.* Proceedings of the ACM on Programming Languages 5(POPL), 2021. [doi:10.1145/3434293](https://doi.org/10.1145/3434293) · [arXiv:2009.05547](https://arxiv.org/abs/2009.05547)

Quotients two related implementations at once, so that univalence makes them equal, with multisets as lists and as association lists for an example ([comparison](design/program-library.md#what-others-do)). Read: the abstract and Example 5.5. Stored: `sha256:5c9f4e4d3a88c1f1950a7e653f84aefda7391d38dea6809439621caf34e67115`.

### Rust B-tree map

The Rust developers. `alloc::collections::btree::map`, in Rust 1.90.0, commit `1159e78`. [Code](https://github.com/rust-lang/rust/blob/1159e78c4747b02ef996e55082b704c09b970588/library/alloc/src/collections/btree/map.rs)

The ordered map of Rust's standard library. Its comment says why a B-tree fits memory better than a binary tree, and that each node is searched from its start, as in `Programs.BTree` ([comparison](experiments/m12-12-ordered-maps.md#how-others-offer-it)). Read: the comment on `BTreeMap` and the names of its operations. Stored copy: `sha256:10ebb069bcac9645c52230639c222684517a4df9f863cb844d127fb540d9a28c`.

### Java navigable map

Doug Lea and Josh Bloch. `java.util.NavigableMap`, in JDK 21, commit `890adb6`. [Code](https://github.com/openjdk/jdk/blob/890adb6410dab4606a4f26a942aed02fb2f55387/src/java.base/share/classes/java/util/NavigableMap.java)

An interface for maps in order, with a method for each of the four nearest keys and views between two keys ([comparison](experiments/m12-12-ordered-maps.md#how-others-offer-it)). Read: the comment on the interface. Stored copy: `sha256:47758c70e91ba72f7cba7139fe939c27a6ef07a2df085feb8310fcc9d052a8ce`.

### Haskell containers

The Haskell containers developers. `Data.Map.Internal`, in containers 0.7, commit `4fda06c`. [Code](https://github.com/haskell/containers/blob/4fda06c43ea14f808748aa8988158946c3ce0caf/containers/src/Data/Map/Internal.hs)

Maps in order as size balanced binary trees. `takeWhileAntitone` takes any test that goes down with the keys, and leaves that condition to the user. `Programs.OrderedMap` has the same general form and asks for a proof ([comparison](experiments/m12-12-ordered-maps.md#how-others-offer-it)). Read: the comments on `lookupGE` and `takeWhileAntitone` and the note on the implementation. Stored copy: `sha256:541dd92c62307a6543edbc0269af44d95973b4de647149a75c5660697e5c2e56`.

### Cohen, Dénès and Mörtberg 2013

Cyril Cohen, Maxime Dénès and Anders Mörtberg. *Refinements for Free!* CPP 2013, LNCS 8307, pp. 147–162, 2013. [doi:10.1007/978-3-319-03545-1_10](https://doi.org/10.1007/978-3-319-03545-1_10)

CoqEAL, a Rocq library that proves an algorithm correct on MathComp's types and carries the proof over to data that computes, matrices among them ([comparison](design/program-library.md#matrices-are-lists-of-rows)). Not read: neither the paper nor the library. What we say about its matrices comes from the review that the comparison names.

### Kellison et al. 2023

Ariel E. Kellison, Andrew W. Appel, Mohit Tekriwal and David Bindel. *LAProof: A Library of Formal Proofs of Accuracy and Correctness for Linear Algebra Programs.* ARITH 2023. [doi:10.1109/ARITH58626.2023.00021](https://doi.org/10.1109/ARITH58626.2023.00021) · [author copy](https://www.cs.princeton.edu/~appel/papers/LAProof.pdf)

A Rocq library that holds matrices as lists of rows, over any type of entries, and proves that its operations agree with MathComp's. It says why it takes lists and not MathComp's matrices ([comparison](design/program-library.md#matrices-are-lists-of-rows)). Read: section III, on its functional models and their connection to MathComp, and the part of the conclusion on why it uses lists. Stored: `sha256:58ad59aea33338e838e955a41e67be4a8bec8c73fa72184b6087da862267d6cd`.

### Lammich 2013

Peter Lammich. *Automatic Data Refinement.* ITP 2013, LNCS 7998, pp. 84–99, 2013. [doi:10.1007/978-3-642-39634-2_9](https://doi.org/10.1007/978-3-642-39634-2_9)

The Autoref tool for Isabelle, which turns algorithms over abstract sets and maps into ones over concrete structures and produces the refinement theorem ([alternatives](design/program-library.md#alternatives)). Read: the abstract only, as quoted by others. Not stored, because the author's site refused the download.

### Mündler and Nipkow 2022

Niels Mündler and Tobias Nipkow. *A Verified Implementation of B+-trees in Isabelle/HOL.* Preprint, version 1, 2022. [arXiv:2208.09066](https://arxiv.org/abs/2208.09066)

Proves look-up, insertion and range queries of B<sup>+</sup>-trees correct by comparing each with an operation on the sorted list of the tree's entries, a method the authors take from Nipkow's work on search trees, which we have not read. `Programs.BTreeRight` follows it ([comparison](experiments/m12-12-ordered-maps.md#why-a-b-tree-of-lists)). Read: version 1, sections 1 to 4 and 6. Stored copy: `sha256:8e8ad289a37bc8bc3494a9ddaf67fd54391af8a72add9bef86566e67ccf8b347`.

### Rattle 2026

Anthropic. *Rattle*, with the proof assistant *AnTT*. Research preview at commit `3237c14`, December 2026. [GitHub](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56)

A language like Rust whose contracts are proved in an implementation of Cartesian cubical type theory. Its libraries of containers and solvers are compared in the [library of programming constructs](design/program-library.md#what-others-do). Read: the page on the AnTT library in large part, and the first half of four other pages. Not built or run. Stored copies of those five: the README `sha256:61596a24d46996fc17ba10efa5f6b038f067bca02e87d85172e8d25eb0a310a3`, AnTT `sha256:51cd880cec13b9324d743c44c464a8f9e66330e3201f7aada09bb134c6c13619`, its library `sha256:44dd9ba9ca8dab8662f93d536edfdf0942db49a4d41b06bf4ef7ef88880ac798`, zlib `sha256:4012cb5f55604541d8547c745186b41791cc4fcab4e8f0387937cef520af08cd` and the example compiler `sha256:34815d9e6c52932fa4899fe7600d4d364bf6549abca11ca0099ea1210393d623`.

## Review and decisions

### Lakatos 1963

Imre Lakatos. *Proofs and Refutations (I).* The British Journal for the Philosophy of Science 14(53), pp. 1–25, 1963. [jstor.org](https://www.jstor.org/stable/685347)

A dialogue on how mathematicians answer a counterexample to a proved conjecture. This first of four parts covers giving the conjecture up and "monsterbarring", in which a term is redefined until the counterexample no longer counts. It is why [a changed definition counts as a changed statement](design/statement-changes.md#who-decides-a-change-to-feijoas-own-theorems). Read: this part in full. The later parts, on restricting a conjecture and on making the failed step of the proof a condition, were not read. Stored copy: `sha256:dc2b40d37ea5d26058029eba4533613daf6e7bad54525d273eb6623feb02c193`.

### Liskov and Wing 1994

Barbara H. Liskov and Jeannette M. Wing. *A Behavioral Notion of Subtyping.* ACM Transactions on Programming Languages and Systems 16(6), pp. 1811–1841, 1994. [Author's copy](https://www.cs.cmu.edu/~wing/publications/LiskovWing94.pdf)

A type may stand in for another if every property provable of the original holds of it: its methods ask for no more and give no less. It is the ground for asking whether the old statement follows from the new one, in [who decides a change to Feijoa's own theorems](design/statement-changes.md#who-decides-a-change-to-feijoas-own-theorems). Read: the subtype requirement on page 1812 and the rules for methods on page 1823. Stored copy: `sha256:81558e904fbb8193a3f2251cacb1014bacb932f9e93ed1e5220046439396b651`.

### Aghion and Tirole 1997

Philippe Aghion and Jean Tirole. *Formal and Real Authority in Organizations.* Journal of Political Economy 105(1), pp. 1–29, 1997. [doi:10.1086/262063](https://doi.org/10.1086/262063)

A model of when a principal should hand a decision to an agent. One who is overloaded and less informed keeps the right to decide but approves what is proposed. It is a reason for [who decides a change to Feijoa's own theorems](design/statement-changes.md#who-decides-a-change-to-feijoas-own-theorems). It also describes an agent who needs no approval first, while the principal evaluates afterwards and can stop the work. Read: the abstract, the introduction and the sections on delegation, overload and contingent delegation. Stored copy: `sha256:ffc6a9820d32232050465b51c71b413981359ae43d8c60c5d5add8ce53a5fb26`.

### NRC 1999

U.S. Nuclear Regulatory Commission. *Changes, Tests, and Experiments.* 64 FR 53582, 4 October 1999. [govinfo.gov](https://www.govinfo.gov/content/pkg/FR-1999-10-04/html/99-25054.htm)

The revision of 10 CFR 50.59, which lists the effects that make a change to a nuclear plant need approval first, and which began to allow minimal increases in risk. The same section takes the first idea and not the second. Read: the rule and the discussion of minimal increases, reporting and cumulative effect. Stored copy: `sha256:ed72b73d402187633e56c8c205772abb39f92bbc39077d5c59acf576af9c73f4`.

### Bench-Capon 2002

Trevor Bench-Capon. *Value Based Argumentation Frameworks.* Preprint, 2002. [arXiv:cs/0207059](https://arxiv.org/abs/cs/0207059)

Gives each argument in a dispute the value that it serves, and shows that some arguments are accepted however the values are ranked, while others depend on the ranking. The same section uses it to say when a choice needs anybody's ranking. Read: sections 1 to 3 and the conclusion. Stored copy: `sha256:b83e249f1f4431e2a4a4124efd9af01d14170ca02c5beb4536251be4e4587b33`.

### Rust RFC 1122

The Rust project. *Language Semver.* RFC 1122, begun 7 May 2015. [github.com/rust-lang/rfcs](https://github.com/rust-lang/rfcs/blob/master/text/1122-language-semver.md)

Says when a release of Rust may break programs that compiled before: to fix unsoundness, a compiler bug or a part of the language that was underspecified, after measuring which published programs break, and with an error that says how to fix them. It adds that a breaking change which corrects only a defect in design "should be rare". The same section takes from it that a forced weakening needs no further gain but does need a remedy. Read: the summary, the detailed design and the alternatives. Stored copy: `sha256:b137cb8c6d83bc5a592655d2228a0b15ec46c7fc472cd2550b352b68db1c37c1`.

### 10 CFR 50.12

U.S. Nuclear Regulatory Commission. *Specific exemptions.* 10 CFR 50.12, 2025 edition. [govinfo.gov](https://www.govinfo.gov/content/pkg/CFR-2025-title10-vol1/pdf/CFR-2025-title10-vol1-sec50-12.pdf)

The grounds on which a nuclear plant may be exempted from a rule: no undue risk, and special circumstances such as a rule that does not serve its purpose in the case, or a benefit that compensates for the loss in safety. The same section takes its test for a weakened theorem from these grounds. Read: the whole section. Stored copy: `sha256:6e4355c9c01ee0c535ced577f97a29340467b97aff972721ccd500bf35202ccf`.

### 14 CFR 21.21

U.S. Federal Aviation Administration. *Issue of type certificate: normal, utility, acrobatic, commuter, and transport category aircraft.* 14 CFR 21.21, 2025 edition. [govinfo.gov](https://www.govinfo.gov/content/pkg/CFR-2025-title14-vol1/pdf/CFR-2025-title14-vol1-sec21-21.pdf)

An aircraft that does not comply with a provision is certified only if other factors give an equivalent level of safety. The same section takes from it that the remedy for a loss belongs to the change. Read: paragraph (b)(1). Stored copy: `sha256:554fb1dd2f4f1751910a2473a16c603236dae487d0f258a38478f8876b59bb2d`.

### Christiano and Sciaraffa 2025

Tom Christiano and Stefan Sciaraffa. *Authority.* Stanford Encyclopedia of Philosophy, revised 7 October 2025. [plato.stanford.edu](https://plato.stanford.edu/entries/authority/)

A survey of what justifies authority. We use its account of Joseph Raz's service conception, with quotations from *The Morality of Freedom* (1986): an authority is justified where following it brings its subjects closer to the reasons that already apply to them. We did not read Raz's own text. Read: the passages on the normal justification, dependence and independence theses. Stored copy: `sha256:04cf5e4c95f6268d6f7a4bb4085956d8480f9347c071a4ee8f7bb39cd9f952de`.

### Letier and van Lamsweerde 2025

Emmanuel Letier and Axel van Lamsweerde. *Obstacle Analysis in Requirements Engineering: Retrospective and Emerging Challenges.* IEEE Transactions on Software Engineering, 2025, invited paper for the journal's 50th anniversary. [doi:10.1109/TSE.2025.3534318](https://doi.org/10.1109/TSE.2025.3534318) · [authors' version](https://discovery.ucl.ac.uk/id/eprint/10204032/)

The authors look back on their method for finding what can defeat a requirement and deciding what to do about it. Weakening the requirement is one of three ways to remove such an obstacle, and where one cannot be removed, new goals keep the critical purposes. The same section takes the lines on alternatives and remedy from it. Read: the section on resolving obstacles. Stored copy: `sha256:05c130df9c56bcfd462e95cfe4d918d308cd04b33d42817db9a9f5b8bcdafc4d`.

### Chaudhuri et al. 2026

Swarat Chaudhuri, Andrew Ferraiuolo, Anton Kovsharov, Tej Chajed, Sam Schlesinger, Karn Seth, Jonathan Katz, Charles Sutton and Pushmeet Kohli. *Formally Verifying Signal's Security at the Machine-Code Level.* Preprint, 2026. [arXiv:2612.26424](https://arxiv.org/abs/2612.26424)

Agents prove a Lean specification of Signal's library, and a separate agent that does not see their work decides each proposed change to the specification by three criteria: necessity, security preservation and minimality. Changes to what is trusted need a person's approval. It is the closest precedent for the same section. Read: every passage on amendments, and supplement S1.3. Stored copy: `sha256:25f3382956919dd5839ed163f739d531f72ff2a8f359b321c9e8a3afe0c1c5a7`.

### Apache sponsorship

Ross Gardler. *The ASF @ 15: Sponsorship and Stewardship.* The Apache Software Foundation, 5 November 2014. [Blog post](https://news.apache.org/foundation/entry/the_asf_15_sponsorship_and) · [source](https://github.com/apache/infrastructure-blogs-archive/blob/8c06c7e52cba38a5289d3a8a06c8c5806e43f2e6/_posts/2014-11-05-the_asf_15_sponsorship_and.html)

The Foundation's president says that sponsorship buys no influence over the Foundation or its projects, and that influence in a project is earned by contributing to it. The page's byline names Sally Khudairi, and Gardler signs the text. [ADR-37](decisions/adr-37-no-owner.md) follows it on what a sponsor's guidance is worth. Read: in full, in the source file. Its digest is `sha256:e6c58b171775b7c42d561ffe6ea61adad5c467bf926c77171fc5b39fde3412b8`. No copy is in the store, because the session that added this entry could not reach it.

### Rust leadership council

*Leadership Council.* Rust RFC 3392, started 2022. [RFC](https://github.com/rust-lang/rfcs/blob/8d5464536b47165c6ddc2d51e5667a482b5c164a/text/3392-leadership-council.md) · [Rust's governance page](https://rust-lang.org/governance)

A council delegates much of the project's authority to teams, which decide what lies in their field, and keeps a listed part itself. The governance page adds that each major decision starts as a request for comments that everybody may discuss. [ADR-37](decisions/adr-37-no-owner.md) compares Feijoa's design proposals with both. Read: the RFC's summary, its section on the Rust Foundation and its note on the core team, and the text of the page in [its source](https://github.com/rust-lang/www.rust-lang.org/blob/4625b4c7d072e3a00b28c74370f3b1022565ca00/locales/en-US/governance.ftl). The RFC's digest is `sha256:9e25477a8dd5d04d721834597b913d9b8fc18376cd92051c7efd15799c3991c1`. No copy is in the store, because the session that added this entry could not reach it.

### Parnas and Clements 1986

David L. Parnas and Paul C. Clements. *A Rational Design Process: How and Why to Fake It.* IEEE Transactions on Software Engineering SE-12(2), pp. 251–257, 1986. [doi:10.1109/TSE.1986.6312940](https://doi.org/10.1109/TSE.1986.6312940) · [authors' version](https://userweb.cs.txstate.edu/~rp31/papers/Fake_it.pdf)

Nobody designs software in a rational order, the authors say, but its documents can be written and kept as if somebody had. They list the documents, the questions that each answers and the common faults. The [guidelines for design documents](design-document-guidelines.md#where-this-comes-from) take from it the aim, the record of rejected alternatives and the duty to correct what a change makes false. Read: all of the 12-page authors' version, not compared with the published one. Stored copy: `sha256:fa32030764533776e1f6dcdaf854bb54dcc277778d94a7c20f3e31cebb102a3d`.

### Nygard 2011

Michael Nygard. *Documenting Architecture Decisions.* Cognitect blog, 15 November 2011. [cognitect.com](https://www.cognitect.com/blog/2011/11/15/documenting-architecture-decisions)

Proposes the architecture decision record: a page or two in the repository for each significant decision, with its context and consequences, kept and marked when a later one supersedes it. The same guidelines use its definition of a significant decision. Read: all of it. Stored copy: `sha256:01bdb22a561924b5eb072b501b530d14157d4a674561dac25cfff3197eb04faf`.

### Ubl 2020

Malte Ubl. *Design Docs at Google.* Industrial Empathy (the author's blog), 6 July 2020. [industrialempathy.com](https://www.industrialempathy.com/posts/design-docs-at-google/)

Describes what design documents at Google contain, and when one is not worth writing: when the solution is not ambiguous, or when the document would be one of those that "are really implementation manuals". The same guidelines take that exemption from it. Read: all of the article, not the comments. Stored copy: `sha256:8f811692813338bb9c7fdbfd55f478e0eb2746749bf1e318149d8856fb690c5f`.

### Rust RFC process

The Rust project. *Rust RFCs*, the description of the process and the template for a proposal, as of commit `8d54645`, read 2026-12-28. [Process](https://github.com/rust-lang/rfcs/blob/8d5464536b47165c6ddc2d51e5667a482b5c164a/README.md) · [template](https://github.com/rust-lang/rfcs/blob/8d5464536b47165c6ddc2d51e5667a482b5c164a/0000-template.md)

Says which changes to Rust need a design proposal and which do not, and what a proposal contains. The same guidelines take both lists from it. Read: the process through "The RFC life-cycle", the whole template, and the compiler team's [policy](https://github.com/rust-lang/rfcs/blob/8d5464536b47165c6ddc2d51e5667a482b5c164a/compiler_changes.md), which sends internal redesigns to a lighter process. Stored copies: process `sha256:de391941f6451a5189082276864ff437135c611483f62483f07c90b07352fb7d`, template `sha256:88423c4b1ad871fd97ab7a5480ae260984fa5ddcde05e05422f6ca1fc85df50f`, compiler policy `sha256:2e2cde27d1ed5d92a34ca66f6d2ada5a3ab065750c2a69bec919af8420683f9d`.

### GHC proposals

The GHC Steering Committee. *GHC Proposals*, the description of the process and the template for a proposal, as of commit `685feb5`, read 2026-12-28. [Process](https://github.com/ghc-proposals/ghc-proposals/blob/685feb59db52f74251ee5d9f78c14909f589e54f/README.rst) · [template](https://github.com/ghc-proposals/ghc-proposals/blob/685feb59db52f74251ee5d9f78c14909f589e54f/proposals/0000-template.rst)

The Haskell compiler's counterpart of the [Rust RFC process](#rust-rfc-process). The same guidelines take from it the questions that a reviewer asks about a design. Read: "What is a proposal?", "How to amend an accepted proposal", "Discussion goals", and the template up to its implementation plan. Stored copies: process `sha256:9f7b48f63962fe6a95ff51e44e111f43b22497dcf5d8d0efa8deb19c32b458f2`, template `sha256:d3eac96188cdb189c4b8c7c6bfae90de041d58ad344df051ae703208fda5ba0a`.

### Rocq CEP 0

*CEP(es), Coq Enhancement Proposal.* The first of the Rocq prover's design proposals, 2016 to 2017; it names its author only as "Enrico". [github.com/rocq-prover/rfcs](https://github.com/rocq-prover/rfcs/blob/e6a893314665b59190f249597313b294530ef45d/text/000-coq-enhancement-proposal.md)

Asks for a document that describes the design of a feature before anyone implements it and that serves as a reference afterwards. The same guidelines cite it for when a document is due. Read: all of it. Stored copy: `sha256:79464a3d07011f40e7ea389b74f2f901f92f06a759adfd765de44017d43f3b20`.

### Google code review guide

Google. *What to look for in a code review*, in Google Engineering Practices, as of commit `3bb3ec2`, read 2026-12-28. [github.com/google/eng-practices](https://github.com/google/eng-practices/blob/3bb3ec25b3b0199f4940b1aa75f0ac5c5753301c/review/reviewer/looking-for.md)

Lists what a reviewer checks. The same guidelines take from its section on documentation that a reviewer asks for what is missing and looks for what the change makes out of date. Read: all of it. Stored copy: `sha256:0a6643fc4ce2bc73e4d7a4ac01df694085adf9bd70cb499c5e8645dfd8c1f839`.

### Gerrit review labels

Gerrit Code Review. *Review Labels*, in the documentation of Gerrit 3.12.0. [Source](https://github.com/GerritCodeReview/gerrit/blob/v3.12.0/Documentation/config-labels.txt) · [published page](https://gerrit-review.googlesource.com/Documentation/config-labels.html)

Says how a project sets, for each kind of vote, when a vote is copied to a new version of a change: a condition on what the new version changed, such as only the commit message, and on the vote. [Reviewing changed statements](design/statement-changes.md#a-later-commit-needs-a-fresh-answer) weighs the same idea for a separate agent's answer and does not adopt it. Read: the section `label.Label-Name.copyCondition`, in the source of 3.12.0. Stored copy, of the published page on 2026-12-29: `sha256:d61536a7a4b9fa50066078c9f91085ef78ae45cb35d030d79b721e7af94018e6`.

## Standards

### Beanstalk protocol

The beanstalkd developers. `doc/protocol.txt`, at commit `25085c5`. [Text](https://github.com/beanstalkd/beanstalkd/blob/25085c5f090031fd7110613a77fd6f816681d801/doc/protocol.txt)

The commands of a job queue in wide use. [`JobQueue.fj`](../examples/services/JobQueue.fj) has five of them, without the priorities, delays and time limits of the original. Read: the introduction and the commands to reserve, release and peek. Stored copy: `sha256:a692070afccf45c24e68e48642ffe094406a84f97550696b9cf32fa9a8fcbdbc`.

### Protocol Buffers encoding

Google. *Encoding*, `content/programming-guides/encoding.md` at commit `7ebe57b`. [Text](https://github.com/protocolbuffers/protocolbuffers.github.io/blob/7ebe57b81235ff57a7eff85c1938666c0f319be2/content/programming-guides/encoding.md)

Numbers in digits of seven bits, which [`Programs.NumberFormat`](../lib/Programs/NumberFormat.fj) also uses. Read: the section on variable-width integers. Stored copy: `sha256:f085e1d5a23afa2c1d3a292269c8cce8b57fe60e6d3935e7ee528896b768a44a`.

### WebAssembly binary integers

WebAssembly Community Group. Core specification, `document/core/binary/values.rst` at commit `7296ef2`. [Text](https://github.com/WebAssembly/spec/blob/7296ef2a49f97948933a429d754ef3beb4a132ac/document/core/binary/values.rst)

The same digits, with a limit on their number for each width of integer. It allows zeros at the end, so that `3` has several encodings, which ours refuses. Read: the part on integers. Stored copy: `sha256:fbc218e4ef45bd959d4f39baf7843d37bb93f497d9bdd966675284655b8f52a0`.

### RFC 8259

T. Bray, editor. *The JavaScript Object Notation (JSON) Data Interchange Format.* RFC 8259, IETF, December 2017. [rfc-editor.org](https://www.rfc-editor.org/rfc/rfc8259)

The JSON that the CLI's `--json` output follows and its tests check.

### JSON-RPC 2.0

JSON-RPC Working Group. *JSON-RPC 2.0 Specification.* 2010, updated 2013. [jsonrpc.org](https://www.jsonrpc.org/specification)

The message format under `feijoa lsp`.

### LSP 3.17

Microsoft. *Language Server Protocol Specification 3.17.* [Specification](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/)

The protocol `feijoa lsp` implements ([agent tooling](design/agent-tooling.md)).

### FIPS 180-4

National Institute of Standards and Technology. *Secure Hash Standard (SHS).* FIPS PUB 180-4, August 2015. [doi:10.6028/NIST.FIPS.180-4](https://doi.org/10.6028/NIST.FIPS.180-4)

SHA-256, by which a [core file](design/object-files.md) names what it was made from.

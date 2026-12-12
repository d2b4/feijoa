# Bibliography

This document lists the papers, theses, systems and standards that Feijoa's design draws on. Each entry gives the work's details, a stable link, and a line on what the work means for Feijoa, naming the decision, rule-sheet section or module it informs where there is one. Other documents cite a work by linking to its entry here, so a work's details live in one place.

Entries are grouped by topic and ordered by year within a group. To add one, check its link and its details against the work or its publisher's record rather than from memory, give a DOI or arXiv identifier where one exists, and mark preprints and theses as such.

## Cubical type theory

### Bezem, Coquand and Huber 2014

Marc Bezem, Thierry Coquand and Simon Huber. *A Model of Type Theory in Cubical Sets.* TYPES 2013, LIPIcs 26, pp. 107–128, 2014. [doi:10.4230/LIPIcs.TYPES.2013.107](https://doi.org/10.4230/LIPIcs.TYPES.2013.107)

A model of dependent type theory in cubical sets with a universe in which an equivalence between types gives an equality; it precedes the cubical type theories below.

### Buchholtz and Morehouse 2017

Ulrik Buchholtz and Edward Morehouse. *Varieties of Cubical Sets.* RAMiCS 2017, LNCS 10226, pp. 77–92, 2017. [doi:10.1007/978-3-319-57418-9_5](https://doi.org/10.1007/978-3-319-57418-9_5) · [arXiv:1701.08189](https://arxiv.org/abs/1701.08189)

Defines a family of cube categories, varying in diagonals, connections and reversals, and shows which of their presheaf categories model homotopy theory.

### Cohen et al. 2018

Cyril Cohen, Thierry Coquand, Simon Huber and Anders Mörtberg. *Cubical Type Theory: A Constructive Interpretation of the Univalence Axiom.* TYPES 2015, LIPIcs 69, 5:1–5:34, 2018. [doi:10.4230/LIPIcs.TYPES.2015.5](https://doi.org/10.4230/LIPIcs.TYPES.2015.5) · [arXiv:1611.02108](https://arxiv.org/abs/1611.02108)

The De Morgan cubical type theory. Feijoa follows its second option for composition in `Bool`, `Nat` and sums (§4.5): `com` reduces when base and tube agree on a constructor and otherwise stays a formal `fhcom` ([ADR-09](decisions.md#adr-09-discrete-type-com-rules-without-equality-reflection)).

### Orton and Pitts 2018

Ian Orton and Andrew M. Pitts. *Axioms for Modelling Cubical Type Theory in a Topos.* Logical Methods in Computer Science 14(4), 2018. [doi:10.23638/LMCS-14(4:23)2018](https://doi.org/10.23638/LMCS-14%284:23%292018) · [arXiv:1712.04864](https://arxiv.org/abs/1712.04864)

States, as axioms in a topos's internal language, what an interval object needs for a path-based model of type theory in the style of [Cohen et al. 2018](#cohen-et-al-2018).

### Licata et al. 2018

Daniel R. Licata, Ian Orton, Andrew M. Pitts and Bas Spitters. *Internal Universes in Models of Homotopy Type Theory.* FSCD 2018, LIPIcs 108, 22:1–22:17, 2018. [doi:10.4230/LIPIcs.FSCD.2018.22](https://doi.org/10.4230/LIPIcs.FSCD.2018.22) · [arXiv:1801.07664](https://arxiv.org/abs/1801.07664)

Builds a universe of cubical fibrations in an internal language extended with a modality, assuming the interval is tiny.

### Huber 2019

Simon Huber. *Canonicity for Cubical Type Theory.* Journal of Automated Reasoning 63(2), pp. 173–210, 2019. [doi:10.1007/s10817-018-9469-1](https://doi.org/10.1007/s10817-018-9469-1) · [arXiv:1607.04156](https://arxiv.org/abs/1607.04156)

Proves canonicity for cubical type theory: a natural number in a context of dimension variables only is judgmentally equal to a numeral.

### Angiuli 2019

Carlo Angiuli. *Computational Semantics of Cartesian Cubical Type Theory.* PhD thesis, Carnegie Mellon University, technical report CMU-CS-19-127, September 2019. [PDF](https://www.csd.cs.cmu.edu/sites/default/files/phd-thesis/CMU-CS-19-127.pdf)

A computational semantics of Cartesian cubical type theory in terms of partial equivalence relations (PERs); `Feijoa/Model` is also a cubical PER model ([model design](design/model.md)).

### Cavallo, Mörtberg and Swan 2020

Evan Cavallo, Anders Mörtberg and Andrew W. Swan. *Unifying Cubical Models of Univalent Type Theory.* CSL 2020, LIPIcs 152, 14:1–14:17, 2020. [doi:10.4230/LIPIcs.CSL.2020.14](https://doi.org/10.4230/LIPIcs.CSL.2020.14)

A cubical-set model of univalent type theory that needs neither diagonal cofibrations nor connections, and recovers the Cartesian and De Morgan models as special cases.

### Angiuli et al. 2021

Carlo Angiuli, Guillaume Brunerie, Thierry Coquand, Robert Harper, Kuen-Bang Hou (Favonia) and Daniel R. Licata. *Syntax and models of Cartesian cubical type theory.* Mathematical Structures in Computer Science 31(4), pp. 424–468, 2021. [doi:10.1017/S0960129521000347](https://doi.org/10.1017/S0960129521000347)

Feijoa's object theory ([ADR-02](decisions.md#adr-02-cartesian-cubical-type-theory-as-the-object-foundation)). The [rule sheet](design/rule-sheet.md) follows its interval and cofibrations (§§2.3–2.4, §2.16), dependent paths, systems and `com` (§§2.4–2.10), and `Glue` and universes (§§2.11–2.12); [rule sheet §9](design/rule-sheet.md#9-provenance-and-departures) records where Feijoa departs.

### Sterling and Angiuli 2021

Jonathan Sterling and Carlo Angiuli. *Normalization for Cubical Type Theory.* LICS 2021, pp. 1–15, 2021. [doi:10.1109/LICS52264.2021.9470719](https://doi.org/10.1109/LICS52264.2021.9470719) · [arXiv:2101.11479](https://arxiv.org/abs/2101.11479)

The normalization result that makes Cartesian cubical type theory the variant Feijoa chose ([ADR-02](decisions.md#adr-02-cartesian-cubical-type-theory-as-the-object-foundation)). The circle rules follow its §2 and Figure 2 ([rule sheet §9](design/rule-sheet.md#9-provenance-and-departures)). The [kernel design](design/kernel.md) treats full conversion completeness for Feijoa's kernel as equivalent to this result and keeps it separate from what Feijoa proves.

### Sterling 2021

Jonathan Sterling. *First Steps in Synthetic Tait Computability: The Objective Metatheory of Cubical Type Theory.* PhD thesis, Carnegie Mellon University, technical report CMU-CS-21-142, October 2021. [PDF](https://csd.cs.cmu.edu/sites/default/files/phd-thesis/CMU-CS-21-142.pdf)

The thesis version of the normalization proof, cited with [Sterling and Angiuli 2021](#sterling-and-angiuli-2021) in [ADR-02](decisions.md#adr-02-cartesian-cubical-type-theory-as-the-object-foundation).

### Coquand, Huber and Sattler 2022

Thierry Coquand, Simon Huber and Christian Sattler. *Canonicity and homotopy canonicity for cubical type theory.* Logical Methods in Computer Science 18(1), 2022. [doi:10.46298/lmcs-18(1:28)2022](https://doi.org/10.46298/lmcs-18%281:28%292022) · [arXiv:1902.06572](https://arxiv.org/abs/1902.06572)

Proves canonicity for cubical type theory, and homotopy canonicity (every natural number is path equal to a numeral) even without the equations that compute the path-lifting operation, both by sconing in a presheaf model.

## Higher inductive types, identity types and quotients

### Hedberg 1998

Michael Hedberg. *A coherence theorem for Martin-Löf's type theory.* Journal of Functional Programming 8(4), pp. 413–436, 1998. [doi:10.1017/S0956796898003153](https://doi.org/10.1017/S0956796898003153)

Hedberg's theorem: a type with decidable equality is a set. [`examples/v2/Hedberg.fj`](../examples/v2/Hedberg.fj) proves it polymorphically and extracts the decision procedures it yields.

### HoTT Book 2013

The Univalent Foundations Program. *Homotopy Type Theory: Univalent Foundations of Mathematics.* Institute for Advanced Study, 2013. [Book page](https://homotopytypetheory.org/book/)

The standard account of homotopy type theory. It covers pushouts (§6.8) and set quotients (§6.10), which Feijoa has as type formers, and Hedberg's theorem (§7.2), the circle's fundamental group (§8.1) and the Hopf fibration (§8.5), which Feijoa's examples prove or build.

### Licata and Shulman 2013

Daniel R. Licata and Michael Shulman. *Calculating the Fundamental Group of the Circle in Homotopy Type Theory.* LICS 2013, pp. 223–232, 2013. [doi:10.1109/LICS.2013.28](https://doi.org/10.1109/LICS.2013.28) · [arXiv:1301.3443](https://arxiv.org/abs/1301.3443)

A formalized proof that the fundamental group of the circle is the integers; [`examples/v2/LoopSpace.fj`](../examples/v2/LoopSpace.fj) checks the same result.

### Swan 2016

Andrew Swan. *An algebraic weak factorisation system on 01-substitution sets: a constructive proof.* Journal of Logic and Analysis 8, 2016. [doi:10.4115/jla.2016.8.1](https://doi.org/10.4115/jla.2016.8.1)

A constructive algebraic weak factorisation system on 01-substitution sets. [Rule sheet §9](design/rule-sheet.md#9-provenance-and-departures) cites it with [Swan 2018a](#swan-2018a) and [Swan 2018b](#swan-2018b) for Feijoa's `Id` with a strict `J` ([ADR-13](decisions.md#adr-13-pathp-first-swans-id-promoted-to-f5c)).

### Swan 2018a

Andrew W. Swan. *Identity Types in Algebraic Model Structures and Cubical Sets.* Preprint, 2018. [arXiv:1808.00915](https://arxiv.org/abs/1808.00915)

Constructs identity types from path objects in cubical-set models, including the [Cohen et al. 2018](#cohen-et-al-2018) model; one of the sources of Feijoa's `Id` (ADR-13).

### Swan 2018b

Andrew W. Swan. *Separating Path and Identity Types in Presheaf Models of Univalent Type Theory.* Preprint, 2018. [arXiv:1808.00920](https://arxiv.org/abs/1808.00920)

Gives counterexamples showing that in a range of presheaf models path types cannot also be identity types, and discusses the regularity condition on Kan operations that would make them so. Feijoa's rule sheet refers to "Swan's regularity collision" where it removes push-through rules for discrete types ([ADR-09](decisions.md#adr-09-discrete-type-com-rules-without-equality-reflection)).

### Coquand, Huber and Mörtberg 2018

Thierry Coquand, Simon Huber and Anders Mörtberg. *On Higher Inductive Types in Cubical Type Theory.* LICS 2018, pp. 255–264, 2018. [doi:10.1145/3209108.3209197](https://doi.org/10.1145/3209108.3209197) · [arXiv:1802.01170](https://arxiv.org/abs/1802.01170)

Adds spheres, the torus, suspensions, truncations and pushouts to cubical type theory, with judgmental computation rules for every constructor and a constructive semantics. Feijoa has the circle, suspensions, truncations and pushouts as built-in types.

### Cavallo and Harper 2019

Evan Cavallo and Robert Harper. *Higher inductive types in cubical computational type theory.* Proceedings of the ACM on Programming Languages 3(POPL), pp. 1–27, 2019. [doi:10.1145/3290314](https://doi.org/10.1145/3290314) · [arXiv:1801.01568](https://arxiv.org/abs/1801.01568) (as *Computational Higher Type Theory IV: Inductive Types*)

The source of Feijoa's parameterized higher inductive types `Susp A` and `Trunc A` ([rule sheet §5](design/rule-sheet.md#5-fragment-f5-parameterized-higher-inductive-types-susp-a-and-trunc-a)) and of the coercion along varying span maps behind `coePushout` (§4.1; [PoC 11](experiments/poc11-f6-quot-pushout.md)).

### Escardó 2021

Martín Hötzel Escardó. *The Cantor–Schröder–Bernstein Theorem for ∞-groupoids.* Journal of Homotopy and Related Structures 16(3), pp. 363–366, 2021. [doi:10.1007/s40062-021-00284-6](https://doi.org/10.1007/s40062-021-00284-6) · [arXiv:2002.07079](https://arxiv.org/abs/2002.07079)

The form of the theorem that [`lib/Combinatorics/SchroederBernstein.fj`](../lib/Combinatorics/SchroederBernstein.fj) proves.

### Cavallo 2021

Evan Cavallo. *Higher Inductive Types and Internal Parametricity for Cubical Type Theory.* PhD thesis, Carnegie Mellon University, technical report CMU-CS-21-100, February 2021. [PDF](https://www.csd.cs.cmu.edu/sites/default/files/phd-thesis/CMU-CS-21-100.pdf)

The thesis treatment of [Cavallo and Harper 2019](#cavallo-and-harper-2019).

## Type theory foundations

### de Bruijn 1972

N. G. de Bruijn. *Lambda calculus notation with nameless dummies, a tool for automatic formula manipulation, with application to the Church-Rosser theorem.* Indagationes Mathematicae (Proceedings) 75(5), pp. 381–392, 1972. [doi:10.1016/1385-7258(72)90034-0](https://doi.org/10.1016/1385-7258%2872%2990034-0)

De Bruijn indices, which Feijoa's core syntax uses in well-scoped form ([ADR-06](decisions.md#adr-06-binder-representation-in-core-syntax)).

### Martin-Löf 1984

Per Martin-Löf. *Intuitionistic Type Theory.* Notes by Giovanni Sambin of lectures given in Padua, June 1980. Bibliopolis, Naples, 1984. [Retypeset edition](https://archive-pml.github.io/)

Martin-Löf type theory, which Feijoa's core extends; Feijoa's `Id` is Swan's version of its identity type.

### Hurkens 1995

Antonius J. C. Hurkens. *A simplification of Girard's paradox.* TLCA 1995, LNCS, pp. 266–278, 1995. [doi:10.1007/BFb0014058](https://doi.org/10.1007/BFb0014058)

A short form of Girard's paradox; Feijoa's negative tests check that the kernel rejects such encodings ([correctness](design/correctness.md)).

### Kovács 2022

András Kovács. *Generalized Universe Hierarchies and First-Class Universe Levels.* CSL 2022, LIPIcs 216, 28:1–28:17, 2022. [doi:10.4230/LIPIcs.CSL.2022.28](https://doi.org/10.4230/LIPIcs.CSL.2022.28) · [arXiv:2103.00223](https://arxiv.org/abs/2103.00223)

Background for Feijoa's universe levels ([ADR-10](decisions.md#adr-10-predicative-tarski-universes-with-level-indexed-codes-explicit-lifts--declaration-level-polymorphism)): universes indexed by levels that are themselves terms of a type.

### Bezem et al. 2023

Marc Bezem, Thierry Coquand, Peter Dybjer and Martín Escardó. *Type Theory with Explicit Universe Polymorphism.* TYPES 2022, LIPIcs 269, 13:1–13:16, 2023. [doi:10.4230/LIPIcs.TYPES.2022.13](https://doi.org/10.4230/LIPIcs.TYPES.2022.13) · [arXiv:2212.03284](https://arxiv.org/abs/2212.03284)

Universe polymorphism with level variables bound at declarations, as in Feijoa's `.{u, v}` ([ADR-10](decisions.md#adr-10-predicative-tarski-universes-with-level-indexed-codes-explicit-lifts--declaration-level-polymorphism)).

## Checking, normalization and elaboration

### Miller 1991

Dale Miller. *A Logic Programming Language with Lambda-Abstraction, Function Variables, and Simple Unification.* Journal of Logic and Computation 1(4), pp. 497–536, 1991. [doi:10.1093/logcom/1.4.497](https://doi.org/10.1093/logcom/1.4.497)

The pattern fragment of higher-order unification, decidable with most general unifiers; `V2`'s face-monotonic Miller unification ([`V2` elaborator](design/v2-elaborator.md)) solves metavariables in this fragment.

### Goguen, McBride and McKinna 2006

Healfdene Goguen, Conor McBride and James McKinna. *Eliminating Dependent Pattern Matching.* In *Algebra, Meaning, and Computation*, LNCS, pp. 521–540, 2006. [doi:10.1007/11780274_27](https://doi.org/10.1007/11780274_27)

Translates dependent pattern matching into eliminators; `V2` likewise compiles `match` and structural recursion to the core eliminators ([language design](design/language.md)).

### Norell 2007

Ulf Norell. *Towards a practical programming language based on dependent type theory.* PhD thesis, Chalmers University of Technology, 2007. [PDF](https://www.cse.chalmers.se/~ulfn/papers/thesis.pdf)

The design of Agda 2, including elaboration with metavariables and implicit arguments as `V2` provides.

### Abel 2013

Andreas Abel. *Normalization by Evaluation: Dependent Types and Impredicativity.* Habilitation thesis, Ludwig-Maximilians-Universität München, 2013. [PDF](https://www.cse.chalmers.se/~abela/habil.pdf)

Normalization by evaluation for dependent types, the technique behind cubical normalizers such as [cooltt](#cooltt).

### Abel, Öhman and Vezzosi 2018

Andreas Abel, Joakim Öhman and Andrea Vezzosi. *Decidability of Conversion for Type Theory in Type Theory.* Proceedings of the ACM on Programming Languages 2(POPL), pp. 1–29, 2018. [doi:10.1145/3158111](https://doi.org/10.1145/3158111)

Decidability of conversion for Martin-Löf type theory, formalized in Agda; background for Feijoa's verified kernel ([kernel design](design/kernel.md)).

### Dunfield and Krishnaswami 2022

Jana Dunfield and Neel Krishnaswami. *Bidirectional Typing.* ACM Computing Surveys 54(5), pp. 1–38, 2022. [doi:10.1145/3450952](https://doi.org/10.1145/3450952) · [arXiv:1908.05839](https://arxiv.org/abs/1908.05839)

A survey of bidirectional type checking, which Feijoa's kernel uses ([kernel design](design/kernel.md)).

### Elaboration zoo

András Kovács. *elaboration-zoo.* Source repository. [GitHub](https://github.com/AndrasKovacs/elaboration-zoo)

Small implementations of elaboration for dependent types with metavariables, implicit arguments and pattern unification.

## Type classes, structures and modules

### Wadler and Blott 1989

Philip Wadler and Stephen Blott. *How to make ad-hoc polymorphism less ad hoc.* POPL 1989, pp. 60–76, 1989. [doi:10.1145/75277.75283](https://doi.org/10.1145/75277.75283)

Introduces type classes, the mechanism [ADR-19](decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) defers in favour of explicit structures.

### Dreyer et al. 2007

Derek Dreyer, Robert Harper, Manuel M. T. Chakravarty and Gabriele Keller. *Modular type classes.* POPL 2007, pp. 63–70, 2007. [doi:10.1145/1190216.1190229](https://doi.org/10.1145/1190216.1190229)

Recovers type classes as a mode of use of ML modules; background for the choice between modules ([ADR-18](decisions.md#adr-18-no-ml-style-modules-or-functors-for-now)) and classes (ADR-19).

### Sozeau and Oury 2008

Matthieu Sozeau and Nicolas Oury. *First-Class Type Classes.* TPHOLs 2008, LNCS 5170, pp. 278–293, 2008. [doi:10.1007/978-3-540-71067-7_23](https://doi.org/10.1007/978-3-540-71067-7_23)

Rocq's type classes, the mechanism Quince was written against and alternative (a) in [ADR-19](decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower).

### Garillot et al. 2009

François Garillot, Georges Gonthier, Assia Mahboubi and Laurence Rideau. *Packaging Mathematical Structures.* TPHOLs 2009, LNCS, pp. 327–342, 2009. [doi:10.1007/978-3-642-03359-9_23](https://doi.org/10.1007/978-3-642-03359-9_23)

Packed classes built on canonical structures, the bundled hierarchy style of alternative (b) in ADR-19.

### Devriese and Piessens 2011

Dominique Devriese and Frank Piessens. *On the bright side of type classes: instance arguments in Agda.* ICFP 2011, pp. 143–155, 2011. [doi:10.1145/2034773.2034796](https://doi.org/10.1145/2034773.2034796)

Agda's instance arguments, the model for the restricted instance search that [ADR-19](decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) would trial.

### Spitters and van der Weegen 2011

Bas Spitters and Eelis van der Weegen. *Type classes for mathematics in type theory.* Mathematical Structures in Computer Science 21(4), pp. 795–825, 2011. [doi:10.1017/S0960129511000119](https://doi.org/10.1017/S0960129511000119)

Unbundled type classes for an algebraic hierarchy, the style ADR-19 attributes to Quince's standard.

### Mahboubi and Tassi 2013

Assia Mahboubi and Enrico Tassi. *Canonical Structures for the Working Coq User.* ITP 2013, LNCS, pp. 19–34, 2013. [doi:10.1007/978-3-642-39634-2_5](https://doi.org/10.1007/978-3-642-39634-2_5)

A tutorial on canonical structures, the other instance mechanism ADR-19 compares.

### Selsam, Ullrich and de Moura 2020

Daniel Selsam, Sebastian Ullrich and Leonardo de Moura. *Tabled Typeclass Resolution.* Preprint, 2020. [arXiv:2001.04301](https://arxiv.org/abs/2001.04301)

Lean 4's instance resolution, the "tabled search" [ADR-19](decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) would reconsider if one candidate per goal proves too weak.

## Verified checkers, extraction and compilation

### Tan et al. 2016

Yong Kiam Tan, Magnus O. Myreen, Ramana Kumar, Anthony Fox, Scott Owens and Michael Norrish. *A new verified compiler backend for CakeML.* ICFP 2016, pp. 60–73, 2016. [doi:10.1145/2951913.2951924](https://doi.org/10.1145/2951913.2951924)

CakeML's verified compiler backend; route C of the [native trusted base note](design/native-tcb.md#route-c-emit-code-for-a-verified-compiler-cakeml).

### Fox et al. 2017

Anthony Fox, Magnus O. Myreen, Yong Kiam Tan and Ramana Kumar. *Verified compilation of CakeML to multiple machine-code targets.* CPP 2017, pp. 125–137, 2017. [doi:10.1145/3018610.3018621](https://doi.org/10.1145/3018610.3018621)

CakeML's machine-code targets, also cited for route C of the [native trusted base note](design/native-tcb.md#route-c-emit-code-for-a-verified-compiler-cakeml).

### Forster, Sozeau and Tabareau 2024

Yannick Forster, Matthieu Sozeau and Nicolas Tabareau. *Verified Extraction from Coq to OCaml.* Proceedings of the ACM on Programming Languages 8(PLDI), pp. 52–75, 2024. [doi:10.1145/3656379](https://doi.org/10.1145/3656379)

A verified extraction pipeline from Rocq through MetaRocq's erasure to OCaml; a point of comparison for Feijoa's verified extraction to `CoreIR` ([ADR-11](decisions.md#adr-11-extraction-via-static-cubical-residualization-coreir-and-self-certifying-lean-emission)).

### Lean4Lean

Mario Carneiro. *Lean4Lean: Verifying a Typechecker for Lean, in Lean.* Preprint, 2024. [arXiv:2403.14064](https://arxiv.org/abs/2403.14064) · [GitHub](https://github.com/digama0/lean4lean)

A Lean kernel reimplemented and partly verified in Lean; the partial verification [vision](vision.md) lists for Lean 4.

### MetaRocq

Matthieu Sozeau, Yannick Forster, Meven Lennon-Bertrand, Jakob Nielsen, Nicolas Tabareau and Théo Winterhalter. *Correct and Complete Type Checking and Certified Erasure for Coq, in Coq.* Journal of the ACM 72(1), pp. 1–74, 2025. [doi:10.1145/3706056](https://doi.org/10.1145/3706056) · [GitHub](https://github.com/MetaRocq/metarocq)

A verified type checker and erasure for Rocq's theory without η, the partial verification [vision](vision.md) lists for Rocq.

### McTT

Junyoung Jang, Antoine Gaulin, Jason Z. S. Hu and Brigitte Pientka. *McTT: A Verified Kernel for a Proof Assistant.* Proceedings of the ACM on Programming Languages 9(ICFP), pp. 190–221, 2025. [doi:10.1145/3747511](https://doi.org/10.1145/3747511)

A kernel for Martin-Löf type theory verified in Rocq with normalization by evaluation, from which an OCaml checker is extracted.

## Systems and libraries

### Lean 4

Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language.* CADE-28, LNCS, pp. 625–635, 2021. [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37) · [lean-lang.org](https://lean-lang.org/)

Feijoa's host and verification language ([ADR-01](decisions.md#adr-01-lean-4-as-host-and-verification-language)).

### Mathlib

The mathlib Community. *The Lean Mathematical Library.* CPP 2020, pp. 367–381, 2020. [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824) · [GitHub](https://github.com/leanprover-community/mathlib4)

Lean's mathematics library, which Feijoa does not depend on ([ADR-12](decisions.md#adr-12-mathlib-dependency-policy)).

### Rocq

The Rocq Prover. [rocq-prover.org](https://rocq-prover.org/)

The proof assistant in which Loquat and Quince are written, and the language of the files that `lib/` ports.

### Coq-HoTT

Andrej Bauer, Jason Gross, Peter LeFanu Lumsdaine, Michael Shulman, Matthieu Sozeau and Bas Spitters. *The HoTT library: a formalization of homotopy type theory in Coq.* CPP 2017, pp. 164–172, 2017. [doi:10.1145/3018610.3018615](https://doi.org/10.1145/3018610.3018615) · [arXiv:1610.04591](https://arxiv.org/abs/1610.04591) · [GitHub](https://github.com/HoTT/Coq-HoTT)

The Rocq homotopy type theory library under Quince; several `lib/` modules port its files ([library ledger](../lib/LEDGER.md)).

### UniMath

The UniMath library of univalent mathematics in Rocq. [GitHub](https://github.com/UniMath/UniMath)

The source of `lib/`'s order theory modules ([library ledger](../lib/LEDGER.md)).

### agda-unimath

The agda-unimath library of univalent mathematics in Agda. [GitHub](https://github.com/UniMath/agda-unimath)

The source of `lib/`'s Cantor and Schröder–Bernstein modules ([library ledger](../lib/LEDGER.md)).

### Cubical Agda

Andrea Vezzosi, Anders Mörtberg and Andreas Abel. *Cubical Agda: A dependently typed programming language with univalence and higher inductive types.* Proceedings of the ACM on Programming Languages 3(ICFP), pp. 1–29, 2019. [doi:10.1145/3341691](https://doi.org/10.1145/3341691). Extended version: Journal of Functional Programming 31, e8, 2021. [doi:10.1017/S0956796821000034](https://doi.org/10.1017/S0956796821000034) · [agda/cubical](https://github.com/agda/cubical)

The cubical proof assistant [vision](vision.md) compares with Feijoa: computational univalence and higher inductive types, with an unverified kernel and compiler.

### cooltt

RedPRL. *cooltt.* Source repository. [GitHub](https://github.com/RedPRL/cooltt)

An implementation of normalization by evaluation and elaboration for Cartesian cubical type theory.

### Loquat

Loquat. Private repository. [GitHub](https://github.com/d2b4/loquat)

Feijoa's sibling: mechanized metatheory of Cartesian cubical type systems in Rocq. The rule sheet cites it at commit `32d2e5f8` ([rule sheet §9](design/rule-sheet.md#9-provenance-and-departures)).

### Quince

Quince. Private repository. [GitHub](https://github.com/d2b4/quince)

Feijoa's sibling: a mathematics library in homotopy type theory in Rocq, the source of most `lib/` ports ([library ledger](../lib/LEDGER.md)).

## Standards

### RFC 8259

T. Bray, editor. *The JavaScript Object Notation (JSON) Data Interchange Format.* RFC 8259, IETF, December 2017. [rfc-editor.org](https://www.rfc-editor.org/rfc/rfc8259)

The JSON that the CLI's `--json` output follows and its tests check.

### JSON-RPC 2.0

JSON-RPC Working Group. *JSON-RPC 2.0 Specification.* 2010, updated 2013. [jsonrpc.org](https://www.jsonrpc.org/specification)

The message format under `feijoa lsp`.

### LSP 3.17

Microsoft. *Language Server Protocol Specification 3.17.* [Specification](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/)

The protocol `feijoa lsp` implements ([`V3` tooling](design/v3-tooling.md)).

### FIPS 180-4

National Institute of Standards and Technology. *Secure Hash Standard (SHS).* FIPS PUB 180-4, August 2015. [doi:10.6028/NIST.FIPS.180-4](https://doi.org/10.6028/NIST.FIPS.180-4)

SHA-256, which keys Feijoa's checked-module cache.

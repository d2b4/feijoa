import Feijoa.Model.Presheaf
import Feijoa.Model.Step
import Feijoa.Model.Universe
import Feijoa.Model.Kan
import Feijoa.Model.Interp
import Feijoa.Model.Soundness

/-!
# Fragment `F3` Semantic Model (`Feijoa.Model`)

Re-exports the Mathlib-free Cartesian cubical presheaves, deterministic open-dimension
weak-head operational semantics, stratified Tarski cubical PER universe hierarchy (`U l`,
`El`, `Glue`, `com`, `fhcom`), full `F3` semantic soundness (`interp_ctxWf`, `interp_tyWf`,
`interp_hasType`, `interp_tyEq`, `interp_tmEq`, `sigWf_sound`), consistency, universe-level
and path disjointness, and ground `Bool`/`Nat` adequacy theorems — all strictly within
`[propext, Quot.sound]`.
-/

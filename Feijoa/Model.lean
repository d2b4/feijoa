import Feijoa.Model.Presheaf
import Feijoa.Model.Step
import Feijoa.Model.Universe
import Feijoa.Model.Kan
import Feijoa.Model.Interp
import Feijoa.Model.Soundness
import Feijoa.Model.HitSoundness

/-!
# Fragment `F3`–`F5` Semantic Model (`Feijoa.Model`)

Re-exports the Mathlib-free Cartesian cubical presheaves, deterministic open-dimension
weak-head operational semantics, stratified Tarski cubical PER universe hierarchy (`U l`,
`El`, `Glue`, `com`, `fhcom`), full semantic soundness (`interp_ctxWf`, `interp_tyWf`,
`interp_hasType`, `interp_tyEq`, `interp_tmEq`, `sigWf_sound`), consistency, universe-level
and path disjointness, ground `Bool`/`Nat`/`List` adequacy, and higher inductive type
soundness (`S¹`, `Susp A`, constructive `π₂(S²) ≠ 0`) — all strictly within
`[propext, Quot.sound]`.
-/

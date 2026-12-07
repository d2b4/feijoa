import Feijoa.Frontend.V2.PrettyV1Check.Defs
import Feijoa.Frontend.V2.PrettyV1Sound

/-!
# Checked `V1` `String` Emission Soundness (`Feijoa.Frontend.V2.PrettyV1Check.Sound`)

Bridges `prettySModuleChecked` (`String` wrapper used by CLI/Cache) to the constructive
`prettySModuleCheckedChars_roundTrip` theorem (`#150`). Isolated from `PrettyV1Check.Defs`
so `feijoa:exe` never compiles proof modules (`#149`).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-- What `prettySModuleChecked` returns parses back to the module it printed, up to source
    positions (`#150`). -/
theorem prettySModuleChecked_roundTrip {m : SModule} {s : String}
    (h : prettySModuleChecked m = .ok s) :
    ∃ m', parseChars s.toList = .ok m' ∧ eraseModSpans m' = eraseModSpans m := by
  unfold prettySModuleChecked at h
  cases hChk : prettySModuleCheckedChars m with
  | error e => rw [hChk] at h; cases e <;> cases h
  | ok cs =>
      rw [hChk] at h
      injection h with hs
      subst hs
      rw [String.toList_ofList]
      exact (prettySModuleCheckedChars_roundTrip hChk).2

end Feijoa.Frontend.V2

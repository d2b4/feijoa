import Feijoa.Frontend.Surface.Validate.Smaller

/-!
# The matcher decides whether core says the text (`Feijoa.Frontend.Surface.Numbered.check`)

`Validate/Numbered.lean` has the rules. They leave at most one way at each step, so `check` follows it and never goes
back. `Validate/Smaller.lean` proves that the questions of one step are smaller together than the one before them
(`Ask.falls`), and so `check` asks at most as many as `Ask.rank` says (`Feijoa/Cost/Matcher.lean`, issue #685).
-/

namespace Feijoa.Frontend.Surface.Numbered
open Feijoa.Frontend Feijoa.Frontend.Surface

/-- Whether the answer to `q` is yes, where `way q` are the questions that must all have the answer yes for that. -/
def follow {α : Type} (way : α → Option (List α)) : (fuel : Nat) → (q : α) → Bool
  | 0, _ => false
  | fuel + 1, q => match way q with
    | none => false
    | some qs => qs.all fun r => follow way fuel r

/-- Whether the answer to `q` is yes. -/
def Ask.holds (G : Globals) (q : Ask) : Bool := follow (Ask.way G) (q.rank + 1) q

/-- Whether `t` says `e`. -/
def check (G : Globals) (c : Ctx) (e : SurfaceExpr) (t : ETm) : Bool := (Ask.expr (c, e, t)).holds G

/-- Whether `t` is the body `e`. -/
def checkBody (G : Globals) (a : At) (e : SurfaceExpr) (t : ETm) : Bool := (Ask.body a e t).holds G

/-- What a question asks. -/
def Ask.Holds (G : Globals) : Ask → Prop
  | .expr g => Matches G g.1 g.2.1 g.2.2
  | .body a e t => Body G a e t

theorem Ask.holds_iff_way {G : Globals} : ∀ q : Ask, q.Holds G ↔ ∃ qs, q.way G = some qs ∧ ∀ r ∈ qs, r.Holds G
  | .expr g => by
      constructor
      · intro ⟨hm, hs⟩
        refine ⟨_, congrArg (Option.map _) hm, fun r hr => ?_⟩
        have ⟨g, hg, e⟩ := List.mem_map.mp hr
        exact e ▸ hs g hg
      · intro ⟨qs, hq, hs⟩
        have ⟨gs, hg, e⟩ := Option.map_eq_some_iff.mp hq
        subst e
        exact .way hg fun g hg => hs _ (List.mem_map_of_mem hg)
  | .body a e t => by
      constructor
      · intro h
        cases h with
        | last hm hs =>
            refine ⟨_, congrArg (Option.map _) hm, fun r hr => ?_⟩
            have ⟨g, hg, e⟩ := List.mem_map.mp ((List.append_nil _).subst (motive := (r ∈ ·)) hr)
            exact e ▸ hs g hg
        | step hm hs hb =>
            refine ⟨_, congrArg (Option.map _) hm, fun r hr => ?_⟩
            rcases List.mem_append.mp hr with hr | hr
            · have ⟨g, hg, e⟩ := List.mem_map.mp hr
              exact e ▸ hs g hg
            · cases List.mem_singleton.mp hr; exact hb
      · intro ⟨qs, hq, hs⟩
        have ⟨⟨gs, r⟩, hg, e⟩ := Option.map_eq_some_iff.mp hq
        subst e
        have h := fun g hg => hs _ (List.mem_append_left _ (List.mem_map_of_mem (f := Ask.expr) (a := g) hg))
        match r with
        | none => exact .last hg h
        | some _ => exact .step hg h (hs _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))

theorem Ask.follow_iff {G : Globals} : ∀ (fuel : Nat) (q : Ask), q.rank < fuel → (follow (Ask.way G) fuel q = true ↔ q.Holds G)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, q, h => by
      rw [Ask.holds_iff_way]
      unfold follow
      cases hq : q.way G with
      | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
      | some qs =>
          have hr (r) (hr : r ∈ qs) := Ask.follow_iff (G := G) fuel r
            (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (rank_le_sum hr) (Ask.falls hq)) (Nat.le_of_lt_succ h))
          refine List.all_eq_true.trans (Iff.intro ?_ ?_)
          · exact fun h => ⟨_, rfl, fun r hm => (hr r hm).mp (h r hm)⟩
          intro ⟨_, e, h⟩ r hm
          cases e
          exact (hr r hm).mpr (h r hm)

theorem Ask.holds_iff {G : Globals} (q : Ask) : q.holds G = true ↔ q.Holds G := follow_iff _ q (Nat.lt_succ_self _)

/-- **`check` accepts exactly what the rules allow.** -/
theorem check_iff {G : Globals} {c e t} : check G c e t = true ↔ Matches G c e t := Ask.holds_iff _

theorem checkBody_iff {G : Globals} {a e t} : checkBody G a e t = true ↔ Body G a e t := Ask.holds_iff _

end Feijoa.Frontend.Surface.Numbered

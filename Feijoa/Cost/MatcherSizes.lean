import CountSteps
import Feijoa.Cost.CountedRun
import Feijoa.Cost.Search
import Feijoa.Frontend.Surface.Validate.Check

/-!
# The sizes and the numbers of core and of text take linear time (`Feijoa.Cost.MatcherSizes`)

Before it compares, the matcher works out the sizes of core and text, for its bound on the depth, and gives each part
a number (`Validate/Part.lean`). A size takes at most three steps for a node of core and four for a node of text, and
the numbers take six and 29. After that, the number of a question takes at most six steps, however large it is.
-/

namespace Feijoa.Frontend.Surface

count_steps ETm.size SurfaceExpr.size Numbered.valSize Numbered.paramSize

theorem ETm.size_steps_le (t : ETm) : size.steps t + 1 ≤ 3 * t.size := by
  induction t using ETm.rec (motive_2 := fun ts => sizeList.steps ts ≤ 3 * ETm.sizeList ts + 1)
  all_goals
    unfold_steps
    simp only [ETm.size, ETm.sizeList]
    omega

theorem ETm.sizeList_steps_le : ∀ (ts : List ETm), sizeList.steps ts ≤ 3 * ETm.sizeList ts + 1
  | [] => by unfold_steps; omega
  | t :: ts => by
      have h1 := t.size_steps_le
      have h2 := sizeList_steps_le ts
      unfold_steps
      simp only [ETm.sizeList]
      omega

theorem SurfaceExpr.size_steps_le (e : SurfaceExpr) : size.steps e + 1 ≤ 4 * e.size := by
  induction e using SurfaceExpr.rec
    (motive_1 := fun _ => True) (motive_3 := fun _ => True) (motive_7 := fun _ => True)
    (motive_4 := fun e => sizeOpt.steps e ≤ 4 * SurfaceExpr.sizeOpt e + 1)
    (motive_5 := fun m => sizeMotive.steps m ≤ 4 * SurfaceExpr.sizeMotive m + 1)
    (motive_6 := fun bs => sizeBranches.steps bs ≤ 4 * SurfaceExpr.sizeBranches bs + 1)
    (motive_8 := fun p => size.steps p.2 + 1 ≤ 4 * p.2.size)
    (motive_9 := fun p => size.steps p.2 + 1 ≤ 4 * p.2.size)
  all_goals first
    | trivial
    | assumption
    | (unfold_steps
       simp only [SurfaceExpr.size, SurfaceExpr.sizeOpt, SurfaceExpr.sizeMotive, SurfaceExpr.sizeBranches]
       omega)

theorem SurfaceExpr.sizeOpt_steps_le : ∀ (e : Option SurfaceExpr), sizeOpt.steps e ≤ 4 * SurfaceExpr.sizeOpt e + 1
  | none => by unfold_steps; omega
  | some e => by have := e.size_steps_le; unfold_steps; simp only [SurfaceExpr.sizeOpt]; omega

theorem SurfaceExpr.sizeMotive_steps_le : ∀ (m : Option (Name × SurfaceExpr)),
    sizeMotive.steps m ≤ 4 * SurfaceExpr.sizeMotive m + 1
  | none => by unfold_steps; omega
  | some (_, e) => by have := e.size_steps_le; unfold_steps; simp only [SurfaceExpr.sizeMotive]; omega

theorem SurfaceExpr.sizeBranches_steps_le : ∀ (bs : List (SurfacePat × SurfaceExpr)),
    sizeBranches.steps bs ≤ 4 * SurfaceExpr.sizeBranches bs + 1
  | [] => by unfold_steps; omega
  | (_, e) :: bs => by
      have := e.size_steps_le
      have := sizeBranches_steps_le bs
      unfold_steps
      simp only [SurfaceExpr.sizeBranches]
      omega

theorem Numbered.valSize_steps_le : ∀ (s : List Entry), valSize.steps s ≤ 4 * valSize s + s.length + 1
  | [] => by unfold_steps; omega
  | k :: s => by
      have := valSize_steps_le s
      cases k <;> unfold_steps <;> simp only [valSize, List.length_cons] <;>
        first | omega | (rename SurfaceExpr => e; have := e.size_steps_le; omega)

theorem Numbered.paramSize_steps_le : ∀ (ps : List SurfaceParam), paramSize.steps ps ≤ 4 * paramSize ps + ps.length + 1
  | [] => by unfold_steps; omega
  | p :: ps => by
      have := paramSize_steps_le ps
      have := p.ty.size_steps_le
      unfold_steps
      simp only [paramSize, List.length_cons]
      omega

/-! ## Numbers

Before it compares, the matcher numbers each part of the core and of the text, in linear time. After that, the number
of a question takes at most six steps, and does not depend on how large the question is. -/

count_steps numberAll number
count_steps List.append Option.toList SurfacePat.names Numbered.letRhsExpr SurfaceExpr.optParts
  SurfaceExpr.motParts SurfaceExpr.parts SurfaceExpr.kids ETm.kids Part.id Numbered.mix Numbered.scopeKey
  Numbered.Placed.key

theorem Numbered.Placed.key_steps_le (p : Placed) : key.steps p ≤ 6 := by
  have h (h n) : mix.steps h n = 1 := rfl
  have h' : scopeKey.steps p.scope = 1 := by cases p.scope <;> rfl
  have h'' {α} (x : Part α) : Part.id.steps x = 1 := rfl
  unfold_steps; simp only [h, h', h'']; omega

section
variable {α : Type} {kids : α → List α} {kids_steps size : α → Nat} {D E : Nat}

theorem numberAll_steps_le {C : Nat} {f : α → Nat → Part α × Nat} {f_steps : α → Nat → Nat}
    (hf : ∀ a i, f_steps a i + D + 2 ≤ C * size a) : ∀ (as : List α) (i : Nat),
    numberAll.steps f f_steps as i + D * as.length ≤ C * total size as + 1
  | [], i => by unfold_steps; simp only [total, List.length_nil]; omega
  | a :: as, i => by
      have h1 := hf a i
      have h2 := numberAll_steps_le (f := f) hf as (f a i).2
      unfold_steps
      simp only [total, List.length_cons, Nat.mul_add]
      omega

/-- Numbering a term takes linear time, if listing the parts of a node takes time linear in their number. -/
theorem number_steps_le (hs : ∀ a, kids_steps a ≤ D * (kids a).length + E) (ht : ∀ a, total size (kids a) < size a) :
    ∀ (n : Nat) (a : α) (i : Nat), number.steps kids kids_steps n a i + D + 2 ≤ (D + E + 5) * size a
  | n, a, i => by
      have h1 := hs a
      have h2 := Nat.mul_le_mul_left (D + E + 5) (ht a)
      rw [Nat.mul_succ] at h2
      cases n with
      | zero => unfold_steps; omega
      | succ n =>
          have h3 := numberAll_steps_le (f := number kids n) (f_steps := fun a i => number.steps kids kids_steps n a i)
            (number_steps_le hs ht n) (kids a) (i + 1)
          unfold_steps
          omega
end

theorem ETm.kids_steps_le (t : ETm) : kids.steps t ≤ 0 * t.kids.length + 1 := by
  cases t <;> unfold_steps <;> omega

theorem ETm.total_kids (t : ETm) : total size t.kids < t.size := by
  have h : ∀ ts : List ETm, total size ts = sizeList ts := fun ts => by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [total, sizeList, ih]
  cases t <;> simp only [kids, h, sizeList, size] <;> omega

/-- The numbers of core take linear time. -/
theorem ETm.number_steps_le (n : Nat) (t : ETm) (i : Nat) : number.steps kids kids.steps n t i ≤ 6 * t.size := by
  have := Surface.number_steps_le kids_steps_le total_kids n t i
  omega

theorem map_steps {α β : Type} {f : α → β} {f_steps : α → Nat} {c : Nat} (h : ∀ a, f_steps a = c) :
    ∀ l : List α, List.map.steps f f_steps l = (c + 1) * l.length + 1
  | [] => rfl
  | a :: l => by
      have h1 := map_steps (f := f) h l
      have h2 := h a
      unfold_steps; simp only [List.length_cons, Nat.mul_succ]; omega

theorem append_steps {α : Type} (l' : List α) : ∀ l : List α, List.append.steps l l' = l.length + 1
  | [] => rfl
  | _ :: l => by have := append_steps l' l; unfold_steps; simp only [List.length_cons]; omega

theorem SurfaceExpr.kids_steps_le (e : SurfaceExpr) : kids.steps e ≤ 4 * e.kids.length + 20 := by
  have ho : ∀ a?, optParts.steps a? ≤ 5 := fun a? => by cases a? <;> exact Nat.le_of_ble_eq_true rfl
  have hm : ∀ a?, motParts.steps a? ≤ 5 := fun a? => by cases a? <;> exact Nat.le_of_ble_eq_true rfl
  have hl : ∀ a? b, Numbered.letRhsExpr.steps a? b ≤ 1 := fun a? b => by cases a? <;> exact Nat.le_of_ble_eq_true rfl
  have hb (bs : List (SurfacePat × SurfaceExpr)) :
      List.map.steps (fun b => (b.1.names, b.2)) (fun b => SurfacePat.names.steps b.1) bs = 2 * bs.length + 1 :=
    map_steps (fun b => by cases b.1 <;> rfl) bs
  have h : parts.steps e ≤ 3 * e.parts.length + 16 := by
    cases e
    all_goals
      unfold_steps
      try simp only [parts, append_steps, hb, List.length_append, List.length_cons, List.length_nil, List.length_map]
      use_bounds [ho, hm, hl]
      omega
  unfold_steps
  rw [map_steps (c := 0) fun _ => rfl, kids, List.length_map]
  omega

theorem SurfaceExpr.total_kids (e : SurfaceExpr) : total size e.kids < e.size := by
  have hb : ∀ bs : List (SurfacePat × SurfaceExpr),
      total size (List.map (fun x => x.2) (bs.map fun b => (b.1.names, b.2))) = sizeBranches bs := fun bs => by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.map, total, sizeBranches, ih]
  cases e
  all_goals
    simp only [kids, parts, optParts, motParts, Numbered.letRhsExpr]
    repeat' first
      | (rename Option SurfaceExpr => a?; cases a?)
      | (rename Option (Name × SurfaceExpr) => m?; cases m?)
    all_goals
      simp only [Option.toList, List.map, List.nil_append, List.cons_append, total, hb, size, sizeOpt, sizeMotive]
      omega

/-- And so do the numbers of the text. -/
theorem SurfaceExpr.number_steps_le (n : Nat) (e : SurfaceExpr) (i : Nat) :
    number.steps kids kids.steps n e i ≤ 29 * e.size := by
  have := Surface.number_steps_le kids_steps_le total_kids n e i
  omega

/-! ## Handing the numbers on

What a smaller question gets costs time in the names that are new in its scope or in the arguments of its call, and never
in the size of its text or core. -/

count_steps Part.kids Numbered.Entry.key Numbered.markAll Numbered.marks Numbered.place Numbered.argZ Numbered.underY
  Part.unapply

theorem Numbered.Entry.key_steps (h : Nat) (k : Entry) : key.steps h k ≤ 2 := by
  cases k <;> exact Nat.le_of_ble_eq_true rfl

theorem Numbered.scopeKey_steps (m : List Mark) : scopeKey.steps m = 1 := by cases m <;> rfl

theorem Numbered.marks_steps_le (m : List Mark) : ∀ (n : Nat) (s : List Entry), marks.steps m n s ≤ 4 * n + 1
  | 0, s => by unfold_steps; omega
  | n + 1, [] => by unfold_steps; omega
  | n + 1, k :: s => by
      have h := marks_steps_le m n s
      unfold_steps; dsimp only; rw [scopeKey_steps]; use_bounds [Entry.key_steps]; omega

/-- How many names are new in the scopes of the questions `zs`. -/
def Numbered.news : List (Nat × Text × Core) → Nat
  | [] => 0
  | z :: zs => z.1 + news zs

theorem Numbered.place_steps_le (m : List Mark) : ∀ (gs : List Goal) (zs : List (Nat × Text × Core)),
    place.steps m gs zs ≤ 4 * news zs + 2 * zs.length + 1
  | [], zs => by unfold_steps; omega
  | _ :: _, [] => by unfold_steps; omega
  | g :: gs, z :: zs => by
      have h1 := place_steps_le m gs zs
      have h2 := marks_steps_le m z.1 g.1.scope
      unfold_steps; simp only [news, List.length_cons]; omega

theorem Numbered.argZ_steps_le : ∀ (ms : List BinderMode) (xs : List Text) (ys : List Core),
    argZ.steps ms xs ys ≤ ys.length + 1
  | _, _, [] => by unfold argZ.steps; split <;> first | omega | contradiction
  | ms, xs, y :: ys => by
      have h := fun ms xs => argZ_steps_le ms xs ys
      rw [List.length_cons]
      unfold argZ.steps
      refine Nat.succ_le_succ ?_
      split
      case h_6 => exact Nat.zero_le _
      all_goals
        rename_i e
        cases e
      all_goals first
        | exact h ..
        | (split <;> exact h ..)

theorem Numbered.underY_steps_le : ∀ (n : Nat) (y : Core), underY.steps n y ≤ n + 1
  | 0, y => by unfold_steps; omega
  | n + 1, .mk a i [_, y] => by have := underY_steps_le n y; unfold_steps; omega
  | n + 1, .mk a i [] | n + 1, .mk a i [_] | n + 1, .mk a i (_ :: _ :: _ :: _) => by unfold_steps; omega

theorem Numbered.markAll_steps_le : ∀ (s : List Entry) (i : Nat), markAll.steps s i ≤ 33 * valSize s + 5 * s.length + 1
  | [], i => by unfold_steps; omega
  | k :: s, i => by
      have h := markAll_steps_le s i
      have h3 : ∀ h n, mix.steps h n = 1 := fun _ _ => rfl
      have h4 : ∀ x : Text, Part.id.steps x = 1 := fun _ => rfl
      have h1 (e : SurfaceExpr) (i) : number.steps SurfaceExpr.kids (fun e => SurfaceExpr.kids.steps e) e.size e i ≤ 29 * e.size :=
        SurfaceExpr.number_steps_le e.size e i
      have h2 := fun e => SurfaceExpr.size_steps_le e
      cases k <;> unfold_steps <;> simp only [valSize, List.length_cons, scopeKey_steps] <;>
        use_bounds [Entry.key_steps, h1, h2, h3, h4] <;> omega

/-- How many applications are in the function part of a numbered term. -/
def Part.spine {α : Type} : Part α → Nat
  | .mk _ _ [f, _] => f.spine + 1
  | _ => 0

theorem Part.unapply_steps_le {α : Type} (app : α → Bool) : ∀ (x : Part α) (xs : List (Part α)),
    unapply.steps app (fun _ => 0) x xs ≤ x.spine + 1
  | .mk a i [f, u], xs => by
      have := unapply_steps_le app f
      unfold_steps; simp only [spine]; split <;> use_bounds [this] <;> omega
  | .mk a i [], _ | .mk a i [_], _ | .mk a i (_ :: _ :: _ :: _), _ => by unfold_steps; omega

end Feijoa.Frontend.Surface

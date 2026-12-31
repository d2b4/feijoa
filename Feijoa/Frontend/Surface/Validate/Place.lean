import Feijoa.Frontend.Surface.Validate.Part
import Feijoa.Frontend.Surface.Validate.Smaller

/-!
# Questions with the numbers of their parts (`Feijoa.Frontend.Surface.Numbered.Placed`)

A question of the matcher has a text, a piece of core and the names in scope (`Validate/Numbered.lean`). Here it
also carries the numbers of these (`Validate/Part.lean`), so that `Validate/Check.lean` can find an answer again
without reading the question. `Placed.ways` takes a question apart as `Ask.ways` does, and hands each smaller
question its numbers. `Placed.ways_right` proves that nothing else changes.
-/

namespace Feijoa.Frontend.Surface

/-- How many names a pattern binds. -/
def SurfacePat.names : SurfacePat → Nat
  | .pSucc _ | .pInl _ | .pInr _ | .pLoop _ | .pInTrunc _ => 1
  | .pCons _ _ => 2
  | .pTrue | .pFalse | .pZero | .pNil | .pBase | .pSquash => 0

namespace SurfaceExpr
open Numbered

def optParts (e? : Option SurfaceExpr) : List (Nat × SurfaceExpr) := e?.toList.map (0, ·)
def motParts (m? : Option (Name × SurfaceExpr)) : List (Nat × SurfaceExpr) := m?.toList.map (1, ·.2)

/-- The parts of a text in the order in which `Numbered.same` compares them, each with the number of names that
    are in scope only there. The value of a `let` is one part together with its type. -/
def parts : SurfaceExpr → List (Nat × SurfaceExpr)
  | .leaf _ | .var .. | .qvar .. | .noImpVar .. | .noImpQVar .. | .byTactics _ | .hole _ => []
  | .unOp _ a | .proj a _ => [(0, a)]
  | .plam _ a => [(1, a)]
  | .binOp _ a b | .app a b | .arrow a b | .prod a b | .eqPath a b | .split _ a _ b => [(0, a), (0, b)]
  | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b => [(0, a), (1, b)]
  | .quot a _ _ b | .cQuot a _ _ b => [(0, a), (2, b)]
  | .pathP _ a b c | .cPathP _ a b c => [(1, a), (0, b), (0, c)]
  | .path a b c | .id a b c | .cId a b c | .quotEq a b c _ | .glue _ a b c | .cGlue _ a b c | .unglue _ a b c =>
      [(0, a), (0, b), (0, c)]
  | .quotTrunc a b c d _ _ => [(0, a), (0, b), (0, c), (0, d)]
  | .pushout a b c d e | .cPushout a b c d e | .glueTm _ a b c d e => [(0, a), (0, b), (0, c), (0, d), (0, e)]
  | .glueP a? b? c _ => optParts a? ++ optParts b? ++ [(0, c)]
  | .lam _ a? b => optParts a? ++ [(1, b)]
  | .letIn _ a? b c => [(0, letRhsExpr a? b), (1, c)]
  | .com _ a _ _ _ _ b c => [(1, a), (1, b), (0, c)]
  | .hcom a _ _ _ _ b c | .fhcom a _ _ _ _ b c => [(0, a), (1, b), (0, c)]
  | .coe _ a _ _ b | .coeTrunc _ a _ _ b => [(1, a), (0, b)]
  | .coeId _ a b c _ _ d => [(1, a), (1, b), (1, c), (0, d)]
  | .coeQuot _ a _ _ b _ _ c => [(1, a), (3, b), (0, c)]
  | .coePushout _ a b c d e _ _ f => [(1, a), (1, b), (1, c), (1, d), (1, e), (0, f)]
  | .emptyRec m? a => motParts m? ++ [(0, a)]
  | .boolRec m? a b c => motParts m? ++ [(0, a), (0, b), (0, c)]
  | .natRec m? a _ _ b c => motParts m? ++ [(0, a), (2, b), (0, c)]
  | .sumRec m? _ a _ b c => motParts m? ++ [(1, a), (1, b), (0, c)]
  | .listRec m? a _ _ _ b c => motParts m? ++ [(0, a), (3, b), (0, c)]
  | .s1Rec m? a _ b c => motParts m? ++ [(0, a), (1, b), (0, c)]
  | .truncRec m? _ a b c => motParts m? ++ [(1, a), (0, b), (0, c)]
  | .idRec _ _ a b c d e => [(2, a), (0, b), (0, c), (0, d), (0, e)]
  | .quotRec m? _ a b c d => motParts m? ++ [(1, a), (0, b), (0, c), (0, d)]
  | .pushoutRec m? _ a _ b _ _ c d => motParts m? ++ [(1, a), (1, b), (2, c), (0, d)]
  | .matchExpr a m? bs => motParts m? ++ (0, a) :: bs.map fun b => (b.1.names, b.2)

def kids (e : SurfaceExpr) : List SurfaceExpr := e.parts.map (·.2)

theorem size_branch : ∀ {bs : List (SurfacePat × SurfaceExpr)} {b}, b ∈ bs → b.2.size ≤ sizeBranches bs
  | (_, _) :: _, _, .head _ => Nat.le_add_right ..
  | (_, _) :: _, _, .tail _ h => Nat.le_trans (size_branch h) (Nat.le_add_left ..)

theorem kids_size (e : SurfaceExpr) : ∀ k ∈ e.kids, k.size < e.size := by
  cases e
  all_goals
    simp only [kids, parts, optParts, motParts, letRhsExpr]
    repeat' first
      | (rename Option SurfaceExpr => a?; cases a?)
      | (rename Option (Name × SurfaceExpr) => m?; cases m?)
    all_goals
      simp only [Option.toList, List.map, List.map_map, List.nil_append, List.cons_append, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, size, sizeOpt, sizeMotive, false_implies, implies_true]
      first
        | done
        | (repeat' apply And.intro) <;> omega
        | (refine ⟨by omega, fun k hk => ?_⟩
           have ⟨b, hb, e⟩ := List.mem_map.mp hk
           have := size_branch hb
           subst e; dsimp only [Function.comp]; omega)
        | (refine ⟨by omega, by omega, fun k hk => ?_⟩
           have ⟨b, hb, e⟩ := List.mem_map.mp hk
           have := size_branch hb
           subst e; dsimp only [Function.comp]; omega)

end SurfaceExpr

theorem ETm.kids_size (t : ETm) : ∀ k ∈ t.kids, k.size < t.size := by
  cases t
  all_goals
    simp only [kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, size, false_implies, implies_true]
    first
      | done
      | (repeat' apply And.intro) <;> omega
      | (intro k hk; have := Numbered.sizeList_mem hk; omega)

namespace Numbered

abbrev Text := Part SurfaceExpr
abbrev Core := Part ETm

/-- What stands in the scope for an entry: a number for the scope from there on, and the value of a `let` with
    its numbers. -/
structure Mark where
  key : Nat
  val : Option Text

/-- A question with the numbers of its text, its core and its scope, and for a body those of the types of the
    parameters to come. -/
structure Placed where
  ask : Ask
  text : Text
  core : Core
  scope : List Mark
  left : List Text := []

/-- `h` with `n` mixed in, a number of 32 binary digits. The product fits in a machine word. -/
def mix (h n : Nat) : Nat := (h * 16777619 + n) % 4294967296

/-- The number of the scope that `m` stands for. -/
def scopeKey : List Mark → Nat
  | [] => 0
  | m :: _ => m.key

/-- `h` with an entry that has no text. -/
def Entry.key (h : Nat) : Entry → Nat
  | .var _ l | .dim _ l | .con _ _ l | .self _ _ l => mix h (l + 1)
  | .val .. => h

/-- The marks of a scope whose first `n` entries are new. `m` has those of the rest. -/
def marks (m : List Mark) : Nat → List Entry → List Mark
  | n + 1, k :: s => let m := marks m n s; ⟨k.key (scopeKey m), none⟩ :: m
  | _, _ => m

/-- The questions of one way with their numbers. For each, `zs` has the number of names that are new in its
    scope, its text and its core. -/
def place (m : List Mark) : List Goal → List (Nat × Text × Core) → List Placed
  | g :: gs, (n, x, y) :: zs => { ask := .expr g, text := x, core := y, scope := marks m n g.1.scope } :: place m gs zs
  | _, _ => []

/-! ### Where the parts are -/

/-- `C, b₁, …, bₙ, t` as `C, t, b₁, …, bₙ`: a `match` has the term that it is on before the branches. -/
def onFirst {α : Type} : List α → List α
  | C :: ks => C :: (ks.getLast?.toList ++ ks.dropLast)
  | [] => []

/-- Without the motive, unless the author wrote it. -/
def dropMot {α : Type} (m? : Option (Name × SurfaceExpr)) (ks : List α) : List α := if m?.isSome then ks else ks.drop 1

/-- The parts of core that `same` compares with the parts of the text `e`, in this order. -/
def coresOf {α : Type} (e : SurfaceExpr) (ks : List α) : List α :=
  match e with
  | .leaf _ | .hole _ => []
  | .eqPath .. | .lam _ none _ => ks.drop 1
  | .glueP f? g? _ _ => match ks with
      | [f, g, a] => (if f?.isSome then [f] else []) ++ (if g?.isSome then [g] else []) ++ [a]
      | _ => []
  | .boolRec m? .. | .matchExpr _ m? _ => dropMot m? (onFirst ks)
  | .emptyRec m? .. | .natRec m? .. | .sumRec m? .. | .listRec m? .. | .s1Rec m? .. | .truncRec m? .. | .quotRec m? ..
  | .pushoutRec m? .. => dropMot m? ks
  | _ => ks

theorem coresOf_map {α β : Type} (f : α → β) (e : SurfaceExpr) (ks : List α) :
    (coresOf e ks).map f = coresOf e (ks.map f) := by
  have h1 : (onFirst ks).map f = onFirst (ks.map f) := by
    cases ks with
    | nil => rfl
    | cons C ks =>
        simp only [onFirst, List.map_cons, List.map_append, List.map_dropLast, List.getLast?_map]
        cases ks.getLast? <;> rfl
  have h2 : ∀ (m? : Option (Name × SurfaceExpr)) (ks : List α), (dropMot m? ks).map f = dropMot m? (ks.map f) := by
    intro m? ks; unfold dropMot; split
    · rfl
    · exact List.map_drop
  unfold coresOf
  split
  case h_5 =>
    rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ks⟩⟩⟩⟩ <;> try rfl
    simp only [List.map_append]; split <;> split <;> rfl
  all_goals first
    | exact List.map_drop
    | (rw [h2, h1]; done)
    | exact h2 _ _
    | rfl

/-- `s'` is `s` with `n` new entries in front, none of them with a text. -/
def News (s : List Entry) : Nat → List Entry → Prop
  | 0, s' => s' = s
  | _ + 1, [] | _ + 1, .val .. :: _ => False
  | n + 1, _ :: s' => News s n s'

/-- Each goal is in the scope `s` with as many new entries as `ns` says. -/
def NewsAll (s : List Entry) : List Nat → List Goal → Prop
  | [], [] => True
  | n :: ns, g :: gs => News s n g.1.scope ∧ NewsAll s ns gs
  | _, _ => False

def _root_.Feijoa.Frontend.Surface.SurfaceExpr.isLet : SurfaceExpr → Bool | .letIn .. => true | _ => false

/-- What `same` leaves to compare are all the parts of the text, in order. -/
theorem same_parts_eq {c e t gs} (h : same c e t = some gs) (hl : e.isLet = false) :
    gs.map (·.2.1) = e.kids ∧ gs.map (·.2.2) = coresOf e t.kids ∧ NewsAll c.scope (e.parts.map (·.1)) gs := by
  unfold same branches at h
  repeat' first | split at h | (dsimp only at h; split at h)
  all_goals first
    | (cases h; done)
    | (cases hl; done)
    | (first | have h := of_given h | have h := (Option.some.inj h).symm
       subst h
       repeat' first
         | (rename Option SurfaceExpr => a?; cases a?)
         | (rename Option (Name × SurfaceExpr) => m?; cases m?)
       all_goals
         refine ⟨rfl, rfl, ?_⟩
         repeat' first | exact trivial | exact rfl | refine ⟨?_, ?_⟩)

/-- The places of what `same` compares, for the text `e` with the parts `xs` and core with the parts `ys`. -/
def sameZ (e : SurfaceExpr) (xs : List Text) (ys : List Core) : List (Nat × Text × Core) :=
  match e, xs, ys with
  | .letIn _ T? _ _, [xv, xb], [.mk _ _ [.mk _ _ [yT, yb], _], ye] =>
      match T?, xv.kids with
      | none, _ => [(0, xv, ye), (1, xb, yb)]
      | some _, [xe, xT] => [(0, xT, yT), (0, xe, ye), (1, xb, yb)]
      | _, _ => []
  | _, _, _ => (e.parts.map (·.1)).zip (xs.zip (coresOf e ys))

/-- The places of the arguments that `args` compares. -/
def argZ : List BinderMode → List Text → List Core → List (Nat × Text × Core)
  | .implicit :: ms, xs, _ :: ys => argZ ms xs ys
  | .inst :: ms, x :: xs, y :: ys => match x with
      | .mk (.unOp .instArg _) _ [x'] => (0, x', y) :: argZ ms xs ys
      | _ => argZ ms (x :: xs) ys
  | .inst :: ms, [], _ :: ys => argZ ms [] ys
  | .explicit :: ms, x :: xs, y :: ys => (0, x, y) :: argZ ms xs ys
  | [], x :: xs, y :: ys => (0, x, y) :: argZ [] xs ys
  | _, _, _ => []

/-- The head of an application and its arguments, where `app` says what is one. -/
def _root_.Feijoa.Frontend.Surface.Part.unapply {α : Type} (app : α → Bool) : Part α → List (Part α) → Part α × List (Part α)
  | .mk a i [f, u], acc => if app a then unapply app f (u :: acc) else (.mk a i [f, u], acc)
  | p, acc => (p, acc)

def isApp : SurfaceExpr → Bool | .app .. => true | _ => false
def isCoreApp : ETm → Bool | .binOp .app _ _ => true | _ => false

/-- The term under `n` binders. -/
def underY : Nat → Core → Core
  | n + 1, .mk _ _ [_, y] => underY n y
  | _, y => y

/-- What `find` finds, with its marks. -/
def findMark (x : Name) : List Entry → List Mark → Option (Entry × List Entry × Option Text × List Mark)
  | e :: s, m :: ms =>
      let hit := match e with | .var y _ | .val y _ | .con y _ _ => nameEq x y && !nameEq x wildcardName | _ => false
      if hit then some (e, s, m.val, ms) else findMark x s ms
  | _, _ => none

/-- `projs`, with the places in core. -/
def projsY (G : Globals) (f : Name) : Nat → List (ModName × Name) → Core → List Core
  | 0, _, _ => []
  | fuel + 1, done, y =>
      match projStep G y.val, (y.unapply isCoreApp []).2.getLast? with
      | some (m, p, _), some ys =>
          let path := (m, p) :: done
          let here : Bool := match findStructOfProj G.env m p with
            | some (sm, sn) => resolveStructField G.env G.mod (G.specs.map (·.mod)) sm sn f = .ok path
            | none => false
          (if here then [ys] else []) ++ projsY G f fuel path ys
      | _, _ => []

/-! ### They are the right parts -/

section
variable (T : Array SurfaceExpr) (C : Array ETm)

/-- The numbers of `x` are those of the text `e`. -/
def TextIs (x : Text) (e : SurfaceExpr) : Prop := x.val = e ∧ x.Right SurfaceExpr.kids T
def CoreIs (y : Core) (t : ETm) : Prop := y.val = t ∧ y.Right ETm.kids C

def MarkIs (m : Mark) : Entry → Prop
  | .val _ e => ∃ x, m.val = some x ∧ TextIs T x e
  | _ => m.val = none

def MarksAre : List Mark → List Entry → Prop
  | [], [] => True
  | m :: ms, k :: s => MarkIs T m k ∧ MarksAre ms s
  | _, _ => False

/-- The places `zs` are right for the goals. -/
def Fits (s : List Entry) : List Goal → List (Nat × Text × Core) → Prop
  | [], [] => True
  | g :: gs, (n, x, y) :: zs => News s n g.1.scope ∧ TextIs T x g.2.1 ∧ CoreIs C y g.2.2 ∧ Fits s gs zs
  | _, _ => False

def TextsAre : List Text → List SurfaceExpr → Prop
  | [], [] => True
  | x :: xs, e :: es => TextIs T x e ∧ TextsAre xs es
  | _, _ => False

/-- The numbers of a question are right. -/
def Placed.Right (p : Placed) : Prop :=
  match p.ask with
  | .expr (c, e, t) => TextIs T p.text e ∧ CoreIs C p.core t ∧ MarksAre T p.scope c.scope
  | .body a e t => TextIs T p.text e ∧ CoreIs C p.core t ∧ MarksAre T p.scope a.c.scope ∧ TextsAre T p.left (a.left.map (·.ty))
end

variable {T : Array SurfaceExpr} {C : Array ETm}

theorem marks_right {m : List Mark} {s : List Entry} (hm : MarksAre T m s) : ∀ {n : Nat} {s' : List Entry},
    News s n s' → MarksAre T (marks m n s') s'
  | 0, s', h => by cases (h : s' = s); cases s <;> exact hm
  | n + 1, k :: s', h => by
      cases k <;> first
        | exact h.elim
        | exact ⟨rfl, marks_right hm h⟩

theorem place_right {m : List Mark} {s : List Entry} (hm : MarksAre T m s) : ∀ {gs : List Goal} {zs},
    Fits T C s gs zs → (place m gs zs).map (·.ask) = gs.map .expr ∧ ∀ p ∈ place m gs zs, p.Right T C
  | [], [], _ => ⟨rfl, nofun⟩
  | g :: gs, (n, x, y) :: zs, h => by
      have ⟨h1, h2, h3, h4⟩ := h
      have ⟨h5, h6⟩ := place_right hm h4
      refine ⟨congrArg _ h5, fun p hp => ?_⟩
      exact match List.mem_cons.mp hp with
        | .inl e => e ▸ ⟨h2, h3, marks_right hm h1⟩
        | .inr hp => h6 p hp

theorem Fits.append {s : List Entry} : ∀ {gs gs' : List Goal} {zs zs'}, Fits T C s gs zs → Fits T C s gs' zs' →
    Fits T C s (gs ++ gs') (zs ++ zs')
  | [], _, [], _, _, h' => h'
  | _ :: _, _, (_, _, _) :: _, _, ⟨h1, h2, h3, h4⟩, h' => ⟨h1, h2, h3, h4.append h'⟩

theorem fits_zip {s : List Entry} : ∀ {gs : List Goal} {ns : List Nat} {xs : List Text} {ys : List Core},
    NewsAll s ns gs → gs.map (·.2.1) = xs.map Part.val → gs.map (·.2.2) = ys.map Part.val →
    (∀ x ∈ xs, x.Right SurfaceExpr.kids T) → (∀ y ∈ ys, y.Right ETm.kids C) → Fits T C s gs (ns.zip (xs.zip ys))
  | [], [], xs, ys, _, _, _, _, _ => trivial
  | g :: gs, n :: ns, x :: xs, y :: ys, ⟨h, h'⟩, hx, hy, h1, h2 => by
      injection hx with hx hx'
      injection hy with hy hy'
      exact ⟨h, ⟨hx.symm, h1 _ (List.mem_cons_self ..)⟩, ⟨hy.symm, h2 _ (List.mem_cons_self ..)⟩,
        fits_zip h' hx' hy' (fun x h => h1 x (List.mem_cons_of_mem _ h)) (fun y h => h2 y (List.mem_cons_of_mem _ h))⟩
  | _ :: _, [], _, _, h, _, _, _, _ => h.elim
  | [], _ :: _, _, _, h, _, _, _, _ => h.elim

/-- The parts of a part, one by one. -/
theorem two {α : Type} {kids : α → List α} {s : Array α} {p : Part α} (h : p.Right kids s) {a b : α} (e : kids p.val = [a, b]) :
    ∃ x y, p.kids = [x, y] ∧ (x.val = a ∧ x.Right kids s) ∧ (y.val = b ∧ y.Right kids s) := by
  have ⟨h1, h2⟩ := h.kids
  rw [e] at h1
  match hk : p.kids, h1 with
  | [x, y], h1 =>
      rw [hk] at h2
      injection h1 with h1 h3; injection h3 with h3
      exact ⟨x, y, rfl, ⟨h1, h2 x (.head _)⟩, ⟨h3, h2 y (.tail _ (.head _))⟩⟩

theorem one {α : Type} {kids : α → List α} {s : Array α} {p : Part α} (h : p.Right kids s) {a : α} (e : kids p.val = [a]) :
    ∃ x, p.kids = [x] ∧ (x.val = a ∧ x.Right kids s) := by
  have ⟨h1, h2⟩ := h.kids
  rw [e] at h1
  match hk : p.kids, h1 with
  | [x], h1 =>
      rw [hk] at h2
      injection h1 with h1
      exact ⟨x, rfl, h1, h2 x (.head _)⟩

theorem first {α : Type} {kids : α → List α} {s : Array α} {p : Part α} (h : p.Right kids s) {a : α} {as : List α}
    (e : kids p.val = a :: as) : ∃ x xs, p.kids = x :: xs ∧ (x.val = a ∧ x.Right kids s) := by
  have ⟨h1, h2⟩ := h.kids
  rw [e] at h1
  match hk : p.kids, h1 with
  | x :: xs, h1 =>
      rw [hk] at h2
      injection h1 with h1
      exact ⟨x, xs, rfl, h1, h2 x (.head _)⟩

theorem coresOf_sub {α : Type} (e : SurfaceExpr) (ks : List α) : ∀ k ∈ coresOf e ks, k ∈ ks := by
  have h1 : ∀ k ∈ onFirst ks, k ∈ ks := by
    cases ks with
    | nil => exact fun _ h => h
    | cons C ks =>
        intro k hk
        simp only [onFirst, List.mem_cons, List.mem_append, Option.mem_toList] at hk ⊢
        exact hk.imp id fun h => h.elim List.mem_of_getLast? fun h => (List.dropLast_sublist _).subset h
  have h2 : ∀ (m? : Option (Name × SurfaceExpr)) (ks : List α), ∀ k ∈ dropMot m? ks, k ∈ ks := by
    intro m? ks k h; unfold dropMot at h; split at h
    · exact h
    · exact List.mem_of_mem_drop h
  unfold coresOf
  split
  case h_5 =>
    rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ks⟩⟩⟩⟩ <;> try exact fun _ h => absurd h List.not_mem_nil
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · split at hk
      · exact List.mem_singleton.mp hk ▸ .head _
      · cases hk
    · split at hk
      · exact List.mem_singleton.mp hk ▸ .tail _ (.head _)
      · cases hk
    · exact List.mem_singleton.mp hk ▸ .tail _ (.tail _ (.head _))
  all_goals first
    | exact fun _ h => absurd h List.not_mem_nil
    | exact fun _ h => List.mem_of_mem_drop h
    | exact fun k h => h1 k (h2 _ _ k h)
    | exact h2 _ _
    | exact fun _ h => h

theorem same_let {c : Ctx} {e z T? v b t gs} (h : same c e t = some gs) (he : e = .letIn z T? v b) :
    ∃ n A' b' p m q r e', t = .binOp .app (.binOp .ann (.lam n A' b') (.pi p m q r)) e' ∧
      gs = opt c T? A' ++ [(c, v, e'), (c.bind z, b, b')] := by
  unfold same at h
  split at h
  all_goals first
    | (cases he; done)
    | (cases he; dsimp only at h; cases h; done)
    | (cases he
       split at h
       · exact ⟨_, _, _, _, _, _, _, _, rfl, of_given h⟩
       · cases h)

theorem same_fits {c e t gs x y} (h : same c e t = some gs) (hx : TextIs T x e) (hy : CoreIs C y t) :
    Fits T C c.scope gs (sameZ e x.kids y.kids) := by
  obtain ⟨rfl, hx⟩ := hx
  obtain ⟨rfl, hy⟩ := hy
  cases hl : x.val.isLet with
  | false =>
      have ⟨h1, h2, h3⟩ := same_parts_eq h hl
      have ⟨h4, h5⟩ := hx.kids
      have ⟨h6, h7⟩ := hy.kids
      have he : sameZ x.val x.kids y.kids = (x.val.parts.map (·.1)).zip (x.kids.zip (coresOf x.val y.kids)) := by
        unfold sameZ; split
        · rename_i he _ _; rw [he] at hl; cases hl
        · rfl
      rw [he]
      exact fits_zip h3 (h1.trans h4.symm) (h2.trans (by rw [coresOf_map, h6])) h5 fun k hk => h7 k (coresOf_sub _ _ k hk)
  | true =>
      cases he : x.val <;> rw [he] at hl <;> try cases hl
      rename_i z T? v b
      have ⟨n, A', b', p, m, q, r, e', ht, h⟩ := same_let h he
      · subst h
        have ⟨xv, xb, hk, hxv, hxb⟩ := two hx (show _ = [letRhsExpr T? v, b] by rw [he]; rfl)
        have ⟨yf, ye, hk', hyf, hye⟩ := two hy (show _ = [.binOp .ann (.lam n A' b') (.pi p m q r), e'] by rw [ht]; rfl)
        have ⟨yl, yp, hk1, hyl, _⟩ := two hyf.2 (show _ = [.lam n A' b', .pi p m q r] by rw [hyf.1]; rfl)
        have ⟨yT, yb, hk2, hyT, hyb⟩ := two hyl.2 (show _ = [A', b'] by rw [hyl.1]; rfl)
        obtain ⟨f, i, _⟩ := yf
        cases hk1
        obtain ⟨l, j, _⟩ := yl
        cases hk2
        rw [hk, hk']
        cases T? with
        | none => exact ⟨rfl, hxv, hye, rfl, hxb, hyb, trivial⟩
        | some T' =>
            have ⟨xe, xT, hk3, hxe, hxT⟩ := two hxv.2 (show _ = [v, T'] by rw [hxv.1]; rfl)
            unfold sameZ
            dsimp only
            rw [hk3]
            exact ⟨rfl, hxT, hyT, rfl, hxe, hye, rfl, hxb, hyb, trivial⟩

theorem unapply_text : ∀ {x : Text} {e : SurfaceExpr} {xs : List Text} {as : List SurfaceExpr}, TextIs T x e → TextsAre T xs as →
    TextIs T (x.unapply isApp xs).1 (collectSurfaceAppAux e as).1 ∧
      TextsAre T (x.unapply isApp xs).2 (collectSurfaceAppAux e as).2 := by
  intro x e xs
  induction x, xs using Part.unapply.induct (app := isApp) generalizing e with
  | case1 a i f u xs ha ih =>
      intro as ⟨h, hr⟩ hs
      cases h
      dsimp only [Part.val] at *
      cases a <;> try cases ha
      have ⟨x, y, hk, hx, hy⟩ := two hr (show _ = [_, _] from rfl)
      cases hk
      unfold Part.unapply collectSurfaceAppAux
      exact ih (as := _ :: as) hx ⟨hy, hs⟩
  | case2 a i f u xs ha =>
      intro as ⟨h, hr⟩ hs
      cases h
      dsimp only [Part.val] at *
      rw [collectSurfaceAppAux.eq_2 _ _ (by rintro f u rfl; exact ha rfl)]
      unfold Part.unapply
      rw [ite_eq_right ha]
      exact ⟨⟨rfl, hr⟩, hs⟩
  | case3 x xs hn =>
      intro as ⟨h, hr⟩ hs
      subst h
      rw [collectSurfaceAppAux.eq_2 _ _ (by
        rintro f u he
        have ⟨y, z, hk, _⟩ := two hr (show _ = [f, u] by rw [he]; rfl)
        cases x; cases hk; exact hn _ _ _ _ rfl), Part.unapply.eq_2 _ _ _ hn]
      exact ⟨⟨rfl, hr⟩, hs⟩

def CoresAre (C : Array ETm) : List Core → List ETm → Prop
  | [], [] => True
  | y :: ys, t :: ts => CoreIs C y t ∧ CoresAre C ys ts
  | _, _ => False

theorem unapply_core : ∀ {y : Core} {t : ETm} {ys : List Core} {ts : List ETm}, CoreIs C y t → CoresAre C ys ts →
    CoreIs C (y.unapply isCoreApp ys).1 (spine t ts).1 ∧ CoresAre C (y.unapply isCoreApp ys).2 (spine t ts).2 := by
  intro y t ys
  induction y, ys using Part.unapply.induct (app := isCoreApp) generalizing t with
  | case1 a i f u ys ha ih =>
      intro ts ⟨h, hr⟩ hs
      cases h
      dsimp only [Part.val] at *
      unfold isCoreApp at ha
      split at ha <;> try cases ha
      have ⟨x, y, hk, hx, hy⟩ := two hr (show _ = [_, _] from rfl)
      cases hk
      unfold Part.unapply spine
      exact ih (ts := _ :: ts) hx ⟨hy, hs⟩
  | case2 a i f u ys ha =>
      intro ts ⟨h, hr⟩ hs
      cases h
      dsimp only [Part.val] at *
      rw [spine.eq_2 _ _ (by rintro f u rfl; exact ha rfl)]
      unfold Part.unapply
      rw [ite_eq_right ha]
      exact ⟨⟨rfl, hr⟩, hs⟩
  | case3 y ys hn =>
      intro ts ⟨h, hr⟩ hs
      subst h
      rw [spine.eq_2 _ _ (by
        rintro f u he
        have ⟨z, w, hk, _⟩ := two hr (show _ = [f, u] by rw [he]; rfl)
        cases y; cases hk; exact hn _ _ _ _ rfl), Part.unapply.eq_2 _ _ _ hn]
      exact ⟨⟨rfl, hr⟩, hs⟩

theorem args_fits {G : Globals} {c : Ctx} : ∀ {ms as ts gs xs ys}, args G c ms as ts = some gs → TextsAre T xs as → CoresAre C ys ts →
    Fits T C c.scope gs (argZ ms xs ys) := by
  intro ms as ts
  fun_induction args G c ms as ts with
  | case1 ms =>
      intro gs xs ys h hx hy
      cases h; cases xs <;> cases ys <;> try cases hx
      · rcases ms with _ | ⟨_ | _ | _, _⟩ <;> exact trivial
      all_goals cases hy
  | case2 ms as t ts ih =>
      intro gs xs ys h hx hy
      cases ys with
      | nil => exact hy.elim
      | cons y ys => exact ih h hx hy.2
  | case3 ms a as t ts ih =>
      intro gs xs ys h hx hy
      cases xs with
      | nil => exact hx.elim
      | cons x xs =>
      cases ys with
      | nil => exact hy.elim
      | cons y ys =>
          have ⟨gs', h1, h2⟩ := Option.map_eq_some_iff.mp h
          subst h2
          obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
          have ⟨x', hk, hx'⟩ := one hx2 (show _ = [a] by rw [hx1]; rfl)
          obtain ⟨v, i, ks⟩ := x
          cases hk; cases hx1
          exact ⟨rfl, hx', hy.1, ih h1 hx3 hy.2⟩
  | case4 ms as t ts hn _ ih =>
      intro gs xs ys h hx hy
      cases ys with
      | nil => exact hy.elim
      | cons y ys =>
      cases xs with
      | nil => cases as with
          | nil => exact ih h trivial hy.2
          | cons => exact hx.elim
      | cons x xs =>
      cases as with
      | nil => exact hx.elim
      | cons a as =>
          have he : argZ (.inst :: ms) (x :: xs) (y :: ys) = argZ ms (x :: xs) ys := by
            conv => lhs; unfold argZ
            split
            · exact (hn _ _ (by rw [← hx.1.1]; rfl)).elim
            · rfl
          rw [he]
          exact ih h hx hy.2
  | case5 => intro _ _ _ h; cases h
  | case6 ms a as t ts ih | case7 a as t ts ih =>
      intro gs xs ys h hx hy
      cases xs with
      | nil => exact hx.elim
      | cons x xs =>
      cases ys with
      | nil => exact hy.elim
      | cons y ys =>
          have ⟨gs', h1, h2⟩ := Option.map_eq_some_iff.mp h
          subst h2
          exact ⟨rfl, hx.1, hy.1, ih h1 hx.2 hy.2⟩
  | case8 => intro _ _ _ h; cases h

/-! ### Expressions -/

/-- `Placed.Right` for a list of ways, which are those of the questions `qs`. -/
def WaysAre (T : Array SurfaceExpr) (C : Array ETm) (ws : List (List Placed)) (qs : List (List Ask)) : Prop :=
  ws.map (·.map (·.ask)) = qs ∧ ∀ w ∈ ws, ∀ p ∈ w, p.Right T C

theorem WaysAre.append {ws ws' qs qs'} (h : WaysAre T C ws qs) (h' : WaysAre T C ws' qs') : WaysAre T C (ws ++ ws') (qs ++ qs') :=
  ⟨by rw [List.map_append, h.1, h'.1], fun w hw => (List.mem_append.mp hw).elim (h.2 w) (h'.2 w)⟩

theorem WaysAre.nil : WaysAre T C [] [] := ⟨rfl, nofun⟩

theorem WaysAre.one {w : List Placed} {qs : List Ask} (h : w.map (·.ask) = qs ∧ ∀ p ∈ w, p.Right T C) : WaysAre T C [w] [qs] :=
  ⟨congrArg (fun x => [x]) h.1, fun _ hw => List.mem_singleton.mp hw ▸ h.2⟩

/-- `call`, with the places of the arguments. -/
def callZ (G : Globals) (c : Ctx) (x : Text) (y : Core) : Option (List Goal × List (Nat × Text × Core)) :=
  let (f, as) := x.unapply isApp []
  match y.unapply isCoreApp [] with
  | (.mk (.leaf (.gvar m? g ls')) _ _, ts) =>
      (callModes G c f.val m? g ls' ts.length).bind fun ms =>
        (args G c ms (as.map Part.val) (ts.map Part.val)).map (·, argZ ms as ts)
  | _ => none

def both (xs : List Text) (ys : List Core) : List (Nat × Text × Core) := (xs.zip ys).map (0, ·)

/-- `other`, with the numbers. -/
def otherPlaced (G : Globals) (c : Ctx) (e : SurfaceExpr) (t : ETm) (x : Text) (y : Core) (m : List Mark) : List (List Placed) :=
  match e, x.kids with
  | .proj e f, [xe] => (projsY G f (G.env.length + 2) [] y).map fun ys => place m [(c, e, ys.val)] [(0, xe, ys)]
  | .unOp .el a, [xa] => [[{ ask := .expr (c, a, t), text := xa, core := y, scope := m }]]
  | .letIn z T? v b, [xv, xb] =>
      if surfaceVarFree z b then
        [[{ ask := .expr (c.add (.val z (letRhsExpr T? v)), b, t), text := xb, core := y,
            scope := ⟨mix (scopeKey m) xv.id, some xv⟩ :: m }]] else []
  | .var z none, _ => match findMark z c.scope m with
      | some (.val _ e, s, some xe, m) => [[{ ask := .expr (c.back s, e, t), text := xe, core := y, scope := m }]]
      | some (.con _ t' v, _) => if v ≤ c.vars && (t'.tshift 0 (c.vars - v)).beq t then [[]] else []
      | _ => []
  | .binOp .ann _ _, xs => (other G c e t).map (place m · (both xs (y.unapply isCoreApp []).1.kids))
  | _, xs => (other G c e t).map (place m · (both xs y.kids))

/-- `ways`, with the numbers. -/
def exprPlaced (G : Globals) (c : Ctx) (e : SurfaceExpr) (t : ETm) (x : Text) (y : Core) (m : List Mark) : List (List Placed) :=
  (same c e t).toList.map (place m · (sameZ e x.kids y.kids)) ++ (callZ G c x y).toList.map (fun w => place m w.1 w.2) ++
  (selfCall G c e t).toList.map (fun _ => []) ++ otherPlaced G c e t x y m ++ (inner c e t).map (place m · (both [x] y.kids))

theorem texts_val : ∀ {xs : List Text} {es}, TextsAre T xs es → xs.map Part.val = es
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, h'⟩ => by rw [List.map, h.1, texts_val h']

theorem cores_val : ∀ {ys : List Core} {ts}, CoresAre C ys ts → ys.map Part.val = ts
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, h'⟩ => by rw [List.map, h.1, cores_val h']

variable {G : Globals} {c : Ctx} {e : SurfaceExpr} {t : ETm} {x : Text} {y : Core} {m : List Mark}

theorem callZ_right (hx : TextIs T x e) (hy : CoreIs C y t) :
    (callZ G c x y).map (·.1) = call G c e t ∧ ∀ w ∈ callZ G c x y, Fits T C c.scope w.1 w.2 := by
  have ⟨h1, h2⟩ := unapply_text (xs := []) (as := []) hx trivial
  have ⟨h3, h4⟩ := unapply_core (ys := []) (ts := []) hy trivial
  unfold callZ call collectSurfaceApp
  generalize x.unapply isApp [] = p at *
  generalize y.unapply isCoreApp [] = q at *
  generalize collectSurfaceAppAux e [] = r at *
  generalize spine t [] = r' at *
  obtain ⟨f, as⟩ := p
  obtain ⟨⟨v, i, ks⟩, ts⟩ := q
  obtain ⟨f', as'⟩ := r
  obtain ⟨v', ts'⟩ := r'
  dsimp only at *
  have h5 := texts_val h2
  have h6 := cores_val h4
  obtain ⟨h1, _⟩ := h1
  obtain ⟨h3, _⟩ := h3
  dsimp only [Part.val] at h3
  subst h1 h3 h5 h6
  split
  · rename_i heq
    cases heq
    dsimp only
    rw [List.length_map]
    cases callModes G c f.val _ _ _ ts.length with
    | none => exact ⟨rfl, fun _ h => nomatch h⟩
    | some ms =>
        dsimp only [Option.bind_some]
        cases ha : args G c ms (as.map Part.val) (ts.map Part.val) with
        | none => exact ⟨rfl, fun _ h => nomatch h⟩
        | some gs => exact ⟨rfl, fun w hw => by cases hw; exact args_fits ha h2 h4⟩
  · rename_i hn
    split
    · rename_i heq; cases heq; exact (hn _ _ _ _ _ _ rfl).elim
    · exact ⟨rfl, fun _ h => nomatch h⟩

theorem findMark_right {z : Name} : ∀ {s : List Entry} {m : List Mark}, MarksAre T m s →
    (findMark z s m).map (fun r => (r.1, r.2.1)) = find z s ∧
      ∀ r ∈ findMark z s m, MarkIs T ⟨0, r.2.2.1⟩ r.1 ∧ MarksAre T r.2.2.2 r.2.1
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | k :: s, n :: m, h => by
      have ih := findMark_right (z := z) h.2
      unfold find findMark
      cases k
      all_goals
        dsimp only
        split
        · exact ⟨rfl, fun r hr => by cases hr; exact h⟩
        · exact ih

theorem projsY_right {f : Name} : ∀ {n : Nat} {done : List (ModName × Name)} {y : Core} {t : ETm}, CoreIs C y t →
    (projsY G f n done y).map (fun ys => [(c, e, ys.val)]) = projs G c e f n done t ∧ ∀ ys ∈ projsY G f n done y, ys.Right ETm.kids C
  | 0, _, _, _, _ => ⟨rfl, nofun⟩
  | n + 1, done, y, t, ⟨h, hr⟩ => by
      subst h
      have ⟨_, h2⟩ := unapply_core (ys := []) (ts := []) ⟨rfl, hr⟩ trivial
      unfold projsY projs
      cases hp : projStep G y.val with
      | none => exact ⟨rfl, nofun⟩
      | some r =>
          obtain ⟨m, p, s⟩ := r
          have hs : (spine y.val []).2.getLast? = some s := by
            unfold projStep at hp
            split at hp
            · rename_i he
              rw [he]
              dsimp only at hp
              split at hp
              · have ⟨_, h, h'⟩ := Option.map_eq_some_iff.mp hp
                cases h'; exact h
              · cases hp
            · cases hp
          have hl : ∀ {ys : List Core} {ts : List ETm}, CoresAre C ys ts → ts.getLast? = some s →
              ∃ y', ys.getLast? = some y' ∧ CoreIs C y' s := by
            intro ys
            induction ys with
            | nil => intro ts h h'; cases ts with | nil => cases h' | cons => exact h.elim
            | cons y ys ih =>
                intro ts h h'
                cases ts with
                | nil => cases h'
                | cons t ts =>
                    cases ts with
                    | nil => cases ys with
                        | nil => cases h'; exact ⟨y, rfl, h.1⟩
                        | cons => exact h.2.elim
                    | cons => cases ys with
                        | nil => exact h.2.elim
                        | cons => rw [List.getLast?_cons_cons] at h' ⊢; exact ih h.2 h'
          have ⟨ys, h3, h4⟩ := hl h2 hs
          rw [h3]
          dsimp only
          have ih := projsY_right (f := f) (n := n) (done := (m, p) :: done) h4
          refine ⟨?_, fun z hz => (List.mem_append.mp hz).elim (fun hz => ?_) (ih.2 z)⟩
          · rw [List.map_append, ih.1]
            have hb : ∀ b : Bool, (if b then [ys] else []).map (fun ys => [(c, e, ys.val)]) = if b then [[(c, e, s)]] else [] := by
              rw [← h4.1]; intro b; cases b <;> rfl
            exact congrArg (· ++ _) (hb _)
          · have hb : ∀ b : Bool, z ∈ (if b then [ys] else []) → z = ys := fun b h => by
              cases b
              · cases h
              · exact List.mem_singleton.mp h
            exact hb _ hz ▸ h4.2

theorem goals_right (hm : MarksAre T m c.scope) {zs} : ∀ {ws : List (List Goal)}, (∀ gs ∈ ws, Fits T C c.scope gs zs) →
    WaysAre T C (ws.map (place m · zs)) (ws.map (·.map .expr))
  | [], _ => .nil
  | gs :: _, h => .append (ws := [_]) (qs := [_]) (.one (place_right hm (h gs (.head _)))) (goals_right hm fun gs hg => h gs (.tail _ hg))

theorem otherPlaced_right (hx : TextIs T x e) (hy : CoreIs C y t) (hm : MarksAre T m c.scope) :
    WaysAre T C (otherPlaced G c e t x y m) ((other G c e t).map (·.map .expr)) := by
  obtain ⟨rfl, hr⟩ := hx
  have hz : ∀ {x x' : Text} {y y' : Core} {e e' t t'}, TextIs T x e ∧ TextIs T x' e' → CoreIs C y t ∧ CoreIs C y' t' →
      Fits T C c.scope [(c, e, t), (c, e', t')] (both [x, x'] [y, y']) :=
    fun h h' => ⟨rfl, h.1, h'.1, rfl, h.2, h'.2, trivial⟩
  unfold otherPlaced
  split
  · rename_i a f xe he hk
    have ⟨z, hz, hza⟩ := one hr (show _ = [a] by rw [he]; rfl)
    cases hk.symm.trans hz
    have ⟨h1, h2⟩ := projsY_right (G := G) (c := c) (e := a) (f := f) (n := G.env.length + 2) (done := []) hy
    rw [he]
    show WaysAre T C _ ((projs G c a f _ [] t).map _)
    rw [← h1]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [List.map_map, List.map_map]; rfl
    · have ⟨ys, hys, e⟩ := List.mem_map.mp hw
      subst e
      exact (place_right hm (gs := [(c, a, ys.val)]) (zs := [(0, xe, ys)]) ⟨rfl, hza, ⟨rfl, h2 ys hys⟩, trivial⟩).2
  · rename_i a xa he hk
    have ⟨z, hz, hza⟩ := one hr (show _ = [a] by rw [he]; rfl)
    cases hk.symm.trans hz
    rw [he]
    exact .one ⟨rfl, fun p hp => List.mem_singleton.mp hp ▸ ⟨hza, hy, hm⟩⟩
  · rename_i z T? v b xv xb he hk
    have ⟨z1, z2, hz, h1, h2⟩ := two hr (show _ = [letRhsExpr T? v, b] by rw [he]; rfl)
    cases hk.symm.trans hz
    rw [he]
    show WaysAre T C _ (List.map _ (if surfaceVarFree z b then _ else _))
    split
    · exact .one ⟨rfl, fun p hp => List.mem_singleton.mp hp ▸ ⟨h2, hy, ⟨_, rfl, h1⟩, hm⟩⟩
    · exact .nil
  · rename_i z he
    have ⟨h1, h2⟩ := findMark_right (z := z) hm
    rw [he]
    unfold other
    dsimp only
    rw [← h1]
    cases hf : findMark z c.scope m with
    | none => exact .nil
    | some r =>
        obtain ⟨k, s, n, m'⟩ := r
        have ⟨h3, h4⟩ := h2 _ hf
        cases k with
        | val _ e =>
            have ⟨xe, h5, h6⟩ := h3
            cases h5
            exact .one ⟨rfl, fun p hp => List.mem_singleton.mp hp ▸ ⟨h6, hy, h4⟩⟩
        | con _ t' v =>
            dsimp only [Option.map_some]
            split
            · exact .one ⟨rfl, nofun⟩
            · exact .nil
        | _ => exact .nil
  · rename_i a A he
    have ⟨z1, z2, hk, h1, h2⟩ := two hr (show _ = [a, A] by rw [he]; rfl)
    refine goals_right hm fun gs hg => ?_
    rw [hk]
    have ⟨h3, _⟩ := unapply_core (ys := []) (ts := []) hy trivial
    rw [he] at hg
    unfold other at hg
    dsimp only at hg
    split at hg
    · rename_i a' T' ts hs
      cases mem_if hg
      rw [hs] at h3
      have ⟨y1, y2, hk', h4, h5⟩ := two h3.2 (show _ = [a', T'] by rw [h3.1]; rfl)
      rw [hk']
      exact hz ⟨h1, h2⟩ ⟨h4, h5⟩
    · cases hg
  · rename_i h3 h4 h1 h0 h2
    refine goals_right hm fun gs hg => ?_
    unfold other at hg
    split at hg
    · rename_i f u f' u' he
      cases mem_if hg
      have ⟨x1, x2, hk, h5, h6⟩ := two hr (show _ = [f, u] by rw [he]; rfl)
      have ⟨y1, y2, hk', h7, h8⟩ := two hy.2 (show _ = [f', u'] by rw [hy.1]; rfl)
      rw [hk, hk']
      exact hz ⟨h5, h6⟩ ⟨h7, h8⟩
    · rename_i he; exact (h4 _ _ he).elim
    · rename_i a f he
      have ⟨z, hz, _⟩ := one hr (show _ = [a] by rw [he]; rfl)
      exact (h1 _ _ _ he hz).elim
    · rename_i a he
      have ⟨z, hz, _⟩ := one hr (show _ = [a] by rw [he]; rfl)
      exact (h0 _ _ he hz).elim
    · rename_i z T? v b he
      have ⟨z1, z2, hz, _⟩ := two hr (show _ = [letRhsExpr T? v, b] by rw [he]; rfl)
      exact (h2 _ _ _ _ _ _ he hz).elim
    · rename_i he; exact (h3 _ he).elim
    · cases hg

theorem exprPlaced_right (hx : TextIs T x e) (hy : CoreIs C y t) (hm : MarksAre T m c.scope) :
    WaysAre T C (exprPlaced G c e t x y m) ((ways G c e t).map (·.map .expr)) := by
  unfold exprPlaced ways
  simp only [List.map_append]
  refine .append (.append (.append (.append ?_ ?_) ?_) (otherPlaced_right hx hy hm)) ?_
  · exact goals_right hm fun gs hg => same_fits (Option.mem_toList.mp hg) hx hy
  · have ⟨h1, h2⟩ := callZ_right (G := G) (c := c) hx hy
    rw [← h1]
    cases hc : callZ G c x y with
    | none => exact .nil
    | some w => exact .one (place_right hm (h2 w hc))
  · cases hs : selfCall G c e t with
    | none => exact .nil
    | some gs => cases selfCall_nil hs; exact .one ⟨rfl, nofun⟩
  · refine goals_right hm fun gs hg => ?_
    obtain ⟨rfl, hr⟩ := hy
    unfold inner at hg
    split at hg <;> first
      | (cases hg; done)
      | (rename_i he
         cases List.mem_singleton.mp hg
         have ⟨z, zs, hk, hz⟩ := first hr (congrArg ETm.kids he)
         rw [hk]; exact ⟨rfl, hx, hz, trivial⟩)

/-! ### Bodies -/

/-- How many entries a branch of a recursion has in front of the parameters, beside the `match`ed name. -/
def recNames : SurfacePat → Nat
  | .pSucc _ => 2
  | .pCons _ _ => 3
  | _ => 0

/-- The places of what `recursion` compares, under `k` parameters to come. -/
def recZ (k : Nat) (e : SurfaceExpr) (xs : List Text) (ys : List Core) : List (Nat × Text × Core) :=
  match e, ys with
  | .matchExpr _ m? [b, b'], [C, z, s, n] =>
      ((if m?.isSome then [k + 1] else []) ++ [0, k + 1 + recNames b.1, k + 1 + recNames b'.1]).zip
        (xs.zip ((if m?.isSome then [underY k C] else []) ++ [n, underY k z, underY k s]))
  | _, _ => []

/-- `bodyWays`, with the numbers. -/
def bodyPlaced (a : At) (e : SurfaceExpr) (t : ETm) (x : Text) (y : Core) (m : List Mark) (left : List Text) : List (List Placed) :=
  ((recursion a e t).toList.map (place m · (recZ a.left.length e x.kids y.kids))) ++
  (match a.left, left, e, t, x.kids, y.kids with
   | p :: ps, xp :: left, e, .lam _ A' t, _, [yA, yb] =>
       let a' := { a with c := a.c.bind p.name, done := a.done ++ [(p.mode, a.c.vars)], left := ps }
       [place m [(a.c, p.ty, A')] [(0, xp, yA)] ++
         [{ ask := .body a' e t, text := x, core := yb, scope := marks m 1 a'.c.scope, left := left }]]
   | [], _, .letIn z T? e b, t, [xv, xb], ys =>
       (match t, ys with
        | .binOp .app (.binOp .ann (.lam _ A' b') (.pi _ n _ _)) e', [_, _] =>
            let a' := { a with c := a.c.bind z, vals := (a.c.vars, e') :: a.vals }
            if letOk (SurfaceExpr.letIn z T? e b).size n then
              let zs := sameZ (.letIn z T? e b) x.kids ys
              [place m (opt a.c T? A' ++ [(a.c, e, e')]) zs ++
                match zs.getLast? with
                | some (_, _, yb) => [{ ask := .body a' b b', text := xb, core := yb, scope := marks m 1 a'.c.scope }]
                | none => []]
            else []
        | _, _ => []) ++
       (if surfaceVarFree z b then
          [[{ ask := .body { a with c := a.c.add (.val z (letRhsExpr T? e)) } b t, text := xb, core := y,
              scope := ⟨mix (scopeKey m) xv.id, some xv⟩ :: m }]] else [])
   | _, _, _, _, _, _ => []) ++
  (if a.left.isEmpty then [place m [(a.c, e, t)] [(0, x, y)]] else []) ++
  (match t, y.kids with
   | .unOp .el t, y :: _ | .unOp .lift t, y :: _ | .binOp .ann t _, y :: _ =>
       [[{ ask := .body a e t, text := x, core := y, scope := m, left := left }]]
   | _, _ => [])

theorem underY_kids {n : Nat} {y a b : Core} (h : y.kids = [a, b]) : underY (n + 1) y = underY n b := by
  cases y; cases h; rfl

theorem under_right {ty : Bool} : ∀ {n : Nat} {t t' : ETm} {y : Core}, under ty n t = some t' → CoreIs C y t → CoreIs C (underY n y) t'
  | 0, _, _, y, h, hy => by cases h; cases y; exact hy
  | n + 1, .pi _ _ A t, t', y, h, ⟨h', hr⟩ => by
      have ⟨y1, y2, hk, h1, h2⟩ := two hr (show _ = [A, t] by rw [h']; rfl)
      rw [underY_kids hk]
      unfold under at h
      split at h
      · exact under_right h h2
      · cases h
  | n + 1, .lam _ A t, t', y, h, ⟨h', hr⟩ => by
      have ⟨y1, y2, hk, h1, h2⟩ := two hr (show _ = [A, t] by rw [h']; rfl)
      rw [underY_kids hk]
      unfold under at h
      split at h
      · cases h
      · exact under_right h h2

def Entry.hasText : Entry → Bool | .val .. => true | _ => false

theorem news_append {s : List Entry} : ∀ {es : List Entry}, (∀ k ∈ es, k.hasText = false) → News s es.length (es ++ s)
  | [], _ => rfl
  | k :: es, h => by
      have ih := news_append (s := s) (es := es) fun k hk => h k (List.mem_cons_of_mem _ hk)
      cases k with
      | val x e => cases h _ (List.mem_cons_self ..)
      | _ => exact ih

theorem tele_plain : ∀ (v : Nat) (ps : List SurfaceParam), (tele v ps).length = ps.length ∧ ∀ k ∈ tele v ps, k.hasText = false
  | _, [] => ⟨rfl, nofun⟩
  | v, p :: ps => by
      have ⟨h1, h2⟩ := tele_plain (v + 1) ps
      unfold tele
      refine ⟨by rw [List.length_append, h1]; rfl, fun k hk => ?_⟩
      rcases List.mem_append.mp hk with hk | hk
      · exact h2 k hk
      · cases List.mem_singleton.mp hk; rfl

theorem branch_eq {c : Ctx} {ps n k t v es b b' g} (h : branch c ps n k t v es b b' = some g) (he : ∀ k ∈ es, k.hasText = false) :
    News c.scope (ps.length + 1 + es.length) g.1.scope ∧ g.2.1 = b ∧ under false ps.length b' = some g.2.2 := by
  have ⟨b₁, h1, h2⟩ := Option.map_eq_some_iff.mp h
  subst h2
  refine ⟨?_, rfl, h1⟩
  have ⟨h3, h4⟩ := tele_plain (c.vars + k) ps
  have := news_append (s := c.scope) (es := es ++ .con n t v :: tele (c.vars + k) ps) fun k hk => by
    rcases List.mem_append.mp hk with hk | hk
    · exact he k hk
    · exact match List.mem_cons.mp hk with
        | .inl e => e ▸ rfl
        | .inr hk => h4 k hk
  simp only [List.length_append, List.length_cons, h3, List.append_assoc, List.cons_append] at this
  rw [show ps.length + 1 + es.length = es.length + (ps.length + 1) by omega]
  simpa only [List.append_assoc, List.cons_append] using this

theorem recursion_fits {a : At} {gs} (h : recursion a e t = some gs) (hx : TextIs T x e) (hy : CoreIs C y t) :
    Fits T C a.c.scope gs (recZ a.left.length e x.kids y.kids) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have ⟨h5, h6⟩ := h2.kids
  have ⟨h7, h8⟩ := h4.kids
  rw [h1] at h5
  rw [h3] at h7
  unfold recursion at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨l, _, h⟩ := h
    split at h
    · cases h
    · split at h <;> first
      | (cases h; done)
      | (split at h
         · cases h
         · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
           obtain ⟨ms, hm, z, hz, s, hs, h⟩ := h
           subst h
           have ⟨z1, z2, z3⟩ := branch_eq hz (fun _ h => absurd h List.not_mem_nil)
           have ⟨s1, s2, s3⟩ := branch_eq hs (fun k hk => by
             repeat' first
               | (cases hk; done)
               | (rcases List.mem_cons.mp hk with hk | hk; subst hk; rfl))
           match hk : y.kids, h7, h8 with
           | [yC, yz, ys, yn], h7, h8 =>
           injection h7 with h9 h7; injection h7 with h10 h7; injection h7 with h11 h7; injection h7 with h12 _
           have rz := under_right z3 ⟨h10, h8 _ (.tail _ (.head _))⟩
           have rs := under_right s3 ⟨h11, h8 _ (.tail _ (.tail _ (.head _)))⟩
           have rn := h8 yn (.tail _ (.tail _ (.tail _ (.head _))))
           unfold sufMot at hm
           split at hm
           · cases hm
             refine fits_zip (ns := [0, _, _]) (ys := [yn, _, _]) ⟨rfl, z1, s1, trivial⟩ ?_ ?_ h6 ?_
             · rw [h5]; show [_, z.2.1, s.2.1] = _; rw [z2, s2]; rfl
             · show [_, z.2.2, s.2.2] = [_, _, _]; rw [h12, rz.1, rs.1]
             · intro w hw
               rcases List.mem_cons.mp hw with rfl | hw
               · exact rn
               rcases List.mem_cons.mp hw with rfl | hw
               · exact rz.2
               · exact List.mem_singleton.mp hw ▸ rs.2
           · have ⟨C', hC, h⟩ := Option.map_eq_some_iff.mp hm
             subst h
             have rC := under_right hC ⟨h9, h8 _ (.head _)⟩
             refine fits_zip (ns := [_, 0, _, _]) (ys := [_, yn, _, _]) ⟨?_, rfl, z1, s1, trivial⟩ ?_ ?_ h6 ?_
             · have ⟨h3, h4⟩ := tele_plain (a.c.vars + 1) a.left
               rw [← h3]
               exact news_append (s := a.c.scope) (es := .var _ _ :: tele (a.c.vars + 1) a.left) fun k hk =>
                 match List.mem_cons.mp hk with
                 | .inl e => e ▸ rfl
                 | .inr hk => h4 k hk
             · rw [h5]; show [_, _, z.2.1, s.2.1] = _; rw [z2, s2]; rfl
             · show [_, _, z.2.2, s.2.2] = [_, _, _, _]; rw [h12, rz.1, rs.1, rC.1]
             · intro w hw
               rcases List.mem_cons.mp hw with rfl | hw
               · exact rC.2
               rcases List.mem_cons.mp hw with rfl | hw
               · exact rn
               rcases List.mem_cons.mp hw with rfl | hw
               · exact rz.2
               · exact List.mem_singleton.mp hw ▸ rs.2)
  · cases h

/-- The questions of one way of a body. -/
def bodyAsks (w : List Goal × Option (At × SurfaceExpr × ETm)) : List Ask :=
  w.1.map .expr ++ w.2.toList.map fun b => .body b.1 b.2.1 b.2.2

theorem place_and {gs : List Goal} {zs} (hm : MarksAre T m c.scope) (h : Fits T C c.scope gs zs) {p : Placed} (hp : p.Right T C) :
    (place m gs zs ++ [p]).map (·.ask) = gs.map .expr ++ [p.ask] ∧ ∀ q ∈ place m gs zs ++ [p], q.Right T C := by
  have ⟨h1, h2⟩ := place_right hm h
  refine ⟨by rw [List.map_append, h1]; rfl, fun q hq => ?_⟩
  exact (List.mem_append.mp hq).elim (h2 q) fun h => List.mem_singleton.mp h ▸ hp

/-- `place_right` for all but the last goal, and the place of that one. -/
theorem place_init {s : List Entry} (hm : MarksAre T m s) {g : Goal} : ∀ {gs : List Goal} {zs}, Fits T C s (gs ++ [g]) zs →
    ((place m gs zs).map (·.ask) = gs.map .expr ∧ ∀ p ∈ place m gs zs, p.Right T C) ∧
      ∃ n x y, zs.getLast? = some (n, x, y) ∧ News s n g.1.scope ∧ TextIs T x g.2.1 ∧ CoreIs C y g.2.2
  | [], [z], ⟨h1, h2, h3, _⟩ => ⟨⟨rfl, nofun⟩, _, _, _, rfl, h1, h2, h3⟩
  | [], _ :: _ :: _, ⟨_, _, _, h⟩ => h.elim
  | [_], [_], ⟨_, _, _, h⟩ => h.elim
  | _ :: _ :: _, [_], ⟨_, _, _, h⟩ => h.elim
  | g' :: gs, (n, x, y) :: z :: zs, ⟨h1, h2, h3, h4⟩ => by
      have ⟨⟨h5, h6⟩, h7⟩ := place_init hm h4
      refine ⟨⟨congrArg _ h5, fun p hp => ?_⟩, by rw [List.getLast?_cons_cons]; exact h7⟩
      exact match List.mem_cons.mp hp with
        | .inl e => e ▸ ⟨h2, h3, marks_right hm h1⟩
        | .inr hp => h6 p hp

theorem bodyPlaced_right {a : At} {left : List Text} (hx : TextIs T x e) (hy : CoreIs C y t) (hm : MarksAre T m a.c.scope)
    (hl : TextsAre T left (a.left.map (·.ty))) :
    WaysAre T C (bodyPlaced a e t x y m left) ((bodyWays a e t).map bodyAsks) := by
  unfold bodyPlaced bodyWays
  simp only [List.map_append]
  refine .append (.append (.append ?_ ?_) ?_) ?_
  · rw [List.map_map]
    have : ((recursion a e t).toList.map (bodyAsks ∘ (·, none))) = (recursion a e t).toList.map (·.map .expr) :=
      List.map_congr_left fun gs _ => List.append_nil _
    rw [this]
    exact goals_right hm fun gs hg => recursion_fits (Option.mem_toList.mp hg) hx hy
  · obtain ⟨c, done, vals, ps⟩ := a
    dsimp only at *
    cases ps with
    | cons p ps =>
        cases t <;> try (cases left <;> exact .nil)
        rename_i n A' t
        cases left with
        | nil => exact hl.elim
        | cons xp left =>
            have ⟨yA, yb, hk, h1, h2⟩ := two hy.2 (show _ = [A', t] by rw [hy.1]; rfl)
            rw [hk]
            exact .one (place_and hm (gs := [(c, p.ty, A')]) (zs := [(0, xp, yA)]) ⟨rfl, hl.1, h1, trivial⟩
              ⟨hx, h2, marks_right (s := c.scope) (n := 1) hm rfl, hl.2⟩)
    | nil =>
        cases e <;> try exact .nil
        rename_i z T? v b
        have ⟨xv, xb, hk, h1, h2⟩ := two hx.2 (show _ = [letRhsExpr T? v, b] by rw [hx.1]; rfl)
        rw [hk]
        dsimp only
        rw [List.map_append]
        refine .append ?_ ?_
        · split
          · rename_i f' A' b' p' n A₁ B₁ e' _ _ _
            split
            · rename_i hn
              have hs : same c (.letIn z T? v b) (.binOp .app (.binOp .ann (.lam f' A' b') (.pi p' n A₁ B₁)) e') =
                  some (opt c T? A' ++ [(c, v, e'), (c.bind z, b, b')]) := by
                unfold same; exact ite_eq_left hn
              have hf := same_fits (T := T) (C := C) hs hx hy
              rw [hk] at hf
              have hf : Fits T C c.scope ((opt c T? A' ++ [(c, v, e')]) ++ [(c.bind z, b, b')])
                  (sameZ (.letIn z T? v b) [xv, xb] y.kids) := by
                rw [List.append_assoc]; exact hf
              have ⟨⟨h3, h4⟩, _, xb', yb, h5, _, _, h6⟩ := place_init hm hf
              rw [h5]
              show WaysAre T C _ (List.map bodyAsks (if _ then _ else _))
              rw [ite_eq_left hn]
              refine .one ⟨by rw [List.map_append, h3]; rfl, fun p hp => (List.mem_append.mp hp).elim (h4 p) fun hp => ?_⟩
              exact List.mem_singleton.mp hp ▸ ⟨h2, h6, marks_right (s := c.scope) (n := 1) hm rfl, trivial⟩
            · rename_i hn
              show WaysAre T C _ (List.map bodyAsks (if _ then _ else _))
              rw [ite_eq_right hn]
              exact .nil
          · rename_i hn
            split
            · rename_i f' A' b' p' n A₁ B₁ e'
              have ⟨y1, y2, hk', _⟩ := two hy.2 (show _ = [.binOp .ann (.lam f' A' b') (.pi p' n A₁ B₁), e'] by rw [hy.1]; rfl)
              exact (hn _ _ _ _ _ _ _ _ _ _ rfl hk').elim
            · exact .nil
        · split
          · exact .one ⟨rfl, fun p hp => List.mem_singleton.mp hp ▸ ⟨h2, hy, ⟨⟨_, rfl, h1⟩, hm⟩, trivial⟩⟩
          · exact .nil
  · split
    · exact .one (place_right hm (gs := [_]) (zs := [_]) ⟨rfl, hx, hy, trivial⟩)
    · exact .nil
  · have strip : ∀ {u us}, t.kids = u :: us → ∃ z zs, y.kids = z :: zs ∧ CoreIs C z u := fun h =>
      first hy.2 (show _ = _ by rw [hy.1]; exact h)
    cases t with
    | unOp o u | binOp o u v =>
        cases o <;> first
          | exact .nil
          | (obtain ⟨z, zs, hk, hz⟩ := strip rfl
             rw [hk]
             exact .one ⟨rfl, fun p hp => List.mem_singleton.mp hp ▸ ⟨hx, hz, hm, hl⟩⟩)
    | _ => exact .nil

/-! ### Questions -/

/-- `Ask.ways`, with the numbers. -/
def Placed.ways (G : Globals) (p : Placed) : List (List Placed) :=
  match p.ask with
  | .expr (c, e, t) => exprPlaced G c e t p.text p.core p.scope
  | .body a e t => bodyPlaced a e t p.text p.core p.scope p.left

/-- **A question with right numbers leads to the questions that `Ask.ways` says, with right numbers.** -/
theorem Placed.ways_right (G : Globals) {p : Placed} (h : p.Right T C) : WaysAre T C (p.ways G) (p.ask.ways G) := by
  obtain ⟨q, x, y, m, left⟩ := p
  match q, h with
  | .expr (c, e, t), ⟨h1, h2, h3⟩ => exact exprPlaced_right h1 h2 h3
  | .body a e t, ⟨h1, h2, h3, h4⟩ => exact bodyPlaced_right h1 h2 h3 h4

end Numbered
end Feijoa.Frontend.Surface

import Feijoa.Frontend.Surface.Validate.Size

/-!
# Numbers for the parts of core and of the text (`Feijoa.Frontend.Surface.Validate.Part`)

The matcher is memoized and has to find its answers again (`Validate/Check.lean`). Reading a whole question each
time would make nested text slow, so every part of the text and of core gets a number once, before the search
(`number`). `number_right` proves that two parts with the same number are the same text or core.
-/

namespace Feijoa.Frontend.Surface

/-- A part of a term with its number and its own parts. -/
inductive Part (α : Type) where
  | mk (val : α) (id : Nat) (kids : List (Part α))

namespace Part
variable {α : Type}

def val : Part α → α | .mk a _ _ => a
def id : Part α → Nat | .mk _ i _ => i
def kids : Part α → List (Part α) | .mk _ _ ks => ks

end Part

variable {α : Type}

/-- Number a list of terms one after another, by `f`. The last argument is the next free number. -/
def numberAll (f : α → Nat → Part α × Nat) : List α → Nat → List (Part α) × Nat
  | [], i => ([], i)
  | a :: as, i =>
      let (p, i) := f a i
      let (ps, i) := numberAll f as i
      (p :: ps, i)

/-- `a` with a number for each of its parts, as `kids` lists them, from the last argument on. It also returns the next
    free number. The first argument bounds the depth. -/
def number (kids : α → List α) : Nat → α → Nat → Part α × Nat
  | 0, a, i => (.mk a i [], i + 1)
  | n + 1, a, i =>
      let (ks, j) := numberAll (number kids n) (kids a) (i + 1)
      (.mk a i ks, j)

/-! ## Equal numbers mean equal terms

The proofs read the numbers as places in an array of terms. -/

/-- The numbers in `p` are places in `s`, and its parts are the ones that `kids` lists. -/
inductive Part.Right (kids : α → List α) (s : Array α) : Part α → Prop where
  | mk {a : α} {i : Nat} {ks : List (Part α)} : s[i]? = some a → ks.map Part.val = kids a →
      (∀ k ∈ ks, k.Right kids s) → Part.Right kids s (.mk a i ks)

theorem Part.Right.same {kids : α → List α} {s : Array α} {p q : Part α} (hp : p.Right kids s) (hq : q.Right kids s)
    (h : p.id = q.id) : p.val = q.val := by
  cases hp with | mk h1 _ _ => cases hq with | mk h2 _ _ =>
  cases h
  exact Option.some.inj (h1.symm.trans h2)

theorem Part.Right.kids {kids : α → List α} {s : Array α} {p : Part α} (h : p.Right kids s) :
    p.kids.map Part.val = kids p.val ∧ ∀ k ∈ p.kids, k.Right kids s := by
  cases h with | mk _ h1 h2 => exact ⟨h1, h2⟩

/-- `t` begins with `s`. -/
def Begins (s t : Array α) : Prop := ∀ (i : Nat) (a : α), s[i]? = some a → t[i]? = some a

theorem Begins.trans {s t u : Array α} (h : Begins s t) (h' : Begins t u) : Begins s u := fun i a hi => h' i a (h i a hi)

theorem Part.Right.mono {kids : α → List α} {s t : Array α} (h : Begins s t) {p : Part α} (hp : p.Right kids s) :
    p.Right kids t := by
  induction hp with | mk h1 h2 _ ih => exact .mk (h _ _ h1) h2 ih

theorem begins_push (s : Array α) (a : α) : Begins s (s.push a) := fun i b h => by
  have ⟨hi, h⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Array.getElem?_push_lt hi, h]

theorem numberAll_right {kids : α → List α} {f : α → Nat → Part α × Nat} : ∀ {as : List α} (s : Array α),
    (∀ a ∈ as, ∀ s : Array α, ∃ t, (f a s.size).1.val = a ∧ (f a s.size).1.Right kids t ∧ Begins s t ∧ t.size = (f a s.size).2) →
    ∃ t, (numberAll f as s.size).1.map Part.val = as ∧ (∀ p ∈ (numberAll f as s.size).1, p.Right kids t) ∧
      Begins s t ∧ t.size = (numberAll f as s.size).2
  | [], s, _ => ⟨s, rfl, nofun, fun _ _ h => h, rfl⟩
  | a :: as, s, h => by
      have ⟨t, h1, h2, h3, h4⟩ := h a (List.mem_cons_self ..) s
      have ⟨u, h5, h6, h7, h8⟩ := numberAll_right t fun a ha => h a (List.mem_cons_of_mem _ ha)
      rw [h4] at h5 h6 h8
      unfold numberAll
      refine ⟨u, by dsimp only [List.map]; rw [h1, h5], fun p hp => ?_, h3.trans h7, h8⟩
      exact match List.mem_cons.mp hp with
        | .inl e => e ▸ h2.mono h7
        | .inr hp => h6 p hp

/-- Each part of the numbered term has a place of its own in an array, where the part stands. -/
theorem number_right {kids : α → List α} {size : α → Nat} (hk : ∀ a, ∀ b ∈ kids a, size b < size a) :
    ∀ {n : Nat} {a : α} (s : Array α), size a ≤ n → ∃ t,
      (number kids n a s.size).1.val = a ∧ (number kids n a s.size).1.Right kids t ∧ Begins s t ∧
        t.size = (number kids n a s.size).2
  | 0, a, s, h => by
      refine ⟨s.push a, rfl, .mk ?_ ?_ nofun, begins_push s a, Array.size_push ..⟩
      · exact Array.getElem?_push_size
      · match hl : kids a with
        | [] => rfl
        | b :: _ => exact absurd (hk a b (hl ▸ List.mem_cons_self ..)) (by omega)
  | n + 1, a, s, h => by
      have ⟨t, h1, h2, h3, h4⟩ := numberAll_right (kids := kids) (f := number kids n) (as := kids a) (s.push a)
        fun b hb s => number_right hk s (by have := hk a b hb; omega)
      rw [Array.size_push] at h1 h2 h4
      exact ⟨t, rfl, .mk (h3 _ _ Array.getElem?_push_size) h1 h2, (begins_push s a).trans h3, h4⟩

/-! ## The parts of core and of the text -/

/-- The parts of a term of core. -/
def ETm.kids : ETm → List ETm
  | .leaf _ | .lvar _ | .loop _ => []
  | .unOp _ a | .plam _ a | .papp a _ | .idIn _ a => [a]
  | .binOp _ a b | .squash a b _ | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b | .quot a _ _ b
  | .cQuot a _ _ b | .lam _ a b | .split _ a _ b | .coe _ a _ _ b | .coeTrunc _ a _ _ b | .emptyRec _ a b => [a, b]
  | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .quotEq a b c _ | .glueP a b c _ | .glue _ a b c
  | .cGlue _ a b c | .unglue _ a b c | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c
  | .coeQuot _ a _ _ b _ _ c => [a, b, c]
  | .quotTrunc a b c d _ _ | .coeId _ a b c _ _ d | .natRec _ a b _ _ c d | .sumRec _ a _ b _ c d
  | .listRec _ a b _ _ _ c d | .s1Rec _ a b _ c d | .truncRec _ a _ b c d => [a, b, c, d]
  | .boolRec _ a d b c => [a, b, c, d]
  | .pushout a b c d e | .cPushout a b c d e | .glueTm _ a b c d e | .idRec _ _ a b c d e | .quotRec _ a _ b c d e
  | .pushoutRec _ a _ b _ c _ _ d e => [a, b, c, d, e]
  | .coePushout _ a b c d e _ _ f => [a, b, c, d, e, f]
  | .emeta _ _ ts => ts

end Feijoa.Frontend.Surface

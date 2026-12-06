import Feijoa.Kernel.Cof
import Feijoa.Frontend.V2.AST
import Feijoa.Frontend.V2.Struct

/-!
# `V2` Factored Elaboration IR & Scoped Cubical Metavariable Store (`Feijoa.Frontend.V2.ElabIR`)

Untrusted total elaboration IR for `Feijoa.Frontend.V2` (ADR-15, `M5.2`):
- Applies PoC 7's `ELeaf`/`EUnOp`/`EBinOp` factoring so shifting, substitution,
  spine instantiation, zonking, occurs checks, variable abstraction, and `SExpr`
  conversion each take ~20–30 lines and compile in `~1–2 s`.
- Implements scoped `(d, Φ, Γ)` metavariables (`MetaEntry`, `ElabState`) and
  **face-monotonicity checking (`faceMonotonic`)** delegating directly to the
  verified mainline cofibration decider `Feijoa.Kernel.entailsDec`.
- Strictly `List Char`-based (`natToChars`, zero `String` / `String.toList`) so
  `checkV2CharModules_sound` stays strictly within `[propext, Quot.sound]` (ADR-05).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

/-! ## 1. Pure `List Char` Number Formatting & Structured `V2` Elaboration Errors -/

/-- Pure `List Char` decimal formatting (avoids `String.toList` `Classical.choice`, ADR-05). -/
def natToCharsAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | _ + 1, 0, acc => if acc.isEmpty then ['0'] else acc
  | fuel + 1, n, acc =>
      let d := Char.ofNat (48 + n % 10)
      let q := n / 10
      if q == 0 then d :: acc else natToCharsAux fuel q (d :: acc)

def natToChars (n : Nat) : List Char :=
  natToCharsAux (n + 1) n []

/-- Fresh depth-indexed motive binder name `_m<depth>` (never `['_']`, avoiding `V1` wildcard lookup). -/
def freshMotiveName (depth : Nat) : Name :=
  '_' :: 'm' :: natToChars depth

/-- Fresh depth-indexed wildcard lambda binder name `_w<depth>` (never `['_']`, avoiding `V1` wildcard lookup). -/
def freshWildName (depth : Nat) : Name :=
  '_' :: 'w' :: natToChars depth

/-- Fresh depth-indexed cofibration `forall`-binder name `_q<depth>` (never `['_']`). -/
def freshCofName (depth : Nat) : Name :=
  '_' :: 'q' :: natToChars depth

/-- Pick the first name `mk k` (`start ≤ k < start + forbidden.length + 1`) not in `forbidden`.
    By pigeonhole (`pickFreshAvoiding_not_mem`), whenever `mk` is injective, the returned name
    is strictly outside `forbidden` (Issues #20, #21, #29). -/
def pickFreshAvoiding (mk : Nat → Name) (forbidden : List Name) (start : Nat := 0) : Name :=
  let rec go : Nat → Nat → Name
    | 0, k => mk k
    | fuel + 1, k =>
        let cand := mk k
        if forbidden.any (fun x => nameEq x cand) then go fuel (k + 1) else cand
  go (forbidden.length + 1) start

private def charDigit : Char → Nat
  | '0' => 0 | '1' => 1 | '2' => 2 | '3' => 3 | '4' => 4
  | '5' => 5 | '6' => 6 | '7' => 7 | '8' => 8 | '9' => 9
  | _ => 0

private def charsToNatAux (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => charsToNatAux (acc * 10 + charDigit c) cs

private theorem charsToNatAux_shift (acc : Nat) (cs : List Char) :
    charsToNatAux acc cs = acc * 10 ^ cs.length + charsToNatAux 0 cs := by
  induction cs generalizing acc with
  | nil => simp [charsToNatAux]
  | cons c cs ih =>
      simp only [charsToNatAux, Nat.zero_mul, Nat.zero_add, List.length_cons]
      rw [ih (acc * 10 + charDigit c), ih (charDigit c)]
      rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ cs.length)]
      omega

private theorem charDigit_ofNat {d : Nat} (hd : d < 10) :
    charDigit (Char.ofNat (48 + d)) = d := by
  match d, hd with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl

private theorem charsToNatAux_natToCharsAux :
    ∀ (fuel n : Nat) (acc : List Char),
      n > 0 → n < fuel →
      charsToNatAux 0 (natToCharsAux fuel n acc) = n * 10 ^ acc.length + charsToNatAux 0 acc
  | 0, _, _, _, hlt => by omega
  | fuel + 1, 0, _, hpos, _ => by omega
  | fuel + 1, n + 1, acc, _, hlt => by
      simp only [natToCharsAux]
      have hmod : (n + 1) % 10 < 10 := Nat.mod_lt _ (by omega)
      cases hq : ((n + 1) / 10 == 0) with
      | true =>
          simp only [↓reduceIte, charsToNatAux, Nat.zero_mul, Nat.zero_add]
          rw [charDigit_ofNat hmod, charsToNatAux_shift]
          have hq0 : (n + 1) / 10 = 0 := Nat.eq_of_beq_eq_true hq
          have heq : (n + 1) % 10 = n + 1 := by omega
          rw [heq]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hqPos : (n + 1) / 10 > 0 := by
            have hne : (n + 1) / 10 ≠ 0 := fun h => by rw [h] at hq; cases hq
            omega
          have hqLt : (n + 1) / 10 < fuel := by omega
          rw [charsToNatAux_natToCharsAux fuel ((n + 1) / 10) (Char.ofNat (48 + (n + 1) % 10) :: acc) hqPos hqLt]
          simp only [List.length_cons, charsToNatAux, Nat.zero_mul, Nat.zero_add]
          rw [charDigit_ofNat hmod, charsToNatAux_shift]
          have hdiv : (n + 1) / 10 * 10 + (n + 1) % 10 = n + 1 := by omega
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm ((n + 1) / 10) (10 ^ acc.length) 10, ← Nat.add_assoc, ← Nat.add_mul, hdiv]

theorem charsToNat_natToChars (n : Nat) : charsToNatAux 0 (natToChars n) = n := by
  cases n with
  | zero => rfl
  | succ k =>
      simp only [natToChars]
      rw [charsToNatAux_natToCharsAux (k + 2) (k + 1) [] (by omega) (by omega)]
      simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, charsToNatAux, Nat.add_zero]

theorem natToChars_injective {m n : Nat} (h : natToChars m = natToChars n) : m = n := by
  have h1 := congrArg (charsToNatAux 0) h
  rw [charsToNat_natToChars, charsToNat_natToChars] at h1
  exact h1

theorem freshCofName_injective {m n : Nat} (h : freshCofName m = freshCofName n) : m = n := by
  unfold freshCofName at h
  injection h with _ h1
  injection h1 with _ h2
  exact natToChars_injective h2

theorem freshWildName_injective {m n : Nat} (h : freshWildName m = freshWildName n) : m = n := by
  unfold freshWildName at h
  injection h with _ h1
  injection h1 with _ h2
  exact natToChars_injective h2

theorem freshMotiveName_injective {m n : Nat} (h : freshMotiveName m = freshMotiveName n) : m = n := by
  unfold freshMotiveName at h
  injection h with _ h1
  injection h1 with _ h2
  exact natToChars_injective h2

theorem freshCofName_ne_wildcard (k : Nat) : freshCofName k ≠ wildcardName := by
  intro h; unfold freshCofName wildcardName at h; injection h with _ h1; cases h1

theorem freshWildName_ne_wildcard (k : Nat) : freshWildName k ≠ wildcardName := by
  intro h; unfold freshWildName wildcardName at h; injection h with _ h1; cases h1

private def eraseOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseOne x ys

private theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {x y : α} :
    ∀ {ys : List α}, y ≠ x → y ∈ ys → y ∈ eraseOne x ys
  | [], _, hy => by cases hy
  | z :: zs, hne, hy => by
      simp only [eraseOne]
      split
      · rename_i hzx
        subst hzx
        rcases List.mem_cons.mp hy with rfl | hrest
        · exact False.elim (hne rfl)
        · exact hrest
      · rcases List.mem_cons.mp hy with rfl | hrest
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem z (mem_eraseOne_of_ne hne hrest)

private theorem length_eraseOne_of_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {ys : List α}, x ∈ ys → (eraseOne x ys).length + 1 = ys.length
  | [], hx => by cases hx
  | z :: zs, hx => by
      simp only [eraseOne]
      split
      · simp
      · rename_i hne
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact False.elim (hne rfl)
        · have ih := length_eraseOne_of_mem hrest
          simp only [List.length_cons]
          omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
      have hxNot : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hsub' : ∀ y ∈ xs, y ∈ eraseOne x ys := by
        intro y hy
        have hne : y ≠ x := fun h => hxNot (h ▸ hy)
        exact mem_eraseOne_of_ne hne (hsub y (List.mem_cons_of_mem x hy))
      have ih := nodup_length_le_of_subset hnd' hsub'
      have hLen := length_eraseOne_of_mem hx
      simp only [List.length_cons]
      omega

private theorem list_all_eq_false_exists {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.all p = false → ∃ x ∈ xs, p x = false
  | [], h => by cases h
  | y :: ys, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with hy | hys
      · exact ⟨y, List.mem_cons_self .., hy⟩
      · obtain ⟨x, hx, hpx⟩ := list_all_eq_false_exists hys
        exact ⟨x, List.mem_cons_of_mem y hx, hpx⟩

private theorem map_range_add_nodup (mk : Nat → Name) (hInj : ∀ a b, mk a = mk b → a = b) :
    ∀ (n start : Nat), ((List.range n).map (fun i => mk (start + i))).Nodup
  | 0, _ => List.nodup_nil
  | n + 1, start => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hmem
        simp only [List.mem_map, List.mem_range, Function.comp_apply] at hmem
        obtain ⟨i, _, hiEq⟩ := hmem
        have := hInj _ _ hiEq
        omega
      · have hEq : (fun x => mk (start + x)) ∘ Nat.succ = (fun i => mk (start + 1 + i)) := by
          funext i; simp only [Function.comp_apply]; congr 1; omega
        rw [hEq]
        exact map_range_add_nodup mk hInj n (start + 1)

private theorem pickFreshAvoiding_go_not_mem (mk : Nat → Name) (forbidden : List Name) :
    ∀ (fuel start : Nat),
      (∃ i, i < fuel ∧ mk (start + i) ∉ forbidden) →
      pickFreshAvoiding.go mk forbidden fuel start ∉ forbidden
  | 0, _, ⟨_, hlt, _⟩ => by omega
  | fuel + 1, start, ⟨i, hlt, hNotMem⟩ => by
      unfold pickFreshAvoiding.go
      dsimp only
      cases hAny : forbidden.any (fun x => nameEq x (mk start)) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro hMem
          have hTrue : forbidden.any (fun x => nameEq x (mk start)) = true :=
            List.any_eq_true.mpr ⟨mk start, hMem, nameEq_true_iff.mpr rfl⟩
          rw [hTrue] at hAny; cases hAny
      | true =>
          simp only [↓reduceIte]
          cases i with
          | zero =>
              simp only [Nat.add_zero] at hNotMem
              obtain ⟨x, hxMem, hxEq⟩ := List.any_eq_true.mp hAny
              have hxe := nameEq_true_iff.mp hxEq
              exact False.elim (hNotMem (hxe ▸ hxMem))
          | succ j =>
              apply pickFreshAvoiding_go_not_mem mk forbidden fuel (start + 1)
              refine ⟨j, by omega, ?_⟩
              have : start + 1 + j = start + (j + 1) := by omega
              rw [this]
              exact hNotMem

/-- Pigeonhole freshness guarantee (strictly `[propext, Quot.sound]`): for any injective candidate
    generator `mk`, `pickFreshAvoiding mk forbidden start` is strictly outside `forbidden`. -/
theorem pickFreshAvoiding_not_mem (mk : Nat → Name) (hInj : ∀ a b, mk a = mk b → a = b)
    (forbidden : List Name) (start : Nat) :
    pickFreshAvoiding mk forbidden start ∉ forbidden := by
  unfold pickFreshAvoiding
  apply pickFreshAvoiding_go_not_mem mk forbidden (forbidden.length + 1) start
  cases hAll : (List.range (forbidden.length + 1)).all
      (fun i => forbidden.any (fun y => nameEq y (mk (start + i)))) with
  | false =>
      obtain ⟨i, hiMem, hiFalse⟩ := list_all_eq_false_exists hAll
      have hiLt : i < forbidden.length + 1 := List.mem_range.mp hiMem
      refine ⟨i, hiLt, fun hMem => ?_⟩
      have ht : forbidden.any (fun y => nameEq y (mk (start + i))) = true :=
        List.any_eq_true.mpr ⟨mk (start + i), hMem, nameEq_true_iff.mpr rfl⟩
      rw [ht] at hiFalse; cases hiFalse
  | true =>
      exfalso
      have hSub : ∀ x ∈ (List.range (forbidden.length + 1)).map (fun i => mk (start + i)), x ∈ forbidden := by
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨i, hiLt, rfl⟩ := hx
        have hiAny : forbidden.any (fun y => nameEq y (mk (start + i))) = true :=
          List.all_eq_true.mp hAll i (List.mem_range.mpr hiLt)
        obtain ⟨y, hyMem, hyEq⟩ := List.any_eq_true.mp hiAny
        exact nameEq_true_iff.mp hyEq ▸ hyMem
      have hNd := map_range_add_nodup mk hInj (forbidden.length + 1) start
      have hLe := nodup_length_le_of_subset hNd hSub
      simp only [List.length_map, List.length_range] at hLe
      omega

private theorem pickFreshAvoiding_go_ne_wildcard (mk : Nat → Name) (hNe : ∀ k, mk k ≠ wildcardName)
    (forbidden : List Name) :
    ∀ (fuel start : Nat), pickFreshAvoiding.go mk forbidden fuel start ≠ wildcardName
  | 0, start => hNe start
  | fuel + 1, start => by
      unfold pickFreshAvoiding.go
      dsimp only
      cases forbidden.any (fun x => nameEq x (mk start)) with
      | true =>
          simp only [↓reduceIte]
          exact pickFreshAvoiding_go_ne_wildcard mk hNe forbidden fuel (start + 1)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hNe start

theorem pickFreshAvoiding_ne_wildcard (mk : Nat → Name) (hNe : ∀ k, mk k ≠ wildcardName)
    (forbidden : List Name) (start : Nat) :
    pickFreshAvoiding mk forbidden start ≠ wildcardName :=
  pickFreshAvoiding_go_ne_wildcard mk hNe forbidden (forbidden.length + 1) start

/-- Specific cause when a structurally recursive self-call is rejected (issue #35). -/
inductive NonStructuralReason where
  | notPredecessor
  | notAtBodyRoot
  | patternShadowsParam (pat : Name)
  | implicitScrutinee (scrut : Name)
  | scrutineeInMotive (scrut : Name)
  | outerLetUsesScrutinee (scrut : Name)
  | outerLetShadows (name : Name)
  | binderShadowedInCall (name : Name)
  | invalidParamNames
  /-- The declaration's own name, used other than as a structural self-call, is also exported
      by the import `imp` (issue #230). -/
  | ownNameIsImported (imp : ModName)
  deriving DecidableEq, Repr

/-- Structured error kinds for type-directed `V2` elaboration (rendered in `CLI/Diagnostics.lean`). -/
inductive V2ElabErr where
  | outOfFuel (mod : ModName) (decl : Name) (span : Span)
  | unsolvedHole (mod : ModName) (decl : Name) (span : Span) (hole : Name)
  | unsolvedMeta (mod : ModName) (decl : Name) (span : Span) (metaId : Nat)
  | unsolvedLvlMeta (mod : ModName) (decl : Name) (span : Span) (lvlId : Nat)
  | unknownLevelVar (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | duplicateLevelParam (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | levelArityMismatch (mod : ModName) (decl : Name) (span : Span) (name : Name) (expected found : Nat)
  | metaScopeEscape (mod : ModName) (decl : Name) (span : Span) (metaId : Nat)
  | metaFaceEscape (mod : ModName) (decl : Name) (span : Span) (metaId : Nat)
  | nameCapture (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | tacticInTransparentDef (mod : ModName) (decl : Name) (span : Span)
  | unknownName (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | unknownQualName (mod : ModName) (decl : Name) (span : Span) (qmod : ModName) (name : Name)
  | unknownImportName (mod : ModName) (span : Span) (qmod : ModName) (name : Name)
  | ambiguousName (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | unknownDim (mod : ModName) (decl : Name) (span : Span) (dim : Name)
  | expectedPi (mod : ModName) (decl : Name) (span : Span)
  | expectedSigma (mod : ModName) (decl : Name) (span : Span)
  | expectedPath (mod : ModName) (decl : Name) (span : Span)
  | expectedSum (mod : ModName) (decl : Name) (span : Span)
  | expectedList (mod : ModName) (decl : Name) (span : Span)
  | expectedSusp (mod : ModName) (decl : Name) (span : Span)
  | expectedTrunc (mod : ModName) (decl : Name) (span : Span)
  | expectedId (mod : ModName) (decl : Name) (span : Span)
  | expectedQuot (mod : ModName) (decl : Name) (span : Span)
  | expectedPushout (mod : ModName) (decl : Name) (span : Span)
  | expectedStruct (mod : ModName) (decl : Name) (span : Span)
  | unknownField (mod : ModName) (decl : Name) (span : Span) (structName field : Name)
  | ambiguousField (mod : ModName) (decl : Name) (span : Span) (structName field : Name)
  | expectedType (mod : ModName) (decl : Name) (span : Span)
  | expectedUniverse (mod : ModName) (decl : Name) (span : Span)
  | cannotInfer (mod : ModName) (decl : Name) (span : Span)
  | badMatch (mod : ModName) (decl : Name) (span : Span)
  | nonStructuralRec (mod : ModName) (decl : Name) (span : Span)
      (reason : NonStructuralReason := .notPredecessor)
  /-- A recursive branch uses the matched variable `scrut`, which there stands for the branch's
      constructor form, but a pattern binder is `_` or repeated, so that form cannot be named
      (issue #38, PR #40 review). -/
  | scrutNeedsNamedBinders (mod : ModName) (decl : Name) (span : Span) (scrut : Name)
  | tacticFailed (mod : ModName) (decl : Name) (span : Span) (tactic : Name) (goalTy? : Option SExpr := none)
  | rewriteMotiveIllTyped (mod : ModName) (decl : Name) (span : Span)
  deriving Repr

/-! ## 2. Dimensions, Cofibrations & `faceMonotonic` (`Feijoa.Kernel.entailsDec`) -/

/-- Unscoped elaboration dimension term (index `0` = innermost dimension binder). -/
inductive EDim where
  | zero
  | one
  | var (idx : Nat)
  deriving DecidableEq, Repr

/-- Unscoped elaboration cofibration. -/
inductive ECof where
  | eq (r s : EDim)
  | or (a b : ECof)
  | and (a b : ECof)
  | all (a : ECof)
  deriving DecidableEq, Repr

def EDim.shift (r : EDim) (c : Nat) (k : Nat := 1) : EDim :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i => .var (if i >= c then i + k else i)

def EDim.dsubst1 (r : EDim) (c : Nat) (val : EDim) : EDim :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i =>
      if i == c then val
      else if i > c then .var (i - 1)
      else .var i

def EDim.applySpine (r : EDim) (σ : List EDim) : EDim :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i => σ.getD i .zero

def EDim.toCore (r : EDim) (d : Nat) : Option (Dim d) :=
  match r with
  | .zero => some .zero
  | .one => some .one
  | .var i => if h : i < d then some (.var ⟨i, h⟩) else none

def ECof.dshift (φ : ECof) (c : Nat) (k : Nat := 1) : ECof :=
  match φ with
  | .eq r s => .eq (r.shift c k) (s.shift c k)
  | .or a b => .or (a.dshift c k) (b.dshift c k)
  | .and a b => .and (a.dshift c k) (b.dshift c k)
  | .all a => .all (a.dshift (c + 1) k)

def ECof.dsubst1 (φ : ECof) (c : Nat) (r : EDim) : ECof :=
  match φ with
  | .eq a b => .eq (a.dsubst1 c r) (b.dsubst1 c r)
  | .or a b => .or (a.dsubst1 c r) (b.dsubst1 c r)
  | .and a b => .and (a.dsubst1 c r) (b.dsubst1 c r)
  | .all a => .all (a.dsubst1 (c + 1) (r.shift 0 1))

def ECof.applySpine (φ : ECof) (σ : List EDim) : ECof :=
  match φ with
  | .eq r s => .eq (r.applySpine σ) (s.applySpine σ)
  | .or a b => .or (a.applySpine σ) (b.applySpine σ)
  | .and a b => .and (a.applySpine σ) (b.applySpine σ)
  | .all a => .all (a.applySpine (.var 0 :: σ.map (·.shift 0 1)))

def ECof.toCore (φ : ECof) (d : Nat) : Option (Cof d) :=
  match φ with
  | .eq r s => do return .ceq (← r.toCore d) (← s.toCore d)
  | .or a b => do return .cor (← a.toCore d) (← b.toCore d)
  | .and a b => do return .cand (← a.toCore d) (← b.toCore d)
  | .all a => do return .call (← a.toCore (d + 1))

/-- **Face-strength monotonicity check via verified `Feijoa.Kernel.entailsDec`:**
    returns `true` iff every face assumption `ψ ∈ Φcur` is already entailed by `?m`'s
    creation face `Φm` transported along dimension spine `σd`. If `false`, `?m` MUST stay frozen. -/
def faceMonotonic (dCur : Nat) (Φm : List ECof) (σd : List EDim) (Φcur : List ECof) : Bool :=
  let ΦmLifted := Φm.map (·.applySpine σd)
  match ΦmLifted.mapM (fun c => c.toCore dCur), Φcur.mapM (fun c => c.toCore dCur) with
  | some coreΦm, some coreΦcur =>
      coreΦcur.all (fun ψ => entailsDec dCur coreΦm ψ)
  | _, _ => false

/-! ## 2b. Universe Level Expressions & Metavariables (`ELvl`) -/

/-- Elaboration-time universe level expression with declaration parameters and level metas. -/
inductive ELvl where
  | zero
  | succ (l : ELvl)
  | lmax (a b : ELvl)
  | lparam (name : Name)
  | lmeta (id : Nat)
  deriving DecidableEq, Repr

namespace ELvl

def ofNat : Nat → ELvl
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

instance (n : Nat) : OfNat ELvl n where
  ofNat := ofNat n

def ofSLvl (mod : ModName) (decl : Name) (sp : Span) (lparams : List Name) :
    SLvl → Except V2ElabErr ELvl
  | .nat n => .ok (ofNat n)
  | .var x =>
      if lparams.any (nameEq · x) then .ok (.lparam x)
      else .error (.unknownLevelVar mod decl sp x)
  | .succ l => do return .succ (← ofSLvl mod decl sp lparams l)
  | .lmax a b => do return .lmax (← ofSLvl mod decl sp lparams a) (← ofSLvl mod decl sp lparams b)

def lsubst (sub : List (Name × ELvl)) : ELvl → ELvl
  | .zero => .zero
  | .succ l => .succ (l.lsubst sub)
  | .lmax a b => .lmax (a.lsubst sub) (b.lsubst sub)
  | .lparam x =>
      match sub.find? (fun p => nameEq p.1 x) with
      | some (_, v) => v
      | none => .lparam x
  | .lmeta id => .lmeta id

def occursMeta (id : Nat) : ELvl → Bool
  | .zero | .lparam _ => false
  | .succ l => l.occursMeta id
  | .lmax a b => a.occursMeta id || b.occursMeta id
  | .lmeta id' => id' == id

def hasAnyMeta : ELvl → Bool
  | .zero | .lparam _ => false
  | .succ l => l.hasAnyMeta
  | .lmax a b => a.hasAnyMeta || b.hasAnyMeta
  | .lmeta _ => true

def peelSucc : ELvl → ELvl × Nat
  | .succ l =>
      let (b, k) := l.peelSucc
      (b, k + 1)
  | l => (l, 0)

def mkLMax : ELvl → ELvl → ELvl
  | .zero, y => y
  | x, .zero => x
  | .succ x, .succ y => .succ (mkLMax x y)
  | x, y =>
      let (xb, xk) := x.peelSucc
      let (yb, yk) := y.peelSucc
      if xb == yb then (if xk >= yk then x else y)
      else .lmax x y

def norm : ELvl → ELvl
  | .zero => .zero
  | .lparam x => .lparam x
  | .lmeta id => .lmeta id
  | .succ l => .succ l.norm
  | .lmax a b => mkLMax a.norm b.norm

/-- Constant strict positive lift offset `k > 0` such that `l ≡ succ^k j` (or `l = m + k, j = m`). -/
def strictDiff? (j l : ELvl) : Option Nat :=
  let (jb, jk) := j.norm.peelSucc
  let (lb, lk) := l.norm.peelSucc
  if jb == lb && jk < lk then some (lk - jk)
  else none

/-- Convert a meta-free `ELvl` into core `Syntax.Lvl` for exact checks via `Lvl.eqDec`/`Lvl.ltDec`. -/
def toCoreLvl? (lparams : List Name) : ELvl → Option Lvl
  | .zero => some .zero
  | .succ l => (l.toCoreLvl? lparams).map .succ
  | .lmax a b => do return .lmax (← a.toCoreLvl? lparams) (← b.toCoreLvl? lparams)
  | .lparam x =>
      let rec idxOf : List Name → Nat → Option Nat
        | [], _ => none
        | y :: ys, i => if nameEq x y then some i else idxOf ys (i + 1)
      (idxOf lparams 0).map .lvar
  | .lmeta _ => none

/-- Convert a meta-free `ELvl` to canonical `SLvl`, rejecting any remaining level meta. -/
def toSLvl (mod : ModName) (decl : Name) (sp : Span) (l : ELvl) : Except V2ElabErr SLvl :=
  let rec go : ELvl → Except V2ElabErr SLvl
    | .zero => .ok (.nat 0)
    | .lparam x => .ok (.var x)
    | .lmeta id => .error (.unsolvedLvlMeta mod decl sp id)
    | .succ inner =>
        match inner.peelSucc with
        | (.zero, k) => .ok (.nat (k + 1))
        | _ => do return .succ (← go inner)
    | .lmax a b => do return .lmax (← go a) (← go b)
  go l.norm

/-- Display-only `ELvl → SLvl` for `--goals` and diagnostics (prints unsolved metas as `?_u<id>`). -/
def toSLvlDisplay (l : ELvl) : SLvl :=
  let rec go : ELvl → SLvl
    | .zero => .nat 0
    | .lparam x => .var x
    | .lmeta id => .var ('?' :: '_' :: 'u' :: natToChars id)
    | .succ inner =>
        match inner.peelSucc with
        | (.zero, k) => .nat (k + 1)
        | _ => .succ (go inner)
    | .lmax a b => .lmax (go a) (go b)
  go l.norm

end ELvl

def checkDistinctLvlParams (mod : ModName) (decl : Name) (sp : Span) :
    List Name → Except V2ElabErr Unit
  | [] => .ok ()
  | x :: xs =>
      if xs.any (nameEq · x) then .error (.duplicateLevelParam mod decl sp x)
      else checkDistinctLvlParams mod decl sp xs

/-! ## 3. Factored `ETm` IR (`ELeaf`, `EUnOp`, `EBinOp`) -/

/-- Nullary leaves and global references in `ETm`. -/
inductive ELeaf where
  | empty | unit | bool | nat | s1
  | u (l : ELvl)
  | cEmpty (l : ELvl) | cUnit (l : ELvl) | cBool (l : ELvl) | cNat (l : ELvl) | cS1 (l : ELvl)
  | cU (l j : ELvl)
  | tt | true | false | zero | nil | base | north | south | abort
  | natLit (k : Nat)
  | gvar (mod? : Option ModName) (name : Name) (lvls : List ELvl := [])
  deriving BEq, Repr

def ELeaf.lsubst (sub : List (Name × ELvl)) : ELeaf → ELeaf
  | .u l => .u (l.lsubst sub)
  | .cEmpty l => .cEmpty (l.lsubst sub)
  | .cUnit l => .cUnit (l.lsubst sub)
  | .cBool l => .cBool (l.lsubst sub)
  | .cNat l => .cNat (l.lsubst sub)
  | .cS1 l => .cS1 (l.lsubst sub)
  | .cU l j => .cU (l.lsubst sub) (j.lsubst sub)
  | .gvar m? nm ls => .gvar m? nm (ls.map (·.lsubst sub))
  | other => other

def ELeaf.hasAnyLvlMeta : ELeaf → Bool
  | .u l | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => l.hasAnyMeta
  | .cU l j => l.hasAnyMeta || j.hasAnyMeta
  | .gvar _ _ ls => ls.any ELvl.hasAnyMeta
  | _ => Bool.false

/-- Unary pass-through type/term constructors in `ETm`. -/
inductive EUnOp where
  | el | lift | list | cList | susp | cSusp | trunc | cTrunc | inTrunc | quotIn
  | inlP | inrP | succ | inl | inr | fst | snd
  deriving DecidableEq, Repr

/-- Binary pass-through type/term constructors in `ETm`. -/
inductive EBinOp where
  | sum | cSum | cons | pair | app | ann
  deriving DecidableEq, Repr

/-- Factored elaboration IR (~29 constructors vs. 59 unfactored) with unscoped de Bruijn
    term/dimension indices and scoped metavariable applications `emeta`. -/
inductive ETm where
  | leaf (k : ELeaf)
  | unOp (op : EUnOp) (a : ETm)
  | binOp (op : EBinOp) (a b : ETm)
  | lvar (idx : Nat)
  | loop (r : EDim)
  | merid (a : ETm) (r : EDim)
  | squash (x y : ETm) (r : EDim)
  | pi (mode : BinderMode) (x : Name) (A B : ETm)
  | sigma (x : Name) (A B : ETm)
  | pathP (i : Name) (A a0 a1 : ETm)
  | cPi (x : Name) (a b : ETm)
  | cSigma (x : Name) (a b : ETm)
  | cPathP (i : Name) (a a0 a1 : ETm)
  | id (A a0 a1 : ETm)
  | cId (a a0 a1 : ETm)
  | idIn (φ : ECof) (p : ETm)
  | quot (A : ETm) (x y : Name) (R : ETm)
  | cQuot (a : ETm) (x y : Name) (r : ETm)
  | quotEq (a0 a1 rel : ETm) (r : EDim)
  | quotTrunc (x y p q : ETm) (r s : EDim)
  | pushout (A B C f g : ETm)
  | cPushout (a b c f g : ETm)
  | glueP (f g c : ETm) (r : EDim)
  | lam (x : Name) (A body : ETm)
  | plam (i : Name) (body : ETm)
  | papp (p : ETm) (r : EDim)
  | split (φ : ECof) (t : ETm) (ψ : ECof) (u : ETm)
  | glue (φ : ECof) (T e B : ETm)
  | cGlue (φ : ECof) (t e b : ETm)
  | glueTm (φ : ECof) (T e t B a : ETm)
  | unglue (φ : ECof) (e B g : ETm)
  | com (i : Name) (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | fhcom (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | coe (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | coeSusp (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | coeTrunc (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | coeId (i : Name) (A a0 a1 : ETm) (r r' : EDim) (b : ETm)
  | coeQuot (i : Name) (A : ETm) (x y : Name) (R : ETm) (r r' : EDim) (b : ETm)
  | coePushout (i : Name) (A B C f g : ETm) (r r' : EDim) (b : ETm)
  | hcom (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | emptyRec (x : Name) (C t : ETm)
  | boolRec (x : Name) (C t u0 u1 : ETm)
  | natRec (x : Name) (C z : ETm) (k r : Name) (s t : ETm)
  | sumRec (x : Name) (C : ETm) (a : Name) (u : ETm) (b : Name) (v t : ETm)
  | listRec (x : Name) (C z : ETm) (h t r : Name) (c xs : ETm)
  | s1Rec (x : Name) (C b : ETm) (i : Name) (l sc : ETm)
  | suspRec (x : Name) (C nT sT : ETm) (a i : Name) (m sc : ETm)
  | truncRec (x : Name) (C : ETm) (a : Name) (f sq sc : ETm)
  | idRec (y p : Name) (C A a0 d e : ETm)
  | quotRec (x : Name) (C : ETm) (a : Name) (f eq tr sc : ETm)
  | pushoutRec (x : Name) (M : ETm) (a : Name) (fl : ETm) (b : Name) (fr : ETm)
      (c i : Name) (fg sc : ETm)
  | emeta (id : Nat) (dSpine : List EDim) (tSpine : List ETm)

-- Manual 1-level outer-dispatch structural `BEq` for `ETm` (avoids `O(k²)` simultaneous-match blowup).
mutual
  def ETm.beqList : List ETm → List ETm → Bool
    | [], [] => true
    | x :: xs, y :: ys => x.beq y && ETm.beqList xs ys
    | _, _ => false

  def ETm.beq (x y : ETm) : Bool :=
    match x with
    | .leaf a => match y with | .leaf b => a == b | _ => false
    | .unOp o1 a => match y with | .unOp o2 b => o1 == o2 && a.beq b | _ => false
    | .binOp o1 a1 b1 => match y with | .binOp o2 a2 b2 => o1 == o2 && a1.beq a2 && b1.beq b2 | _ => false
    | .lvar i => match y with | .lvar j => i == j | _ => false
    | .loop r => match y with | .loop s => r == s | _ => false
    | .merid a1 r1 => match y with | .merid a2 r2 => r1 == r2 && a1.beq a2 | _ => false
    | .squash x1 y1 r1 => match y with
        | .squash x2 y2 r2 => r1 == r2 && x1.beq x2 && y1.beq y2 | _ => false
    | .pi m1 x1 A1 B1 => match y with
        | .pi m2 x2 A2 B2 => m1 == m2 && x1 == x2 && A1.beq A2 && B1.beq B2 | _ => false
    | .sigma x1 A1 B1 => match y with
        | .sigma x2 A2 B2 => x1 == x2 && A1.beq A2 && B1.beq B2 | _ => false
    | .pathP i1 A1 x1 y1 => match y with
        | .pathP i2 A2 x2 y2 => i1 == i2 && A1.beq A2 && x1.beq x2 && y1.beq y2 | _ => false
    | .cPi x1 a1 b1 => match y with | .cPi x2 a2 b2 => x1 == x2 && a1.beq a2 && b1.beq b2 | _ => false
    | .cSigma x1 a1 b1 => match y with | .cSigma x2 a2 b2 => x1 == x2 && a1.beq a2 && b1.beq b2 | _ => false
    | .cPathP i1 a1 x1 y1 => match y with
        | .cPathP i2 a2 x2 y2 => i1 == i2 && a1.beq a2 && x1.beq x2 && y1.beq y2 | _ => false
    | .id A1 x1 y1 => match y with
        | .id A2 x2 y2 => A1.beq A2 && x1.beq x2 && y1.beq y2 | _ => false
    | .cId a1 x1 y1 => match y with
        | .cId a2 x2 y2 => a1.beq a2 && x1.beq x2 && y1.beq y2 | _ => false
    | .idIn φ1 p1 => match y with
        | .idIn φ2 p2 => φ1 == φ2 && p1.beq p2 | _ => false
    | .quot A1 x1 y1 R1 => match y with
        | .quot A2 x2 y2 R2 => x1 == x2 && y1 == y2 && A1.beq A2 && R1.beq R2 | _ => false
    | .cQuot a1 x1 y1 r1 => match y with
        | .cQuot a2 x2 y2 r2 => x1 == x2 && y1 == y2 && a1.beq a2 && r1.beq r2 | _ => false
    | .quotEq a01 a11 rel1 r1 => match y with
        | .quotEq a02 a12 rel2 r2 => r1 == r2 && a01.beq a02 && a11.beq a12 && rel1.beq rel2 | _ => false
    | .quotTrunc x1 y1 p1 q1 r1 s1 => match y with
        | .quotTrunc x2 y2 p2 q2 r2 s2 =>
            r1 == r2 && s1 == s2 && x1.beq x2 && y1.beq y2 && p1.beq p2 && q1.beq q2
        | _ => false
    | .pushout A1 B1 C1 f1 g1 => match y with
        | .pushout A2 B2 C2 f2 g2 =>
            A1.beq A2 && B1.beq B2 && C1.beq C2 && f1.beq f2 && g1.beq g2
        | _ => false
    | .cPushout a1 b1 c1 f1 g1 => match y with
        | .cPushout a2 b2 c2 f2 g2 =>
            a1.beq a2 && b1.beq b2 && c1.beq c2 && f1.beq f2 && g1.beq g2
        | _ => false
    | .glueP f1 g1 c1 r1 => match y with
        | .glueP f2 g2 c2 r2 => r1 == r2 && f1.beq f2 && g1.beq g2 && c1.beq c2
        | _ => false
    | .lam x1 A1 b1 => match y with | .lam x2 A2 b2 => x1 == x2 && A1.beq A2 && b1.beq b2 | _ => false
    | .plam i1 b1 => match y with | .plam i2 b2 => i1 == i2 && b1.beq b2 | _ => false
    | .papp p1 r1 => match y with | .papp p2 r2 => r1 == r2 && p1.beq p2 | _ => false
    | .split φ1 t1 ψ1 u1 => match y with
        | .split φ2 t2 ψ2 u2 => φ1 == φ2 && ψ1 == ψ2 && t1.beq t2 && u1.beq u2 | _ => false
    | .glue φ1 T1 e1 B1 => match y with
        | .glue φ2 T2 e2 B2 => φ1 == φ2 && T1.beq T2 && e1.beq e2 && B1.beq B2 | _ => false
    | .cGlue φ1 t1 e1 b1 => match y with
        | .cGlue φ2 t2 e2 b2 => φ1 == φ2 && t1.beq t2 && e1.beq e2 && b1.beq b2 | _ => false
    | .glueTm φ1 T1 e1 t1 B1 a1 => match y with
        | .glueTm φ2 T2 e2 t2 B2 a2 =>
            φ1 == φ2 && T1.beq T2 && e1.beq e2 && t1.beq t2 && B1.beq B2 && a1.beq a2
        | _ => false
    | .unglue φ1 e1 B1 g1 => match y with
        | .unglue φ2 e2 B2 g2 => φ1 == φ2 && e1.beq e2 && B1.beq B2 && g1.beq g2 | _ => false
    | .com i1 A1 r1 s1 φ1 j1 t1 b1 => match y with
        | .com i2 A2 r2 s2 φ2 j2 t2 b2 =>
            i1 == i2 && r1 == r2 && s1 == s2 && φ1 == φ2 && j1 == j2 && A1.beq A2 && t1.beq t2 && b1.beq b2
        | _ => false
    | .fhcom A1 r1 s1 φ1 j1 t1 b1 => match y with
        | .fhcom A2 r2 s2 φ2 j2 t2 b2 =>
            r1 == r2 && s1 == s2 && φ1 == φ2 && j1 == j2 && A1.beq A2 && t1.beq t2 && b1.beq b2
        | _ => false
    | .coe i1 A1 r1 s1 b1 => match y with
        | .coe i2 A2 r2 s2 b2 => i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && b1.beq b2 | _ => false
    | .coeSusp i1 A1 r1 s1 b1 => match y with
        | .coeSusp i2 A2 r2 s2 b2 => i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && b1.beq b2 | _ => false
    | .coeTrunc i1 A1 r1 s1 b1 => match y with
        | .coeTrunc i2 A2 r2 s2 b2 => i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && b1.beq b2 | _ => false
    | .coeId i1 A1 x1 y1 r1 s1 b1 => match y with
        | .coeId i2 A2 x2 y2 r2 s2 b2 =>
            i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && x1.beq x2 && y1.beq y2 && b1.beq b2
        | _ => false
    | .coeQuot i1 A1 x1 y1 R1 r1 s1 b1 => match y with
        | .coeQuot i2 A2 x2 y2 R2 r2 s2 b2 =>
            i1 == i2 && x1 == x2 && y1 == y2 && r1 == r2 && s1 == s2 && A1.beq A2 && R1.beq R2 && b1.beq b2
        | _ => false
    | .coePushout i1 A1 B1 C1 f1 g1 r1 s1 b1 => match y with
        | .coePushout i2 A2 B2 C2 f2 g2 r2 s2 b2 =>
            i1 == i2 && r1 == r2 && s1 == s2 &&
            A1.beq A2 && B1.beq B2 && C1.beq C2 && f1.beq f2 && g1.beq g2 && b1.beq b2
        | _ => false
    | .hcom A1 r1 s1 φ1 j1 t1 b1 => match y with
        | .hcom A2 r2 s2 φ2 j2 t2 b2 =>
            r1 == r2 && s1 == s2 && φ1 == φ2 && j1 == j2 && A1.beq A2 && t1.beq t2 && b1.beq b2
        | _ => false
    | .emptyRec x1 C1 t1 => match y with | .emptyRec x2 C2 t2 => x1 == x2 && C1.beq C2 && t1.beq t2 | _ => false
    | .boolRec x1 C1 t1 u1 v1 => match y with
        | .boolRec x2 C2 t2 u2 v2 => x1 == x2 && C1.beq C2 && t1.beq t2 && u1.beq u2 && v1.beq v2
        | _ => false
    | .natRec x1 C1 z1 k1 r1 s1 t1 => match y with
        | .natRec x2 C2 z2 k2 r2 s2 t2 =>
            x1 == x2 && k1 == k2 && r1 == r2 && C1.beq C2 && z1.beq z2 && s1.beq s2 && t1.beq t2
        | _ => false
    | .sumRec x1 C1 a1 u1 b1 v1 t1 => match y with
        | .sumRec x2 C2 a2 u2 b2 v2 t2 =>
            x1 == x2 && a1 == a2 && b1 == b2 && C1.beq C2 && u1.beq u2 && v1.beq v2 && t1.beq t2
        | _ => false
    | .listRec x1 C1 z1 h1 t1 r1 c1 xs1 => match y with
        | .listRec x2 C2 z2 h2 t2 r2 c2 xs2 =>
            x1 == x2 && h1 == h2 && t1 == t2 && r1 == r2 && C1.beq C2 && z1.beq z2 && c1.beq c2 && xs1.beq xs2
        | _ => false
    | .s1Rec x1 C1 b1 i1 l1 sc1 => match y with
        | .s1Rec x2 C2 b2 i2 l2 sc2 =>
            x1 == x2 && i1 == i2 && C1.beq C2 && b1.beq b2 && l1.beq l2 && sc1.beq sc2
        | _ => false
    | .suspRec x1 C1 n1 s1 a1 i1 m1 sc1 => match y with
        | .suspRec x2 C2 n2 s2 a2 i2 m2 sc2 =>
            x1 == x2 && a1 == a2 && i1 == i2 && C1.beq C2 && n1.beq n2 && s1.beq s2 && m1.beq m2 && sc1.beq sc2
        | _ => false
    | .truncRec x1 C1 a1 f1 sq1 sc1 => match y with
        | .truncRec x2 C2 a2 f2 sq2 sc2 =>
            x1 == x2 && a1 == a2 && C1.beq C2 && f1.beq f2 && sq1.beq sq2 && sc1.beq sc2
        | _ => false
    | .idRec y1 p1 C1 A1 a01 d1 e1 => match y with
        | .idRec y2 p2 C2 A2 a02 d2 e2 =>
            y1 == y2 && p1 == p2 && C1.beq C2 && A1.beq A2 && a01.beq a02 && d1.beq d2 && e1.beq e2
        | _ => false
    | .quotRec x1 C1 a1 f1 eq1 tr1 sc1 => match y with
        | .quotRec x2 C2 a2 f2 eq2 tr2 sc2 =>
            x1 == x2 && a1 == a2 && C1.beq C2 && f1.beq f2 && eq1.beq eq2 && tr1.beq tr2 && sc1.beq sc2
        | _ => false
    | .pushoutRec x1 M1 a1 fl1 b1 fr1 c1 i1 fg1 sc1 => match y with
        | .pushoutRec x2 M2 a2 fl2 b2 fr2 c2 i2 fg2 sc2 =>
            x1 == x2 && a1 == a2 && b1 == b2 && c1 == c2 && i1 == i2 &&
            M1.beq M2 && fl1.beq fl2 && fr1.beq fr2 && fg1.beq fg2 && sc1.beq sc2
        | _ => false
    | .emeta id1 ds1 ts1 => match y with
        | .emeta id2 ds2 ts2 => id1 == id2 && ds1 == ds2 && ETm.beqList ts1 ts2 | _ => false
end

instance : BEq ETm := ⟨ETm.beq⟩

/-! ## 4. Compact Receiver-First Traversals on `ETm` -/

def ETm.tshift (t : ETm) (c : Nat) (k : Nat := 1) : ETm :=
  match t with
  | .leaf l => .leaf l
  | .unOp op a => .unOp op (a.tshift c k)
  | .binOp op a b => .binOp op (a.tshift c k) (b.tshift c k)
  | .lvar idx => .lvar (if idx >= c then idx + k else idx)
  | .loop r => .loop r
  | .merid a r => .merid (a.tshift c k) r
  | .squash x y r => .squash (x.tshift c k) (y.tshift c k) r
  | .pi m x A B => .pi m x (A.tshift c k) (B.tshift (c + 1) k)
  | .sigma x A B => .sigma x (A.tshift c k) (B.tshift (c + 1) k)
  | .pathP i A a0 a1 => .pathP i (A.tshift c k) (a0.tshift c k) (a1.tshift c k)
  | .cPi x a b => .cPi x (a.tshift c k) (b.tshift (c + 1) k)
  | .cSigma x a b => .cSigma x (a.tshift c k) (b.tshift (c + 1) k)
  | .cPathP i a a0 a1 => .cPathP i (a.tshift c k) (a0.tshift c k) (a1.tshift c k)
  | .id A a0 a1 => .id (A.tshift c k) (a0.tshift c k) (a1.tshift c k)
  | .cId a a0 a1 => .cId (a.tshift c k) (a0.tshift c k) (a1.tshift c k)
  | .idIn φ p => .idIn φ (p.tshift c k)
  | .quot A x y R => .quot (A.tshift c k) x y (R.tshift (c + 2) k)
  | .cQuot a x y r => .cQuot (a.tshift c k) x y (r.tshift (c + 2) k)
  | .quotEq a0 a1 rel r => .quotEq (a0.tshift c k) (a1.tshift c k) (rel.tshift c k) r
  | .quotTrunc x y p q r s => .quotTrunc (x.tshift c k) (y.tshift c k) (p.tshift c k) (q.tshift c k) r s
  | .pushout A B C f g =>
      .pushout (A.tshift c k) (B.tshift c k) (C.tshift c k) (f.tshift c k) (g.tshift c k)
  | .cPushout a b cp f g =>
      .cPushout (a.tshift c k) (b.tshift c k) (cp.tshift c k) (f.tshift c k) (g.tshift c k)
  | .glueP f g cp r => .glueP (f.tshift c k) (g.tshift c k) (cp.tshift c k) r
  | .lam x A b => .lam x (A.tshift c k) (b.tshift (c + 1) k)
  | .plam i b => .plam i (b.tshift c k)
  | .papp p r => .papp (p.tshift c k) r
  | .split φ a ψ b => .split φ (a.tshift c k) ψ (b.tshift c k)
  | .glue φ T e B => .glue φ (T.tshift c k) (e.tshift c k) (B.tshift c k)
  | .cGlue φ a e b => .cGlue φ (a.tshift c k) (e.tshift c k) (b.tshift c k)
  | .glueTm φ T e u B a => .glueTm φ (T.tshift c k) (e.tshift c k) (u.tshift c k) (B.tshift c k) (a.tshift c k)
  | .unglue φ e B g => .unglue φ (e.tshift c k) (B.tshift c k) (g.tshift c k)
  | .com i A r r' φ j u b => .com i (A.tshift c k) r r' φ j (u.tshift c k) (b.tshift c k)
  | .fhcom A r r' φ j u b => .fhcom (A.tshift c k) r r' φ j (u.tshift c k) (b.tshift c k)
  | .coe i A r r' b => .coe i (A.tshift c k) r r' (b.tshift c k)
  | .coeSusp i A r r' b => .coeSusp i (A.tshift c k) r r' (b.tshift c k)
  | .coeTrunc i A r r' b => .coeTrunc i (A.tshift c k) r r' (b.tshift c k)
  | .coeId i A a0 a1 r r' b =>
      .coeId i (A.tshift c k) (a0.tshift c k) (a1.tshift c k) r r' (b.tshift c k)
  | .coeQuot i A x y R r r' b =>
      .coeQuot i (A.tshift c k) x y (R.tshift (c + 2) k) r r' (b.tshift c k)
  | .coePushout i A B C f g r r' b =>
      .coePushout i (A.tshift c k) (B.tshift c k) (C.tshift c k)
        (f.tshift c k) (g.tshift c k) r r' (b.tshift c k)
  | .hcom A r r' φ j u b => .hcom (A.tshift c k) r r' φ j (u.tshift c k) (b.tshift c k)
  | .emptyRec x C u => .emptyRec x (C.tshift (c + 1) k) (u.tshift c k)
  | .boolRec x C u u0 u1 => .boolRec x (C.tshift (c + 1) k) (u.tshift c k) (u0.tshift c k) (u1.tshift c k)
  | .natRec x C z k' r s u => .natRec x (C.tshift (c + 1) k) (z.tshift c k) k' r (s.tshift (c + 2) k) (u.tshift c k)
  | .sumRec x C a u0 b v u =>
      .sumRec x (C.tshift (c + 1) k) a (u0.tshift (c + 1) k) b (v.tshift (c + 1) k) (u.tshift c k)
  | .listRec x C z h t' r col xs =>
      .listRec x (C.tshift (c + 1) k) (z.tshift c k) h t' r (col.tshift (c + 3) k) (xs.tshift c k)
  | .s1Rec x C b i l sc => .s1Rec x (C.tshift (c + 1) k) (b.tshift c k) i (l.tshift c k) (sc.tshift c k)
  | .suspRec x C nT sT a i m sc =>
      .suspRec x (C.tshift (c + 1) k) (nT.tshift c k) (sT.tshift c k) a i (m.tshift (c + 1) k) (sc.tshift c k)
  | .truncRec x C a f sq sc =>
      .truncRec x (C.tshift (c + 1) k) a (f.tshift (c + 1) k) (sq.tshift c k) (sc.tshift c k)
  | .idRec y p C A a0 d e =>
      .idRec y p (C.tshift (c + 2) k) (A.tshift c k) (a0.tshift c k) (d.tshift c k) (e.tshift c k)
  | .quotRec x C a f eq tr sc =>
      .quotRec x (C.tshift (c + 1) k) a (f.tshift (c + 1) k) (eq.tshift c k) (tr.tshift c k) (sc.tshift c k)
  | .pushoutRec x M a fl b fr cp i fg sc =>
      .pushoutRec x (M.tshift (c + 1) k) a (fl.tshift (c + 1) k) b (fr.tshift (c + 1) k)
        cp i (fg.tshift (c + 1) k) (sc.tshift c k)
  | .emeta mid ds ts => .emeta mid ds (ts.map (·.tshift c k))

def ETm.dshift (t : ETm) (c : Nat) (k : Nat := 1) : ETm :=
  match t with
  | .leaf l => .leaf l
  | .unOp op a => .unOp op (a.dshift c k)
  | .binOp op a b => .binOp op (a.dshift c k) (b.dshift c k)
  | .lvar idx => .lvar idx
  | .loop r => .loop (r.shift c k)
  | .merid a r => .merid (a.dshift c k) (r.shift c k)
  | .squash x y r => .squash (x.dshift c k) (y.dshift c k) (r.shift c k)
  | .pi m x A B => .pi m x (A.dshift c k) (B.dshift c k)
  | .sigma x A B => .sigma x (A.dshift c k) (B.dshift c k)
  | .pathP i A a0 a1 => .pathP i (A.dshift (c + 1) k) (a0.dshift c k) (a1.dshift c k)
  | .cPi x a b => .cPi x (a.dshift c k) (b.dshift c k)
  | .cSigma x a b => .cSigma x (a.dshift c k) (b.dshift c k)
  | .cPathP i a a0 a1 => .cPathP i (a.dshift (c + 1) k) (a0.dshift c k) (a1.dshift c k)
  | .id A a0 a1 => .id (A.dshift c k) (a0.dshift c k) (a1.dshift c k)
  | .cId a a0 a1 => .cId (a.dshift c k) (a0.dshift c k) (a1.dshift c k)
  | .idIn φ p => .idIn (φ.dshift c k) (p.dshift c k)
  | .quot A x y R => .quot (A.dshift c k) x y (R.dshift c k)
  | .cQuot a x y r => .cQuot (a.dshift c k) x y (r.dshift c k)
  | .quotEq a0 a1 rel r => .quotEq (a0.dshift c k) (a1.dshift c k) (rel.dshift c k) (r.shift c k)
  | .quotTrunc x y p q r s =>
      .quotTrunc (x.dshift c k) (y.dshift c k) (p.dshift c k) (q.dshift c k) (r.shift c k) (s.shift c k)
  | .pushout A B C f g =>
      .pushout (A.dshift c k) (B.dshift c k) (C.dshift c k) (f.dshift c k) (g.dshift c k)
  | .cPushout a b cp f g =>
      .cPushout (a.dshift c k) (b.dshift c k) (cp.dshift c k) (f.dshift c k) (g.dshift c k)
  | .glueP f g cp r => .glueP (f.dshift c k) (g.dshift c k) (cp.dshift c k) (r.shift c k)
  | .lam x A b => .lam x (A.dshift c k) (b.dshift c k)
  | .plam i b => .plam i (b.dshift (c + 1) k)
  | .papp p r => .papp (p.dshift c k) (r.shift c k)
  | .split φ a ψ b => .split (φ.dshift c k) (a.dshift c k) (ψ.dshift c k) (b.dshift c k)
  | .glue φ T e B => .glue (φ.dshift c k) (T.dshift c k) (e.dshift c k) (B.dshift c k)
  | .cGlue φ a e b => .cGlue (φ.dshift c k) (a.dshift c k) (e.dshift c k) (b.dshift c k)
  | .glueTm φ T e u B a =>
      .glueTm (φ.dshift c k) (T.dshift c k) (e.dshift c k) (u.dshift c k) (B.dshift c k) (a.dshift c k)
  | .unglue φ e B g => .unglue (φ.dshift c k) (e.dshift c k) (B.dshift c k) (g.dshift c k)
  | .com i A r r' φ j u b =>
      .com i (A.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (φ.dshift c k) j (u.dshift (c + 1) k) (b.dshift c k)
  | .fhcom A r r' φ j u b =>
      .fhcom (A.dshift c k) (r.shift c k) (r'.shift c k) (φ.dshift c k) j (u.dshift (c + 1) k) (b.dshift c k)
  | .coe i A r r' b => .coe i (A.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
  | .coeSusp i A r r' b => .coeSusp i (A.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
  | .coeTrunc i A r r' b => .coeTrunc i (A.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
  | .coeId i A a0 a1 r r' b =>
      .coeId i (A.dshift (c + 1) k) (a0.dshift (c + 1) k) (a1.dshift (c + 1) k)
        (r.shift c k) (r'.shift c k) (b.dshift c k)
  | .coeQuot i A x y R r r' b =>
      .coeQuot i (A.dshift (c + 1) k) x y (R.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
  | .coePushout i A B C f g r r' b =>
      .coePushout i (A.dshift (c + 1) k) (B.dshift (c + 1) k) (C.dshift (c + 1) k)
        (f.dshift (c + 1) k) (g.dshift (c + 1) k) (r.shift c k) (r'.shift c k) (b.dshift c k)
  | .hcom A r r' φ j u b =>
      .hcom (A.dshift c k) (r.shift c k) (r'.shift c k) (φ.dshift c k) j (u.dshift (c + 1) k) (b.dshift c k)
  | .emptyRec x C u => .emptyRec x (C.dshift c k) (u.dshift c k)
  | .boolRec x C u u0 u1 => .boolRec x (C.dshift c k) (u.dshift c k) (u0.dshift c k) (u1.dshift c k)
  | .natRec x C z k' r s u => .natRec x (C.dshift c k) (z.dshift c k) k' r (s.dshift c k) (u.dshift c k)
  | .sumRec x C a u0 b v u => .sumRec x (C.dshift c k) a (u0.dshift c k) b (v.dshift c k) (u.dshift c k)
  | .listRec x C z h t' r col xs =>
      .listRec x (C.dshift c k) (z.dshift c k) h t' r (col.dshift c k) (xs.dshift c k)
  | .s1Rec x C b i l sc =>
      .s1Rec x (C.dshift c k) (b.dshift c k) i (l.dshift (c + 1) k) (sc.dshift c k)
  | .suspRec x C nT sT a i m sc =>
      .suspRec x (C.dshift c k) (nT.dshift c k) (sT.dshift c k) a i (m.dshift (c + 1) k) (sc.dshift c k)
  | .truncRec x C a f sq sc =>
      .truncRec x (C.dshift c k) a (f.dshift c k) (sq.dshift c k) (sc.dshift c k)
  | .idRec y p C A a0 d e =>
      .idRec y p (C.dshift c k) (A.dshift c k) (a0.dshift c k) (d.dshift c k) (e.dshift c k)
  | .quotRec x C a f eq tr sc =>
      .quotRec x (C.dshift c k) a (f.dshift c k) (eq.dshift c k) (tr.dshift c k) (sc.dshift c k)
  | .pushoutRec x M a fl b fr cp i fg sc =>
      .pushoutRec x (M.dshift c k) a (fl.dshift c k) b (fr.dshift c k)
        cp i (fg.dshift (c + 1) k) (sc.dshift c k)
  | .emeta mid ds ts => .emeta mid (ds.map (·.shift c k)) (ts.map (·.dshift c k))

def ETm.tsubst1 (t : ETm) (c : Nat) (val : ETm) : ETm :=
  match t with
  | .leaf l => .leaf l
  | .unOp op a => .unOp op (a.tsubst1 c val)
  | .binOp op a b => .binOp op (a.tsubst1 c val) (b.tsubst1 c val)
  | .lvar idx =>
      if idx == c then val
      else if idx > c then .lvar (idx - 1)
      else .lvar idx
  | .loop r => .loop r
  | .merid a r => .merid (a.tsubst1 c val) r
  | .squash x y r => .squash (x.tsubst1 c val) (y.tsubst1 c val) r
  | .pi m x A B => .pi m x (A.tsubst1 c val) (B.tsubst1 (c + 1) (val.tshift 0 1))
  | .sigma x A B => .sigma x (A.tsubst1 c val) (B.tsubst1 (c + 1) (val.tshift 0 1))
  | .pathP i A a0 a1 => .pathP i (A.tsubst1 c (val.dshift 0 1)) (a0.tsubst1 c val) (a1.tsubst1 c val)
  | .cPi x a b => .cPi x (a.tsubst1 c val) (b.tsubst1 (c + 1) (val.tshift 0 1))
  | .cSigma x a b => .cSigma x (a.tsubst1 c val) (b.tsubst1 (c + 1) (val.tshift 0 1))
  | .cPathP i a a0 a1 => .cPathP i (a.tsubst1 c (val.dshift 0 1)) (a0.tsubst1 c val) (a1.tsubst1 c val)
  | .id A a0 a1 => .id (A.tsubst1 c val) (a0.tsubst1 c val) (a1.tsubst1 c val)
  | .cId a a0 a1 => .cId (a.tsubst1 c val) (a0.tsubst1 c val) (a1.tsubst1 c val)
  | .idIn φ p => .idIn φ (p.tsubst1 c val)
  | .quot A x y R => .quot (A.tsubst1 c val) x y (R.tsubst1 (c + 2) (val.tshift 0 2))
  | .cQuot a x y r => .cQuot (a.tsubst1 c val) x y (r.tsubst1 (c + 2) (val.tshift 0 2))
  | .quotEq a0 a1 rel r => .quotEq (a0.tsubst1 c val) (a1.tsubst1 c val) (rel.tsubst1 c val) r
  | .quotTrunc x y p q r s =>
      .quotTrunc (x.tsubst1 c val) (y.tsubst1 c val) (p.tsubst1 c val) (q.tsubst1 c val) r s
  | .pushout A B C f g =>
      .pushout (A.tsubst1 c val) (B.tsubst1 c val) (C.tsubst1 c val) (f.tsubst1 c val) (g.tsubst1 c val)
  | .cPushout a b cp f g =>
      .cPushout (a.tsubst1 c val) (b.tsubst1 c val) (cp.tsubst1 c val) (f.tsubst1 c val) (g.tsubst1 c val)
  | .glueP f g cp r => .glueP (f.tsubst1 c val) (g.tsubst1 c val) (cp.tsubst1 c val) r
  | .lam x A b => .lam x (A.tsubst1 c val) (b.tsubst1 (c + 1) (val.tshift 0 1))
  | .plam i b => .plam i (b.tsubst1 c (val.dshift 0 1))
  | .papp p r => .papp (p.tsubst1 c val) r
  | .split φ a ψ b => .split φ (a.tsubst1 c val) ψ (b.tsubst1 c val)
  | .glue φ T e B => .glue φ (T.tsubst1 c val) (e.tsubst1 c val) (B.tsubst1 c val)
  | .cGlue φ a e b => .cGlue φ (a.tsubst1 c val) (e.tsubst1 c val) (b.tsubst1 c val)
  | .glueTm φ T e u B a =>
      .glueTm φ (T.tsubst1 c val) (e.tsubst1 c val) (u.tsubst1 c val) (B.tsubst1 c val) (a.tsubst1 c val)
  | .unglue φ e B g => .unglue φ (e.tsubst1 c val) (B.tsubst1 c val) (g.tsubst1 c val)
  | .com i A r r' φ j u b =>
      .com i (A.tsubst1 c (val.dshift 0 1)) r r' φ j (u.tsubst1 c (val.dshift 0 1)) (b.tsubst1 c val)
  | .fhcom A r r' φ j u b =>
      .fhcom (A.tsubst1 c val) r r' φ j (u.tsubst1 c (val.dshift 0 1)) (b.tsubst1 c val)
  | .coe i A r r' b => .coe i (A.tsubst1 c (val.dshift 0 1)) r r' (b.tsubst1 c val)
  | .coeSusp i A r r' b => .coeSusp i (A.tsubst1 c (val.dshift 0 1)) r r' (b.tsubst1 c val)
  | .coeTrunc i A r r' b => .coeTrunc i (A.tsubst1 c (val.dshift 0 1)) r r' (b.tsubst1 c val)
  | .coeId i A a0 a1 r r' b =>
      let vd := val.dshift 0 1
      .coeId i (A.tsubst1 c vd) (a0.tsubst1 c vd) (a1.tsubst1 c vd) r r' (b.tsubst1 c val)
  | .coeQuot i A x y R r r' b =>
      let vd := val.dshift 0 1
      .coeQuot i (A.tsubst1 c vd) x y (R.tsubst1 (c + 2) (vd.tshift 0 2)) r r' (b.tsubst1 c val)
  | .coePushout i A B C f g r r' b =>
      let vd := val.dshift 0 1
      .coePushout i (A.tsubst1 c vd) (B.tsubst1 c vd) (C.tsubst1 c vd)
        (f.tsubst1 c vd) (g.tsubst1 c vd) r r' (b.tsubst1 c val)
  | .hcom A r r' φ j u b =>
      .hcom (A.tsubst1 c val) r r' φ j (u.tsubst1 c (val.dshift 0 1)) (b.tsubst1 c val)
  | .emptyRec x C u => .emptyRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (u.tsubst1 c val)
  | .boolRec x C u u0 u1 =>
      .boolRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (u.tsubst1 c val) (u0.tsubst1 c val) (u1.tsubst1 c val)
  | .natRec x C z k' r s u =>
      .natRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (z.tsubst1 c val) k' r
        (s.tsubst1 (c + 2) (val.tshift 0 2)) (u.tsubst1 c val)
  | .sumRec x C a u0 b v u =>
      .sumRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) a (u0.tsubst1 (c + 1) (val.tshift 0 1))
        b (v.tsubst1 (c + 1) (val.tshift 0 1)) (u.tsubst1 c val)
  | .listRec x C z h t' r col xs =>
      .listRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (z.tsubst1 c val) h t' r
        (col.tsubst1 (c + 3) (val.tshift 0 3)) (xs.tsubst1 c val)
  | .s1Rec x C b i l sc =>
      .s1Rec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (b.tsubst1 c val) i
        (l.tsubst1 c (val.dshift 0 1)) (sc.tsubst1 c val)
  | .suspRec x C nT sT a i m sc =>
      .suspRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) (nT.tsubst1 c val) (sT.tsubst1 c val) a i
        (m.tsubst1 (c + 1) ((val.dshift 0 1).tshift 0 1)) (sc.tsubst1 c val)
  | .truncRec x C a f sq sc =>
      .truncRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) a (f.tsubst1 (c + 1) (val.tshift 0 1))
        (sq.tsubst1 c val) (sc.tsubst1 c val)
  | .idRec y p C A a0 d e =>
      .idRec y p (C.tsubst1 (c + 2) (val.tshift 0 2)) (A.tsubst1 c val) (a0.tsubst1 c val)
        (d.tsubst1 c val) (e.tsubst1 c val)
  | .quotRec x C a f eq tr sc =>
      .quotRec x (C.tsubst1 (c + 1) (val.tshift 0 1)) a (f.tsubst1 (c + 1) (val.tshift 0 1))
        (eq.tsubst1 c val) (tr.tsubst1 c val) (sc.tsubst1 c val)
  | .pushoutRec x M a fl b fr cp i fg sc =>
      let v1 := val.tshift 0 1
      .pushoutRec x (M.tsubst1 (c + 1) v1) a (fl.tsubst1 (c + 1) v1) b (fr.tsubst1 (c + 1) v1)
        cp i (fg.tsubst1 (c + 1) ((val.dshift 0 1).tshift 0 1)) (sc.tsubst1 c val)
  | .emeta mid ds ts => .emeta mid ds (ts.map (·.tsubst1 c val))

def ETm.dsubst1 (t : ETm) (c : Nat) (r : EDim) : ETm :=
  match t with
  | .leaf l => .leaf l
  | .unOp op a => .unOp op (a.dsubst1 c r)
  | .binOp op a b => .binOp op (a.dsubst1 c r) (b.dsubst1 c r)
  | .lvar idx => .lvar idx
  | .loop s => .loop (s.dsubst1 c r)
  | .merid a s => .merid (a.dsubst1 c r) (s.dsubst1 c r)
  | .squash x y s => .squash (x.dsubst1 c r) (y.dsubst1 c r) (s.dsubst1 c r)
  | .pi m x A B => .pi m x (A.dsubst1 c r) (B.dsubst1 c r)
  | .sigma x A B => .sigma x (A.dsubst1 c r) (B.dsubst1 c r)
  | .pathP i A a0 a1 => .pathP i (A.dsubst1 (c + 1) (r.shift 0 1)) (a0.dsubst1 c r) (a1.dsubst1 c r)
  | .cPi x a b => .cPi x (a.dsubst1 c r) (b.dsubst1 c r)
  | .cSigma x a b => .cSigma x (a.dsubst1 c r) (b.dsubst1 c r)
  | .cPathP i a a0 a1 => .cPathP i (a.dsubst1 (c + 1) (r.shift 0 1)) (a0.dsubst1 c r) (a1.dsubst1 c r)
  | .id A a0 a1 => .id (A.dsubst1 c r) (a0.dsubst1 c r) (a1.dsubst1 c r)
  | .cId a a0 a1 => .cId (a.dsubst1 c r) (a0.dsubst1 c r) (a1.dsubst1 c r)
  | .idIn φ p => .idIn (φ.dsubst1 c r) (p.dsubst1 c r)
  | .quot A x y R => .quot (A.dsubst1 c r) x y (R.dsubst1 c r)
  | .cQuot a x y rel => .cQuot (a.dsubst1 c r) x y (rel.dsubst1 c r)
  | .quotEq a0 a1 rel s => .quotEq (a0.dsubst1 c r) (a1.dsubst1 c r) (rel.dsubst1 c r) (s.dsubst1 c r)
  | .quotTrunc x y p q s1 s2 =>
      .quotTrunc (x.dsubst1 c r) (y.dsubst1 c r) (p.dsubst1 c r) (q.dsubst1 c r) (s1.dsubst1 c r) (s2.dsubst1 c r)
  | .pushout A B C f g =>
      .pushout (A.dsubst1 c r) (B.dsubst1 c r) (C.dsubst1 c r) (f.dsubst1 c r) (g.dsubst1 c r)
  | .cPushout a b cp f g =>
      .cPushout (a.dsubst1 c r) (b.dsubst1 c r) (cp.dsubst1 c r) (f.dsubst1 c r) (g.dsubst1 c r)
  | .glueP f g cp s => .glueP (f.dsubst1 c r) (g.dsubst1 c r) (cp.dsubst1 c r) (s.dsubst1 c r)
  | .lam x A b => .lam x (A.dsubst1 c r) (b.dsubst1 c r)
  | .plam i b => .plam i (b.dsubst1 (c + 1) (r.shift 0 1))
  | .papp p s => .papp (p.dsubst1 c r) (s.dsubst1 c r)
  | .split φ a ψ b => .split (φ.dsubst1 c r) (a.dsubst1 c r) (ψ.dsubst1 c r) (b.dsubst1 c r)
  | .glue φ T e B => .glue (φ.dsubst1 c r) (T.dsubst1 c r) (e.dsubst1 c r) (B.dsubst1 c r)
  | .cGlue φ a e b => .cGlue (φ.dsubst1 c r) (a.dsubst1 c r) (e.dsubst1 c r) (b.dsubst1 c r)
  | .glueTm φ T e u B a =>
      .glueTm (φ.dsubst1 c r) (T.dsubst1 c r) (e.dsubst1 c r) (u.dsubst1 c r) (B.dsubst1 c r) (a.dsubst1 c r)
  | .unglue φ e B g => .unglue (φ.dsubst1 c r) (e.dsubst1 c r) (B.dsubst1 c r) (g.dsubst1 c r)
  | .com i A s s' φ j u b =>
      .com i (A.dsubst1 (c + 1) (r.shift 0 1)) (s.dsubst1 c r) (s'.dsubst1 c r) (φ.dsubst1 c r) j
        (u.dsubst1 (c + 1) (r.shift 0 1)) (b.dsubst1 c r)
  | .fhcom A s s' φ j u b =>
      .fhcom (A.dsubst1 c r) (s.dsubst1 c r) (s'.dsubst1 c r) (φ.dsubst1 c r) j
        (u.dsubst1 (c + 1) (r.shift 0 1)) (b.dsubst1 c r)
  | .coe i A s s' b => .coe i (A.dsubst1 (c + 1) (r.shift 0 1)) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
  | .coeSusp i A s s' b => .coeSusp i (A.dsubst1 (c + 1) (r.shift 0 1)) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
  | .coeTrunc i A s s' b => .coeTrunc i (A.dsubst1 (c + 1) (r.shift 0 1)) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
  | .coeId i A a0 a1 s s' b =>
      let r1 := r.shift 0 1
      .coeId i (A.dsubst1 (c + 1) r1) (a0.dsubst1 (c + 1) r1) (a1.dsubst1 (c + 1) r1)
        (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
  | .coeQuot i A x y R s s' b =>
      let r1 := r.shift 0 1
      .coeQuot i (A.dsubst1 (c + 1) r1) x y (R.dsubst1 (c + 1) r1) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
  | .coePushout i A B C f g s s' b =>
      let r1 := r.shift 0 1
      .coePushout i (A.dsubst1 (c + 1) r1) (B.dsubst1 (c + 1) r1) (C.dsubst1 (c + 1) r1)
        (f.dsubst1 (c + 1) r1) (g.dsubst1 (c + 1) r1) (s.dsubst1 c r) (s'.dsubst1 c r) (b.dsubst1 c r)
  | .hcom A s s' φ j u b =>
      .hcom (A.dsubst1 c r) (s.dsubst1 c r) (s'.dsubst1 c r) (φ.dsubst1 c r) j
        (u.dsubst1 (c + 1) (r.shift 0 1)) (b.dsubst1 c r)
  | .emptyRec x C u => .emptyRec x (C.dsubst1 c r) (u.dsubst1 c r)
  | .boolRec x C u u0 u1 => .boolRec x (C.dsubst1 c r) (u.dsubst1 c r) (u0.dsubst1 c r) (u1.dsubst1 c r)
  | .natRec x C z k' r' s u => .natRec x (C.dsubst1 c r) (z.dsubst1 c r) k' r' (s.dsubst1 c r) (u.dsubst1 c r)
  | .sumRec x C a u0 b v u => .sumRec x (C.dsubst1 c r) a (u0.dsubst1 c r) b (v.dsubst1 c r) (u.dsubst1 c r)
  | .listRec x C z h t' r' col xs =>
      .listRec x (C.dsubst1 c r) (z.dsubst1 c r) h t' r' (col.dsubst1 c r) (xs.dsubst1 c r)
  | .s1Rec x C b i l sc =>
      .s1Rec x (C.dsubst1 c r) (b.dsubst1 c r) i (l.dsubst1 (c + 1) (r.shift 0 1)) (sc.dsubst1 c r)
  | .suspRec x C nT sT a i m sc =>
      .suspRec x (C.dsubst1 c r) (nT.dsubst1 c r) (sT.dsubst1 c r) a i
        (m.dsubst1 (c + 1) (r.shift 0 1)) (sc.dsubst1 c r)
  | .truncRec x C a f sq sc =>
      .truncRec x (C.dsubst1 c r) a (f.dsubst1 c r) (sq.dsubst1 c r) (sc.dsubst1 c r)
  | .idRec y p C A a0 d e =>
      .idRec y p (C.dsubst1 c r) (A.dsubst1 c r) (a0.dsubst1 c r) (d.dsubst1 c r) (e.dsubst1 c r)
  | .quotRec x C a f eq tr sc =>
      .quotRec x (C.dsubst1 c r) a (f.dsubst1 c r) (eq.dsubst1 c r) (tr.dsubst1 c r) (sc.dsubst1 c r)
  | .pushoutRec x M a fl b fr cp i fg sc =>
      .pushoutRec x (M.dsubst1 c r) a (fl.dsubst1 c r) b (fr.dsubst1 c r)
        cp i (fg.dsubst1 (c + 1) (r.shift 0 1)) (sc.dsubst1 c r)
  | .emeta mid ds ts => .emeta mid (ds.map (·.dsubst1 c r)) (ts.map (·.dsubst1 c r))

/-- Simultaneous dimension + term spine instantiation for unfolding a solved metavariable body. -/
def ETm.instSpine (t : ETm) (ds : List EDim) (ts : List ETm) : ETm :=
  let ds1 := .var 0 :: ds.map (·.shift 0 1)
  let tsD := ts.map (·.dshift 0 1)
  let ts1 := .lvar 0 :: ts.map (·.tshift 0 1)
  match t with
  | .leaf l => .leaf l
  | .unOp op a => .unOp op (a.instSpine ds ts)
  | .binOp op a b => .binOp op (a.instSpine ds ts) (b.instSpine ds ts)
  | .lvar idx => ts.getD idx (.lvar idx)
  | .loop r => .loop (r.applySpine ds)
  | .merid a r => .merid (a.instSpine ds ts) (r.applySpine ds)
  | .squash x y r => .squash (x.instSpine ds ts) (y.instSpine ds ts) (r.applySpine ds)
  | .pi m x A B => .pi m x (A.instSpine ds ts) (B.instSpine ds ts1)
  | .sigma x A B => .sigma x (A.instSpine ds ts) (B.instSpine ds ts1)
  | .pathP i A a0 a1 => .pathP i (A.instSpine ds1 tsD) (a0.instSpine ds ts) (a1.instSpine ds ts)
  | .cPi x a b => .cPi x (a.instSpine ds ts) (b.instSpine ds ts1)
  | .cSigma x a b => .cSigma x (a.instSpine ds ts) (b.instSpine ds ts1)
  | .cPathP i a a0 a1 => .cPathP i (a.instSpine ds1 tsD) (a0.instSpine ds ts) (a1.instSpine ds ts)
  | .id A a0 a1 => .id (A.instSpine ds ts) (a0.instSpine ds ts) (a1.instSpine ds ts)
  | .cId a a0 a1 => .cId (a.instSpine ds ts) (a0.instSpine ds ts) (a1.instSpine ds ts)
  | .idIn φ p => .idIn (φ.applySpine ds) (p.instSpine ds ts)
  | .quot A x y R =>
      let ts2 := .lvar 0 :: .lvar 1 :: ts.map (·.tshift 0 2)
      .quot (A.instSpine ds ts) x y (R.instSpine ds ts2)
  | .cQuot a x y r =>
      let ts2 := .lvar 0 :: .lvar 1 :: ts.map (·.tshift 0 2)
      .cQuot (a.instSpine ds ts) x y (r.instSpine ds ts2)
  | .quotEq a0 a1 rel r =>
      .quotEq (a0.instSpine ds ts) (a1.instSpine ds ts) (rel.instSpine ds ts) (r.applySpine ds)
  | .quotTrunc x y p q r s =>
      .quotTrunc (x.instSpine ds ts) (y.instSpine ds ts) (p.instSpine ds ts) (q.instSpine ds ts)
        (r.applySpine ds) (s.applySpine ds)
  | .pushout A B C f g =>
      .pushout (A.instSpine ds ts) (B.instSpine ds ts) (C.instSpine ds ts)
        (f.instSpine ds ts) (g.instSpine ds ts)
  | .cPushout a b c f g =>
      .cPushout (a.instSpine ds ts) (b.instSpine ds ts) (c.instSpine ds ts)
        (f.instSpine ds ts) (g.instSpine ds ts)
  | .glueP f g c r =>
      .glueP (f.instSpine ds ts) (g.instSpine ds ts) (c.instSpine ds ts) (r.applySpine ds)
  | .lam x A b => .lam x (A.instSpine ds ts) (b.instSpine ds ts1)
  | .plam i b => .plam i (b.instSpine ds1 tsD)
  | .papp p r => .papp (p.instSpine ds ts) (r.applySpine ds)
  | .split φ a ψ b => .split (φ.applySpine ds) (a.instSpine ds ts) (ψ.applySpine ds) (b.instSpine ds ts)
  | .glue φ T e B => .glue (φ.applySpine ds) (T.instSpine ds ts) (e.instSpine ds ts) (B.instSpine ds ts)
  | .cGlue φ a e b => .cGlue (φ.applySpine ds) (a.instSpine ds ts) (e.instSpine ds ts) (b.instSpine ds ts)
  | .glueTm φ T e u B a =>
      .glueTm (φ.applySpine ds) (T.instSpine ds ts) (e.instSpine ds ts) (u.instSpine ds ts)
        (B.instSpine ds ts) (a.instSpine ds ts)
  | .unglue φ e B g => .unglue (φ.applySpine ds) (e.instSpine ds ts) (B.instSpine ds ts) (g.instSpine ds ts)
  | .com i A r r' φ j u b =>
      .com i (A.instSpine ds1 tsD) (r.applySpine ds) (r'.applySpine ds) (φ.applySpine ds) j
        (u.instSpine ds1 tsD) (b.instSpine ds ts)
  | .fhcom A r r' φ j u b =>
      .fhcom (A.instSpine ds ts) (r.applySpine ds) (r'.applySpine ds) (φ.applySpine ds) j
        (u.instSpine ds1 tsD) (b.instSpine ds ts)
  | .coe i A r r' b => .coe i (A.instSpine ds1 tsD) (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
  | .coeSusp i A r r' b => .coeSusp i (A.instSpine ds1 tsD) (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
  | .coeTrunc i A r r' b => .coeTrunc i (A.instSpine ds1 tsD) (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
  | .coeId i A a0 a1 r r' b =>
      .coeId i (A.instSpine ds1 tsD) (a0.instSpine ds1 tsD) (a1.instSpine ds1 tsD)
        (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
  | .coeQuot i A x y R r r' b =>
      let ts2D := .lvar 0 :: .lvar 1 :: ts.map (fun e => (e.dshift 0 1).tshift 0 2)
      .coeQuot i (A.instSpine ds1 tsD) x y (R.instSpine ds1 ts2D)
        (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
  | .coePushout i A B C f g r r' b =>
      .coePushout i (A.instSpine ds1 tsD) (B.instSpine ds1 tsD) (C.instSpine ds1 tsD)
        (f.instSpine ds1 tsD) (g.instSpine ds1 tsD)
        (r.applySpine ds) (r'.applySpine ds) (b.instSpine ds ts)
  | .hcom A r r' φ j u b =>
      .hcom (A.instSpine ds ts) (r.applySpine ds) (r'.applySpine ds) (φ.applySpine ds) j
        (u.instSpine ds1 tsD) (b.instSpine ds ts)
  | .emptyRec x C u => .emptyRec x (C.instSpine ds ts1) (u.instSpine ds ts)
  | .boolRec x C u u0 u1 => .boolRec x (C.instSpine ds ts1) (u.instSpine ds ts) (u0.instSpine ds ts) (u1.instSpine ds ts)
  | .natRec x C z k' r s u =>
      let ts2 := .lvar 0 :: .lvar 1 :: ts.map (·.tshift 0 2)
      .natRec x (C.instSpine ds ts1) (z.instSpine ds ts) k' r (s.instSpine ds ts2) (u.instSpine ds ts)
  | .sumRec x C a u0 b v u =>
      .sumRec x (C.instSpine ds ts1) a (u0.instSpine ds ts1) b (v.instSpine ds ts1) (u.instSpine ds ts)
  | .listRec x C z h t' r col xs =>
      let ts3 := .lvar 0 :: .lvar 1 :: .lvar 2 :: ts.map (·.tshift 0 3)
      .listRec x (C.instSpine ds ts1) (z.instSpine ds ts) h t' r (col.instSpine ds ts3) (xs.instSpine ds ts)
  | .s1Rec x C b i l sc =>
      .s1Rec x (C.instSpine ds ts1) (b.instSpine ds ts) i (l.instSpine ds1 tsD) (sc.instSpine ds ts)
  | .suspRec x C nT sT a i m sc =>
      let ts1D := .lvar 0 :: ts.map (fun e => (e.dshift 0 1).tshift 0 1)
      .suspRec x (C.instSpine ds ts1) (nT.instSpine ds ts) (sT.instSpine ds ts) a i
        (m.instSpine ds1 ts1D) (sc.instSpine ds ts)
  | .truncRec x C a f sq sc =>
      .truncRec x (C.instSpine ds ts1) a (f.instSpine ds ts1) (sq.instSpine ds ts) (sc.instSpine ds ts)
  | .idRec y p C A a0 d e =>
      let ts2 := .lvar 0 :: .lvar 1 :: ts.map (·.tshift 0 2)
      .idRec y p (C.instSpine ds ts2) (A.instSpine ds ts) (a0.instSpine ds ts)
        (d.instSpine ds ts) (e.instSpine ds ts)
  | .quotRec x C a f eq tr sc =>
      .quotRec x (C.instSpine ds ts1) a (f.instSpine ds ts1) (eq.instSpine ds ts)
        (tr.instSpine ds ts) (sc.instSpine ds ts)
  | .pushoutRec x M a fl b fr cp i fg sc =>
      let ts1D := .lvar 0 :: ts.map (fun e => (e.dshift 0 1).tshift 0 1)
      .pushoutRec x (M.instSpine ds ts1) a (fl.instSpine ds ts1) b (fr.instSpine ds ts1)
        cp i (fg.instSpine ds1 ts1D) (sc.instSpine ds ts)
  | .emeta mid ds' ts' => .emeta mid (ds'.map (·.applySpine ds)) (ts'.map (·.instSpine ds ts))

/-- Count occurrences of `.lvar target` inside `t` (for dual `let` sharing vs. zeta lowering). -/
def ETm.countVar (t : ETm) (target : Nat) : Nat :=
  match t with
  | .leaf _ | .loop _ => 0
  | .lvar k => if k == target then 1 else 0
  | .unOp _ a | .plam _ a | .papp a _ | .merid a _ | .idIn _ a => a.countVar target
  | .binOp _ a b | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b
  | .squash a b _ => a.countVar target + b.countVar target
  | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b | .lam _ a b =>
      a.countVar target + b.countVar (target + 1)
  | .quot a _ _ r | .cQuot a _ _ r =>
      a.countVar target + r.countVar (target + 2)
  | .quotEq a0 a1 rel _ =>
      a0.countVar target + a1.countVar target + rel.countVar target
  | .quotTrunc x y p q _ _ =>
      x.countVar target + y.countVar target + p.countVar target + q.countVar target
  | .coeQuot _ A _ _ R _ _ b =>
      A.countVar target + R.countVar (target + 2) + b.countVar target
  | .coePushout _ A B C f g _ _ b =>
      A.countVar target + B.countVar target + C.countVar target +
        f.countVar target + g.countVar target + b.countVar target
  | .emptyRec _ C u => C.countVar (target + 1) + u.countVar target
  | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .glue _ a b c | .cGlue _ a b c
  | .glueP a b c _
  | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c | .unglue _ a b c =>
      a.countVar target + b.countVar target + c.countVar target
  | .coeId _ a b c _ _ d =>
      a.countVar target + b.countVar target + c.countVar target + d.countVar target
  | .boolRec _ C u u0 u1 =>
      C.countVar (target + 1) + u.countVar target + u0.countVar target + u1.countVar target
  | .natRec _ C z _ _ s u =>
      C.countVar (target + 1) + z.countVar target + s.countVar (target + 2) + u.countVar target
  | .sumRec _ C _ u0 _ v u =>
      C.countVar (target + 1) + u0.countVar (target + 1) + v.countVar (target + 1) + u.countVar target
  | .listRec _ C z _ _ _ c xs =>
      C.countVar (target + 1) + z.countVar target + c.countVar (target + 3) + xs.countVar target
  | .s1Rec _ C b _ l sc =>
      C.countVar (target + 1) + b.countVar target + l.countVar target + sc.countVar target
  | .suspRec _ C nT sT _ _ m sc =>
      C.countVar (target + 1) + nT.countVar target + sT.countVar target + m.countVar (target + 1) + sc.countVar target
  | .truncRec _ C _ f sq sc =>
      C.countVar (target + 1) + f.countVar (target + 1) + sq.countVar target + sc.countVar target
  | .idRec _ _ C A a0 d e =>
      C.countVar (target + 2) + A.countVar target + a0.countVar target + d.countVar target + e.countVar target
  | .quotRec _ C _ f eq tr sc =>
      C.countVar (target + 1) + f.countVar (target + 1) + eq.countVar target + tr.countVar target + sc.countVar target
  | .pushoutRec _ M _ fl _ fr _ _ fg sc =>
      M.countVar (target + 1) + fl.countVar (target + 1) + fr.countVar (target + 1) +
        fg.countVar (target + 1) + sc.countVar target
  | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
      a.countVar target + b.countVar target + c.countVar target + d.countVar target + e.countVar target
  | .emeta _ _ ts => ts.foldl (fun acc x => acc + x.countVar target) 0

/-- Abstract occurrences of local variable `targetIdx` into binder `0` for motive inference. -/
def ETm.abstractVar (t : ETm) (depth targetIdx : Nat) : ETm :=
  match t with
  | .leaf l => .leaf l
  | .loop r => .loop r
  | .merid a r => .merid (a.abstractVar depth targetIdx) r
  | .squash x y r => .squash (x.abstractVar depth targetIdx) (y.abstractVar depth targetIdx) r
  | .lvar k =>
      if k == targetIdx + depth then .lvar depth
      else if k < depth then .lvar k
      else .lvar (k + 1)
  | .unOp op a => .unOp op (a.abstractVar depth targetIdx)
  | .binOp op a b => .binOp op (a.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
  | .pi m x a b => .pi m x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
  | .sigma x a b => .sigma x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
  | .cPi x a b => .cPi x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
  | .cSigma x a b => .cSigma x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
  | .lam x a b => .lam x (a.abstractVar depth targetIdx) (b.abstractVar (depth + 1) targetIdx)
  | .plam i b => .plam i (b.abstractVar depth targetIdx)
  | .papp p r => .papp (p.abstractVar depth targetIdx) r
  | .pathP i A a0 a1 =>
      .pathP i (A.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
  | .cPathP i a a0 a1 =>
      .cPathP i (a.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
  | .id A a0 a1 =>
      .id (A.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
  | .cId a a0 a1 =>
      .cId (a.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
  | .idIn φ p => .idIn φ (p.abstractVar depth targetIdx)
  | .quot A x y R => .quot (A.abstractVar depth targetIdx) x y (R.abstractVar (depth + 2) targetIdx)
  | .cQuot a x y r => .cQuot (a.abstractVar depth targetIdx) x y (r.abstractVar (depth + 2) targetIdx)
  | .quotEq a0 a1 rel r =>
      .quotEq (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx) (rel.abstractVar depth targetIdx) r
  | .quotTrunc x y p q r s =>
      .quotTrunc (x.abstractVar depth targetIdx) (y.abstractVar depth targetIdx)
        (p.abstractVar depth targetIdx) (q.abstractVar depth targetIdx) r s
  | .pushout A B C f g =>
      .pushout (A.abstractVar depth targetIdx) (B.abstractVar depth targetIdx)
        (C.abstractVar depth targetIdx) (f.abstractVar depth targetIdx) (g.abstractVar depth targetIdx)
  | .cPushout a b c f g =>
      .cPushout (a.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
        (c.abstractVar depth targetIdx) (f.abstractVar depth targetIdx) (g.abstractVar depth targetIdx)
  | .glueP f g c r =>
      .glueP (f.abstractVar depth targetIdx) (g.abstractVar depth targetIdx) (c.abstractVar depth targetIdx) r
  | .split φ a ψ b => .split φ (a.abstractVar depth targetIdx) ψ (b.abstractVar depth targetIdx)
  | .glue φ T e B => .glue φ (T.abstractVar depth targetIdx) (e.abstractVar depth targetIdx) (B.abstractVar depth targetIdx)
  | .cGlue φ a e b => .cGlue φ (a.abstractVar depth targetIdx) (e.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
  | .glueTm φ T e u B a =>
      .glueTm φ (T.abstractVar depth targetIdx) (e.abstractVar depth targetIdx)
        (u.abstractVar depth targetIdx) (B.abstractVar depth targetIdx) (a.abstractVar depth targetIdx)
  | .unglue φ e B g => .unglue φ (e.abstractVar depth targetIdx) (B.abstractVar depth targetIdx) (g.abstractVar depth targetIdx)
  | .com i A r r' φ j u b =>
      .com i (A.abstractVar depth targetIdx) r r' φ j (u.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
  | .fhcom A r r' φ j u b =>
      .fhcom (A.abstractVar depth targetIdx) r r' φ j (u.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
  | .coe i A r r' b => .coe i (A.abstractVar depth targetIdx) r r' (b.abstractVar depth targetIdx)
  | .coeSusp i A r r' b => .coeSusp i (A.abstractVar depth targetIdx) r r' (b.abstractVar depth targetIdx)
  | .coeTrunc i A r r' b => .coeTrunc i (A.abstractVar depth targetIdx) r r' (b.abstractVar depth targetIdx)
  | .coeId i A a0 a1 r r' b =>
      .coeId i (A.abstractVar depth targetIdx) (a0.abstractVar depth targetIdx) (a1.abstractVar depth targetIdx)
        r r' (b.abstractVar depth targetIdx)
  | .coeQuot i A x y R r r' b =>
      .coeQuot i (A.abstractVar depth targetIdx) x y (R.abstractVar (depth + 2) targetIdx)
        r r' (b.abstractVar depth targetIdx)
  | .coePushout i A B C f g r r' b =>
      .coePushout i (A.abstractVar depth targetIdx) (B.abstractVar depth targetIdx)
        (C.abstractVar depth targetIdx) (f.abstractVar depth targetIdx) (g.abstractVar depth targetIdx)
        r r' (b.abstractVar depth targetIdx)
  | .hcom A r r' φ j u b =>
      .hcom (A.abstractVar depth targetIdx) r r' φ j (u.abstractVar depth targetIdx) (b.abstractVar depth targetIdx)
  | .emptyRec x C u => .emptyRec x (C.abstractVar (depth + 1) targetIdx) (u.abstractVar depth targetIdx)
  | .boolRec x C u u0 u1 =>
      .boolRec x (C.abstractVar (depth + 1) targetIdx) (u.abstractVar depth targetIdx)
        (u0.abstractVar depth targetIdx) (u1.abstractVar depth targetIdx)
  | .natRec x C z k r s u =>
      .natRec x (C.abstractVar (depth + 1) targetIdx) (z.abstractVar depth targetIdx) k r
        (s.abstractVar (depth + 2) targetIdx) (u.abstractVar depth targetIdx)
  | .sumRec x C a u0 b v u =>
      .sumRec x (C.abstractVar (depth + 1) targetIdx) a (u0.abstractVar (depth + 1) targetIdx)
        b (v.abstractVar (depth + 1) targetIdx) (u.abstractVar depth targetIdx)
  | .listRec x C z h t' r col xs =>
      .listRec x (C.abstractVar (depth + 1) targetIdx) (z.abstractVar depth targetIdx) h t' r
        (col.abstractVar (depth + 3) targetIdx) (xs.abstractVar depth targetIdx)
  | .s1Rec x C b i l sc =>
      .s1Rec x (C.abstractVar (depth + 1) targetIdx) (b.abstractVar depth targetIdx) i
        (l.abstractVar depth targetIdx) (sc.abstractVar depth targetIdx)
  | .suspRec x C nT sT a i m sc =>
      .suspRec x (C.abstractVar (depth + 1) targetIdx) (nT.abstractVar depth targetIdx)
        (sT.abstractVar depth targetIdx) a i (m.abstractVar (depth + 1) targetIdx)
        (sc.abstractVar depth targetIdx)
  | .truncRec x C a f sq sc =>
      .truncRec x (C.abstractVar (depth + 1) targetIdx) a (f.abstractVar (depth + 1) targetIdx)
        (sq.abstractVar depth targetIdx) (sc.abstractVar depth targetIdx)
  | .idRec y p C A a0 d e =>
      .idRec y p (C.abstractVar (depth + 2) targetIdx) (A.abstractVar depth targetIdx)
        (a0.abstractVar depth targetIdx) (d.abstractVar depth targetIdx) (e.abstractVar depth targetIdx)
  | .quotRec x C a f eq tr sc =>
      .quotRec x (C.abstractVar (depth + 1) targetIdx) a (f.abstractVar (depth + 1) targetIdx)
        (eq.abstractVar depth targetIdx) (tr.abstractVar depth targetIdx) (sc.abstractVar depth targetIdx)
  | .pushoutRec x M a fl b fr cp i fg sc =>
      .pushoutRec x (M.abstractVar (depth + 1) targetIdx) a (fl.abstractVar (depth + 1) targetIdx)
        b (fr.abstractVar (depth + 1) targetIdx) cp i (fg.abstractVar (depth + 1) targetIdx)
        (sc.abstractVar depth targetIdx)
  | .emeta mid ds ts => .emeta mid ds (ts.map (·.abstractVar depth targetIdx))

/-- Occurs check for metavariable `id` inside `t`. -/
def ETm.occursMeta (t : ETm) (id : Nat) : Bool :=
  match t with
  | .leaf _ | .lvar _ | .loop _ => false
  | .unOp _ a | .plam _ a | .papp a _ | .merid a _ | .idIn _ a => a.occursMeta id
  | .binOp _ a b | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b
  | .lam _ a b | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b
  | .squash a b _ | .quot a _ _ b | .cQuot a _ _ b | .emptyRec _ a b =>
      a.occursMeta id || b.occursMeta id
  | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .quotEq a b c _ | .glueP a b c _
  | .coeQuot _ a _ _ b _ _ c | .glue _ a b c | .cGlue _ a b c
  | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c | .unglue _ a b c =>
      a.occursMeta id || b.occursMeta id || c.occursMeta id
  | .boolRec _ a b c d | .natRec _ a b _ _ c d | .sumRec _ a _ b _ c d | .quotTrunc a b c d _ _
  | .listRec _ a b _ _ _ c d | .s1Rec _ a b _ c d | .truncRec _ a _ b c d | .coeId _ a b c _ _ d =>
      a.occursMeta id || b.occursMeta id || c.occursMeta id || d.occursMeta id
  | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e
  | .suspRec _ a b c _ _ d e | .idRec _ _ a b c d e | .quotRec _ a _ b c d e
  | .pushoutRec _ a _ b _ c _ _ d e =>
      a.occursMeta id || b.occursMeta id || c.occursMeta id || d.occursMeta id || e.occursMeta id
  | .coePushout _ a b c d e _ _ f =>
      a.occursMeta id || b.occursMeta id || c.occursMeta id || d.occursMeta id || e.occursMeta id || f.occursMeta id
  | .emeta id' _ ts => id' == id || ts.any (·.occursMeta id)

/-- Check whether `t` contains any remaining `emeta`. -/
def ETm.hasAnyMeta (t : ETm) : Bool :=
  match t with
  | .leaf _ | .lvar _ | .loop _ => false
  | .unOp _ a | .plam _ a | .papp a _ | .merid a _ | .idIn _ a => a.hasAnyMeta
  | .binOp _ a b | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b
  | .lam _ a b | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b
  | .squash a b _ | .quot a _ _ b | .cQuot a _ _ b | .emptyRec _ a b =>
      a.hasAnyMeta || b.hasAnyMeta
  | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .quotEq a b c _ | .glueP a b c _
  | .coeQuot _ a _ _ b _ _ c | .glue _ a b c | .cGlue _ a b c
  | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c | .unglue _ a b c =>
      a.hasAnyMeta || b.hasAnyMeta || c.hasAnyMeta
  | .boolRec _ a b c d | .natRec _ a b _ _ c d | .sumRec _ a _ b _ c d | .quotTrunc a b c d _ _
  | .listRec _ a b _ _ _ c d | .s1Rec _ a b _ c d | .truncRec _ a _ b c d | .coeId _ a b c _ _ d =>
      a.hasAnyMeta || b.hasAnyMeta || c.hasAnyMeta || d.hasAnyMeta
  | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e
  | .suspRec _ a b c _ _ d e | .idRec _ _ a b c d e | .quotRec _ a _ b c d e
  | .pushoutRec _ a _ b _ c _ _ d e =>
      a.hasAnyMeta || b.hasAnyMeta || c.hasAnyMeta || d.hasAnyMeta || e.hasAnyMeta
  | .coePushout _ a b c d e _ _ f =>
      a.hasAnyMeta || b.hasAnyMeta || c.hasAnyMeta || d.hasAnyMeta || e.hasAnyMeta || f.hasAnyMeta
  | .emeta _ _ _ => true

/-- Substitute declaration universe level parameters across an `ETm`. -/
def ETm.lsubst (t : ETm) (sub : List (Name × ELvl)) : ETm :=
  if sub.isEmpty then t
  else
    match t with
    | .leaf l => .leaf (l.lsubst sub)
    | .lvar idx => .lvar idx
    | .loop r => .loop r
    | .merid a r => .merid (a.lsubst sub) r
    | .squash x y r => .squash (x.lsubst sub) (y.lsubst sub) r
    | .unOp op a => .unOp op (a.lsubst sub)
    | .binOp op a b => .binOp op (a.lsubst sub) (b.lsubst sub)
    | .pi m x A B => .pi m x (A.lsubst sub) (B.lsubst sub)
    | .sigma x A B => .sigma x (A.lsubst sub) (B.lsubst sub)
    | .pathP i A a0 a1 => .pathP i (A.lsubst sub) (a0.lsubst sub) (a1.lsubst sub)
    | .cPi x a b => .cPi x (a.lsubst sub) (b.lsubst sub)
    | .cSigma x a b => .cSigma x (a.lsubst sub) (b.lsubst sub)
    | .cPathP i a a0 a1 => .cPathP i (a.lsubst sub) (a0.lsubst sub) (a1.lsubst sub)
    | .id A a0 a1 => .id (A.lsubst sub) (a0.lsubst sub) (a1.lsubst sub)
    | .cId a a0 a1 => .cId (a.lsubst sub) (a0.lsubst sub) (a1.lsubst sub)
    | .idIn φ p => .idIn φ (p.lsubst sub)
    | .quot A x y R => .quot (A.lsubst sub) x y (R.lsubst sub)
    | .cQuot a x y r => .cQuot (a.lsubst sub) x y (r.lsubst sub)
    | .quotEq a0 a1 rel r => .quotEq (a0.lsubst sub) (a1.lsubst sub) (rel.lsubst sub) r
    | .quotTrunc x y p q r s => .quotTrunc (x.lsubst sub) (y.lsubst sub) (p.lsubst sub) (q.lsubst sub) r s
    | .pushout A B C f g => .pushout (A.lsubst sub) (B.lsubst sub) (C.lsubst sub) (f.lsubst sub) (g.lsubst sub)
    | .cPushout a b c f g => .cPushout (a.lsubst sub) (b.lsubst sub) (c.lsubst sub) (f.lsubst sub) (g.lsubst sub)
    | .glueP f g c r => .glueP (f.lsubst sub) (g.lsubst sub) (c.lsubst sub) r
    | .lam x A b => .lam x (A.lsubst sub) (b.lsubst sub)
    | .plam i b => .plam i (b.lsubst sub)
    | .papp p r => .papp (p.lsubst sub) r
    | .split φ a ψ b => .split φ (a.lsubst sub) ψ (b.lsubst sub)
    | .glue φ T e B => .glue φ (T.lsubst sub) (e.lsubst sub) (B.lsubst sub)
    | .cGlue φ a e b => .cGlue φ (a.lsubst sub) (e.lsubst sub) (b.lsubst sub)
    | .glueTm φ T e u B a =>
        .glueTm φ (T.lsubst sub) (e.lsubst sub) (u.lsubst sub) (B.lsubst sub) (a.lsubst sub)
    | .unglue φ e B g => .unglue φ (e.lsubst sub) (B.lsubst sub) (g.lsubst sub)
    | .com i A r r' φ j u b => .com i (A.lsubst sub) r r' φ j (u.lsubst sub) (b.lsubst sub)
    | .fhcom A r r' φ j u b => .fhcom (A.lsubst sub) r r' φ j (u.lsubst sub) (b.lsubst sub)
    | .coe i A r r' b => .coe i (A.lsubst sub) r r' (b.lsubst sub)
    | .coeSusp i A r r' b => .coeSusp i (A.lsubst sub) r r' (b.lsubst sub)
    | .coeTrunc i A r r' b => .coeTrunc i (A.lsubst sub) r r' (b.lsubst sub)
    | .coeId i A a0 a1 r r' b =>
        .coeId i (A.lsubst sub) (a0.lsubst sub) (a1.lsubst sub) r r' (b.lsubst sub)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (A.lsubst sub) x y (R.lsubst sub) r r' (b.lsubst sub)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (A.lsubst sub) (B.lsubst sub) (C.lsubst sub) (f.lsubst sub) (g.lsubst sub) r r' (b.lsubst sub)
    | .hcom A r r' φ j u b => .hcom (A.lsubst sub) r r' φ j (u.lsubst sub) (b.lsubst sub)
    | .emptyRec x C u => .emptyRec x (C.lsubst sub) (u.lsubst sub)
    | .boolRec x C u u0 u1 => .boolRec x (C.lsubst sub) (u.lsubst sub) (u0.lsubst sub) (u1.lsubst sub)
    | .natRec x C z k r s u => .natRec x (C.lsubst sub) (z.lsubst sub) k r (s.lsubst sub) (u.lsubst sub)
    | .sumRec x C a u0 b v u => .sumRec x (C.lsubst sub) a (u0.lsubst sub) b (v.lsubst sub) (u.lsubst sub)
    | .listRec x C z h t' r col xs =>
        .listRec x (C.lsubst sub) (z.lsubst sub) h t' r (col.lsubst sub) (xs.lsubst sub)
    | .s1Rec x C b i l sc => .s1Rec x (C.lsubst sub) (b.lsubst sub) i (l.lsubst sub) (sc.lsubst sub)
    | .suspRec x C nT sT a i m sc =>
        .suspRec x (C.lsubst sub) (nT.lsubst sub) (sT.lsubst sub) a i (m.lsubst sub) (sc.lsubst sub)
    | .truncRec x C a f sq sc =>
        .truncRec x (C.lsubst sub) a (f.lsubst sub) (sq.lsubst sub) (sc.lsubst sub)
    | .idRec y p C A a0 d e =>
        .idRec y p (C.lsubst sub) (A.lsubst sub) (a0.lsubst sub) (d.lsubst sub) (e.lsubst sub)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (C.lsubst sub) a (f.lsubst sub) (eq.lsubst sub) (tr.lsubst sub) (sc.lsubst sub)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x (M.lsubst sub) a (fl.lsubst sub) b (fr.lsubst sub) cp i (fg.lsubst sub) (sc.lsubst sub)
    | .emeta mid ds ts => .emeta mid ds (ts.map (·.lsubst sub))

/-- Check whether `t` contains any unsolved `ELvl.lmeta`. -/
def ETm.hasAnyLvlMeta (t : ETm) : Bool :=
  match t with
  | .leaf l => l.hasAnyLvlMeta
  | .lvar _ | .loop _ => false
  | .unOp _ a | .plam _ a | .papp a _ | .merid a _ | .idIn _ a => a.hasAnyLvlMeta
  | .binOp _ a b | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b
  | .lam _ a b | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b
  | .squash a b _ | .quot a _ _ b | .cQuot a _ _ b | .emptyRec _ a b =>
      a.hasAnyLvlMeta || b.hasAnyLvlMeta
  | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .quotEq a b c _ | .glueP a b c _
  | .coeQuot _ a _ _ b _ _ c | .glue _ a b c | .cGlue _ a b c
  | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c | .unglue _ a b c =>
      a.hasAnyLvlMeta || b.hasAnyLvlMeta || c.hasAnyLvlMeta
  | .boolRec _ a b c d | .natRec _ a b _ _ c d | .sumRec _ a _ b _ c d | .quotTrunc a b c d _ _
  | .listRec _ a b _ _ _ c d | .s1Rec _ a b _ c d | .truncRec _ a _ b c d | .coeId _ a b c _ _ d =>
      a.hasAnyLvlMeta || b.hasAnyLvlMeta || c.hasAnyLvlMeta || d.hasAnyLvlMeta
  | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e
  | .suspRec _ a b c _ _ d e | .idRec _ _ a b c d e | .quotRec _ a _ b c d e
  | .pushoutRec _ a _ b _ c _ _ d e =>
      a.hasAnyLvlMeta || b.hasAnyLvlMeta || c.hasAnyLvlMeta || d.hasAnyLvlMeta || e.hasAnyLvlMeta
  | .coePushout _ a b c d e _ _ f =>
      a.hasAnyLvlMeta || b.hasAnyLvlMeta || c.hasAnyLvlMeta || d.hasAnyLvlMeta || e.hasAnyLvlMeta || f.hasAnyLvlMeta
  | .emeta _ _ ts => ts.any ETm.hasAnyLvlMeta

/-- Substitute `inTrunc (lvar 0)` into motive `C` (matching `TSub.inTruncSub` in core syntax). -/
def eInTruncSub (C : ETm) : ETm :=
  (C.tshift 1 1).tsubst1 0 (.unOp .inTrunc (.lvar 0))

/-- Substitute `quotIn (lvar 0)` into motive `C` (matching `TSub.quotInSub` in core syntax). -/
def eQuotInSub (C : ETm) : ETm :=
  (C.tshift 1 1).tsubst1 0 (.unOp .quotIn (.lvar 0))

/-- Substitute `inlP (lvar 0)` into motive `M` (matching `TSub.inlPSub` in core syntax). -/
def eInlPSub (M : ETm) : ETm :=
  (M.tshift 1 1).tsubst1 0 (.unOp .inlP (.lvar 0))

/-- Substitute `inrP (lvar 0)` into motive `M` (matching `TSub.inrPSub` in core syntax). -/
def eInrPSub (M : ETm) : ETm :=
  (M.tshift 1 1).tsubst1 0 (.unOp .inrP (.lvar 0))

/-- Substitute `glueP f g (lvar 0) (var 0)` into motive `M` (matching `TSub.gluePSub` in core syntax). -/
def eGluePSub (f g M : ETm) : ETm :=
  ((M.dshift 0 1).tshift 1 1).tsubst1 0
    (.glueP ((f.dshift 0 1).tshift 0 1) ((g.dshift 0 1).tshift 0 1) (.lvar 0) (.var 0))

/-- Reflexivity abbreviation `reflId a0 := idIn [0 = 0] (<_> a0)` in `ETm`. -/
def eReflId (a0 : ETm) : ETm :=
  .idIn (.eq .zero .zero) (.plam ['_'] (a0.dshift 0 1))

/-- Capture-avoiding simultaneous substitution of `(u1, u0)` for de Bruijn variables `(1, 0)` in `C`. -/
def ETm.tsubst2 (C u1 u0 : ETm) : ETm :=
  (C.tsubst1 0 (u0.tshift 0 1)).tsubst1 0 u1

/-- Derived `truncSqTy A C` in `ETm` matching `Feijoa.Syntax.truncSqTy` exactly:
    `Π (x : Trunc A) (y : Trunc A) (u : C[x]) (v : C[y]). PathP (i. C[squash x y i]) u v`. -/
def eTruncSqTy (A C : ETm) : ETm :=
  let tA0 := ETm.unOp .trunc A
  let tA1 := ETm.unOp .trunc (A.tshift 0 1)
  let Cx := C.tshift 0 1
  let Cy := (C.tshift 1 1).tshift 0 1
  let Csq := ((C.dshift 0 1).tshift 1 4).tsubst1 0 (.squash (.lvar 3) (.lvar 2) (.var 0))
  .pi .explicit ['_', 'x'] tA0
    (.pi .explicit ['_', 'y'] tA1
      (.pi .explicit ['_', 'u'] Cx
        (.pi .explicit ['_', 'v'] Cy
          (.pathP ['_', 'i'] Csq (.lvar 1) (.lvar 0)))))

/-- Derived `quotEqTy A R C f` in `ETm` matching `Feijoa.Syntax.quotEqTy` exactly:
    `Π (a0 : A) (a1 : A) (rel : R[a0, a1]). PathP (i. C[quotEq a0 a1 rel i]) (f[a0]) (f[a1])`. -/
def eQuotEqTy (A R C f : ETm) : ETm :=
  let Ceq := ((C.dshift 0 1).tshift 1 3).tsubst1 0 (.quotEq (.lvar 2) (.lvar 1) (.lvar 0) (.var 0))
  let fa0 := (f.tshift 1 3).tsubst1 0 (.lvar 2)
  let fa1 := (f.tshift 1 3).tsubst1 0 (.lvar 1)
  .pi .explicit ['_', 'a', '0'] A
    (.pi .explicit ['_', 'a', '1'] (A.tshift 0 1)
      (.pi .explicit ['_', 'r', 'e', 'l'] R
        (.pathP ['_', 'i'] Ceq fa0 fa1)))

/-- Derived `quotSetTy A R C` in `ETm` matching `Feijoa.Syntax.quotSetTy` exactly:
    `Π (x y : Q) (p q : PathP (_. Q) x y) (u : C[x]) (v : C[y])
       (hp : PathP (j. C[p @ j]) u v) (hq : PathP (j. C[q @ j]) u v).
       PathP (i. PathP (j. C[quotTrunc x y p q i j]) u v) hp hq`. -/
def eQuotSetTy (A R C : ETm) : ETm :=
  let Q : ETm := .quot A ['_', 'x'] ['_', 'y'] R
  let Q1 := Q.tshift 0 1
  let Q2d := (Q.dshift 0 1).tshift 0 2
  let Q3d := (Q.dshift 0 1).tshift 0 3
  let Cx := (C.tshift 1 4).tsubst1 0 (.lvar 3)
  let Cy := (C.tshift 1 5).tsubst1 0 (.lvar 3)
  let Cp := ((C.dshift 0 1).tshift 1 6).tsubst1 0 (.papp (.lvar 3) (.var 0))
  let Cq := ((C.dshift 0 1).tshift 1 7).tsubst1 0 (.papp (.lvar 3) (.var 0))
  let Ctr := ((C.dshift 0 2).tshift 1 8).tsubst1 0
    (.quotTrunc (.lvar 7) (.lvar 6) (.lvar 5) (.lvar 4) (.var 1) (.var 0))
  .pi .explicit ['_', 'x'] Q
    (.pi .explicit ['_', 'y'] Q1
      (.pi .explicit ['_', 'p'] (.pathP ['_'] Q2d (.lvar 1) (.lvar 0))
        (.pi .explicit ['_', 'q'] (.pathP ['_'] Q3d (.lvar 2) (.lvar 1))
          (.pi .explicit ['_', 'u'] Cx
            (.pi .explicit ['_', 'v'] Cy
              (.pi .explicit ['_', 'h', 'p'] (.pathP ['_', 'j'] Cp (.lvar 1) (.lvar 0))
                (.pi .explicit ['_', 'h', 'q'] (.pathP ['_', 'j'] Cq (.lvar 2) (.lvar 1))
                  (.pathP ['_', 'i']
                    (.pathP ['_', 'j'] Ctr (.lvar 3) (.lvar 2))
                    (.lvar 1) (.lvar 0)))))))))

/-- Contractible-fiber `Equiv A B` type matching `Feijoa.Syntax.equivTy` exactly. -/
def mkEquivTy (A B : ETm) : ETm :=
  let hfiber (A' B' fn b : ETm) : ETm :=
    .sigma ['x'] A'
      (.pathP ['_'] ((B'.dshift 0 1).tshift 0 1) (.binOp .app (fn.tshift 0 1) (.lvar 0)) (b.tshift 0 1))
  let isContr (C : ETm) : ETm :=
    .sigma ['c'] C
      (.pi .explicit ['w'] (C.tshift 0 1)
        (.pathP ['_'] (((C.dshift 0 1).tshift 0 1).tshift 0 1) (.lvar 1) (.lvar 0)))
  let isEquiv (A' B' fn : ETm) : ETm :=
    .pi .explicit ['y'] B' (isContr (hfiber (A'.tshift 0 1) (B'.tshift 0 1) (fn.tshift 0 1) (.lvar 0)))
  .sigma ['f'] (.pi .explicit ['x'] A (B.tshift 0 1)) (isEquiv (A.tshift 0 1) (B.tshift 0 1) (.lvar 0))

/-! ## 5. Global, Local & Metavariable State Structures -/

/-- Global declaration info tracked across topologically ordered `V2` modules. -/
structure GlobalInfo where
  mod : ModName
  name : Name
  levelParams : List Name := []
  ty : ETm
  modes : List BinderMode
  body? : Option ETm -- `some` only for transparent `def`
  structMeta? : Option V2StructMeta := none

/-- Convert elaboration `GlobalInfo` list to `V2MetaEnv` for shared `resolveStructField`. -/
def globalsToMetaEnv (globals : List GlobalInfo) : V2MetaEnv :=
  globals.map fun g =>
    { mod := g.mod, name := g.name, modes := g.modes,
      levelArity := g.levelParams.length, structMeta? := g.structMeta? }

/-- Local variable entry (`val? = some e` for definitional `let` bindings). -/
structure LocalEntry where
  name : Name
  ty : ETm
  val? : Option ETm := none

/-- Scoped cubical metavariable created in context `(d, Φ, n)` with optional expected type. -/
structure MetaEntry where
  id : Nat
  d : Nat
  Φ : List ECof
  n : Nat
  ty? : Option ETm := none
  sol : Option ETm := none

/-- Postponed unification constraint retaining its exact `(d, Φ, lctx)` context. -/
structure PostponedConstraint where
  d : Nat
  Φ : List ECof
  lctx : List LocalEntry
  lhs : ETm
  rhs : ETm

/-- Recorded open goal / named hole for `refine` and `feijoa check --goals` inspection. -/
structure OpenGoal where
  metaId : Nat
  mod : ModName
  decl : Name
  span : Span
  holeName : Option Name
  dctx : List Name
  Φ : List ECof
  lctx : List LocalEntry
  target : ETm

/-- Mutable-threaded elaboration state for one declaration. -/
structure ElabState where
  metas : List MetaEntry := []
  nextId : Nat := 0
  lvlMetas : List (Nat × Option ELvl) := []
  nextLvlId : Nat := 0
  postponed : List PostponedConstraint := []
  postponedLvls : List (ELvl × ELvl) := []
  reifiedBaseLvls : List Nat := []
  sawFaceBlock : Bool := false
  sawScopeEscape : Bool := false
  allowHoles : Bool := false
  recordedGoals : List OpenGoal := []

def lookupMeta (st : ElabState) (id : Nat) : Option MetaEntry :=
  st.metas.find? (·.id == id)

def solveMetaEntry (st : ElabState) (id : Nat) (sol : ETm) : ElabState :=
  { st with metas := st.metas.map fun m => if m.id == id then { m with sol := some sol } else m }

def lookupLvlMeta (st : ElabState) (id : Nat) : Option (Option ELvl) :=
  (st.lvlMetas.find? (·.1 == id)).map Prod.snd

def solveLvlMeta (st : ElabState) (id : Nat) (sol : ELvl) : ElabState :=
  { st with lvlMetas := st.lvlMetas.map fun p => if p.1 == id then (p.1, some sol) else p }

def freshLvlMeta (st : ElabState) : ElabState × Nat × ELvl :=
  let id := st.nextLvlId
  ({ st with lvlMetas := (id, none) :: st.lvlMetas, nextLvlId := id + 1 }, id, .lmeta id)

def freshLvlMetas (st : ElabState) : Nat → ElabState × List ELvl
  | 0 => (st, [])
  | k + 1 =>
      let (st1, _, l) := freshLvlMeta st
      let (st2, ls) := freshLvlMetas st1 k
      (st2, l :: ls)

def countSolvedMetas (st : ElabState) : Nat :=
  st.metas.foldl (fun acc m => if m.sol.isSome then acc + 1 else acc) 0

def countSolvedLvlMetas (st : ElabState) : Nat :=
  st.lvlMetas.foldl (fun acc p => if p.2.isSome then acc + 1 else acc) 0

/-- Result of a fuel-bounded `V2` front-end loop (`Issue #21`).
    Separating `.outOfFuel` at the type level prevents any caller from silently
    treating budget exhaustion as a completed normalization or unification result. -/
inductive BudgetRes (α : Type) where
  | ok (val : α)
  | outOfFuel
  deriving Repr, DecidableEq

namespace BudgetRes

def bind {α β : Type} : BudgetRes α → (α → BudgetRes β) → BudgetRes β
  | .ok a, f => f a
  | .outOfFuel, _ => .outOfFuel

def map {α β : Type} (f : α → β) : BudgetRes α → BudgetRes β
  | .ok a => .ok (f a)
  | .outOfFuel => .outOfFuel

def toExcept {α : Type} (mod : ModName) (decl : Name) (sp : Span) :
    BudgetRes α → Except V2ElabErr α
  | .ok a => .ok a
  | .outOfFuel => .error (.outOfFuel mod decl sp)

def getD {α : Type} (fallback : α) : BudgetRes α → α
  | .ok a => a
  | .outOfFuel => fallback

def seqList {α : Type} : List (BudgetRes α) → BudgetRes (List α)
  | [] => .ok []
  | r :: rs => r.bind fun x => (seqList rs).map (x :: ·)

end BudgetRes

instance : Monad BudgetRes where
  pure := BudgetRes.ok
  bind := BudgetRes.bind

def zonkLvlStep (expand : ELvl → BudgetRes ELvl) (st : ElabState) : ELvl → BudgetRes ELvl
  | .zero => .ok .zero
  | .lparam x => .ok (.lparam x)
  | .succ a => (zonkLvlStep expand st a).map .succ
  | .lmax a b =>
      (zonkLvlStep expand st a).bind fun a' =>
        (zonkLvlStep expand st b).map fun b' => ELvl.mkLMax a' b'
  | .lmeta id =>
      match lookupLvlMeta st id with
      | some (some sol) => expand sol
      | _ => .ok (.lmeta id)

def zonkLvl (fuel : Nat) (st : ElabState) (l : ELvl) : BudgetRes ELvl :=
  match fuel with
  | 0 => (zonkLvlStep (fun _ => .outOfFuel) st l).map ELvl.norm
  | fuel + 1 => (zonkLvlStep (zonkLvl fuel st) st l).map ELvl.norm

def ELeaf.zonk (fuel : Nat) (st : ElabState) : ELeaf → BudgetRes ELeaf
  | .u l => (zonkLvl fuel st l).map .u
  | .cEmpty l => (zonkLvl fuel st l).map .cEmpty
  | .cUnit l => (zonkLvl fuel st l).map .cUnit
  | .cBool l => (zonkLvl fuel st l).map .cBool
  | .cNat l => (zonkLvl fuel st l).map .cNat
  | .cS1 l => (zonkLvl fuel st l).map .cS1
  | .cU l j => (zonkLvl fuel st l).bind fun l' => (zonkLvl fuel st j).map (.cU l')
  | .gvar m? nm ls => (BudgetRes.seqList (ls.map (zonkLvl fuel st))).map (fun ls' => .gvar m? nm ls')
  | other => .ok other

def freshMeta (st : ElabState) (d : Nat) (Φ : List ECof) (n : Nat) (ty? : Option ETm := none) :
    ElabState × ETm :=
  let id := st.nextId
  let ds := (List.range d).map EDim.var
  let ts := (List.range n).map ETm.lvar
  let entry : MetaEntry := { id := id, d := d, Φ := Φ, n := n, ty? := ty?, sol := none }
  ({ st with metas := entry :: st.metas, nextId := id + 1 }, .emeta id ds ts)

/-- One structural pass unfolding solved metavariables across unbounded AST depth;
    calls `expand` only when a solved meta body itself may contain chained metas. -/
def zonkStep (expand : ETm → BudgetRes ETm) (lvlFuel : Nat) (st : ElabState) : ETm → BudgetRes ETm
  | .leaf l => (l.zonk lvlFuel st).map .leaf
  | .lvar idx => .ok (.lvar idx)
  | .loop r => .ok (.loop r)
  | .merid a r => (zonkStep expand lvlFuel st a).map fun a' => .merid a' r
  | .squash x y r => do
      return .squash (← zonkStep expand lvlFuel st x) (← zonkStep expand lvlFuel st y) r
  | .unOp op a => (zonkStep expand lvlFuel st a).map (.unOp op)
  | .binOp op a b => do
      return .binOp op (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st b)
  | .pi m x A B => do
      return .pi m x (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st B)
  | .sigma x A B => do
      return .sigma x (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st B)
  | .pathP i A a0 a1 => do
      return .pathP i (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1)
  | .cPi x a b => do
      return .cPi x (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st b)
  | .cSigma x a b => do
      return .cSigma x (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st b)
  | .cPathP i a a0 a1 => do
      return .cPathP i (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1)
  | .id A a0 a1 => do
      return .id (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1)
  | .cId a a0 a1 => do
      return .cId (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1)
  | .idIn φ p => (zonkStep expand lvlFuel st p).map (.idIn φ)
  | .quot A x y R => do
      return .quot (← zonkStep expand lvlFuel st A) x y (← zonkStep expand lvlFuel st R)
  | .cQuot a x y r => do
      return .cQuot (← zonkStep expand lvlFuel st a) x y (← zonkStep expand lvlFuel st r)
  | .quotEq a0 a1 rel r => do
      return .quotEq (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1) (← zonkStep expand lvlFuel st rel) r
  | .quotTrunc x y p q r s => do
      return .quotTrunc (← zonkStep expand lvlFuel st x) (← zonkStep expand lvlFuel st y)
        (← zonkStep expand lvlFuel st p) (← zonkStep expand lvlFuel st q) r s
  | .pushout A B C f g => do
      return .pushout (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st B)
        (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st g)
  | .cPushout a b c f g => do
      return .cPushout (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st b)
        (← zonkStep expand lvlFuel st c) (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st g)
  | .glueP f g c r => do
      return .glueP (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st g)
        (← zonkStep expand lvlFuel st c) r
  | .lam x A b => do
      return .lam x (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st b)
  | .plam i b => (zonkStep expand lvlFuel st b).map (.plam i)
  | .papp p r => (zonkStep expand lvlFuel st p).map fun p' => .papp p' r
  | .split φ a ψ b => do
      return .split φ (← zonkStep expand lvlFuel st a) ψ (← zonkStep expand lvlFuel st b)
  | .glue φ T e B => do
      return .glue φ (← zonkStep expand lvlFuel st T) (← zonkStep expand lvlFuel st e) (← zonkStep expand lvlFuel st B)
  | .cGlue φ a e b => do
      return .cGlue φ (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st e) (← zonkStep expand lvlFuel st b)
  | .glueTm φ T e u B a => do
      return .glueTm φ (← zonkStep expand lvlFuel st T) (← zonkStep expand lvlFuel st e) (← zonkStep expand lvlFuel st u)
        (← zonkStep expand lvlFuel st B) (← zonkStep expand lvlFuel st a)
  | .unglue φ e B g => do
      return .unglue φ (← zonkStep expand lvlFuel st e) (← zonkStep expand lvlFuel st B) (← zonkStep expand lvlFuel st g)
  | .com i A r r' φ j u b => do
      return .com i (← zonkStep expand lvlFuel st A) r r' φ j (← zonkStep expand lvlFuel st u) (← zonkStep expand lvlFuel st b)
  | .fhcom A r r' φ j u b => do
      return .fhcom (← zonkStep expand lvlFuel st A) r r' φ j (← zonkStep expand lvlFuel st u) (← zonkStep expand lvlFuel st b)
  | .coe i A r r' b => do
      return .coe i (← zonkStep expand lvlFuel st A) r r' (← zonkStep expand lvlFuel st b)
  | .coeSusp i A r r' b => do
      return .coeSusp i (← zonkStep expand lvlFuel st A) r r' (← zonkStep expand lvlFuel st b)
  | .coeTrunc i A r r' b => do
      return .coeTrunc i (← zonkStep expand lvlFuel st A) r r' (← zonkStep expand lvlFuel st b)
  | .coeId i A a0 a1 r r' b => do
      return .coeId i (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1) r r' (← zonkStep expand lvlFuel st b)
  | .coeQuot i A x y R r r' b => do
      return .coeQuot i (← zonkStep expand lvlFuel st A) x y (← zonkStep expand lvlFuel st R) r r' (← zonkStep expand lvlFuel st b)
  | .coePushout i A B C f g r r' b => do
      return .coePushout i (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st B)
        (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st g)
        r r' (← zonkStep expand lvlFuel st b)
  | .hcom A r r' φ j u b => do
      return .hcom (← zonkStep expand lvlFuel st A) r r' φ j (← zonkStep expand lvlFuel st u) (← zonkStep expand lvlFuel st b)
  | .emptyRec x C u => do
      return .emptyRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st u)
  | .boolRec x C u u0 u1 => do
      return .boolRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st u) (← zonkStep expand lvlFuel st u0) (← zonkStep expand lvlFuel st u1)
  | .natRec x C z0 k r s u => do
      return .natRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st z0) k r (← zonkStep expand lvlFuel st s) (← zonkStep expand lvlFuel st u)
  | .sumRec x C a u0 b v u => do
      return .sumRec x (← zonkStep expand lvlFuel st C) a (← zonkStep expand lvlFuel st u0) b (← zonkStep expand lvlFuel st v) (← zonkStep expand lvlFuel st u)
  | .listRec x C z0 h t' r col xs => do
      return .listRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st z0) h t' r
        (← zonkStep expand lvlFuel st col) (← zonkStep expand lvlFuel st xs)
  | .s1Rec x C b i l sc => do
      return .s1Rec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st b) i (← zonkStep expand lvlFuel st l) (← zonkStep expand lvlFuel st sc)
  | .suspRec x C nT sT a i m sc => do
      return .suspRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st nT) (← zonkStep expand lvlFuel st sT) a i
        (← zonkStep expand lvlFuel st m) (← zonkStep expand lvlFuel st sc)
  | .truncRec x C a f sq sc => do
      return .truncRec x (← zonkStep expand lvlFuel st C) a (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st sq) (← zonkStep expand lvlFuel st sc)
  | .idRec y p C A a0 d e => do
      return .idRec y p (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st a0)
        (← zonkStep expand lvlFuel st d) (← zonkStep expand lvlFuel st e)
  | .quotRec x C a f eq tr sc => do
      return .quotRec x (← zonkStep expand lvlFuel st C) a (← zonkStep expand lvlFuel st f)
        (← zonkStep expand lvlFuel st eq) (← zonkStep expand lvlFuel st tr) (← zonkStep expand lvlFuel st sc)
  | .pushoutRec x M a fl b fr cp i fg sc => do
      return .pushoutRec x (← zonkStep expand lvlFuel st M) a (← zonkStep expand lvlFuel st fl)
        b (← zonkStep expand lvlFuel st fr) cp i (← zonkStep expand lvlFuel st fg) (← zonkStep expand lvlFuel st sc)
  | .emeta id ds ts => do
      let ts' ← BudgetRes.seqList (ts.map (zonkStep expand lvlFuel st))
      match lookupMeta st id with
      | some m =>
          match m.sol with
          | some sol => expand (sol.instSpine ds ts')
          | none => .ok (.emeta id ds ts')
      | none => .ok (.emeta id ds ts')

/-- Unfold all solved metavariables in `t` across unbounded AST depth, bounding meta-chain
    expansion depth by `fuel` and reporting `.outOfFuel` if a solved chain exceeds `fuel`. -/
def zonk (fuel : Nat) (st : ElabState) (t : ETm) : BudgetRes ETm :=
  match fuel with
  | 0 => zonkStep (fun _ => .outOfFuel) 0 st t
  | fuel + 1 => zonkStep (zonk fuel st) (fuel + 1) st t

/-! ## 6. Canonical `ETm → SExpr` Emission (Rejecting Any Unsolved Meta) -/

def edimToSDim (dNames : List Name) : EDim → SDim
  | .zero => .zero
  | .one => .one
  | .var i => .var (dNames.getD i ['_', 'd'])

def ecofToSCof (dNames : List Name) : ECof → SCof
  | .eq r s => .eq (edimToSDim dNames r) (edimToSDim dNames s)
  | .or a b => .or (ecofToSCof dNames a) (ecofToSCof dNames b)
  | .and a b => .and (ecofToSCof dNames a) (ecofToSCof dNames b)
  | .all a =>
      let fresh := pickFreshAvoiding freshCofName dNames dNames.length
      .all fresh (ecofToSCof (fresh :: dNames) a)

def eleafToSExpr (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span) (st : ElabState) :
    ELeaf → Except V2ElabErr SExpr
  | .empty => .ok .empty | .unit => .ok .unit | .bool => .ok .bool | .nat => .ok .nat | .s1 => .ok .s1
  | .u l => do return .u (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cEmpty l => do return .cEmpty (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cUnit l => do return .cUnit (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cBool l => do return .cBool (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cNat l => do return .cNat (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cS1 l => do return .cS1 (← (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp)
  | .cU l j => do
      let l' ← (zonkLvl fuel st l).toExcept mod decl sp
      let j' ← (zonkLvl fuel st j).toExcept mod decl sp
      return .cU (← l'.toSLvl mod decl sp) (← j'.toSLvl mod decl sp)
  | .tt => .ok .tt | .true => .ok .true | .false => .ok .false | .zero => .ok .zero
  | .natLit k => .ok (.natLit k)
  | .nil => .ok .nil | .base => .ok .base | .north => .ok .north | .south => .ok .south | .abort => .ok .abort
  | .gvar none nm ls => do
      let sls ← ls.mapM fun l => do (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp
      .ok (.var nm sls)
  | .gvar (some m) nm ls => do
      let sls ← ls.mapM fun l => do (← (zonkLvl fuel st l).toExcept mod decl sp).toSLvl mod decl sp
      .ok (.qvar m nm sls)

def eleafToSExprDisplay (st : ElabState) : ELeaf → SExpr
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cEmpty l => .cEmpty ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cUnit l => .cUnit ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cBool l => .cBool ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cNat l => .cNat ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cS1 l => .cS1 ((zonkLvl 16 st l).getD l).toSLvlDisplay
  | .cU l j => .cU ((zonkLvl 16 st l).getD l).toSLvlDisplay ((zonkLvl 16 st j).getD j).toSLvlDisplay
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero
  | .natLit k => .natLit k
  | .nil => .nil | .base => .base | .north => .north | .south => .south | .abort => .abort
  | .gvar none nm ls => .var nm (ls.map fun l => ((zonkLvl 16 st l).getD l).toSLvlDisplay)
  | .gvar (some m) nm ls => .qvar m nm (ls.map fun l => ((zonkLvl 16 st l).getD l).toSLvlDisplay)

def eunOpToSExpr : EUnOp → SExpr → SExpr
  | .el, a => .el a | .lift, a => .lift a | .list, a => .list a | .cList, a => .cList a
  | .susp, a => .susp a | .cSusp, a => .cSusp a
  | .trunc, a => .trunc a | .cTrunc, a => .cTrunc a | .inTrunc, a => .inTrunc a
  | .quotIn, a => .quotIn a
  | .inlP, a => .inlP a | .inrP, a => .inrP a
  | .succ, a => .succ a | .inl, a => .inl a | .inr, a => .inr a
  | .fst, a => .fst a | .snd, a => .snd a

def ebinOpToSExpr : EBinOp → SExpr → SExpr → SExpr
  | .sum, a, b => .sum a b | .cSum, a, b => .cSum a b
  | .cons, a, b => .cons a b | .pair, a, b => .pair a b
  | .app, a, b => .app a b | .ann, a, b => .ann a b

/-! ### Emission hygiene (defect `D4`, 2026-11-26 review)

`ETm` refers to binders by de Bruijn index; canonical `V1` `SExpr` refers to them by name and
resolves a name to its **nearest** binder. Zeta-expanded `let`, solved implicit arguments,
generated binder names and inferred motives can all place a reference to an outer binder under
an inner binder of the same name. Printing such a reference by name would silently retarget it,
so emission refuses with `nameCapture` instead of producing a different program. -/

/-- `true` iff the name at de Bruijn position `idx` is also bound at a nearer position. -/
def nameShadowedAt (names : List Name) (idx : Nat) : Bool :=
  (names.take idx).any (fun n => nameEq n (names.getD idx []))

/-- The captured dimension name, if printing `r` by name would resolve to a nearer binder. -/
def edimCaptured (dNames : List Name) : EDim → Option Name
  | .var i => if nameShadowedAt dNames i then some (dNames.getD i []) else none
  | _ => none

/-- The first captured dimension name inside a cofibration (mirrors `ecofToSCof` naming). -/
def ecofCaptured (dNames : List Name) : ECof → Option Name
  | .eq r s =>
      match edimCaptured dNames r with
      | some n => some n
      | none => edimCaptured dNames s
  | .or a b | .and a b =>
      match ecofCaptured dNames a with
      | some n => some n
      | none => ecofCaptured dNames b
  | .all a => ecofCaptured (pickFreshAvoiding freshCofName dNames dNames.length :: dNames) a

/-- Convert a zonked `ETm` to canonical `V1` `SExpr`, reporting the exact metavariable error
    (`metaFaceEscape` / `metaScopeEscape` / `unsolvedMeta` / `unsolvedLvlMeta`) if any meta remains,
    and `nameCapture` if printing a de Bruijn reference by name would resolve to a nearer binder. -/
def etmToSExpr (fuel : Nat) (mod : ModName) (decl : Name) (sp : Span) (st : ElabState)
    (dNames tNames : List Name) (t : ETm) : Except V2ElabErr SExpr :=
  let dimS (dNames : List Name) (r : EDim) : Except V2ElabErr SDim :=
    match edimCaptured dNames r with
    | some nm => .error (.nameCapture mod decl sp nm)
    | none => .ok (edimToSDim dNames r)
  let cofS (dNames : List Name) (φ : ECof) : Except V2ElabErr SCof :=
    match ecofCaptured dNames φ with
    | some nm => .error (.nameCapture mod decl sp nm)
    | none => .ok (ecofToSCof dNames φ)
  let rec go (dNames tNames : List Name) : ETm → Except V2ElabErr SExpr
    | .leaf (.gvar none nm ls) =>
        -- An unqualified global printed under a local binder of the same name would be captured.
        if tNames.any (fun n => nameEq n nm) then .error (.nameCapture mod decl sp nm)
        else eleafToSExpr fuel mod decl sp st (.gvar none nm ls)
    | .leaf l => eleafToSExpr fuel mod decl sp st l
    | .unOp op a => do return eunOpToSExpr op (← go dNames tNames a)
    | .binOp op a b => do return ebinOpToSExpr op (← go dNames tNames a) (← go dNames tNames b)
    | .lvar idx =>
        if nameShadowedAt tNames idx then .error (.nameCapture mod decl sp (tNames.getD idx []))
        else .ok (.var (tNames.getD idx ['_', 'v']))
    | .loop r => do return .loop (← dimS dNames r)
    | .merid a r => do return .merid (← go dNames tNames a) (← dimS dNames r)
    | .squash x y r => do return .squash (← go dNames tNames x) (← go dNames tNames y) (← dimS dNames r)
    | .pi _ x A B => do return .pi x (← go dNames tNames A) (← go dNames (x :: tNames) B)
    | .sigma x A B => do return .sigma x (← go dNames tNames A) (← go dNames (x :: tNames) B)
    | .pathP i A a0 a1 => do
        return .pathP i (← go (i :: dNames) tNames A) (← go dNames tNames a0) (← go dNames tNames a1)
    | .cPi x a b => do return .cPi x (← go dNames tNames a) (← go dNames (x :: tNames) b)
    | .cSigma x a b => do return .cSigma x (← go dNames tNames a) (← go dNames (x :: tNames) b)
    | .cPathP i a a0 a1 => do
        return .cPathP i (← go (i :: dNames) tNames a) (← go dNames tNames a0) (← go dNames tNames a1)
    | .id A a0 a1 => do
        return .id (← go dNames tNames A) (← go dNames tNames a0) (← go dNames tNames a1)
    | .cId a a0 a1 => do
        return .cId (← go dNames tNames a) (← go dNames tNames a0) (← go dNames tNames a1)
    | .idIn φ p => do
        return .idIn (← cofS dNames φ) (← go dNames tNames p)
    | .quot A x y R => do
        return .quot (← go dNames tNames A) x y (← go dNames (y :: x :: tNames) R)
    | .cQuot a x y r => do
        return .cQuot (← go dNames tNames a) x y (← go dNames (y :: x :: tNames) r)
    | .quotEq a0 a1 rel r => do
        return .quotEq (← go dNames tNames a0) (← go dNames tNames a1) (← go dNames tNames rel) (← dimS dNames r)
    | .quotTrunc x y p q r s => do
        return .quotTrunc (← go dNames tNames x) (← go dNames tNames y) (← go dNames tNames p)
          (← go dNames tNames q) (← dimS dNames r) (← dimS dNames s)
    | .pushout A B C f g => do
        return .pushout (← go dNames tNames A) (← go dNames tNames B) (← go dNames tNames C)
          (← go dNames tNames f) (← go dNames tNames g)
    | .cPushout a b c f g => do
        return .cPushout (← go dNames tNames a) (← go dNames tNames b) (← go dNames tNames c)
          (← go dNames tNames f) (← go dNames tNames g)
    | .glueP f g c r => do
        return .glueP (← go dNames tNames f) (← go dNames tNames g) (← go dNames tNames c) (← dimS dNames r)
    | .lam x A b => do return .lam x (← go dNames tNames A) (← go dNames (x :: tNames) b)
    | .plam i b => do return .plam i (← go (i :: dNames) tNames b)
    | .papp p r => do return .papp (← go dNames tNames p) (← dimS dNames r)
    | .split φ a ψ b => do
        return .split (← cofS dNames φ) (← go dNames tNames a) (← cofS dNames ψ) (← go dNames tNames b)
    | .glue φ T e B => do
        return .glue (← cofS dNames φ) (← go dNames tNames T) (← go dNames tNames e) (← go dNames tNames B)
    | .cGlue φ a e b => do
        return .cGlue (← cofS dNames φ) (← go dNames tNames a) (← go dNames tNames e) (← go dNames tNames b)
    | .glueTm φ T e u B a => do
        return .glueTm (← cofS dNames φ) (← go dNames tNames T) (← go dNames tNames e)
          (← go dNames tNames u) (← go dNames tNames B) (← go dNames tNames a)
    | .unglue φ e B g => do
        return .unglue (← cofS dNames φ) (← go dNames tNames e) (← go dNames tNames B) (← go dNames tNames g)
    | .com i A r r' φ j u b => do
        return .com i (← go (i :: dNames) tNames A) (← dimS dNames r) (← dimS dNames r')
          (← cofS dNames φ) j (← go (j :: dNames) tNames u) (← go dNames tNames b)
    | .fhcom A r r' φ j u b => do
        return .fhcom (← go dNames tNames A) (← dimS dNames r) (← dimS dNames r')
          (← cofS dNames φ) j (← go (j :: dNames) tNames u) (← go dNames tNames b)
    | .coe i A r r' b => do
        return .coe i (← go (i :: dNames) tNames A) (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coeSusp i A r r' b => do
        return .coeSusp i (← go (i :: dNames) tNames A) (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coeTrunc i A r r' b => do
        return .coeTrunc i (← go (i :: dNames) tNames A) (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coeId i A a0 a1 r r' b => do
        return .coeId i (← go (i :: dNames) tNames A) (← go (i :: dNames) tNames a0)
          (← go (i :: dNames) tNames a1) (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coeQuot i A x y R r r' b => do
        return .coeQuot i (← go (i :: dNames) tNames A) x y (← go (i :: dNames) (y :: x :: tNames) R)
          (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .coePushout i A B C f g r r' b => do
        return .coePushout i (← go (i :: dNames) tNames A) (← go (i :: dNames) tNames B)
          (← go (i :: dNames) tNames C) (← go (i :: dNames) tNames f) (← go (i :: dNames) tNames g)
          (← dimS dNames r) (← dimS dNames r') (← go dNames tNames b)
    | .hcom A r r' φ j u b => do
        return .hcom (← go dNames tNames A) (← dimS dNames r) (← dimS dNames r')
          (← cofS dNames φ) j (← go (j :: dNames) tNames u) (← go dNames tNames b)
    | .emptyRec x C u => do return .emptyRec x (← go dNames (x :: tNames) C) (← go dNames tNames u)
    | .boolRec x C u u0 u1 => do
        return .boolRec x (← go dNames (x :: tNames) C) (← go dNames tNames u)
          (← go dNames tNames u0) (← go dNames tNames u1)
    | .natRec x C z k r s u => do
        return .natRec x (← go dNames (x :: tNames) C) (← go dNames tNames z) k r
          (← go dNames (r :: k :: tNames) s) (← go dNames tNames u)
    | .sumRec x C a u0 b v u => do
        return .sumRec x (← go dNames (x :: tNames) C) a (← go dNames (a :: tNames) u0)
          b (← go dNames (b :: tNames) v) (← go dNames tNames u)
    | .listRec x C z h t' r col xs => do
        return .listRec x (← go dNames (x :: tNames) C) (← go dNames tNames z) h t' r
          (← go dNames (r :: t' :: h :: tNames) col) (← go dNames tNames xs)
    | .s1Rec x C b i l sc => do
        return .s1Rec x (← go dNames (x :: tNames) C) (← go dNames tNames b) i
          (← go (i :: dNames) tNames l) (← go dNames tNames sc)
    | .suspRec x C nT sT a i m sc => do
        return .suspRec x (← go dNames (x :: tNames) C) (← go dNames tNames nT) (← go dNames tNames sT)
          a i (← go (i :: dNames) (a :: tNames) m) (← go dNames tNames sc)
    | .truncRec x C a f sq sc => do
        return .truncRec x (← go dNames (x :: tNames) C) a (← go dNames (a :: tNames) f)
          (← go dNames tNames sq) (← go dNames tNames sc)
    | .idRec y p C A a0 d e => do
        return .idRec y p (← go dNames (p :: y :: tNames) C) (← go dNames tNames A)
          (← go dNames tNames a0) (← go dNames tNames d) (← go dNames tNames e)
    | .quotRec x C a f eq tr sc => do
        return .quotRec x (← go dNames (x :: tNames) C) a (← go dNames (a :: tNames) f)
          (← go dNames tNames eq) (← go dNames tNames tr) (← go dNames tNames sc)
    | .pushoutRec x M a fl b fr cp i fg sc => do
        return .pushoutRec x (← go dNames (x :: tNames) M) a (← go dNames (a :: tNames) fl)
          b (← go dNames (b :: tNames) fr) cp i (← go (i :: dNames) (cp :: tNames) fg)
          (← go dNames tNames sc)
    | .emeta id _ _ =>
        if st.sawFaceBlock then .error (.metaFaceEscape mod decl sp id)
        else if st.sawScopeEscape then .error (.metaScopeEscape mod decl sp id)
        else .error (.unsolvedMeta mod decl sp id)
  go dNames tNames t

/-- Display-only `ETm → SExpr` conversion for `--goals` and diagnostics (prints unsolved metas as `?_<id>`). -/
def etmToSExprDisplay (st : ElabState) (dNames tNames : List Name) (t : ETm) : SExpr :=
  let rec go (dNames tNames : List Name) : ETm → SExpr
    | .leaf l => eleafToSExprDisplay st l
    | .unOp op a => eunOpToSExpr op (go dNames tNames a)
    | .binOp op a b => ebinOpToSExpr op (go dNames tNames a) (go dNames tNames b)
    | .lvar idx => .var (tNames.getD idx ['_', 'v'])
    | .loop r => .loop (edimToSDim dNames r)
    | .merid a r => .merid (go dNames tNames a) (edimToSDim dNames r)
    | .squash x y r => .squash (go dNames tNames x) (go dNames tNames y) (edimToSDim dNames r)
    | .pi _ x A B => .pi x (go dNames tNames A) (go dNames (x :: tNames) B)
    | .sigma x A B => .sigma x (go dNames tNames A) (go dNames (x :: tNames) B)
    | .pathP i A a0 a1 => .pathP i (go (i :: dNames) tNames A) (go dNames tNames a0) (go dNames tNames a1)
    | .cPi x a b => .cPi x (go dNames tNames a) (go dNames (x :: tNames) b)
    | .cSigma x a b => .cSigma x (go dNames tNames a) (go dNames (x :: tNames) b)
    | .cPathP i a a0 a1 => .cPathP i (go (i :: dNames) tNames a) (go dNames tNames a0) (go dNames tNames a1)
    | .id A a0 a1 => .id (go dNames tNames A) (go dNames tNames a0) (go dNames tNames a1)
    | .cId a a0 a1 => .cId (go dNames tNames a) (go dNames tNames a0) (go dNames tNames a1)
    | .idIn φ p => .idIn (ecofToSCof dNames φ) (go dNames tNames p)
    | .quot A x y R => .quot (go dNames tNames A) x y (go dNames (y :: x :: tNames) R)
    | .cQuot a x y r => .cQuot (go dNames tNames a) x y (go dNames (y :: x :: tNames) r)
    | .quotEq a0 a1 rel r =>
        .quotEq (go dNames tNames a0) (go dNames tNames a1) (go dNames tNames rel) (edimToSDim dNames r)
    | .quotTrunc x y p q r s =>
        .quotTrunc (go dNames tNames x) (go dNames tNames y) (go dNames tNames p) (go dNames tNames q)
          (edimToSDim dNames r) (edimToSDim dNames s)
    | .pushout A B C f g =>
        .pushout (go dNames tNames A) (go dNames tNames B) (go dNames tNames C)
          (go dNames tNames f) (go dNames tNames g)
    | .cPushout a b c f g =>
        .cPushout (go dNames tNames a) (go dNames tNames b) (go dNames tNames c)
          (go dNames tNames f) (go dNames tNames g)
    | .glueP f g c r =>
        .glueP (go dNames tNames f) (go dNames tNames g) (go dNames tNames c) (edimToSDim dNames r)
    | .lam x A b => .lam x (go dNames tNames A) (go dNames (x :: tNames) b)
    | .plam i b => .plam i (go (i :: dNames) tNames b)
    | .papp p r => .papp (go dNames tNames p) (edimToSDim dNames r)
    | .split φ a ψ b => .split (ecofToSCof dNames φ) (go dNames tNames a) (ecofToSCof dNames ψ) (go dNames tNames b)
    | .glue φ T e B => .glue (ecofToSCof dNames φ) (go dNames tNames T) (go dNames tNames e) (go dNames tNames B)
    | .cGlue φ a e b => .cGlue (ecofToSCof dNames φ) (go dNames tNames a) (go dNames tNames e) (go dNames tNames b)
    | .glueTm φ T e u B a =>
        .glueTm (ecofToSCof dNames φ) (go dNames tNames T) (go dNames tNames e)
          (go dNames tNames u) (go dNames tNames B) (go dNames tNames a)
    | .unglue φ e B g => .unglue (ecofToSCof dNames φ) (go dNames tNames e) (go dNames tNames B) (go dNames tNames g)
    | .com i A r r' φ j u b =>
        .com i (go (i :: dNames) tNames A) (edimToSDim dNames r) (edimToSDim dNames r')
          (ecofToSCof dNames φ) j (go (j :: dNames) tNames u) (go dNames tNames b)
    | .fhcom A r r' φ j u b =>
        .fhcom (go dNames tNames A) (edimToSDim dNames r) (edimToSDim dNames r')
          (ecofToSCof dNames φ) j (go (j :: dNames) tNames u) (go dNames tNames b)
    | .coe i A r r' b =>
        .coe i (go (i :: dNames) tNames A) (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coeSusp i A r r' b =>
        .coeSusp i (go (i :: dNames) tNames A) (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coeTrunc i A r r' b =>
        .coeTrunc i (go (i :: dNames) tNames A) (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coeId i A a0 a1 r r' b =>
        .coeId i (go (i :: dNames) tNames A) (go (i :: dNames) tNames a0) (go (i :: dNames) tNames a1)
          (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (go (i :: dNames) tNames A) x y (go (i :: dNames) (y :: x :: tNames) R)
          (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (go (i :: dNames) tNames A) (go (i :: dNames) tNames B) (go (i :: dNames) tNames C)
          (go (i :: dNames) tNames f) (go (i :: dNames) tNames g)
          (edimToSDim dNames r) (edimToSDim dNames r') (go dNames tNames b)
    | .hcom A r r' φ j u b =>
        .hcom (go dNames tNames A) (edimToSDim dNames r) (edimToSDim dNames r')
          (ecofToSCof dNames φ) j (go (j :: dNames) tNames u) (go dNames tNames b)
    | .emptyRec x C u => .emptyRec x (go dNames (x :: tNames) C) (go dNames tNames u)
    | .boolRec x C u u0 u1 =>
        .boolRec x (go dNames (x :: tNames) C) (go dNames tNames u) (go dNames tNames u0) (go dNames tNames u1)
    | .natRec x C z k r s u =>
        .natRec x (go dNames (x :: tNames) C) (go dNames tNames z) k r (go dNames (r :: k :: tNames) s) (go dNames tNames u)
    | .sumRec x C a u0 b v u =>
        .sumRec x (go dNames (x :: tNames) C) a (go dNames (a :: tNames) u0) b (go dNames (b :: tNames) v) (go dNames tNames u)
    | .listRec x C z h t' r col xs =>
        .listRec x (go dNames (x :: tNames) C) (go dNames tNames z) h t' r
          (go dNames (r :: t' :: h :: tNames) col) (go dNames tNames xs)
    | .s1Rec x C b i l sc =>
        .s1Rec x (go dNames (x :: tNames) C) (go dNames tNames b) i (go (i :: dNames) tNames l) (go dNames tNames sc)
    | .suspRec x C nT sT a i m sc =>
        .suspRec x (go dNames (x :: tNames) C) (go dNames tNames nT) (go dNames tNames sT)
          a i (go (i :: dNames) (a :: tNames) m) (go dNames tNames sc)
    | .truncRec x C a f sq sc =>
        .truncRec x (go dNames (x :: tNames) C) a (go dNames (a :: tNames) f)
          (go dNames tNames sq) (go dNames tNames sc)
    | .idRec y p C A a0 d e =>
        .idRec y p (go dNames (p :: y :: tNames) C) (go dNames tNames A)
          (go dNames tNames a0) (go dNames tNames d) (go dNames tNames e)
    | .quotRec x C a f eq tr sc =>
        .quotRec x (go dNames (x :: tNames) C) a (go dNames (a :: tNames) f)
          (go dNames tNames eq) (go dNames tNames tr) (go dNames tNames sc)
    | .pushoutRec x M a fl b fr cp i fg sc =>
        .pushoutRec x (go dNames (x :: tNames) M) a (go dNames (a :: tNames) fl)
          b (go dNames (b :: tNames) fr) cp i (go (i :: dNames) (cp :: tNames) fg) (go dNames tNames sc)
    | .emeta id _ _ => .var ('?' :: '_' :: natToChars id)
  go dNames tNames ((zonk 16 st t).getD t)

/-- Display-ready goal record returned by `inspectV2CharGoals` (`feijoa check --goals`). -/
structure DisplayGoal where
  mod : ModName
  decl : Name
  span : Span
  holeName : Option Name
  dims : List Name
  faces : List SCof
  locals : List (Name × SExpr)
  target : SExpr
  deriving Repr

/-- Convert an `OpenGoal` into a `DisplayGoal` with fully zonked `SExpr` types. -/
def openGoalToDisplay (st : ElabState) (g : OpenGoal) : DisplayGoal :=
  let rec convLocals : List LocalEntry → List (Name × SExpr)
    | [] => []
    | le :: rest =>
        let restNames := rest.map (·.name)
        (le.name, etmToSExprDisplay st g.dctx restNames le.ty) :: convLocals rest
  let tNames := g.lctx.map (·.name)
  { mod := g.mod
    decl := g.decl
    span := g.span
    holeName := g.holeName
    dims := g.dctx.reverse
    faces := g.Φ.reverse.map (ecofToSCof g.dctx)
    locals := (convLocals g.lctx).reverse
    target := etmToSExprDisplay st g.dctx tNames g.target }

/-! ## 6. Canonical `V1` `SExpr` → `ETm` Converter (for `V3` Hint-Assisted Cache Reuse) -/

/-- Convert a surface `SLvl` directly to `ELvl` (zero `String`, strictly constructive). -/
def slvlToELvl : SLvl → ELvl
  | .nat n => ELvl.ofNat n
  | .var x => .lparam x
  | .succ l => .succ (slvlToELvl l)
  | .lmax a b => .lmax (slvlToELvl a) (slvlToELvl b)

/-- Find the 0-based de Bruijn index of `nm` in a binder name list, rejecting `wildcardName`
    to match `Feijoa.Frontend.lookupLocal`. -/
def lookupNameIdx (nm : Name) : List Name → Option Nat
  | [] => none
  | x :: xs =>
      if nameEq nm wildcardName then none
      else if nameEq x nm then some 0
      else (lookupNameIdx nm xs).map (· + 1)

/-- Convert a surface `SDim` into an `EDim` under `dNames`. -/
def sdimToEDim (dNames : List Name) : SDim → Option EDim
  | .zero => some .zero
  | .one => some .one
  | .var x => (lookupNameIdx x dNames).map .var

/-- Convert a surface `SCof` into an `ECof` under `dNames`. -/
def scofToECof (dNames : List Name) : SCof → Option ECof
  | .eq r s => do return .eq (← sdimToEDim dNames r) (← sdimToEDim dNames s)
  | .or a b => do return .or (← scofToECof dNames a) (← scofToECof dNames b)
  | .and a b => do return .and (← scofToECof dNames a) (← scofToECof dNames b)
  | .all i a => do return .all (← scofToECof (i :: dNames) a)

/-- Convert a canonical `V1` `SExpr` back into `ETm` so cached `V1` hints can populate
    `GlobalInfo` for downstream `V2` modules without re-elaborating unchanged dependencies. -/
def sexprToETm (dNames tNames : List Name) : SExpr → Option ETm
  | .empty => some (.leaf .empty)
  | .unit => some (.leaf .unit)
  | .bool => some (.leaf .bool)
  | .nat => some (.leaf .nat)
  | .s1 => some (.leaf .s1)
  | .u l => some (.leaf (.u (slvlToELvl l)))
  | .cEmpty l => some (.leaf (.cEmpty (slvlToELvl l)))
  | .cUnit l => some (.leaf (.cUnit (slvlToELvl l)))
  | .cBool l => some (.leaf (.cBool (slvlToELvl l)))
  | .cNat l => some (.leaf (.cNat (slvlToELvl l)))
  | .cS1 l => some (.leaf (.cS1 (slvlToELvl l)))
  | .cU l j => some (.leaf (.cU (slvlToELvl l) (slvlToELvl j)))
  | .tt => some (.leaf .tt)
  | .true => some (.leaf .true)
  | .false => some (.leaf .false)
  | .zero => some (.leaf .zero)
  | .natLit k => some (.leaf (.natLit k))
  | .nil => some (.leaf .nil)
  | .base => some (.leaf .base)
  | .north => some (.leaf .north)
  | .south => some (.leaf .south)
  | .abort => some (.leaf .abort)
  | .var nm ls =>
      match ls, lookupNameIdx nm tNames with
      | [], some idx => some (.lvar idx)
      | _, _ => some (.leaf (.gvar none nm (ls.map slvlToELvl)))
  | .qvar mod nm ls => some (.leaf (.gvar (some mod) nm (ls.map slvlToELvl)))
  | .el a => (sexprToETm dNames tNames a).map (.unOp .el)
  | .lift a => (sexprToETm dNames tNames a).map (.unOp .lift)
  | .list a => (sexprToETm dNames tNames a).map (.unOp .list)
  | .cList a => (sexprToETm dNames tNames a).map (.unOp .cList)
  | .susp a => (sexprToETm dNames tNames a).map (.unOp .susp)
  | .cSusp a => (sexprToETm dNames tNames a).map (.unOp .cSusp)
  | .trunc a => (sexprToETm dNames tNames a).map (.unOp .trunc)
  | .cTrunc a => (sexprToETm dNames tNames a).map (.unOp .cTrunc)
  | .inTrunc a => (sexprToETm dNames tNames a).map (.unOp .inTrunc)
  | .quotIn a => (sexprToETm dNames tNames a).map (.unOp .quotIn)
  | .inlP a => (sexprToETm dNames tNames a).map (.unOp .inlP)
  | .inrP a => (sexprToETm dNames tNames a).map (.unOp .inrP)
  | .succ a => (sexprToETm dNames tNames a).map (.unOp .succ)
  | .inl a => (sexprToETm dNames tNames a).map (.unOp .inl)
  | .inr a => (sexprToETm dNames tNames a).map (.unOp .inr)
  | .fst a => (sexprToETm dNames tNames a).map (.unOp .fst)
  | .snd a => (sexprToETm dNames tNames a).map (.unOp .snd)
  | .sum a b => do return .binOp .sum (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .cSum a b => do return .binOp .cSum (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .cons a b => do return .binOp .cons (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .pair a b => do return .binOp .pair (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .app a b => do return .binOp .app (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .ann a b => do return .binOp .ann (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
  | .loop r => (sdimToEDim dNames r).map .loop
  | .merid a r => do return .merid (← sexprToETm dNames tNames a) (← sdimToEDim dNames r)
  | .squash x y r => do return .squash (← sexprToETm dNames tNames x) (← sexprToETm dNames tNames y) (← sdimToEDim dNames r)
  | .pi x a b => do return .pi .explicit x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .sigma x a b => do return .sigma x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .pathP i a a0 a1 => do
      return .pathP i (← sexprToETm (i :: dNames) tNames a)
        (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
  | .cPi x a b => do return .cPi x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .cSigma x a b => do return .cSigma x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .cPathP i a a0 a1 => do
      return .cPathP i (← sexprToETm (i :: dNames) tNames a)
        (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
  | .id a a0 a1 => do
      return .id (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
  | .cId a a0 a1 => do
      return .cId (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
  | .idIn φ p => do return .idIn (← scofToECof dNames φ) (← sexprToETm dNames tNames p)
  | .quot a x y R => do
      return .quot (← sexprToETm dNames tNames a) x y (← sexprToETm dNames (y :: x :: tNames) R)
  | .cQuot a x y r => do
      return .cQuot (← sexprToETm dNames tNames a) x y (← sexprToETm dNames (y :: x :: tNames) r)
  | .quotEq a0 a1 rel r => do
      return .quotEq (← sexprToETm dNames tNames a0) (← sexprToETm dNames tNames a1)
        (← sexprToETm dNames tNames rel) (← sdimToEDim dNames r)
  | .quotTrunc x y p q r s => do
      return .quotTrunc (← sexprToETm dNames tNames x) (← sexprToETm dNames tNames y)
        (← sexprToETm dNames tNames p) (← sexprToETm dNames tNames q)
        (← sdimToEDim dNames r) (← sdimToEDim dNames s)
  | .pushout a b c f g => do
      return .pushout (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
        (← sexprToETm dNames tNames c) (← sexprToETm dNames tNames f) (← sexprToETm dNames tNames g)
  | .cPushout a b c f g => do
      return .cPushout (← sexprToETm dNames tNames a) (← sexprToETm dNames tNames b)
        (← sexprToETm dNames tNames c) (← sexprToETm dNames tNames f) (← sexprToETm dNames tNames g)
  | .glueP f g c r => do
      return .glueP (← sexprToETm dNames tNames f) (← sexprToETm dNames tNames g)
        (← sexprToETm dNames tNames c) (← sdimToEDim dNames r)
  | .lam x a b => do return .lam x (← sexprToETm dNames tNames a) (← sexprToETm dNames (x :: tNames) b)
  | .plam i b => do return .plam i (← sexprToETm (i :: dNames) tNames b)
  | .papp p r => do return .papp (← sexprToETm dNames tNames p) (← sdimToEDim dNames r)
  | .split φ t ψ u => do
      return .split (← scofToECof dNames φ) (← sexprToETm dNames tNames t)
        (← scofToECof dNames ψ) (← sexprToETm dNames tNames u)
  | .glue φ T e B => do
      return .glue (← scofToECof dNames φ) (← sexprToETm dNames tNames T)
        (← sexprToETm dNames tNames e) (← sexprToETm dNames tNames B)
  | .cGlue φ t e b => do
      return .cGlue (← scofToECof dNames φ) (← sexprToETm dNames tNames t)
        (← sexprToETm dNames tNames e) (← sexprToETm dNames tNames b)
  | .glueTm φ T e t B a => do
      return .glueTm (← scofToECof dNames φ) (← sexprToETm dNames tNames T)
        (← sexprToETm dNames tNames e) (← sexprToETm dNames tNames t)
        (← sexprToETm dNames tNames B) (← sexprToETm dNames tNames a)
  | .unglue φ e B g => do
      return .unglue (← scofToECof dNames φ) (← sexprToETm dNames tNames e)
        (← sexprToETm dNames tNames B) (← sexprToETm dNames tNames g)
  | .com i A r r' φ j t b => do
      return .com i (← sexprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r')
        (← scofToECof dNames φ) j (← sexprToETm (j :: dNames) tNames t)
        (← sexprToETm dNames tNames b)
  | .fhcom A r r' φ j t b => do
      return .fhcom (← sexprToETm dNames tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r')
        (← scofToECof dNames φ) j (← sexprToETm (j :: dNames) tNames t)
        (← sexprToETm dNames tNames b)
  | .coe i A r r' b => do
      return .coe i (← sexprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coeSusp i A r r' b => do
      return .coeSusp i (← sexprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coeTrunc i A r r' b => do
      return .coeTrunc i (← sexprToETm (i :: dNames) tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coeId i A a0 a1 r r' b => do
      return .coeId i (← sexprToETm (i :: dNames) tNames A)
        (← sexprToETm (i :: dNames) tNames a0) (← sexprToETm (i :: dNames) tNames a1)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coeQuot i A x y R r r' b => do
      return .coeQuot i (← sexprToETm (i :: dNames) tNames A) x y
        (← sexprToETm (i :: dNames) (y :: x :: tNames) R)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .coePushout i A B C f g r r' b => do
      return .coePushout i (← sexprToETm (i :: dNames) tNames A) (← sexprToETm (i :: dNames) tNames B)
        (← sexprToETm (i :: dNames) tNames C) (← sexprToETm (i :: dNames) tNames f)
        (← sexprToETm (i :: dNames) tNames g)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r') (← sexprToETm dNames tNames b)
  | .hcom A r r' φ j t b => do
      return .hcom (← sexprToETm dNames tNames A)
        (← sdimToEDim dNames r) (← sdimToEDim dNames r')
        (← scofToECof dNames φ) j (← sexprToETm (j :: dNames) tNames t)
        (← sexprToETm dNames tNames b)
  | .emptyRec x C t => do
      return .emptyRec x (← sexprToETm dNames (x :: tNames) C) (← sexprToETm dNames tNames t)
  | .boolRec x C t u0 u1 => do
      return .boolRec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames t) (← sexprToETm dNames tNames u0) (← sexprToETm dNames tNames u1)
  | .natRec x C z k r s t => do
      return .natRec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames z) k r (← sexprToETm dNames (r :: k :: tNames) s)
        (← sexprToETm dNames tNames t)
  | .sumRec x C a u b v t => do
      return .sumRec x (← sexprToETm dNames (x :: tNames) C)
        a (← sexprToETm dNames (a :: tNames) u)
        b (← sexprToETm dNames (b :: tNames) v) (← sexprToETm dNames tNames t)
  | .listRec x C z h t r c xs => do
      return .listRec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames z) h t r (← sexprToETm dNames (r :: t :: h :: tNames) c)
        (← sexprToETm dNames tNames xs)
  | .s1Rec x C b i l sc => do
      return .s1Rec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames b) i (← sexprToETm (i :: dNames) tNames l) (← sexprToETm dNames tNames sc)
  | .suspRec x C nT sT a i m sc => do
      return .suspRec x (← sexprToETm dNames (x :: tNames) C)
        (← sexprToETm dNames tNames nT) (← sexprToETm dNames tNames sT)
        a i (← sexprToETm (i :: dNames) (a :: tNames) m) (← sexprToETm dNames tNames sc)
  | .truncRec x C a f sq sc => do
      return .truncRec x (← sexprToETm dNames (x :: tNames) C)
        a (← sexprToETm dNames (a :: tNames) f) (← sexprToETm dNames tNames sq) (← sexprToETm dNames tNames sc)
  | .idRec y p C A a0 d e => do
      return .idRec y p (← sexprToETm dNames (p :: y :: tNames) C)
        (← sexprToETm dNames tNames A) (← sexprToETm dNames tNames a0)
        (← sexprToETm dNames tNames d) (← sexprToETm dNames tNames e)
  | .quotRec x C a f eq tr sc => do
      return .quotRec x (← sexprToETm dNames (x :: tNames) C)
        a (← sexprToETm dNames (a :: tNames) f) (← sexprToETm dNames tNames eq)
        (← sexprToETm dNames tNames tr) (← sexprToETm dNames tNames sc)
  | .pushoutRec x M a fl b fr cp i fg sc => do
      return .pushoutRec x (← sexprToETm dNames (x :: tNames) M)
        a (← sexprToETm dNames (a :: tNames) fl) b (← sexprToETm dNames (b :: tNames) fr)
        cp i (← sexprToETm (i :: dNames) (cp :: tNames) fg) (← sexprToETm dNames tNames sc)

/-- Annotate outer `ETm.pi` binder modes from a `V2Decl`'s declared `BinderMode` list. -/
def applyBinderModes : List BinderMode → ETm → ETm
  | m :: ms, .pi _ x A B => .pi m x A (applyBinderModes ms B)
  | _, t => t

/-- Reconstruct `List GlobalInfo` for downstream modules from a cached `V1` `SModule` hint
    paired with its `V2Module` (returning `none` if headers/decl counts/names diverge). -/
def globalInfosOfHint (m : V2Module) (sm : SModule) (globals : List GlobalInfo) :
    Option (List GlobalInfo) :=
  let rec go : List GlobalInfo → List V2Decl → List SDecl → Option (List GlobalInfo)
    | acc, [], [] => some acc
    | acc, vd :: vds, sd :: sds =>
        if nameEq vd.name sd.name && decide (vd.kind = sd.kind) &&
           decide (vd.levelParams = sd.levelParams) then do
          let tyRaw ← sexprToETm [] [] sd.ty
          let modes := declModes vd
          let ty := applyBinderModes modes tyRaw
          let body? ←
            match sd.kind, sd.body with
            | .defDecl, some b => (sexprToETm [] [] b).map some
            | _, _ => some none
          let impSpecs := m.effectiveImportSpecs
          let gi : GlobalInfo :=
            { mod := m.name, name := sd.name, levelParams := sd.levelParams,
              ty := ty, modes := modes, body? := body?,
              structMeta? := vd.structMeta?.map (resolveStructMetaParentsSpecs (globalsToMetaEnv acc) m.name impSpecs) }
          go (gi :: acc) vds sds
        else none
    | _, _, _ => none
  if modNameEq m.name sm.name &&
     decide (m.imports.map Prod.snd = sm.imports.map Prod.snd) then
    go globals m.decls sm.decls
  else none

/-! ## 7. Cofibration Emission Round-Trip & α-Equivalence Completeness (Issues #20, #29) -/

/-- `true` iff every de Bruijn dimension variable in `r` is `< n`. -/
def edimBound (n : Nat) : EDim → Bool
  | .zero | .one => true
  | .var i => decide (i < n)

/-- `true` iff every de Bruijn dimension variable in `φ` is within depth `n`. -/
def ecofBound (n : Nat) : ECof → Bool
  | .eq r s => edimBound n r && edimBound n s
  | .or a b | .and a b => ecofBound n a && ecofBound n b
  | .all a => ecofBound (n + 1) a

private theorem lookupNameIdx_getD_of_nodup :
    ∀ (xs : List Name) (i : Nat),
      xs.Nodup →
      (∀ d ∈ xs, d ≠ wildcardName) →
      i < xs.length →
      lookupNameIdx (xs.getD i ['_', 'd']) xs = some i
  | [], _, _, _, hlt => by simp at hlt
  | x :: xs, 0, _, hNoW, _ => by
      have hxW : nameEq x wildcardName = false := by
        cases h : nameEq x wildcardName with
        | false => rfl
        | true => exact False.elim (hNoW x (List.mem_cons_self ..) (nameEq_true_iff.mp h))
      have hGet : (x :: xs).getD 0 ['_', 'd'] = x := rfl
      rw [hGet]
      simp only [lookupNameIdx, hxW, Bool.false_eq_true, ↓reduceIte, nameEq_true_iff.mpr rfl]
  | x :: xs, i + 1, hNd, hNoW, hlt => by
      have hlt' : i < xs.length := by simp at hlt; omega
      have hxNot : x ∉ xs := (List.nodup_cons.mp hNd).1
      have hNd' : xs.Nodup := (List.nodup_cons.mp hNd).2
      have hNoW' : ∀ d ∈ xs, d ≠ wildcardName := fun d hd => hNoW d (List.mem_cons_of_mem x hd)
      have hGet : (x :: xs).getD (i + 1) ['_', 'd'] = xs.getD i ['_', 'd'] := by
        simp [List.getD]
      have hMem : xs.getD i ['_', 'd'] ∈ xs := by
        simp only [List.getD, List.getElem?_eq_getElem hlt', Option.getD_some]
        exact List.getElem_mem hlt'
      have hNeW : nameEq (xs.getD i ['_', 'd']) wildcardName = false := by
        cases h : nameEq (xs.getD i ['_', 'd']) wildcardName with
        | false => rfl
        | true => exact False.elim (hNoW' _ hMem (nameEq_true_iff.mp h))
      have hNeX : nameEq x (xs.getD i ['_', 'd']) = false := by
        cases h : nameEq x (xs.getD i ['_', 'd']) with
        | false => rfl
        | true => exact False.elim (hxNot (nameEq_true_iff.mp h ▸ hMem))
      rw [hGet]
      simp only [lookupNameIdx, hNeW, hNeX, Bool.false_eq_true, ↓reduceIte]
      rw [lookupNameIdx_getD_of_nodup xs i hNd' hNoW' hlt']
      rfl

/-- `sdimToEDim` is a left inverse to `edimToSDim` on any well-scoped `EDim` over a duplicate-free,
    wildcard-free dimension name context. -/
theorem sdimToEDim_edimToSDim (dNames : List Name) (r : EDim)
    (hNd : dNames.Nodup) (hNoW : ∀ d ∈ dNames, d ≠ wildcardName)
    (hB : edimBound dNames.length r = true) :
    sdimToEDim dNames (edimToSDim dNames r) = some r := by
  cases r with
  | zero => rfl
  | one => rfl
  | var i =>
      simp only [edimBound, decide_eq_true_eq] at hB
      simp only [edimToSDim, sdimToEDim]
      rw [lookupNameIdx_getD_of_nodup dNames i hNd hNoW hB]
      rfl

/-- `scofToECof` is a left inverse to `ecofToSCof` on any well-scoped `ECof` over a duplicate-free,
    wildcard-free dimension name context (strictly `[propext, Quot.sound]`, Issues #20 & #29 item 3). -/
theorem scofToECof_ecofToSCof (dNames : List Name) (φ : ECof)
    (hNd : dNames.Nodup) (hNoW : ∀ d ∈ dNames, d ≠ wildcardName)
    (hB : ecofBound dNames.length φ = true) :
    scofToECof dNames (ecofToSCof dNames φ) = some φ := by
  induction φ generalizing dNames with
  | eq r s =>
      simp only [ecofBound, Bool.and_eq_true] at hB
      simp only [ecofToSCof, scofToECof]
      rw [sdimToEDim_edimToSDim dNames r hNd hNoW hB.1,
          sdimToEDim_edimToSDim dNames s hNd hNoW hB.2]
      rfl
  | or a b iha ihb =>
      simp only [ecofBound, Bool.and_eq_true] at hB
      simp only [ecofToSCof, scofToECof]
      rw [iha dNames hNd hNoW hB.1, ihb dNames hNd hNoW hB.2]
      rfl
  | and a b iha ihb =>
      simp only [ecofBound, Bool.and_eq_true] at hB
      simp only [ecofToSCof, scofToECof]
      rw [iha dNames hNd hNoW hB.1, ihb dNames hNd hNoW hB.2]
      rfl
  | all a iha =>
      simp only [ecofBound] at hB
      simp only [ecofToSCof, scofToECof]
      let fresh := pickFreshAvoiding freshCofName dNames dNames.length
      have hFreshNot : fresh ∉ dNames :=
        pickFreshAvoiding_not_mem freshCofName (fun _ _ => freshCofName_injective) dNames dNames.length
      have hFreshNeW : fresh ≠ wildcardName :=
        pickFreshAvoiding_ne_wildcard freshCofName freshCofName_ne_wildcard dNames dNames.length
      have hNd' : (fresh :: dNames).Nodup := List.nodup_cons.mpr ⟨hFreshNot, hNd⟩
      have hNoW' : ∀ d ∈ fresh :: dNames, d ≠ wildcardName := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hrest
        · exact hFreshNeW
        · exact hNoW d hrest
      have hB' : ecofBound (fresh :: dNames).length a = true := by
        simpa [List.length_cons] using hB
      rw [iha (fresh :: dNames) hNd' hNoW' hB']
      rfl

private theorem lookupNameIdx_getElem? :
    ∀ {nm : Name} {xs : List Name} {k : Nat},
      lookupNameIdx nm xs = some k → xs[k]? = some nm ∧ nm ≠ wildcardName
  | _, [], _, h => by cases h
  | nm, x :: xs, k, h => by
      simp only [lookupNameIdx] at h
      cases hw : nameEq nm wildcardName with
      | true => rw [hw] at h; cases h
      | false =>
          rw [hw] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hNeW : nm ≠ wildcardName := fun heq => by
            rw [heq, nameEq_true_iff.mpr rfl] at hw; cases hw
          cases hx : nameEq x nm with
          | true =>
              rw [hx] at h; simp only [↓reduceIte, Option.some.injEq] at h
              subst h
              exact ⟨by simp [nameEq_true_iff.mp hx], hNeW⟩
          | false =>
              rw [hx] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
              rcases h with ⟨j, hj, rfl⟩
              have ih := lookupNameIdx_getElem? hj
              exact ⟨by simpa using ih.1, ih.2⟩

private theorem dimNameAlphaEq_of_lookupNameIdx
    (dNames : List Name) (ren : List (Name × Name)) {x x' : Name} {k : Nat}
    (h1 : lookupNameIdx x (ren.map Prod.fst ++ dNames) = some k)
    (h2 : lookupNameIdx x' (ren.map Prod.snd ++ dNames) = some k) :
    dimNameAlphaEq ren x x' = true := by
  induction ren generalizing k with
  | nil =>
      simp only [List.map_nil, List.nil_append] at h1 h2
      have hg1 := (lookupNameIdx_getElem? h1).1
      have hg2 := (lookupNameIdx_getElem? h2).1
      rw [hg1] at hg2
      injection hg2 with heq
      subst heq
      exact nameEq_true_iff.mpr rfl
  | cons p rest ih =>
      rcases p with ⟨b, b'⟩
      simp only [List.map_cons, List.cons_append, lookupNameIdx] at h1 h2
      cases hw1 : nameEq x wildcardName with
      | true => rw [hw1] at h1; cases h1
      | false =>
          rw [hw1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          cases hw2 : nameEq x' wildcardName with
          | true => rw [hw2] at h2; cases h2
          | false =>
              rw [hw2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
              simp only [dimNameAlphaEq, hw1, hw2, Bool.not_false, Bool.true_and]
              cases hb1 : nameEq b x with
              | true =>
                  rw [hb1] at h1; simp only [↓reduceIte, Option.some.injEq] at h1
                  have hxb : nameEq x b = true := nameEq_true_iff.mpr (nameEq_true_iff.mp hb1).symm
                  cases hb2 : nameEq b' x' with
                  | true =>
                      have hxb' : nameEq x' b' = true := nameEq_true_iff.mpr (nameEq_true_iff.mp hb2).symm
                      simp [hxb, hxb']
                  | false =>
                      rw [hb2] at h2
                      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h2
                      rcases h2 with ⟨j, _, hj⟩
                      omega
              | false =>
                  rw [hb1] at h1
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h1
                  rcases h1 with ⟨j1, hj1, hk1⟩
                  have hxb : nameEq x b = false := by
                    cases h : nameEq x b with
                    | false => rfl
                    | true =>
                        have := nameEq_true_iff.mpr (nameEq_true_iff.mp h).symm
                        rw [this] at hb1; cases hb1
                  cases hb2 : nameEq b' x' with
                  | true =>
                      rw [hb2] at h2; simp only [↓reduceIte, Option.some.injEq] at h2
                      omega
                  | false =>
                      rw [hb2] at h2
                      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h2
                      rcases h2 with ⟨j2, hj2, hk2⟩
                      have hxb' : nameEq x' b' = false := by
                        cases h : nameEq x' b' with
                        | false => rfl
                        | true =>
                            have := nameEq_true_iff.mpr (nameEq_true_iff.mp h).symm
                            rw [this] at hb2; cases hb2
                      have hjEq : j1 = j2 := by omega
                      subst hjEq
                      simp only [hxb, hxb', Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                      exact ih hj1 hj2

private theorem sdimAlphaEq_of_sdimToEDim
    (dNames : List Name) (ren : List (Name × Name)) {r r' : SDim} {e : EDim}
    (h1 : sdimToEDim (ren.map Prod.fst ++ dNames) r = some e)
    (h2 : sdimToEDim (ren.map Prod.snd ++ dNames) r' = some e) :
    sdimAlphaEq ren r r' = true := by
  cases r <;> cases r' <;> simp only [sdimToEDim, Option.map_eq_some_iff] at h1 h2
  · rfl
  · cases h1; cases h2
  · cases h1; rcases h2 with ⟨_, _, h2⟩; cases h2
  · cases h1; cases h2
  · rfl
  · cases h1; rcases h2 with ⟨_, _, h2⟩; cases h2
  · rcases h1 with ⟨_, _, h1⟩; cases h1; cases h2
  · rcases h1 with ⟨_, _, h1⟩; cases h1; cases h2
  · rcases h1 with ⟨k1, hk1, he1⟩
    rcases h2 with ⟨k2, hk2, he2⟩
    rw [← he1] at he2
    injection he2 with hk
    subst hk
    exact dimNameAlphaEq_of_lookupNameIdx dNames ren hk1 hk2

private theorem scofToECof_eq_some_inv {ds : List Name} {r s : SDim} {e : ECof}
    (h : scofToECof ds (.eq r s) = some e) :
    ∃ er es, sdimToEDim ds r = some er ∧ sdimToEDim ds s = some es ∧ e = .eq er es := by
  unfold scofToECof at h
  cases hr : sdimToEDim ds r with
  | none => rw [hr] at h; cases h
  | some er =>
      rw [hr] at h
      cases hs : sdimToEDim ds s with
      | none => rw [hs] at h; cases h
      | some es =>
          rw [hs] at h
          change some (ECof.eq er es) = some e at h
          injection h with heq
          exact ⟨er, es, rfl, rfl, heq.symm⟩

private theorem scofToECof_or_some_inv {ds : List Name} {a b : SCof} {e : ECof}
    (h : scofToECof ds (.or a b) = some e) :
    ∃ ea eb, scofToECof ds a = some ea ∧ scofToECof ds b = some eb ∧ e = .or ea eb := by
  unfold scofToECof at h
  cases ha : scofToECof ds a with
  | none => rw [ha] at h; cases h
  | some ea =>
      rw [ha] at h
      cases hb : scofToECof ds b with
      | none => rw [hb] at h; cases h
      | some eb =>
          rw [hb] at h
          change some (ECof.or ea eb) = some e at h
          injection h with heq
          exact ⟨ea, eb, rfl, rfl, heq.symm⟩

private theorem scofToECof_and_some_inv {ds : List Name} {a b : SCof} {e : ECof}
    (h : scofToECof ds (.and a b) = some e) :
    ∃ ea eb, scofToECof ds a = some ea ∧ scofToECof ds b = some eb ∧ e = .and ea eb := by
  unfold scofToECof at h
  cases ha : scofToECof ds a with
  | none => rw [ha] at h; cases h
  | some ea =>
      rw [ha] at h
      cases hb : scofToECof ds b with
      | none => rw [hb] at h; cases h
      | some eb =>
          rw [hb] at h
          change some (ECof.and ea eb) = some e at h
          injection h with heq
          exact ⟨ea, eb, rfl, rfl, heq.symm⟩

private theorem scofToECof_all_some_inv {ds : List Name} {i : Name} {a : SCof} {e : ECof}
    (h : scofToECof ds (.all i a) = some e) :
    ∃ ea, scofToECof (i :: ds) a = some ea ∧ e = .all ea := by
  unfold scofToECof at h
  cases ha : scofToECof (i :: ds) a with
  | none => rw [ha] at h; cases h
  | some ea =>
      rw [ha] at h
      change some (ECof.all ea) = some e at h
      injection h with heq
      exact ⟨ea, rfl, heq.symm⟩

private theorem scofAlphaEq_of_scofToECof
    (dNames : List Name) (ren : List (Name × Name)) {φ φ' : SCof} {e : ECof}
    (h1 : scofToECof (ren.map Prod.fst ++ dNames) φ = some e)
    (h2 : scofToECof (ren.map Prod.snd ++ dNames) φ' = some e) :
    scofAlphaEq ren φ φ' = true := by
  induction φ generalizing φ' ren e with
  | eq r s =>
      obtain ⟨er1, es1, hr1, hs1, rfl⟩ := scofToECof_eq_some_inv h1
      cases φ' with
      | eq r' s' =>
          obtain ⟨er2, es2, hr2, hs2, heq⟩ := scofToECof_eq_some_inv h2
          injection heq with her hes
          subst her; subst hes
          simp only [scofAlphaEq, Bool.and_eq_true]
          exact ⟨sdimAlphaEq_of_sdimToEDim dNames ren hr1 hr2,
                 sdimAlphaEq_of_sdimToEDim dNames ren hs1 hs2⟩
      | or _ _ => obtain ⟨_, _, _, _, h⟩ := scofToECof_or_some_inv h2; cases h
      | and _ _ => obtain ⟨_, _, _, _, h⟩ := scofToECof_and_some_inv h2; cases h
      | all _ _ => obtain ⟨_, _, h⟩ := scofToECof_all_some_inv h2; cases h
  | or a b iha ihb =>
      obtain ⟨ea1, eb1, ha1, hb1, rfl⟩ := scofToECof_or_some_inv h1
      cases φ' with
      | eq _ _ => obtain ⟨_, _, _, _, h⟩ := scofToECof_eq_some_inv h2; cases h
      | or a' b' =>
          obtain ⟨ea2, eb2, ha2, hb2, heq⟩ := scofToECof_or_some_inv h2
          injection heq with hea heb
          subst hea; subst heb
          simp only [scofAlphaEq, Bool.and_eq_true]
          exact ⟨iha ren ha1 ha2, ihb ren hb1 hb2⟩
      | and _ _ => obtain ⟨_, _, _, _, h⟩ := scofToECof_and_some_inv h2; cases h
      | all _ _ => obtain ⟨_, _, h⟩ := scofToECof_all_some_inv h2; cases h
  | and a b iha ihb =>
      obtain ⟨ea1, eb1, ha1, hb1, rfl⟩ := scofToECof_and_some_inv h1
      cases φ' with
      | eq _ _ => obtain ⟨_, _, _, _, h⟩ := scofToECof_eq_some_inv h2; cases h
      | or _ _ => obtain ⟨_, _, _, _, h⟩ := scofToECof_or_some_inv h2; cases h
      | and a' b' =>
          obtain ⟨ea2, eb2, ha2, hb2, heq⟩ := scofToECof_and_some_inv h2
          injection heq with hea heb
          subst hea; subst heb
          simp only [scofAlphaEq, Bool.and_eq_true]
          exact ⟨iha ren ha1 ha2, ihb ren hb1 hb2⟩
      | all _ _ => obtain ⟨_, _, h⟩ := scofToECof_all_some_inv h2; cases h
  | all i a iha =>
      obtain ⟨ea1, ha1, rfl⟩ := scofToECof_all_some_inv h1
      cases φ' with
      | eq _ _ => obtain ⟨_, _, _, _, h⟩ := scofToECof_eq_some_inv h2; cases h
      | or _ _ => obtain ⟨_, _, _, _, h⟩ := scofToECof_or_some_inv h2; cases h
      | and _ _ => obtain ⟨_, _, _, _, h⟩ := scofToECof_and_some_inv h2; cases h
      | all i' a' =>
          obtain ⟨ea2, ha2, heq⟩ := scofToECof_all_some_inv h2
          injection heq with hea
          subst hea
          exact iha ((i, i') :: ren) ha1 ha2

/-- Completeness of `scofAlphaEq` (strictly `[propext, Quot.sound]`, zero `Nodup` hypothesis, Issue #29 item 3b):
    whenever two surface cofibrations `φ, φ'` lower to the same de Bruijn `ECof` under `dNames`,
    `scofAlphaEq [] φ φ' = true`. -/
theorem scofAlphaEq_complete (dNames : List Name) (φ φ' : SCof) (e : ECof)
    (h1 : scofToECof dNames φ = some e) (h2 : scofToECof dNames φ' = some e) :
    scofAlphaEq [] φ φ' = true :=
  scofAlphaEq_of_scofToECof dNames [] h1 h2

end Feijoa.Frontend.V2

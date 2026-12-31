import Feijoa.Frontend.Surface.ElabIR.Emit
import Feijoa.Frontend.Resolve.Graph

/-!
# Surface Elaboration IR Freshness & Cofibration Round-Trip Proofs (`Feijoa.Frontend.Surface.ElabIR.Sound`)

Pigeonhole freshness guarantees for `natToChars` / `pickFreshAvoiding`, cofibration emission
left-inverse (`scofToECof_ecofToSCof`), and α-equivalence completeness (`scofAlphaEq_complete`).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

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

/-- Kept `let`s of different sizes have different names, so core says which size it means. -/
theorem letName_injective {m n : Nat} (h : letName m = letName n) : m = n := by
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

private theorem nameEq_symm (a b : Name) : nameEq a b = nameEq b a := by
  cases h1 : nameEq a b <;> cases h2 : nameEq b a
  · rfl
  · exfalso
    have heq := nameEq_true_iff.mp h2
    subst heq
    rw [nameEq_true_iff.mpr rfl] at h1; cases h1
  · exfalso
    have heq := nameEq_true_iff.mp h1
    subst heq
    rw [nameEq_true_iff.mpr rfl] at h2; cases h2
  · rfl

/-- The resolver's lookup of a level parameter and the reading of names in printed core find the same binder (`#150`). -/
theorem lookupLocal_val_eq_lookupNameIdx :
    ∀ (ctx : List Name) (nm : Name), (lookupLocal ctx nm).map Fin.val = lookupNameIdx nm ctx
  | [], _ => rfl
  | y :: rest, nm => by
      dsimp only [lookupLocal, lookupNameIdx]
      cases hw : nameEq nm wildcardName with
      | true => rfl
      | false =>
          rw [nameEq_symm nm y]
          cases hy : nameEq y nm with
          | true => rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have ih := lookupLocal_val_eq_lookupNameIdx rest nm
              cases hLoc : lookupLocal rest nm with
              | none =>
                  rw [hLoc] at ih
                  simp only [Option.map] at ih ⊢
                  rw [← ih]
              | some idx =>
                  rw [hLoc] at ih
                  simp only [Option.map] at ih ⊢
                  rw [← ih]; rfl

end Feijoa.Frontend.Surface

import Feijoa.Extract.EmitLean.Defs

namespace Feijoa.Extract

/-!
# Stage 3: Self-Certifying Lean 4 Emitter — Binder-Freshness & Linear Accumulator Proofs (`#151`)

Proves constructively (`[propext, Quot.sound]` max, zero `Classical.choice`):
1. `freshVarName_injective`: `_v<depth>` binder names are injective in `depth`.
2. `lookupVarName_ne_fresh_ge` & `lookupVarName_idx_injective`: under `EnvNames.FreshBelow`,
   no generated `_v<d'>` (`depth ≤ d'`) shadows any outer variable, and all variables in
   scope map to pairwise-distinct names.
3. `emitIRExpr_allSubenvsFresh`: `emitIRExpr` maintains `EnvNames.FreshBelow` across every
   1-, 2-, 3-, and 4-binder extension (`natCase`, `natFold`, `natFoldFun`, `sumCase`, `listCase`, `listFold`,
   `listFoldFun`, `natFoldStop`, `listFoldStop`, `lam`, `letIn`), starting from
   `EnvNames.FreshBelow 0 .nil` at `emitLeanModuleWith`.
4. `emitIRExpr_eq_spec` & `emitIRExprAST_eq_spec`: the linear-time difference-list emitters
   produce the exact character-for-character strings of `emitIRExprSpec` and `emitIRExprASTSpec`.
-/

/-! ## 1. Constructive Injectivity of `freshVarName` -/

private def decodeDigits : Nat → List UInt8 → Nat
  | acc, [] => acc
  | acc, b :: bs => decodeDigits (acc * 10 + (b.toNat - 48)) bs

private theorem digitChar_val (r : Nat) (hr : r < 10) :
    (Nat.digitChar r).val.toNat = 48 + r := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem digitChar_utf8 (r : Nat) (hr : r < 10) :
    String.utf8EncodeChar (Nat.digitChar r) = [UInt8.ofNat (48 + r)] ∧
    (UInt8.ofNat (48 + r)).toNat - 48 = r := by
  have hc := digitChar_val r hr
  refine ⟨?_, ?_⟩
  · unfold String.utf8EncodeChar
    dsimp only []
    rw [hc]
    split <;> first | rfl | omega
  · simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show 48 + r < 256 by omega)]
    omega

private theorem decode_one_digit (acc r : Nat) (hr : r < 10) (rest : List UInt8) :
    decodeDigits acc (String.utf8EncodeChar (Nat.digitChar r) ++ rest) =
      decodeDigits (acc * 10 + r) rest := by
  obtain ⟨hb, hv⟩ := digitChar_utf8 r hr
  rw [hb, List.singleton_append]
  change decodeDigits (acc * 10 + ((UInt8.ofNat (48 + r)).toNat - 48)) rest = _
  rw [hv]

private theorem toDigitsCore_decode (fuel n : Nat) (ds : List Char) (hfuel : n < fuel) :
    decodeDigits 0 ((Nat.toDigitsCore 10 fuel n ds).flatMap String.utf8EncodeChar) =
      decodeDigits n (ds.flatMap String.utf8EncodeChar) := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ fuel ih =>
      rw [Nat.toDigitsCore.eq_2]
      split
      · rename_i hdiv
        rw [List.flatMap_cons, decode_one_digit 0 (n % 10) (by omega)]
        exact congrArg (fun k => decodeDigits k (ds.flatMap String.utf8EncodeChar)) (by omega)
      · rename_i hdiv
        rw [ih (n / 10) _ (by omega), List.flatMap_cons,
          decode_one_digit (n / 10) (n % 10) (by omega)]
        exact congrArg (fun k => decodeDigits k (ds.flatMap String.utf8EncodeChar)) (by omega)

/-- Emitted binder names `_v<depth>` are injective (`[propext, Quot.sound]` max, zero `Classical.choice`). -/
theorem freshVarName_injective {d1 d2 : Nat} (h : freshVarName d1 = freshVarName d2) :
    d1 = d2 := by
  have hb := congrArg (fun s => s.toByteArray.data.toList) h
  simp only [freshVarName, toString, Nat.repr, String.toByteArray_append,
    String.toByteArray_ofList, ByteArray.data_append, List.utf8Encode, List.data_toByteArray,
    Array.toList_append] at hb
  have hd : (Nat.toDigits 10 d1).flatMap String.utf8EncodeChar =
      (Nat.toDigits 10 d2).flatMap String.utf8EncodeChar :=
    List.append_cancel_left hb
  have h1 := toDigitsCore_decode (d1 + 1) d1 [] (by omega)
  have h2 := toDigitsCore_decode (d2 + 1) d2 [] (by omega)
  change decodeDigits 0 ((Nat.toDigits 10 d1).flatMap String.utf8EncodeChar) = d1 at h1
  change decodeDigits 0 ((Nat.toDigits 10 d2).flatMap String.utf8EncodeChar) = d2 at h2
  rw [hd, h2] at h1
  exact h1.symm

/-! ## 2. Binder-Freshness & Non-Shadowing Invariant (`EnvNames.FreshBelow`) -/

/-- Every variable name in `names : EnvNames Γ` is of the form `_v<k>` with strictly
    decreasing `k < bound` from innermost to outermost binder (#151). -/
inductive EnvNames.FreshBelow : Nat → {Γ : List IRTy} → EnvNames Γ → Prop where
  | nil {bound : Nat} : EnvNames.FreshBelow bound .nil
  | cons {bound k : Nat} {A : IRTy} {Γ : List IRTy} {rest : EnvNames Γ}
      (hk : k < bound) (hrest : EnvNames.FreshBelow k rest) :
      EnvNames.FreshBelow bound (.cons (A := A) (freshVarName k) rest)

theorem lookupVarName_exists_lt {bound : Nat} {Γ : List IRTy} {A : IRTy}
    {names : EnvNames Γ} (h : EnvNames.FreshBelow bound names) (m : IRMem Γ A) :
    ∃ k, k < bound ∧ lookupVarName names m = freshVarName k := by
  induction m generalizing bound with
  | here =>
      cases h with
      | cons hk _ => exact ⟨_, hk, rfl⟩
  | there _ ih =>
      cases h with
      | cons hk hrest =>
          obtain ⟨k0, hk0, heq⟩ := ih hrest
          exact ⟨k0, Nat.lt_trans hk0 hk, heq⟩

/-- **Outer-Variable Non-Shadowing (`lookupVarName_ne_fresh_ge`):** under `FreshBelow depth names`,
    no fresh binder `freshVarName d'` with `depth ≤ d'` collides with any variable in `names`. -/
theorem lookupVarName_ne_fresh_ge {depth d' : Nat} {Γ : List IRTy} {A : IRTy}
    {names : EnvNames Γ} (h : EnvNames.FreshBelow depth names) (hle : depth ≤ d')
    (m : IRMem Γ A) :
    lookupVarName names m ≠ freshVarName d' := by
  obtain ⟨k, hk, heq⟩ := lookupVarName_exists_lt h m
  rw [heq]
  intro hcol
  have := freshVarName_injective hcol
  omega

/-- **In-Scope Variable Distinctness (`lookupVarName_idx_injective`):** under `FreshBelow depth names`,
    two `IRMem` lookups yield the same identifier only if they refer to the exact same de Bruijn slot. -/
theorem lookupVarName_idx_injective {depth : Nat} {Γ : List IRTy} {A₁ A₂ : IRTy}
    {names : EnvNames Γ} (h : EnvNames.FreshBelow depth names)
    {m₁ : IRMem Γ A₁} {m₂ : IRMem Γ A₂}
    (heq : lookupVarName names m₁ = lookupVarName names m₂) :
    m₁.idx = m₂.idx := by
  induction m₁ generalizing depth A₂ with
  | here =>
      cases m₂ with
      | here => rfl
      | there m₂' =>
          cases h with
          | cons _ hrest =>
              exact absurd heq.symm (lookupVarName_ne_fresh_ge hrest (Nat.le_refl _) m₂')
  | there m₁' ih =>
      cases m₂ with
      | here =>
          cases h with
          | cons _ hrest =>
              exact absurd heq (lookupVarName_ne_fresh_ge hrest (Nat.le_refl _) m₁')
      | there m₂' =>
          cases h with
          | cons _ hrest =>
              exact congrArg (· + 1) (ih hrest heq)

/-- Inductive witness that `EnvNames.FreshBelow` holds at every subterm reached by `emitIRExpr`. -/
def AllSubenvsFresh (depth : Nat) {Γ : List IRTy} {A : IRTy} (names : EnvNames Γ) :
    IRExpr Γ A → Prop
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => EnvNames.FreshBelow depth names
  | .succ e | .fst e | .snd e | .inl e | .inr e =>
      EnvNames.FreshBelow depth names ∧ AllSubenvsFresh depth names e
  | .ite c t e =>
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh depth names c ∧ AllSubenvsFresh depth names t ∧ AllSubenvsFresh depth names e
  | .natCase z s n | .natFoldStop z s n =>
      let vk := freshVarName depth
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh depth names z ∧
      AllSubenvsFresh (depth + 1) (.cons vk names) s ∧
      AllSubenvsFresh depth names n
  | .natFold z s n =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh depth names z ∧
      AllSubenvsFresh (depth + 2) (.cons vih (.cons vk names)) s ∧
      AllSubenvsFresh depth names n
  | .natFoldFun z s n =>
      let vk := freshVarName depth
      let vih := freshVarName (depth + 1)
      let va := freshVarName (depth + 2)
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh depth names z ∧
      AllSubenvsFresh (depth + 3) (.cons va (.cons vih (.cons vk names))) s ∧
      AllSubenvsFresh depth names n
  | .natOp _ a b | .pair a b | .cons a b | .app a b =>
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh depth names a ∧ AllSubenvsFresh depth names b
  | .sumCase u v s =>
      let vx := freshVarName depth
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh (depth + 1) (.cons vx names) u ∧
      AllSubenvsFresh (depth + 1) (.cons vx names) v ∧
      AllSubenvsFresh depth names s
  | .listCase z c xs | .listFoldStop z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh depth names z ∧
      AllSubenvsFresh (depth + 2) (.cons vt (.cons vh names)) c ∧
      AllSubenvsFresh depth names xs
  | .listFold z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh depth names z ∧
      AllSubenvsFresh (depth + 3) (.cons vih (.cons vt (.cons vh names))) c ∧
      AllSubenvsFresh depth names xs
  | .listFoldFun z c xs =>
      let vh := freshVarName depth
      let vt := freshVarName (depth + 1)
      let vih := freshVarName (depth + 2)
      let vb := freshVarName (depth + 3)
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh depth names z ∧
      AllSubenvsFresh (depth + 4) (.cons vb (.cons vih (.cons vt (.cons vh names)))) c ∧
      AllSubenvsFresh depth names xs
  | .lam body =>
      let vx := freshVarName depth
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh (depth + 1) (.cons vx names) body
  | .letIn e body =>
      let vx := freshVarName depth
      EnvNames.FreshBelow depth names ∧
      AllSubenvsFresh depth names e ∧
      AllSubenvsFresh (depth + 1) (.cons vx names) body

/-- **`emitIRExpr` Binder-Freshness Preservation (`emitIRExpr_allSubenvsFresh`):**
    every binder case strictly advances `depth` in lockstep with `EnvNames.cons`,
    preserving `EnvNames.FreshBelow` across the entire `IRExpr` tree (#151). -/
theorem emitIRExpr_allSubenvsFresh {depth : Nat} {Γ : List IRTy} {A : IRTy}
    {names : EnvNames Γ} (h : EnvNames.FreshBelow depth names) (e : IRExpr Γ A) :
    AllSubenvsFresh depth names e := by
  induction e generalizing depth with
  | var _ | unitLit | bLit _ | nLit _ | nil => exact h
  | succ _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih => exact ⟨h, ih h⟩
  | ite _ _ _ ihc iht ihe => exact ⟨h, ihc h, iht h, ihe h⟩
  | natCase _ _ _ ihz ihs ihn | natFoldStop _ _ _ ihz ihs ihn =>
      exact ⟨h, ihz h, ihs (.cons (Nat.lt_succ_self depth) h), ihn h⟩
  | natFold _ _ _ ihz ihs ihn =>
      exact ⟨h, ihz h,
        ihs (.cons (Nat.lt_succ_self (depth + 1)) (.cons (Nat.lt_succ_self depth) h)), ihn h⟩
  | natOp _ _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | app _ _ iha ihb => exact ⟨h, iha h, ihb h⟩
  | sumCase _ _ _ ihu ihv ihs =>
      exact ⟨h, ihu (.cons (Nat.lt_succ_self depth) h),
        ihv (.cons (Nat.lt_succ_self depth) h), ihs h⟩
  | listCase _ _ _ ihz ihc ihxs | listFoldStop _ _ _ ihz ihc ihxs =>
      exact ⟨h, ihz h,
        ihc (.cons (Nat.lt_succ_self (depth + 1)) (.cons (Nat.lt_succ_self depth) h)), ihxs h⟩
  | natFoldFun _ _ _ ihz ihc ihxs | listFold _ _ _ ihz ihc ihxs =>
      exact ⟨h, ihz h,
        ihc (.cons (Nat.lt_succ_self (depth + 2))
          (.cons (Nat.lt_succ_self (depth + 1)) (.cons (Nat.lt_succ_self depth) h))),
        ihxs h⟩
  | listFoldFun _ _ _ ihz ihc ihxs =>
      exact ⟨h, ihz h,
        ihc (.cons (Nat.lt_succ_self (depth + 3)) (.cons (Nat.lt_succ_self (depth + 2))
          (.cons (Nat.lt_succ_self (depth + 1)) (.cons (Nat.lt_succ_self depth) h)))),
        ihxs h⟩
  | lam _ ihb =>
      exact ⟨h, ihb (.cons (Nat.lt_succ_self depth) h)⟩
  | letIn _ _ ihe ihb =>
      exact ⟨h, ihe h, ihb (.cons (Nat.lt_succ_self depth) h)⟩

/-! ## 3. Linear Difference-List Accumulator Equivalence Proofs -/

private theorem foldl_append_prefix (xs : List String) :
    ∀ (p init : String),
      xs.foldl (fun r s => r ++ s) (p ++ init) = p ++ xs.foldl (fun r s => r ++ s) init := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
      intro p init
      simp only [List.foldl_cons, String.append_assoc]
      exact ih p (init ++ x)

@[simp] private theorem toString_string (s : String) : toString s = s := rfl

@[simp] private theorem string_join_nil : String.join [] = "" := rfl

@[simp] private theorem string_join_cons (s : String) (xs : List String) :
    String.join (s :: xs) = s ++ String.join xs := by
  change xs.foldl (fun r t => r ++ t) ("" ++ s) = s ++ xs.foldl (fun r t => r ++ t) ""
  have h : "" ++ s = s ++ "" := by simp
  rw [h]
  exact foldl_append_prefix xs s ""

private theorem emitIRTyAcc_eq (A : IRTy) :
    ∀ (k : List String), String.join (emitIRTyAcc A k) = emitIRTySpec A ++ String.join k := by
  induction A with
  | unit | bool | nat => intro k; dsimp only [emitIRTyAcc, emitIRTySpec]; rw [string_join_cons]
  | pair _ _ ihA ihB | sum _ _ ihA ihB | arr _ _ ihA ihB =>
      intro k
      dsimp only [emitIRTyAcc, emitIRTySpec, toString]
      simp only [string_join_cons, ihA, ihB, String.append_assoc]
  | list _ ihA =>
      intro k
      dsimp only [emitIRTyAcc, emitIRTySpec, toString]
      simp only [string_join_cons, ihA, String.append_assoc]

theorem emitIRTy_eq_spec (A : IRTy) : emitIRTy A = emitIRTySpec A := by
  simp only [emitIRTy, emitIRTyAcc_eq, string_join_nil, String.append_empty]

private theorem emitIRTyASTAcc_eq (A : IRTy) :
    ∀ (k : List String), String.join (emitIRTyASTAcc A k) = emitIRTyASTSpec A ++ String.join k := by
  induction A with
  | unit | bool | nat => intro k; dsimp only [emitIRTyASTAcc, emitIRTyASTSpec]; rw [string_join_cons]
  | pair _ _ ihA ihB | sum _ _ ihA ihB | arr _ _ ihA ihB =>
      intro k
      dsimp only [emitIRTyASTAcc, emitIRTyASTSpec, toString]
      simp only [string_join_cons, ihA, ihB, String.append_assoc]
  | list _ ihA =>
      intro k
      dsimp only [emitIRTyASTAcc, emitIRTyASTSpec, toString]
      simp only [string_join_cons, ihA, String.append_assoc]

theorem emitIRTyAST_eq_spec (A : IRTy) : emitIRTyAST A = emitIRTyASTSpec A := by
  simp only [emitIRTyAST, emitIRTyASTAcc_eq, string_join_nil, String.append_empty]

private theorem emitIRMemASTAcc_eq {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) :
    ∀ (k : List String), String.join (emitIRMemASTAcc m k) = emitIRMemASTSpec m ++ String.join k := by
  induction m with
  | here => intro k; dsimp only [emitIRMemASTAcc, emitIRMemASTSpec]; rw [string_join_cons]
  | there _ ihm =>
      intro k
      dsimp only [emitIRMemASTAcc, emitIRMemASTSpec, toString]
      simp only [string_join_cons, ihm, String.append_assoc]

theorem emitIRMemAST_eq_spec {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) :
    emitIRMemAST m = emitIRMemASTSpec m := by
  simp only [emitIRMemAST, emitIRMemASTAcc_eq, string_join_nil, String.append_empty]

private theorem emitIRExprASTAcc_eq {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (k : List String),
      String.join (emitIRExprASTAcc e k) = emitIRExprASTSpec e ++ String.join k := by
  induction e with
  | var m =>
      intro k
      dsimp only [emitIRExprASTAcc, emitIRExprASTSpec, toString]
      simp only [string_join_cons, emitIRMemASTAcc_eq, String.append_assoc]
  | unitLit => intro k; dsimp only [emitIRExprASTAcc, emitIRExprASTSpec]; rw [string_join_cons]
  | bLit b =>
      cases b <;> (intro k; dsimp only [emitIRExprASTAcc, emitIRExprASTSpec]; rw [string_join_cons])
  | nLit _ =>
      intro k
      dsimp only [emitIRExprASTAcc, emitIRExprASTSpec]
      simp only [string_join_cons, toString_string, String.append_assoc]
  | succ _ ihe | lam _ ihe =>
      intro k
      dsimp only [emitIRExprASTAcc, emitIRExprASTSpec, toString]
      simp only [string_join_cons, ihe, String.append_assoc]
  | ite _ _ _ ih1 ih2 ih3 | natCase _ _ _ ih1 ih2 ih3 | natFold _ _ _ ih1 ih2 ih3 | natFoldFun _ _ _ ih1 ih2 ih3
  | listCase _ _ _ ih1 ih2 ih3 | listFold _ _ _ ih1 ih2 ih3 | listFoldFun _ _ _ ih1 ih2 ih3
  | natFoldStop _ _ _ ih1 ih2 ih3 | listFoldStop _ _ _ ih1 ih2 ih3 | sumCase _ _ _ ih1 ih2 ih3 =>
      intro k
      dsimp only [emitIRExprASTAcc, emitIRExprASTSpec, toString]
      simp only [string_join_cons, emitIRTyASTAcc_eq, ih1, ih2, ih3, String.append_assoc]
  | natOp _ _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | app _ _ ih1 ih2 | letIn _ _ ih1 ih2 =>
      intro k
      dsimp only [emitIRExprASTAcc, emitIRExprASTSpec, toString]
      simp only [string_join_cons, emitIRTyASTAcc_eq, ih1, ih2, String.append_assoc]
  | fst _ ih1 | snd _ ih1 | inl _ ih1 | inr _ ih1 =>
      intro k
      dsimp only [emitIRExprASTAcc, emitIRExprASTSpec, toString]
      simp only [string_join_cons, emitIRTyASTAcc_eq, ih1, String.append_assoc]
  | nil =>
      intro k
      dsimp only [emitIRExprASTAcc, emitIRExprASTSpec, toString]
      simp only [string_join_cons, emitIRTyASTAcc_eq, String.append_assoc]

/-- **Linear `emitIRExprAST` Equivalence (`emitIRExprAST_eq_spec`, `[propext]`):** -/
theorem emitIRExprAST_eq_spec {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    emitIRExprAST e = emitIRExprASTSpec e := by
  simp only [emitIRExprAST, emitIRExprASTAcc_eq, string_join_nil, String.append_empty]

private theorem emitIRExprAcc_eq {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (depth : Nat) (names : EnvNames Γ) (k : List String),
      String.join (emitIRExprAcc depth names e k) =
        emitIRExprSpec depth names e ++ String.join k := by
  induction e with
  | var _ | unitLit =>
      intro depth names k; dsimp only [emitIRExprAcc, emitIRExprSpec]; rw [string_join_cons]
  | bLit b =>
      cases b <;> (intro depth names k; dsimp only [emitIRExprAcc, emitIRExprSpec]; rw [string_join_cons])
  | nLit _ =>
      intro depth names k
      dsimp only [emitIRExprAcc, emitIRExprSpec]
      simp only [string_join_cons, toString_string, String.append_assoc]
  | succ _ ih1 | fst _ ih1 | snd _ ih1 | inl _ ih1 | inr _ ih1 | lam _ ih1 =>
      intro depth names k
      dsimp only [emitIRExprAcc, emitIRExprSpec, toString]
      simp only [string_join_cons, emitIRTyAcc_eq, ih1, String.append_assoc]
  | natOp _ _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | app _ _ ih1 ih2 | letIn _ _ ih1 ih2 =>
      intro depth names k
      dsimp only [emitIRExprAcc, emitIRExprSpec, toString]
      simp only [string_join_cons, emitIRTyAcc_eq, ih1, ih2, String.append_assoc]
  | ite _ _ _ ih1 ih2 ih3 | natCase _ _ _ ih1 ih2 ih3 | natFold _ _ _ ih1 ih2 ih3 | natFoldFun _ _ _ ih1 ih2 ih3
  | sumCase _ _ _ ih1 ih2 ih3 | listCase _ _ _ ih1 ih2 ih3 | listFold _ _ _ ih1 ih2 ih3
  | listFoldFun _ _ _ ih1 ih2 ih3 | natFoldStop _ _ _ ih1 ih2 ih3 | listFoldStop _ _ _ ih1 ih2 ih3 =>
      intro depth names k
      dsimp only [emitIRExprAcc, emitIRExprSpec, toString]
      simp only [string_join_cons, emitIRTyAcc_eq, ih1, ih2, ih3, String.append_assoc]
  | nil =>
      intro depth names k
      dsimp only [emitIRExprAcc, emitIRExprSpec, toString]
      simp only [string_join_cons, emitIRTyAcc_eq, String.append_assoc]

/-- **Linear `emitIRExpr` Equivalence (`emitIRExpr_eq_spec`, `[propext]`):** -/
theorem emitIRExpr_eq_spec (depth : Nat) {Γ : List IRTy} {A : IRTy}
    (names : EnvNames Γ) (e : IRExpr Γ A) :
    emitIRExpr depth names e = emitIRExprSpec depth names e := by
  simp only [emitIRExpr, emitIRExprAcc_eq, string_join_nil, String.append_empty]

end Feijoa.Extract

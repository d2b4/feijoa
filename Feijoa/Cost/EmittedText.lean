import Feijoa.Extract.EmitLean.Sound
import Feijoa.Extract.EmitLean.TypeNamesSound
import Feijoa.Cost.Nodes
import Lean.Elab.Tactic.Simproc

/-!
# How long the emitted program is (`Feijoa.Cost.EmittedText`)

The printer writes each large type once and its name everywhere else (issue #726), so the text is in proportion to the
nodes of the program and the number of different types in it, times the digits of a name:

- `emitIRExpr_length_le`: the program as Lean code;
- `emitTypeDefs_length_le`: the definitions of the types.
-/

namespace Feijoa.Extract

/-- The digits of the numbers in a program. -/
def IRExpr.digits {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .nLit n => (toString n).utf8ByteSize
  | .var _ | .unitLit | .bLit _ | .nil => 0
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.digits
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.digits + b.digits
  | .ite a b c | .natCase a b c | .natFold a b c | .natFoldFun a b c | .sumCase a b c | .listCase a b c
  | .listFold a b c | .listFoldFun a b c | .natFoldStop a b c | .listFoldStop a b c => a.digits + b.digits + c.digits

/-- Every name is at most `V` bytes long. -/
inductive EnvNames.Short (V : Nat) : {Γ : List IRTy} → EnvNames Γ → Prop where
  | nil : EnvNames.Short V .nil
  | cons {A : IRTy} {Γ : List IRTy} {x : String} {r : EnvNames Γ} (hx : x.utf8ByteSize ≤ V) (hr : r.Short V) :
      EnvNames.Short V (.cons (A := A) x r)

theorem lookupVarName_size {V : Nat} : {Γ : List IRTy} → {A : IRTy} → (names : EnvNames Γ) → names.Short V →
    (m : IRMem Γ A) → (lookupVarName names m).utf8ByteSize ≤ V
  | _ :: _, _, .cons _ _, .cons h _, .here => h
  | _ :: _, _, .cons _ r, .cons _ h, .there m => lookupVarName_size r h m


open Lean Meta in
/-- The size of a string that stands in the text. -/
simproc_decl literalSize (String.utf8ByteSize _) := fun e => do
  let .app _ x := e | return .continue
  let .lit (.strVal s) := (← instantiateMVars x).consumeMData | return .continue
  let n := mkNatLit s.utf8ByteSize
  return .done { expr := n, proof? := some (← mkExpectedTypeHint (← mkEqRefl n) (← mkEq e n)) }

/-- A list holds what it was extended from. -/
theorem types_sub (ast : Bool) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (k : List IRTy) (B : IRTy), B ∈ k → B ∈ e.types ast k := by
  induction e <;> intro k B h <;> unfold IRExpr.types <;> (try split) <;>
    (first | assumption | (repeat' apply List.mem_cons_of_mem) <;> first
      | assumption
      | (rename_i ih; exact ih _ _ h)
      | (rename_i ih₁ ih₂; exact ih₁ _ _ (ih₂ _ _ h))
      | (rename_i ih₁ ih₂ ih₃; exact ih₁ _ _ (ih₂ _ _ (ih₃ _ _ h)))
      | (rename_i ih _; exact ih _ _ h)
      | (rename_i ih₁ ih₂ _; exact ih₁ _ _ (ih₂ _ _ h))
      | (rename_i ih₁ ih₂ ih₃ _; exact ih₁ _ _ (ih₂ _ _ (ih₃ _ _ h))))

theorem emitNatOp_size (o : NatOp) : (emitNatOp o).utf8ByteSize ≤ 26 := by cases o <;> decide

theorem toString_self (s : String) : toString s = s := rfl

/-- `h` puts a type in the list that `ht` is about, behind at most three types of the node itself. -/
local macro "inner " ht:ident h:term : tactic => `(tactic| (unfold IRExpr.types at $ht:ident; first
  | exact $ht _ $h
  | exact $ht _ (.tail _ $h)
  | exact $ht _ (.tail _ (.tail _ $h))
  | exact $ht _ (.tail _ (.tail _ (.tail _ $h)))
  | (split at $ht:ident <;> first
      | exact $ht _ $h
      | exact $ht _ (.tail _ $h)
      | exact $ht _ (.tail _ (.tail _ $h)))))

/-- Add up the text of one node: the pieces, and the types that `ht` bounds. -/
local macro "sizes " ht:ident : tactic => `(tactic| (
  try unfold IRExpr.types at $ht:ident
  try split at $ht:ident
  all_goals
    try have := $ht _ (.head _)
    try have := $ht _ (.tail _ (.head _))
    try have := $ht _ (.tail _ (.tail _ (.head _)))
    dsimp only [emitIRExprSpec]
    simp only [toString_self, String.utf8ByteSize_append, literalSize, Nat.add_mul, Nat.one_mul]
    omega))

theorem emitIRExprSpec_size_le (ty : IRTy → String) {V L N : Nat} (hV : ∀ d < N, (freshVarName d).utf8ByteSize ≤ V)
    (ast : Bool) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (depth : Nat) (names : EnvNames Γ) (k : List IRTy), names.Short V → depth + 4 * e.nodes ≤ N →
      (∀ B ∈ e.types ast k, (ty B).utf8ByteSize ≤ L) →
      (emitIRExprSpec ty depth names e).utf8ByteSize ≤ e.nodes * (90 + 5 * L + 4 * V) + e.digits := by
  induction e <;> intro depth names k hn hd ht <;> dsimp only [IRExpr.nodes, IRExpr.digits] at hd ⊢ <;>
    have v0 := hV depth (by omega) <;> have v1 := hV (depth + 1) (by omega) <;>
    have v2 := hV (depth + 2) (by omega) <;> have v3 := hV (depth + 3) (by omega)
  case var m =>
      have := lookupVarName_size names hn m
      dsimp only [emitIRExprSpec]; omega
  case bLit b => cases b <;> sizes ht
  case unitLit | nil | nLit => sizes ht
  case succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      have := ih depth names k hn (by omega) (fun B hB => by inner ht hB)
      sizes ht
  case lam e ih =>
      have := ih (depth + 1) (.cons (freshVarName depth) names) k (.cons v0 hn) (by omega) (fun B hB => by inner ht hB)
      sizes ht
  case natOp o a b iha ihb =>
      have := iha depth names (b.types ast k) hn (by omega) (fun B hB => by inner ht hB)
      have := ihb depth names k hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B hB))
      have := emitNatOp_size o
      sizes ht
  case pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      have := iha depth names (b.types ast k) hn (by omega) (fun B hB => by inner ht hB)
      have := ihb depth names k hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B hB))
      sizes ht
  case letIn a b iha ihb =>
      have := iha depth names (b.types ast k) hn (by omega) (fun B hB => by inner ht hB)
      have := ihb (depth + 1) (.cons (freshVarName depth) names) k (.cons v0 hn) (by omega)
        (fun B hB => by inner ht (types_sub ast a _ B hB))
      sizes ht
  case ite a b c iha ihb ihc =>
      have := iha depth names (b.types ast (c.types ast k)) hn (by omega) (fun B hB => by inner ht hB)
      have := ihb depth names (c.types ast k) hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B hB))
      have := ihc depth names k hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B (types_sub ast b _ B hB)))
      sizes ht
  case sumCase a b c iha ihb ihc =>
      have := iha (depth + 1) (.cons (freshVarName depth) names) (b.types ast (c.types ast k)) (.cons v0 hn) (by omega)
        (fun B hB => by inner ht hB)
      have := ihb (depth + 1) (.cons (freshVarName depth) names) (c.types ast k) (.cons v0 hn) (by omega)
        (fun B hB => by inner ht (types_sub ast a _ B hB))
      have := ihc depth names k hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B (types_sub ast b _ B hB)))
      sizes ht
  case natCase a b c iha ihb ihc | natFoldStop a b c iha ihb ihc =>
      have := iha depth names (b.types ast (c.types ast k)) hn (by omega) (fun B hB => by inner ht hB)
      have := ihb (depth + 1) (.cons (freshVarName depth) names) (c.types ast k) (.cons v0 hn) (by omega)
        (fun B hB => by inner ht (types_sub ast a _ B hB))
      have := ihc depth names k hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B (types_sub ast b _ B hB)))
      sizes ht
  case natFold a b c iha ihb ihc =>
      have := iha depth names (b.types ast (c.types ast k)) hn (by omega) (fun B hB => by inner ht hB)
      have := ihb (depth + 2) (.cons (freshVarName (depth + 1)) (.cons (freshVarName depth) names)) (c.types ast k)
        (EnvNames.Short.cons v1 (EnvNames.Short.cons v0 hn)) (by omega) (fun B hB => by inner ht (types_sub ast a _ B hB))
      have := ihc depth names k hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B (types_sub ast b _ B hB)))
      sizes ht
  case listCase a b c iha ihb ihc | listFoldStop a b c iha ihb ihc =>
      have := iha depth names (b.types ast (c.types ast k)) hn (by omega) (fun B hB => by inner ht hB)
      have := ihb (depth + 2) (.cons (freshVarName (depth + 1)) (.cons (freshVarName depth) names)) (c.types ast k)
        (EnvNames.Short.cons v1 (EnvNames.Short.cons v0 hn)) (by omega) (fun B hB => by inner ht (types_sub ast a _ B hB))
      have := ihc depth names k hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B (types_sub ast b _ B hB)))
      sizes ht
  case natFoldFun a b c iha ihb ihc | listFold a b c iha ihb ihc =>
      have := iha depth names (b.types ast (c.types ast k)) hn (by omega) (fun B hB => by inner ht hB)
      have := ihb (depth + 3) (.cons (freshVarName (depth + 2)) (.cons (freshVarName (depth + 1))
        (.cons (freshVarName depth) names))) (c.types ast k)
        (EnvNames.Short.cons v2 (EnvNames.Short.cons v1 (EnvNames.Short.cons v0 hn))) (by omega) (fun B hB => by inner ht (types_sub ast a _ B hB))
      have := ihc depth names k hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B (types_sub ast b _ B hB)))
      sizes ht
  case listFoldFun a b c iha ihb ihc =>
      have := iha depth names (b.types ast (c.types ast k)) hn (by omega) (fun B hB => by inner ht hB)
      have := ihb (depth + 4) (.cons (freshVarName (depth + 3)) (.cons (freshVarName (depth + 2))
        (.cons (freshVarName (depth + 1)) (.cons (freshVarName depth) names)))) (c.types ast k)
        (EnvNames.Short.cons v3 (EnvNames.Short.cons v2 (EnvNames.Short.cons v1 (EnvNames.Short.cons v0 hn)))) (by omega) (fun B hB => by inner ht (types_sub ast a _ B hB))
      have := ihc depth names k hn (by omega) (fun B hB => by inner ht (types_sub ast a _ B (types_sub ast b _ B hB)))
      sizes ht

/-! ## Numbers and names -/

private theorem digit_size (r : Nat) (h : r < 10) : (String.ofList [Nat.digitChar r]).utf8ByteSize = 1 := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem toDigitsCore_size : ∀ (fuel n : Nat) (ds : List Char) (b : Nat), n < 2 ^ b → 0 < b →
    (String.ofList (Nat.toDigitsCore 10 fuel n ds)).utf8ByteSize ≤ b + (String.ofList ds).utf8ByteSize
  | 0, _, _, _, _, _ => Nat.le_add_left _ _
  | fuel + 1, n, ds, b, h, hb => by
      have hd := digit_size (n % 10) (Nat.mod_lt _ (by decide))
      have hc : (String.ofList (Nat.digitChar (n % 10) :: ds)).utf8ByteSize = 1 + (String.ofList ds).utf8ByteSize := by
        rw [← List.singleton_append, String.ofList_append, String.utf8ByteSize_append, hd]
      rw [Nat.toDigitsCore.eq_2]
      split
      · rw [hc]; omega
      · next h10 =>
          cases b with
          | zero => omega
          | succ b =>
            have h2 : n / 10 < 2 ^ b := by rw [Nat.pow_succ] at h; omega
            have hb : 0 < b := by
              cases b with
              | zero => rw [Nat.pow_zero] at h2; omega
              | succ b => exact Nat.succ_pos b
            have := toDigitsCore_size fuel (n / 10) (Nat.digitChar (n % 10) :: ds) b h2 hb
            rw [hc] at this; omega

theorem toString_size (n : Nat) : (toString n).utf8ByteSize ≤ Nat.log2 n + 1 :=
  toDigitsCore_size (n + 1) n [] (Nat.log2 n + 1) Nat.lt_log2_self (Nat.succ_pos _)

/-- No number below `n` has more than `D` digits. -/
def Digits (n D : Nat) : Prop := ∀ m < n, (toString m).utf8ByteSize ≤ D

theorem digits_log2 {n N : Nat} (h : n ≤ N) : Digits n (Nat.log2 N + 1) := fun m hm => by
  refine Nat.le_trans (toString_size m) (Nat.succ_le_succ ?_)
  have hN : N ≠ 0 := by omega
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => exact (Nat.le_log2 hN).2 (Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero m)) (Nat.le_trans (Nat.le_of_lt hm) h))

theorem emitTyRef_size_le {Ts : List IRTy} {D : Nat} (hD : Digits Ts.length D) : ∀ (r : TyRef) {A : IRTy},
    r.expand Ts = some A → (emitTyRef r).utf8ByteSize ≤ r.nodes * (7 + D)
  | .name n, _, h => by
      have := hD n (List.getElem?_eq_some_iff.1 h).1
      dsimp only [emitTyRef, TyRef.nodes, nameLimit]
      simp only [toString_self, String.utf8ByteSize_append, literalSize]; omega
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => by
      dsimp only [emitTyRef, TyRef.nodes]; simp only [literalSize]; omega
  | .pair a b, _, h | .sum a b, _, h | .arr a b, _, h => by
      unfold TyRef.expand at h
      cases ha : a.expand Ts with
      | none => rw [ha] at h; cases h
      | some A =>
        cases hb : b.expand Ts with
        | none => rw [ha, hb] at h; cases h
        | some B =>
            have := emitTyRef_size_le hD a ha
            have := emitTyRef_size_le hD b hb
            dsimp only [emitTyRef, TyRef.nodes]
            simp only [toString_self, String.utf8ByteSize_append, literalSize, Nat.add_mul]; omega
  | .list a, _, h => by
      unfold TyRef.expand at h
      cases ha : a.expand Ts with
      | none => rw [ha] at h; cases h
      | some A =>
          have := emitTyRef_size_le hD a ha
          dsimp only [emitTyRef, TyRef.nodes]
          simp only [toString_self, String.utf8ByteSize_append, literalSize, Nat.add_mul]; omega

theorem emitTyRefAST_size_le {Ts : List IRTy} {D : Nat} (hD : Digits Ts.length D) : ∀ (r : TyRef) {A : IRTy},
    r.expand Ts = some A → (emitTyRefAST r).utf8ByteSize ≤ r.nodes * (28 + D)
  | .name n, _, h => by
      have := hD n (List.getElem?_eq_some_iff.1 h).1
      dsimp only [emitTyRefAST, TyRef.nodes, nameLimit]
      simp only [toString_self, String.utf8ByteSize_append, literalSize]; omega
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => by
      dsimp only [emitTyRefAST, TyRef.nodes]; simp only [literalSize]; omega
  | .pair a b, _, h | .sum a b, _, h | .arr a b, _, h => by
      unfold TyRef.expand at h
      cases ha : a.expand Ts with
      | none => rw [ha] at h; cases h
      | some A =>
        cases hb : b.expand Ts with
        | none => rw [ha, hb] at h; cases h
        | some B =>
            have := emitTyRefAST_size_le hD a ha
            have := emitTyRefAST_size_le hD b hb
            dsimp only [emitTyRefAST, TyRef.nodes]
            simp only [toString_self, String.utf8ByteSize_append, literalSize, Nat.add_mul]; omega
  | .list a, _, h => by
      unfold TyRef.expand at h
      cases ha : a.expand Ts with
      | none => rw [ha] at h; cases h
      | some A =>
          have := emitTyRefAST_size_le hD a ha
          dsimp only [emitTyRefAST, TyRef.nodes]
          simp only [toString_self, String.utf8ByteSize_append, literalSize, Nat.add_mul]; omega

theorem emitTypeDefsAcc_size_le (ast : Bool) {D W : Nat} : ∀ (n : Nat) (rs : List TyRef) (k : List String), Digits n D →
    (∀ r ∈ rs, (emitTyRef r).utf8ByteSize + (emitTyRefAST r).utf8ByteSize ≤ W) →
    (String.join (emitTypeDefsAcc ast n rs k)).utf8ByteSize ≤ n * (72 + 2 * D + W) + (String.join k).utf8ByteSize
  | 0, _, _, _, _ => by unfold emitTypeDefsAcc; exact Nat.le_add_left _ _
  | n + 1, [], _, _, _ => Nat.le_add_left _ _
  | n + 1, r :: rs, k, hD, h => by
      have h1 := hD n (Nat.lt_succ_self n)
      have h2 := h r (.head _)
      unfold emitTypeDefsAcc
      refine Nat.le_trans (emitTypeDefsAcc_size_le ast n rs _ (fun m hm => hD m (Nat.lt_succ_of_lt hm))
        (fun r hr => h r (.tail _ hr))) ?_
      cases ast <;>
        simp only [string_join_cons, toString_self, String.utf8ByteSize_append, literalSize, Nat.add_mul, ite_true,
          Bool.false_eq_true, ite_false] <;> omega

/-! ## The program as a term for its `IRExpr` -/

/-- How far the variables point, added up. `emitIRMemASTSpec` writes a variable as so many `there`s. -/
def IRExpr.reach {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var m => m.idx
  | .nLit _ | .unitLit | .bLit _ | .nil => 0
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.reach
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.reach + b.reach
  | .ite a b c | .natCase a b c | .natFold a b c | .natFoldFun a b c | .sumCase a b c | .listCase a b c
  | .listFold a b c | .listFoldFun a b c | .natFoldStop a b c | .listFoldStop a b c => a.reach + b.reach + c.reach

theorem emitIRMemASTSpec_size {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) :
    (emitIRMemASTSpec m).utf8ByteSize ≤ 29 * m.idx + 25 := by
  induction m with
  | here => dsimp only [emitIRMemASTSpec, IRMem.idx]; simp only [literalSize]; omega
  | there m ih =>
      rw [show m.there.idx = m.idx + 1 from rfl]
      dsimp only [emitIRMemASTSpec]
      simp only [toString_self, String.utf8ByteSize_append, literalSize]; omega

theorem emitNatOpAST_size (o : NatOp) : (emitNatOpAST o).utf8ByteSize ≤ 26 := by cases o <;> decide

/-- As `sizes`, for the other printer. -/
local macro "sizesAST " ht:ident : tactic => `(tactic| (
  try unfold IRExpr.types at $ht:ident
  try rw [ite_eq_left rfl] at $ht:ident
  try have := $ht _ (.head _)
  try have := $ht _ (.tail _ (.head _))
  try have := $ht _ (.tail _ (.tail _ (.head _)))
  dsimp only [emitIRExprASTSpec]
  simp only [toString_self, String.utf8ByteSize_append, literalSize, Nat.add_mul, Nat.one_mul]
  omega))

theorem emitIRExprASTSpec_size_le (ty : IRTy → String) {L : Nat} {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (k : List IRTy), (∀ B ∈ e.types true k, (ty B).utf8ByteSize ≤ L) →
      (emitIRExprASTSpec ty e).utf8ByteSize ≤ e.nodes * (80 + 3 * L) + 29 * e.reach + e.digits := by
  induction e <;> intro k ht <;> dsimp only [IRExpr.nodes, IRExpr.digits, IRExpr.reach]
  case var m => have := emitIRMemASTSpec_size m; sizesAST ht
  case bLit b => cases b <;> sizesAST ht
  case unitLit | nil | nLit => sizesAST ht
  case succ e ih | fst e ih | snd e ih | inl e ih | inr e ih | lam e ih =>
      have := ih k (fun B hB => by inner ht hB)
      sizesAST ht
  case natOp o a b iha ihb =>
      have := iha (b.types true k) (fun B hB => by inner ht hB)
      have := ihb k (fun B hB => by inner ht (types_sub true a _ B hB))
      have := emitNatOpAST_size o
      sizesAST ht
  case pair a b iha ihb | cons a b iha ihb | app a b iha ihb | letIn a b iha ihb =>
      have := iha (b.types true k) (fun B hB => by inner ht hB)
      have := ihb k (fun B hB => by inner ht (types_sub true a _ B hB))
      sizesAST ht
  all_goals
      next a b c iha ihb ihc =>
      have := iha (b.types true (c.types true k)) (fun B hB => by inner ht hB)
      have := ihb (c.types true k) (fun B hB => by inner ht (types_sub true a _ B hB))
      have := ihc k (fun B hB => by inner ht (types_sub true a _ B (types_sub true b _ B hB)))
      sizesAST ht

/-! ## The whole text -/

theorem expand_take {Ts : List IRTy} {n : Nat} {r : TyRef} {A : IRTy} (h : r.expand (Ts.take n) = some A) :
    r.expand Ts = some A := by
  have := r.expand_append (Ts.drop n) h
  rwa [List.take_append_drop] at this

private theorem add_up {n t l d a b x y : Nat} (e1 : t * x ≤ t * (44 * l + 760)) (e2 : n * y ≤ n * (44 * l + 760))
    (hb : b ≤ n * y + d) (ha : a ≤ 8 * (l + 8)) :
    t * x + (15 + (a + (6 + (b + (1 + 0))))) ≤ n * (44 * l + 760) + t * (44 * l + 760) + (44 * l + 760) + d := by
  omega

/-- **How long the program is as Lean code.** `Ts` are the types that have a name. They are different, and each is a type in
    the program or a part of one. So the text is at most in proportion to the nodes of the program and its different types,
    times the logarithm of their number, beside the digits of the numbers in the program. -/
theorem emitExported_size_le (ast : Bool) (prog : ExtractedProg) :
    ∃ Ts : List IRTy, Ts.Nodup ∧ (∀ T ∈ Ts, ∃ A ∈ prog.types ast, T.PartOf A) ∧
      (emitExported ast (TyTable.addAll (prog.types ast) {}) prog).utf8ByteSize ≤
        (prog.ir.nodes + Ts.length + 1) * (44 * Nat.log2 (4 * prog.ir.nodes + Ts.length) + 760) + prog.ir.digits := by
  obtain ⟨Ts, hnd, hpart, hnamed, -, hdefs, hmean, hsmall⟩ := nameTypes_sound (prog.types ast)
  refine ⟨Ts, hnd, hpart, ?_⟩
  generalize hN : 4 * prog.ir.nodes + Ts.length = N
  have hD : Digits Ts.length (Nat.log2 N + 1) := digits_log2 (by omega)
  have hV : ∀ d < 4 * prog.ir.nodes, (freshVarName d).utf8ByteSize ≤ Nat.log2 N + 3 := fun d hd => by
    have := digits_log2 (N := N) (by omega) d hd
    dsimp only [freshVarName]
    simp only [toString_self, String.utf8ByteSize_append, literalSize]; omega
  -- what the printer writes for a type
  have hty : ∀ B ∈ prog.types ast, (emitTyRef ((TyTable.addAll (prog.types ast) {}).ref B)).utf8ByteSize ≤
      8 * (Nat.log2 N + 8) := fun B hB => by
    refine Nat.le_trans (emitTyRef_size_le hD _ (hmean B)) (Nat.le_trans (Nat.mul_le_mul_right _ (hsmall B hB)) ?_)
    rw [show nameLimit = 8 from rfl]; omega
  have hbody := emitIRExprSpec_size_le _ hV ast prog.ir 0 .nil [] .nil (by omega)
    (fun B hB => hty B (.tail _ hB))
  have hsig := hty _ (.head _)
  have hrefs : ∀ r ∈ (TyTable.addAll (prog.types ast) {}).defs,
      (emitTyRef r).utf8ByteSize + (emitTyRefAST r).utf8ByteSize ≤ 17 * (2 * Nat.log2 N + 37) := fun r hr => by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_reverse.2 hr)
    obtain ⟨⟨T, _, hx⟩, hb⟩ := hdefs n r hn
    have h1 := Nat.le_trans (emitTyRef_size_le hD r (expand_take hx)) (Nat.mul_le_mul_right _ hb)
    have h2 := Nat.le_trans (emitTyRefAST_size_le hD r (expand_take hx)) (Nat.mul_le_mul_right _ hb)
    rw [show 2 * nameLimit + 1 = 17 from rfl] at h1 h2; omega
  unfold emitExported
  dsimp only []
  rw [emitIRExpr_eq_spec, hnamed]
  refine Nat.le_trans (emitTypeDefsAcc_size_le ast _ _ _ hD hrefs) ?_
  simp only [string_join_cons, string_join_nil, String.utf8ByteSize_append, literalSize]
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have e1 : Ts.length * (72 + 2 * (Nat.log2 N + 1) + 17 * (2 * Nat.log2 N + 37)) ≤
      Ts.length * (44 * Nat.log2 N + 760) := Nat.mul_le_mul_left _ (by omega)
  have e2 : prog.ir.nodes * (90 + 5 * (8 * (Nat.log2 N + 8)) + 4 * (Nat.log2 N + 3)) ≤
      prog.ir.nodes * (44 * Nat.log2 N + 760) := Nat.mul_le_mul_left _ (by omega)
  exact add_up e1 e2 hbody hsig

/-- **How long the program is as a term for its `IRExpr`,** which `--verify` adds. A variable is written as so many `there`s
    as there are others before it. -/
theorem emitExportedIR_size_le (prog : ExtractedProg) :
    ∃ Ts : List IRTy, Ts.Nodup ∧ (∀ T ∈ Ts, ∃ A ∈ prog.types true, T.PartOf A) ∧
      (emitExportedIR (TyTable.addAll (prog.types true) {}) prog).utf8ByteSize ≤
        (prog.ir.nodes + 1) * (24 * Nat.log2 Ts.length + 900) + 29 * prog.ir.reach + prog.ir.digits := by
  obtain ⟨Ts, hnd, hpart, hnamed, -, hdefs, hmean, hsmall⟩ := nameTypes_sound (prog.types true)
  refine ⟨Ts, hnd, hpart, ?_⟩
  have hD : Digits Ts.length (Nat.log2 Ts.length + 1) := digits_log2 (Nat.le_refl _)
  have hty : ∀ B ∈ prog.types true, (emitTyRefAST ((TyTable.addAll (prog.types true) {}).ref B)).utf8ByteSize ≤
      8 * (Nat.log2 Ts.length + 29) := fun B hB => by
    refine Nat.le_trans (emitTyRefAST_size_le hD _ (hmean B)) (Nat.le_trans (Nat.mul_le_mul_right _ (hsmall B hB)) ?_)
    rw [show nameLimit = 8 from rfl]; omega
  have hbody := emitIRExprASTSpec_size_le _ prog.ir [] (fun B hB => hty B (.tail _ hB))
  have hsig := hty _ (.head _)
  unfold emitExportedIR
  dsimp only []
  rw [emitIRExprAST_eq_spec]
  simp only [toString_self, String.utf8ByteSize_append, literalSize]
  rw [Nat.add_mul, Nat.one_mul]
  have e2 : prog.ir.nodes * (80 + 3 * (8 * (Nat.log2 Ts.length + 29))) ≤
      prog.ir.nodes * (24 * Nat.log2 Ts.length + 900) := Nat.mul_le_mul_left _ (by omega)
  omega

end Feijoa.Extract

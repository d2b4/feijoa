import Feijoa.Cost.Nodes
import Feijoa.Cost.TypeNames

/-!
# How long it takes to print a program (`Feijoa.Cost.PrinterSteps`)

The printer puts each piece of text in front of a list. It goes through the program once, asks for each type of a node
what to write for it, and looks up the name of each variable:

- `emitIRExprAcc_steps_le`: the program as Lean code;
- `emitIRExprASTAcc_steps_le`: the program as a term, for `--verify`;
- `emitTypeDefsAcc_steps_le`: the definitions of the types that have a name.

Joining the pieces takes time in the length of the text, which `Feijoa/Cost/EmittedText.lean` bounds.
-/

/-- Joining two strings and writing a number are one step here. The text that they make counts in `EmittedText.lean`. -/
def String.append.steps (_ _ : String) : Nat := 1
def Nat.repr.steps (_ : Nat) : Nat := 1

namespace Feijoa.Extract

count_steps emitNatOp emitNatOpAST freshVarName lookupVarName emitIRMemASTAcc
count_steps emitIRExprAcc emitIRExprASTAcc emitTyRef emitTyRefAST emitTypeDefsAcc

theorem lookupVarName_steps_le : {Γ : List IRTy} → {A : IRTy} → (names : EnvNames Γ) → (m : IRMem Γ A) →
    lookupVarName.steps names m ≤ Γ.length
  | _ :: _, _, .cons _ _, .here => Nat.succ_le_succ (Nat.zero_le _)
  | _ :: _, _, .cons _ r, .there m => Nat.succ_le_succ (lookupVarName_steps_le r m)

theorem emitIRMemASTAcc_steps_le : {Γ : List IRTy} → {A : IRTy} → (m : IRMem Γ A) → (k : List String) →
    emitIRMemASTAcc.steps m k ≤ Γ.length
  | _ :: _, _, .here, _ => Nat.succ_le_succ (Nat.zero_le _)
  | _ :: _, _, .there m, _ => Nat.succ_le_succ (emitIRMemASTAcc_steps_le m _)

private theorem repr_steps (n : Nat) : Nat.repr.steps n ≤ 1 := Nat.le_refl _

private theorem name_steps (d : Nat) : freshVarName.steps d ≤ 3 := Nat.le_refl _

private theorem op_steps (o : NatOp) : emitNatOp.steps o ≤ 1 ∧ emitNatOpAST.steps o ≤ 1 := by
  cases o <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem max2 {a b c n : Nat} (h : n + (max a b + c) ≤ N) : n + a + c ≤ N ∧ n + b + c ≤ N := by
  have := Nat.le_max_left a b; have := Nat.le_max_right a b; exact ⟨by omega, by omega⟩

private theorem max3 {a b c d n : Nat} (h : n + (max (max a b) c + d) ≤ N) : n + a + d ≤ N ∧ n + b + d ≤ N ∧ n + c + d ≤ N := by
  have := Nat.le_max_left a b; have := Nat.le_max_right a b
  have := Nat.le_max_left (max a b) c; have := Nat.le_max_right (max a b) c
  exact ⟨by omega, by omega, by omega⟩

private theorem below {f : IRTy → Nat} (hs : ∀ B, f B ≤ s) : ∃ r : IRTy → Nat, ∀ B, f B = s - r B :=
  ⟨fun B => s - f B, fun B => by have := hs B; show f B = s - (s - f B); omega⟩

/-- Add up the steps of one node, with the bounds for its parts. -/
local macro "add_up " h:ident " [" hs:ident,* "]" : tactic => `(tactic| (
  unfold_steps
  try simp only [$h:ident]
  use_bounds [repr_steps, name_steps, $hs,*]
  simp only [Nat.add_mul, Nat.one_mul]
  omega))

section
variable (ty : IRTy → String) (ty_steps : IRTy → Nat) {s N : Nat} (hs : ∀ B, ty_steps B ≤ s)
include hs

/-- For each node one step, one for each variable in scope, and at most five types. -/
theorem emitIRExprAcc_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (depth : Nat) (names : EnvNames Γ) (k : List String), Γ.length + e.height ≤ N →
      emitIRExprAcc.steps ty ty_steps depth names e k ≤ e.nodes * (N + 5 * s + 10) := by
  obtain ⟨r, hr⟩ := below hs
  induction e <;> intro depth names k h <;> dsimp only [IRExpr.height] at h <;> dsimp only [IRExpr.nodes]
  case var m => have := lookupVarName_steps_le names m; unfold_steps; omega
  case bLit b => cases b <;> unfold_steps <;> omega
  case unitLit | nLit => add_up hr []
  case nil => add_up hr []
  case succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      have ih := fun d ns k => ih d ns k (by omega)
      add_up hr [ih]
  case lam e ih =>
      have ih := fun d ns k => ih d ns k (by rw [List.length_cons]; omega)
      add_up hr [ih]
  case natOp o a b iha ihb =>
      obtain ⟨ha, hb⟩ := max2 h; have := op_steps o
      have iha := fun d ns k => iha d ns k (by omega)
      have ihb := fun d ns k => ihb d ns k (by omega)
      add_up hr [iha, ihb]
  case pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      obtain ⟨ha, hb⟩ := max2 h
      have iha := fun d ns k => iha d ns k (by omega)
      have ihb := fun d ns k => ihb d ns k (by omega)
      add_up hr [iha, ihb]
  case letIn a b iha ihb =>
      obtain ⟨ha, hb⟩ := max2 h
      have iha := fun d ns k => iha d ns k (by omega)
      have ihb := fun d ns k => ihb d ns k (by rw [List.length_cons]; omega)
      add_up hr [iha, ihb]
  all_goals
    rename_i iha ihb ihc
    obtain ⟨ha, hb, hc⟩ := max3 h
    have iha := fun d ns k => iha d ns k (by first | omega | (simp only [List.length_cons]; omega))
    have ihb := fun d ns k => ihb d ns k (by first | omega | (simp only [List.length_cons]; omega))
    have ihc := fun d ns k => ihc d ns k (by first | omega | (simp only [List.length_cons]; omega))
    add_up hr [iha, ihb, ihc]

/-- The same for `--verify`. There the position of a variable is written in unary. -/
theorem emitIRExprASTAcc_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ k : List String, Γ.length + e.height ≤ N → emitIRExprASTAcc.steps ty ty_steps e k ≤ e.nodes * (N + 5 * s + 10) := by
  obtain ⟨r, hr⟩ := below hs
  induction e <;> intro k h <;> dsimp only [IRExpr.height] at h <;> dsimp only [IRExpr.nodes]
  case var m => have := fun k => emitIRMemASTAcc_steps_le m k; unfold_steps; use_bounds [this]; omega
  case bLit b => cases b <;> unfold_steps <;> omega
  case unitLit | nLit => add_up hr []
  case nil => add_up hr []
  case succ e ih | fst e ih | snd e ih | inl e ih | inr e ih | lam e ih =>
      have ih := fun k => ih k (by first | omega | (simp only [List.length_cons]; omega))
      add_up hr [ih]
  case natOp o a b iha ihb =>
      obtain ⟨ha, hb⟩ := max2 h; have := op_steps o
      have iha := fun k => iha k (by omega)
      have ihb := fun k => ihb k (by omega)
      add_up hr [iha, ihb]
  case pair a b iha ihb | cons a b iha ihb | app a b iha ihb | letIn a b iha ihb =>
      obtain ⟨ha, hb⟩ := max2 h
      have iha := fun k => iha k (by omega)
      have ihb := fun k => ihb k (by first | omega | (simp only [List.length_cons]; omega))
      add_up hr [iha, ihb]
  all_goals
    rename_i iha ihb ihc
    obtain ⟨ha, hb, hc⟩ := max3 h
    have iha := fun k => iha k (by first | omega | (simp only [List.length_cons]; omega))
    have ihb := fun k => ihb k (by first | omega | (simp only [List.length_cons]; omega))
    have ihc := fun k => ihc k (by first | omega | (simp only [List.length_cons]; omega))
    add_up hr [iha, ihb, ihc]
end

private theorem append_steps (a b : String) : String.append.steps a b ≤ 1 := Nat.le_refl _

theorem emitTyRef_steps_le (r : TyRef) : emitTyRef.steps r ≤ 6 * r.nodes := by
  have h : nameLimit = 8 := rfl
  induction r <;> unfold_steps <;> dsimp only [TyRef.nodes] <;> use_bounds [append_steps, repr_steps] <;> omega

theorem emitTyRefAST_steps_le (r : TyRef) : emitTyRefAST.steps r ≤ 6 * r.nodes := by
  have h : nameLimit = 8 := rfl
  induction r <;> unfold_steps <;> dsimp only [TyRef.nodes] <;> use_bounds [append_steps, repr_steps] <;> omega

/-- A name for a type has at most eight nodes (`nameTypes_sound`), so each definition takes a fixed number of steps. -/
theorem emitTypeDefsAcc_steps_le (ast : Bool) : ∀ (n : Nat) (rs : List TyRef) (k : List String),
    (∀ r ∈ rs, r.nodes ≤ nameLimit) → emitTypeDefsAcc.steps ast n rs k ≤ rs.length * 120 + 1
  | 0, _, _, _ => by unfold_steps; omega
  | _ + 1, [], _, _ => by unfold_steps; omega
  | n + 1, r :: rs, k, h => by
      have ih := fun k => emitTypeDefsAcc_steps_le ast n rs k (fun r' h' => h r' (.tail _ h'))
      have h1 := And.intro (emitTyRef_steps_le r) (emitTyRefAST_steps_le r); have h2 := h r (.head _); have h3 : nameLimit = 8 := rfl
      unfold_steps; rw [List.length_cons]
      split <;> use_bounds [ih, append_steps, repr_steps] <;> omega

end Feijoa.Extract

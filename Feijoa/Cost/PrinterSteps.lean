import Feijoa.Cost.Nodes
import Feijoa.Cost.TypeNames

/-!
# How long it takes to print a program (`Feijoa.Cost.PrinterSteps`)

The printer puts each piece of text in front of a list. It goes through the program once, asks for each type of a node
what to write for it, and looks up the name of each variable:

- `emitIRExprAcc_steps_le`: the program as Lean code, if writing a type `B` takes `ty_steps B` steps;
- `emitIRExprASTAcc_steps_le`: the program as a term, for `--verify`;
- `ExtractedProg.print_steps_le`, `ExtractedProg.printAST_steps_le`: the same for the printers that run, which find the name of
  each type in the table;
- `ExtractedProg.defs_steps_le`: the definitions of the types that have a name.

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

/-- The values of `f` at the types of a list, added up. -/
def typeSum (f : IRTy → Nat) : List IRTy → Nat
  | [] => 0
  | A :: As => f A + typeSum f As

/-- The sum over the types of a program, and over what their list was extended from. -/
theorem typeSum_types (f : IRTy → Nat) (ast : Bool) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ k : List IRTy, typeSum f (e.types ast k) = typeSum f (e.types ast []) + typeSum f k := by
  induction e <;> intro k
  case var | unitLit | bLit | nLit => exact (Nat.zero_add _).symm
  case nil A => rfl
  case succ h | fst h | snd h | inl h | inr h | lam h =>
    unfold IRExpr.types; (try split) <;> simp only [typeSum, h k] <;> omega
  case natOp a b h₁ h₂ | pair a b h₁ h₂ | cons a b h₁ h₂ | app a b h₁ h₂ | letIn a b h₁ h₂ =>
    unfold IRExpr.types; (try split) <;> simp only [typeSum, h₂ k, h₁ (b.types ast k), h₁ (b.types ast [])] <;> omega
  all_goals
    rename_i a b c h₁ h₂ h₃
    unfold IRExpr.types; (try split) <;> simp only [typeSum, h₃ k, h₂ (c.types ast k), h₂ (c.types ast []),
      h₁ (b.types ast (c.types ast k)), h₁ (b.types ast (c.types ast []))] <;> omega

section
variable (ty : IRTy → String) (ty_steps : IRTy → Nat) (ast : Bool) {N : Nat}

/-- For each node ten steps and one for each level of the program. Beside them, writing a type is paid at most three times for each
    place where the list of types has it. -/
theorem emitIRExprAcc_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (depth : Nat) (names : EnvNames Γ) (k : List String), Γ.length + e.height ≤ N →
      emitIRExprAcc.steps ty ty_steps depth names e k ≤ e.nodes * (N + 10) + 3 * typeSum ty_steps (e.types ast []) := by
  induction e <;> intro depth names k h <;> dsimp only [IRExpr.height] at h <;> dsimp only [IRExpr.nodes]
  case var m => have := lookupVarName_steps_le names m; unfold_steps; omega
  case bLit b => cases b <;> unfold_steps <;> omega
  case unitLit | nLit | nil => unfold_steps; unfold IRExpr.types; use_bounds [repr_steps]; simp only [typeSum]; omega
  case succ e ih | fst e ih | snd e ih | inl e ih | inr e ih | lam e ih =>
      have ih := fun d ns k => ih d ns k (by first | omega | (rw [List.length_cons]; omega))
      unfold_steps; (try dsimp only); use_bounds [name_steps, ih]; unfold IRExpr.types
      (try split) <;> simp only [typeSum, Nat.add_mul, Nat.one_mul] <;> omega
  case natOp o a b iha ihb =>
      obtain ⟨ha, hb⟩ := max2 h; have := op_steps o
      have iha := fun d ns k => iha d ns k (by omega)
      have ihb := fun d ns k => ihb d ns k (by omega)
      unfold_steps; use_bounds [iha, ihb]; unfold IRExpr.types
      rw [typeSum_types _ _ a]; simp only [Nat.add_mul, Nat.one_mul]; omega
  case pair a b iha ihb | cons a b iha ihb | app a b iha ihb | letIn a b iha ihb =>
      obtain ⟨ha, hb⟩ := max2 h
      have iha := fun d ns k => iha d ns k (by omega)
      have ihb := fun d ns k => ihb d ns k (by first | omega | (rw [List.length_cons]; omega))
      unfold_steps; (try dsimp only); use_bounds [name_steps, iha, ihb]; unfold IRExpr.types
      (try split) <;> simp only [typeSum, typeSum_types _ _ a (b.types _ _), Nat.add_mul, Nat.one_mul] <;> omega
  all_goals
    rename_i a b c iha ihb ihc
    obtain ⟨ha, hb, hc⟩ := max3 h
    have iha := fun d ns k => iha d ns k (by first | omega | (simp only [List.length_cons]; omega))
    have ihb := fun d ns k => ihb d ns k (by first | omega | (simp only [List.length_cons]; omega))
    have ihc := fun d ns k => ihc d ns k (by first | omega | (simp only [List.length_cons]; omega))
    unfold_steps; (try dsimp only); use_bounds [name_steps, iha, ihb, ihc]; unfold IRExpr.types
    (try split) <;> simp only [typeSum, typeSum_types _ _ a (b.types _ _), typeSum_types _ _ b (c.types _ _), Nat.add_mul, Nat.one_mul] <;> omega

/-- The same for `--verify`. There the position of a variable is written in unary. -/
theorem emitIRExprASTAcc_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ k : List String, Γ.length + e.height ≤ N →
      emitIRExprASTAcc.steps ty ty_steps e k ≤ e.nodes * (N + 10) + 3 * typeSum ty_steps (e.types true []) := by
  induction e <;> intro k h <;> dsimp only [IRExpr.height] at h <;> dsimp only [IRExpr.nodes]
  case var m => have := fun k => emitIRMemASTAcc_steps_le m k; unfold_steps; use_bounds [this]; omega
  case bLit b => cases b <;> unfold_steps <;> omega
  case unitLit | nLit | nil => unfold_steps; unfold IRExpr.types; use_bounds [repr_steps]; simp only [typeSum]; omega
  case succ e ih | fst e ih | snd e ih | inl e ih | inr e ih | lam e ih =>
      have ih := fun k => ih k (by first | omega | (rw [List.length_cons]; omega))
      unfold_steps; use_bounds [ih]; unfold IRExpr.types
      (try rw [ite_eq_left rfl]) <;> simp only [typeSum, Nat.add_mul, Nat.one_mul] <;> omega
  case natOp o a b iha ihb =>
      obtain ⟨ha, hb⟩ := max2 h; have := op_steps o
      have iha := fun k => iha k (by omega)
      have ihb := fun k => ihb k (by omega)
      unfold_steps; use_bounds [iha, ihb]; unfold IRExpr.types
      rw [typeSum_types _ _ a]; simp only [Nat.add_mul, Nat.one_mul]; omega
  case pair a b iha ihb | cons a b iha ihb | app a b iha ihb | letIn a b iha ihb =>
      obtain ⟨ha, hb⟩ := max2 h
      have iha := fun k => iha k (by omega)
      have ihb := fun k => ihb k (by first | omega | (rw [List.length_cons]; omega))
      unfold_steps; use_bounds [iha, ihb]; unfold IRExpr.types
      (try rw [ite_eq_left rfl]) <;> simp only [typeSum, typeSum_types _ _ a (b.types _ _), Nat.add_mul, Nat.one_mul] <;> omega
  all_goals
    rename_i a b c iha ihb ihc
    obtain ⟨ha, hb, hc⟩ := max3 h
    have iha := fun k => iha k (by first | omega | (simp only [List.length_cons]; omega))
    have ihb := fun k => ihb k (by first | omega | (simp only [List.length_cons]; omega))
    have ihc := fun k => ihc k (by first | omega | (simp only [List.length_cons]; omega))
    unfold_steps; use_bounds [iha, ihb, ihc]; unfold IRExpr.types
    (try rw [ite_eq_left rfl]) <;> simp only [typeSum, typeSum_types _ _ a (b.types _ _), typeSum_types _ _ b (c.types _ _), Nat.add_mul,
      Nat.one_mul] <;> omega
end

private theorem append_steps (a b : String) : String.append.steps a b ≤ 1 := Nat.le_refl _

theorem emitTyRef_steps_le (r : TyRef) : emitTyRef.steps r ≤ 6 * r.nodes := by
  have h : nameLimit = 8 := rfl
  induction r <;> unfold_steps <;> dsimp only [TyRef.nodes] <;> use_bounds [append_steps, repr_steps] <;> omega

theorem emitTyRefAST_steps_le (r : TyRef) : emitTyRefAST.steps r ≤ 6 * r.nodes := by
  have h : nameLimit = 8 := rfl
  induction r <;> unfold_steps <;> dsimp only [TyRef.nodes] <;> use_bounds [append_steps, repr_steps] <;> omega

/-- `defs_steps_le` below says that the definitions of the table that runs are this small. -/
theorem emitTypeDefsAcc_steps_le (ast : Bool) : ∀ (n : Nat) (rs : List TyRef) (k : List String),
    (∀ r ∈ rs, r.nodes ≤ 2 * nameLimit + 1) → emitTypeDefsAcc.steps ast n rs k ≤ rs.length * 228 + 1
  | 0, _, _, _ => by unfold_steps; omega
  | _ + 1, [], _, _ => by unfold_steps; omega
  | n + 1, r :: rs, k, h => by
      have ih := fun k => emitTypeDefsAcc_steps_le ast n rs k (fun r' h' => h r' (.tail _ h'))
      have h1 := And.intro (emitTyRef_steps_le r) (emitTyRefAST_steps_le r); have h2 := h r (.head _); have h3 : nameLimit = 8 := rfl
      unfold_steps; rw [List.length_cons]
      split <;> use_bounds [ih, append_steps, repr_steps] <;> omega

private theorem typeSum_le {f : IRTy → Nat} {c : Nat} : ∀ {As : List IRTy}, (∀ A ∈ As, f A ≤ sizeOf A * c) →
    typeSum f As ≤ TyTable.total As * c
  | [], _ => Nat.zero_le _
  | A :: As, h => by
      have h1 := h A (.head _)
      have h2 := typeSum_le (As := As) fun B hB => h B (.tail _ hB)
      show f A + typeSum f As ≤ (sizeOf A + TyTable.total As) * c
      rw [Nat.add_mul]; omega

private theorem ref_nodes {As : List IRTy} {A : IRTy} (h : A ∈ As) : ((TyTable.addAll As {}).ref A).nodes ≤ 8 := by
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := nameTypes_sound As
  exact h8 A h

private theorem write_le {As : List IRTy} {A : IRTy} {x : Nat} (hx : x ≤ 6 * 8) :
    TyTable.ref.steps (TyTable.addAll As {}) A + x + 1 ≤ sizeOf A * (2 * Nat.log2 (4 * TyTable.total As + 15) + 58) := by
  have h1 := TyTable.ref_steps_le As A
  have h2 : 1 ≤ sizeOf A := by cases A <;> simp only [IRTy.unit.sizeOf_spec, IRTy.bool.sizeOf_spec, IRTy.nat.sizeOf_spec,
    IRTy.pair.sizeOf_spec, IRTy.sum.sizeOf_spec, IRTy.list.sizeOf_spec, IRTy.arr.sizeOf_spec] <;> omega
  have h3 : sizeOf A * (2 * Nat.log2 (4 * TyTable.total As + 15) + 8) + sizeOf A * 50 =
    sizeOf A * (2 * Nat.log2 (4 * TyTable.total As + 15) + 58) := (Nat.mul_add ..).symm
  omega

private theorem print_le {n As} {Bs : List IRTy} {f : IRTy → Nat} {C : IRTy} (hA : As = C :: Bs)
    (h : ∀ A ∈ As, f A ≤ sizeOf A * (2 * Nat.log2 (4 * TyTable.total As + 15) + 58)) (hn : n ≤ x + 3 * typeSum f Bs) :
    n ≤ x + TyTable.total As * (6 * Nat.log2 (4 * TyTable.total As + 15) + 174) := by
  have h1 := typeSum_le h
  have h2 : typeSum f As = f C + typeSum f Bs := by rw [hA]; rfl
  have h3 : 3 * (TyTable.total As * (2 * Nat.log2 (4 * TyTable.total As + 15) + 58)) =
    TyTable.total As * (6 * Nat.log2 (4 * TyTable.total As + 15) + 174) := by
      rw [Nat.mul_left_comm, Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- **The definitions that `emitExported` prints first.** Each takes at most 228 steps, because what a name stands for is written
    with at most 17 nodes (`nameTypes_sound`). -/
theorem ExtractedProg.defs_steps_le (ast : Bool) (prog : ExtractedProg) (k : List String) :
    let t := TyTable.addAll (prog.types ast) {}
    emitTypeDefsAcc.steps ast t.named t.defs k ≤ t.named * 228 + 1 := by
  obtain ⟨_, _, _, h3, h4, h5, _⟩ := nameTypes_sound (prog.types ast)
  intro t
  rw [show t.named = t.defs.length from h3.trans h4.symm]
  refine emitTypeDefsAcc_steps_le ast _ _ k fun r hr => ?_
  obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_reverse.2 hr)
  exact (h5 n r hn).2

/-- **The printer that `emitExported` calls.** For each node of the program ten steps and one for each level, and for each node of a
    type that the program has at most six searches in the table and 174 steps. The second part is as much as naming the types takes. -/
theorem ExtractedProg.print_steps_le (ast : Bool) (prog : ExtractedProg) :
    let t := TyTable.addAll (prog.types ast) {}
    emitIRExprAcc.steps (fun A => emitTyRef (t.ref A)) (fun A => TyTable.ref.steps t A + emitTyRef.steps (t.ref A) + 1) 0 .nil
      prog.ir [] ≤ prog.ir.nodes * (prog.ir.height + 10) +
        TyTable.total (prog.types ast) * (6 * Nat.log2 (4 * TyTable.total (prog.types ast) + 15) + 174) :=
  print_le (C := prog.sig.toIRTy) rfl
    (fun _ h => write_le (Nat.le_trans (emitTyRef_steps_le _) (Nat.mul_le_mul_left _ (ref_nodes h))))
    (emitIRExprAcc_steps_le _ _ ast prog.ir 0 .nil [] (Nat.le_of_eq (Nat.zero_add _)))

/-- The printer that `emitExportedIR` calls, for `--verify`. -/
theorem ExtractedProg.printAST_steps_le (prog : ExtractedProg) :
    let t := TyTable.addAll (prog.types true) {}
    emitIRExprASTAcc.steps (fun A => emitTyRefAST (t.ref A)) (fun A => TyTable.ref.steps t A + emitTyRefAST.steps (t.ref A) + 1)
      prog.ir [] ≤ prog.ir.nodes * (prog.ir.height + 10) +
        TyTable.total (prog.types true) * (6 * Nat.log2 (4 * TyTable.total (prog.types true) + 15) + 174) :=
  print_le (C := prog.sig.toIRTy) rfl
    (fun _ h => write_le (Nat.le_trans (emitTyRefAST_steps_le _) (Nat.mul_le_mul_left _ (ref_nodes h))))
    (emitIRExprASTAcc_steps_le _ _ prog.ir [] (Nat.le_of_eq (Nat.zero_add _)))

end Feijoa.Extract

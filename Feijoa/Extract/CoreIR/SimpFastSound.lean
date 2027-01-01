import Feijoa.Extract.CoreIR.SimpFast
import Feijoa.Extract.CoreIR.LoopsSound

namespace Feijoa.Extract

/-! ## `simpFast` is `simp` -/

theorem Use.noUse_join (a : Use) : Use.join noUse a = a := by cases a; simp only [join, Nat.zero_add, Bool.false_or]
theorem Use.join_noUse (a : Use) : a.join noUse = a := by cases a; simp only [join, Nat.add_zero, Bool.or_false]

theorem Uses.get_join : ∀ (us vs : Uses) (i : Nat), (us.join vs).get i = (us.get i).join (vs.get i)
  | [], _, _ => (Use.noUse_join _).symm
  | _ :: _, [], _ => (Use.join_noUse _).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: us, _ :: vs, i + 1 => get_join us vs i

theorem Uses.get_tail : ∀ (us : Uses) (i : Nat), us.tail.get i = us.get (i + 1)
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem Uses.get_inside : ∀ (us : Uses) (i : Nat), us.inside.get i = { us.get i with direct := false }
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: us, i + 1 => get_inside us i

theorem IRMem.get_use (s : Bool) {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) :
    ∀ i, (m.use s).get i = if m.isAt i then ⟨1, true, s⟩ else noUse := by
  induction m with
  | here => intro i; cases i <;> rfl
  | there m ih => intro i; cases i with
    | zero => rfl
    | succ i => exact ih i

/-- The uses of all variables agree with what the three walks find for one. -/
theorem IRExpr.get_allUses {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ i, e.allUses.get i = ⟨e.uses i, e.direct i, !e.hasRoom i succRoom⟩ := by
  induction e
  case var m => intro i; rw [allUses, IRMem.get_use, uses, direct, hasRoom]; cases m.isAt i <;> rfl
  case succ e ih =>
    intro i
    cases e
    case var m => rw [allUses, IRMem.get_use, uses, direct, hasRoom, uses, direct, hasRoom]; cases m.isAt i <;> rfl
    all_goals exact ih i
  all_goals
    intro i
    simp only [allUses, uses, direct, hasRoom, Uses.get, Uses.get_join, Uses.get_inside, Uses.get_tail, Use.join, Bool.not_and,
      Bool.not_true, Bool.or_false, Nat.add_assoc, Bool.or_assoc, Use.mk.injEq, Nat.reduceAdd, *]
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | rfl
    | trivial
    | omega
    | exact congrArg _ (Bool.or_comm ..)
    | (rw [Bool.or_left_comm]; exact congrArg _ (Bool.or_comm ..))
    | exact (Bool.or_comm ..).trans (Bool.or_assoc ..)

theorem IRExpr.goesTo_eq {Γ Δ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr Δ A) (i : Nat) :
    e.goesTo (b.allUses.get i) = e.goesIn b i := by
  rw [get_allUses]; simp only [goesTo, goesIn, Bool.not_not]

namespace IRUsed

theorem used_expr {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.used.expr = e ∧ e.used.uses = e.allUses := by
  induction e with
  | lam b ih => exact ⟨congrArg IRExpr.lam ih.1, congrArg (fun us => us.tail.inside) ih.2⟩
  | _ => exact ⟨rfl, rfl⟩

theorem body_used {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) : (IRExpr.lam b).used.body b = b.used := by
  have h := (used_expr b).1
  show (⟨b, b.used.uses, b.used.bodies⟩ : IRUsed _ _) = b.used
  cases hb : b.used; rw [hb] at h; subst h; rfl

theorem letU_used {Γ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr (X :: Γ) A) :
    letU e.used b.used = (IRExpr.letS e b).used := by
  unfold letU IRExpr.letS
  rw [(used_expr e).1, (used_expr b).1, (used_expr e).2, (used_expr b).2, IRExpr.goesTo_eq]
  split <;> rfl

theorem eta_eq {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) :
    b.eta = .lam b ∨ ∃ m, b.eta = .var m := by
  have one : ∀ {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) f, b.eta1 = some f → ∃ m, f = .var m := fun b f h => by
    unfold IRExpr.eta1 at h; (repeat' split at h) <;> first | cases h | (obtain ⟨m, _, rfl⟩ := optMap_some h; exact ⟨m, rfl⟩)
  have two : ∀ {Γ : List IRTy} {A B C : IRTy} (b : IRExpr (B :: A :: Γ) C) f, b.eta2 = some f → ∃ m, f = .var m :=
    fun b f h => by
      unfold IRExpr.eta2 at h; (repeat' split at h) <;> first | cases h | (obtain ⟨m, _, rfl⟩ := optMap_some h; exact ⟨m, rfl⟩)
  unfold IRExpr.eta; split
  · split
    · rename_i h; exact .inr (two _ _ h)
    · exact .inl rfl
  · split
    · rename_i h; exact .inr (one _ _ h)
    · exact .inl rfl

theorem etaU_used {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) : etaU b.used = b.eta.used := by
  unfold etaU; rw [(used_expr b).1]
  rcases eta_eq b with h | ⟨m, h⟩ <;> rw [h] <;> rfl

theorem fstU_used {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : fstU p.used = p.fstS.used := by
  cases p
  case pair a b => show (if b.isValue then a.used else _) = (if b.isValue then a else _ : IRExpr _ _).used; split <;> rfl
  all_goals rfl

theorem sndU_used {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : sndU p.used = p.sndS.used := by
  cases p
  case pair a b => show (if a.isValue then b.used else _) = (if a.isValue then b else _ : IRExpr _ _).used; split <;> rfl
  all_goals rfl

theorem appU_used {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A) :
    appU f.used a.used = (f.appS a).used := by
  unfold appU IRExpr.appS; rw [(used_expr f).1]
  cases h : f.lamBody? with
  | some b => cases lamBody?_some h; exact (congrArg (letU a.used) (body_used b)).trans (letU_used a b)
  | none => simp only [(used_expr f).2, (used_expr a).1, (used_expr a).2]; rfl

theorem app2U_used {Γ : List IRTy} {A B C : IRTy} (f : IRExpr Γ (.arr A (.arr B C))) (e : IRExpr Γ A) (a : IRExpr Γ B) :
    app2U f.used e.used a.used = (f.app2S e a).used := by
  unfold app2U IRExpr.app2S; rw [(used_expr f).1]
  cases h : f.lamBody? with
  | some g =>
    cases lamBody?_some h
    simp only [body_used, letU_used, appU_used]
    cases h : g.lamBody? with
    | some b =>
      cases lamBody?_some h
      simp only [body_used, (used_expr a).1, (used_expr e).1, (used_expr b).2, IRExpr.goesTo_eq]
      split <;> rfl
    | none => rfl
  | none => simp only [(used_expr f).2, (used_expr a).1, (used_expr a).2, (used_expr e).1, (used_expr e).2]; rfl

theorem split_used {Γ : List IRTy} {A B C : IRTy} (u : IRExpr (A :: Γ) C) (v : IRExpr (B :: Γ) C) (s : IRExpr Γ (.sum A B)) :
    sumU.split u.used v.used s.used = (IRExpr.sumCase u v s).used := by
  unfold sumU.split; simp only [used_expr]; rfl

theorem sumU_used {Γ : List IRTy} {A B C : IRTy} (u : IRExpr (A :: Γ) C) (v : IRExpr (B :: Γ) C) (s : IRExpr Γ (.sum A B)) :
    sumU u.used v.used s.used = (IRExpr.sumS u v s).used := by
  cases C
  case sum A' B' =>
    simp only [sumU, IRExpr.sumS, (used_expr u).1, (used_expr v).1, split_used]
    cases A.same A' with
    | none => rfl
    | some h => cases B.same B' with
      | none => rfl
      | some h' =>
        obtain ⟨rfl⟩ := h; obtain ⟨rfl⟩ := h'
        show (if _ then _ else _) = IRExpr.used (if _ then _ else _)
        split <;> rfl
  all_goals exact split_used u v s

theorem natU_used {Γ : List IRTy} {C : IRTy} (z : IRExpr Γ C) (s : IRExpr (.nat :: Γ) C) (n : IRExpr Γ .nat) :
    natU z.used s.used n.used = (IRExpr.natS z s n).used := by
  have hs : natU.split z.used s.used n.used = (IRExpr.natCase z s n).used := by
    unfold natU.split; simp only [used_expr]; rfl
  cases C
  case nat =>
    show (if z.used.expr.isNatBack s.used.expr then n.used else natU.split z.used s.used n.used) =
      (if z.isNatBack s then n else .natCase z s n).used
    rw [(used_expr z).1, (used_expr s).1, hs]; split <;> rfl
  all_goals exact hs

theorem succU_used {Γ : List IRTy} (e : IRExpr Γ .nat) : succU e.used = (IRExpr.succ e).used := by
  cases e <;> rfl

end IRUsed

open IRUsed in
theorem IRExpr.simpU_eq {Γ : List IRTy} {A : IRTy} : ∀ e : IRExpr Γ A, e.simpU = e.simp.used
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => rfl
  | .succ e => by rw [simpU, simpU_eq e]; exact succU_used _
  | .natOp _ a b | .pair a b | .cons a b => by rw [simpU, simpU_eq a, simpU_eq b]; simp only [used_expr]; rfl
  | .inl a | .inr a => by rw [simpU, simpU_eq a]; simp only [used_expr]; rfl
  | .ite a b c | .natFold a b c | .natFoldFun a b c | .natFoldStop a b c | .listCase a b c | .listFold a b c
  | .listFoldFun a b c | .listFoldStop a b c => by
    rw [simpU, simpU_eq a, simpU_eq b, simpU_eq c]; simp only [used_expr]; rfl
  | .natCase z s n => by rw [simpU, simpU_eq z, simpU_eq s, simpU_eq n]; exact natU_used ..
  | .sumCase u v s => by rw [simpU, simpU_eq u, simpU_eq v, simpU_eq s]; exact sumU_used ..
  | .fst p => by rw [simpU, simpU_eq p]; exact fstU_used _
  | .snd p => by rw [simpU, simpU_eq p]; exact sndU_used _
  | .lam b => by rw [simpU, simpU_eq b]; exact etaU_used _
  | .letIn e b => by rw [simpU, simpU_eq e, simpU_eq b]; exact letU_used ..
  | .app f a => by
    cases f
    case app f e => rw [simpU, simpU_eq f, simpU_eq e, simpU_eq a]; exact app2U_used ..
    all_goals (rw [simpU, simpU_eq _, simpU_eq a]; exact appU_used ..; intro _ _ _ h; cases h)

/-- The simplifier that runs gives the program of `IRExpr.simp`. -/
theorem IRExpr.simpFast_eq {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : e.simpFast = e.simp := by
  rw [simpFast, simpU_eq]; exact (IRUsed.used_expr _).1

theorem IRExpr.eval_optAll {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (ρ : EnvIR Γ) :
    e.optAll.eval ρ = e.eval ρ := by
  simp only [optAll, simpFast_eq, eval_optDemand, eval_simp, eval_optIndex, eval_optNat, eval_optCase]

end Feijoa.Extract

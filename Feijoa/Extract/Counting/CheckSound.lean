import Feijoa.Extract.Counting.CheckDefs
import Feijoa.Extract.Counting.CountSound
import Feijoa.Extract.Counting.LibSound
import Feijoa.Extract.Counting.TermSound
import Feijoa.Extract.Counting.ToTermSound
import Feijoa.Kernel.Check.Sound

/-!
# A function that passes the check counts the program (ADR-33)

`ExtractedProg.checkSteps_sound`: if the check succeeds, the function in the checked module equals, for all
inputs, the pair of the steps that `feijoa extract --run --steps` prints and the result of the program.
-/

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel

/-! ## Terms without level variables -/

theorem IRTy.toTy_lmap (g : Nat → Lvl) {d n : Nat} : ∀ (A : IRTy), (A.toTy (d := d) (n := n)).lmap g = A.toTy
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [toTy, Ty.lmap, toTy_lmap g A, toTy_lmap g B]
  | .arr A B => by simp [toTy, Ty.lmap, toTy_lmap g A, toTy_lmap g B]
  | .sum A B => by simp [toTy, Ty.lmap, toTy_lmap g A, toTy_lmap g B]
  | .list A => by simp [toTy, Ty.lmap, toTy_lmap g A]

theorem IRTy.toCode_lmap (g : Nat → Lvl) {d n : Nat} : ∀ (A : IRTy), (A.toCode (d := d) (n := n)).lmap g = A.toCode
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [toCode, Tm.lmap, toCode_lmap g A, toCode_lmap g B]
  | .arr A B => by simp [toCode, Tm.lmap, toCode_lmap g A, toCode_lmap g B]
  | .sum A B => by simp [toCode, Tm.lmap, toCode_lmap g A, toCode_lmap g B]
  | .list A => by simp [toCode, Tm.lmap, toCode_lmap g A]

theorem withType_lmap (g : Nat → Lvl) {d n : Nat} {b : Bool} {A : IRTy} {t : Tm d n} (h : t.lmap g = t) :
    (t.withType b A).lmap g = t.withType b A := by
  unfold Tm.withType
  split <;> simp only [Tm.lmap, h, IRTy.toTy_lmap]

theorem FjExpr.quote_lmap (N : StepNames) (g : Nat → Lvl) : ∀ {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A),
    (e.quote N).lmap g = e.quote N
  | _, _, .var _ | _, _, .named _ _ | _, _, .unitLit | _, _, .bLit true | _, _, .bLit false | _, _, .nLit _ => rfl
  | _, _, .lib l => by
      cases l <;> simp [quote, StepLib.quote, Tm.lmap, IRTy.toCode_lmap]
  | _, .list A, .nil => by simp only [quote, Tm.lmap, IRTy.toTy_lmap]
  | _, _, .succ e => by simp only [quote, Tm.lmap, e.quote_lmap N g]
  | _, _, .fst p | _, _, .snd p => by simp only [quote, Tm.lmap, withType_lmap g (p.quote_lmap N g)]
  | _, _, .app f u => by simp only [quote, Tm.lmap, withType_lmap g (f.quote_lmap N g), u.quote_lmap N g]
  | _, _, .listRec z f xs => by
      simp only [quote, Tm.lmap, z.quote_lmap N g, f.quote_lmap N g, withType_lmap g (xs.quote_lmap N g),
        IRTy.toTy_lmap]
  | _, .sum _ _, .inl e | _, .sum _ _, .inr e => by
      simp only [quote, Tm.lmap, e.quote_lmap N g, IRTy.toTy_lmap]
  | _, .arr _ _, .lam e => by simp only [quote, Tm.lmap, e.quote_lmap N g, IRTy.toTy_lmap]
  | _, _, .pair a b | _, _, .cons a b => by
      simp only [quote, Tm.lmap, a.quote_lmap N g, b.quote_lmap N g]
  | _, _, .ite a b c | _, _, .natRec a b c | _, _, .sumRec a b c => by
      simp only [quote, Tm.lmap, a.quote_lmap N g, b.quote_lmap N g, c.quote_lmap N g,
        IRTy.toTy_lmap]

/-! ## The definitions that a term relies on -/

theorem IRMem.toFin_eq {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : m.toFin = ⟨m.idx, m.idx_lt⟩ := by
  induction m with
  | here => rfl
  | there m ih => simp only [toFin, ih]; rfl

theorem FjExpr.core_eq (N : StepNames) {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : e.core N _ rfl = e.quote N := by
  induction e with
  | bLit b => cases b <;> rfl
  | var m => simp only [core, quote, IRMem.toFin_eq]
  | lib | named | unitLit | nLit | nil => rfl
  | lam e ih => simp only [core, quote]; exact congrArg _ ih
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih => simp only [core, quote, ih]
  | pair a b iha ihb | cons a b iha ihb | app a b iha ihb => simp only [core, quote, iha, ihb]
  | ite a b c iha ihb ihc => simp only [core, quote, iha, ihb, ihc]
  | @natRec Γ A z s i ihz ihs ihi =>
      simp only [core, quote, ihz, ihi]
      exact congrArg (fun x : Tm 0 (Γ.length + 2) => Tm.natRec A.toTy (z.quote N) x (i.quote N)) ihs
  | @sumRec Γ A B C u v s ihu ihv ihs =>
      simp only [core, quote, ihs]
      exact (congrArg (fun x : Tm 0 (Γ.length + 1) => Tm.sumRec C.toTy x (v.core N _ rfl) (s.quote N)) ihu).trans
        (congrArg (fun x : Tm 0 (Γ.length + 1) => Tm.sumRec C.toTy (u.quote N) x (s.quote N)) ihv)
  | @listRec Γ A B z f xs ihz ihf ihxs =>
      simp only [core, quote, ihz, ihxs]
      exact congrArg (fun x : Tm 0 (Γ.length + 3) =>
        Tm.listRec B.toTy (z.quote N) x ((xs.quote N).withType xs.needsType (.list A))) ihf

theorem FjExpr.decl_eq (N : StepNames) {A : IRTy} (e : FjExpr [] A) : e.decl N = ⟨A.toTy, .defDecl (e.quote N), 0⟩ :=
  congrArg (fun t => Decl.mk A.toTy (.defDecl t) 0) (e.core_eq N)


variable {S : Sig}

/-- The value of a closed program, with no variables to replace. -/
theorem FjExpr.closed_value (hSig : SigWf S) (N : StepNames) {A : IRTy} (e : FjExpr [] A) (h : e.Good S N) :
    Value S A (e.quote N) (e.eval ()) := by
  have := e.quote_value hSig N h (γ := TSub.id) (ρ := ()) trivial
  rwa [Tm.tsubst_id] at this

theorem named_value (hSig : SigWf S) (N : StepNames) {A : IRTy} (i : Nat) (e : FjExpr [] A) (h : e.Good S N)
    (hl : S.lookup (N.named i) = some (e.decl N)) : Value S A (.const (N.named i)) (e.eval ()) := by
  rw [e.decl_eq] at hl
  have hδ := TmEq.const_delta (S := S) (d := 0) (n := 0) (Φ := []) (ls := []) .nil hl rfl
  unfold Tm.lsubst Ty.lsubst at hδ
  rw [e.quote_lmap, IRTy.toTy_lmap, tm_closedShift_zero, ty_closedShift_zero] at hδ
  exact (e.closed_value hSig N h).expand hSig hδ

/-- The check of one definition succeeded. -/
def StepNeed.Ok (S : Sig) (N : StepNames) : StepNeed → Prop
  | .lib l => Value S _ (l.quote N) l.eval
  | .named i e => S.lookup (N.named i) = some (e.decl N)

theorem FjExpr.good_of_needs (hSig : SigWf S) (N : StepNames) : ∀ {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A)
    (rest : List StepNeed), (∀ x ∈ e.needs rest, x.Ok S N) → e.Good S N ∧ ∀ x ∈ rest, x.Ok S N := by
  intro Γ A e
  induction e with
  | lib l => intro rest h; exact ⟨h _ (.head _), fun x hx => h x (.tail _ hx)⟩
  | named i e ih =>
      intro rest h
      obtain ⟨he, h⟩ := ih _ h
      exact ⟨named_value hSig N i e he (h _ (.head _)), fun x hx => h x (.tail _ hx)⟩
  | var _ | unitLit | bLit _ | nLit _ | nil => intro rest h; exact ⟨trivial, h⟩
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih | lam e ih => intro rest h; exact ih rest h
  | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      intro rest h
      obtain ⟨ha, h⟩ := iha _ h
      obtain ⟨hb, h⟩ := ihb _ h
      exact ⟨⟨ha, hb⟩, h⟩
  | ite a b c iha ihb ihc | natRec a b c iha ihb ihc | sumRec a b c iha ihb ihc | listRec a b c iha ihb ihc =>
      intro rest h
      obtain ⟨ha, h⟩ := iha _ h
      obtain ⟨hb, h⟩ := ihb _ h
      obtain ⟨hc, h⟩ := ihc _ h
      exact ⟨⟨ha, hb, hc⟩, h⟩

/-! ## The functions of `lib/` -/

theorem StepLib.value_of_check (hSig : SigWf S) {fuel : Nat} (N : StepNames) {A : IRTy} (l : StepLib A)
    (hc : l.check fuel S N = true) (h : l.def.Good S N) : Value S A (l.quote N) l.eval := by
  unfold StepLib.check at hc
  split at hc
  · next h1 =>
      split at hc
      · next h2 =>
          letI : GlueCmp := .asWritten
          have ht := checkType_sound hSig fuel .nil (A.toTy_wf .nil) h1
          have hv := l.def.closed_value hSig N h
          rw [l.eval_def] at hv
          exact hv.expand hSig (convTm_sound hSig fuel ht (hv.hasType hSig) (l.def.core_eq N ▸ h2))
      · cases hc
  · cases hc

theorem StepLib.value_of_closure (hSig : SigWf S) {fuel : Nat} (N : StepNames) {A : IRTy} (l : StepLib A)
    (hc : ∀ x ∈ l.closure, x.2.check fuel S N = true) : Value S A (l.quote N) l.eval := by
  have use : ∀ {B : IRTy} (d : StepLib B), ⟨B, d⟩ ∈ l.closure → d.def.Good S N → Value S B (d.quote N) d.eval :=
    fun d hd => d.value_of_check hSig N (hc _ hd)
  cases l with
  | op o =>
      cases o with
      | add | sub => exact use _ (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
      | mul =>
          have h1 := use (.op .add) (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
          exact use _ (by simp [closure]) (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using h1)
      | pow =>
          have h1 := use (.op .add) (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
          have h2 := use (.op .mul) (by simp [closure])
            (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using h1)
          exact use _ (by simp [closure]) (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using h2)
      | div =>
          have h1 := use .divMod (by simp [closure]) (by simp [StepLib.def, FjExpr.Good, FjExpr.app2])
          exact use _ (by simp [closure]) (by simpa [StepLib.def, FjExpr.Good, FjExpr.app2] using h1)
      | mod =>
          have h1 := use .divMod (by simp [closure]) (by simp [StepLib.def, FjExpr.Good, FjExpr.app2])
          have h2 := use (.op .sub) (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
          exact use _ (by simp [closure]) (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using ⟨h2, h1⟩)
  | divMod => exact use _ (by simp [closure]) (by simp [StepLib.def, FjExpr.Good, FjExpr.app2])
  | powRun =>
      have h1 := use .divMod (by simp [closure]) (by simp [StepLib.def, FjExpr.Good, FjExpr.app2])
      have h2 := use (.op .sub) (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
      have h3 := use (.op .mod) (by simp [closure])
        (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using ⟨h2, h1⟩)
      have h4 := use (.op .div) (by simp [closure]) (by simpa [StepLib.def, FjExpr.Good, FjExpr.app2] using h1)
      have h5 := use (.op .add) (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
      have h6 := use (.op .mul) (by simp [closure]) (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using h5)
      have h7 := use (.op .pow) (by simp [closure]) (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using h6)
      exact use _ (by simp [closure])
        (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using ⟨⟨⟨h5, h4⟩, h3⟩, h7⟩)
  | tick A | bnd A B =>
      have h1 := use (.op .add) (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
      exact use _ (by simp [closure]) (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using h1)
  | resume A => exact use _ (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
  | stopTwice A | stopFold A =>
      have h1 := use (.op .add) (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
      have h2 := use (.tick A) (by simp [closure])
        (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using h1)
      have h3 := use (.bnd (.sum A (.sum .unit (.arr A (.pair .nat A)))) A) (by simp [closure])
        (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using h1)
      have h4 := use (.bnd A A) (by simp [closure])
        (by simpa [StepLib.def, FjExpr.Good, FjExpr.natOp, FjExpr.app2] using h1)
      have h5 := use (.resume A) (by simp [closure]) (by simp [StepLib.def, FjExpr.Good])
      have h6 := use (.stopTwice A) (by simp [closure])
        (by simp [StepLib.def, FjExpr.Good, FjExpr.tickOf, FjExpr.bndOf, FjExpr.app2, h2, h3, h4, h5])
      first
        | exact h6
        | exact use _ (by simp [closure])
            (by simp [StepLib.def, FjExpr.Good, FjExpr.tickOf, FjExpr.bndOf, FjExpr.app2, h2, h3, h4, h5, h6])

theorem IRTy.eq_of_same : ∀ A B : IRTy, A.same B = true → A = B := by
  intro A
  induction A with
  | unit | bool | nat => intro B h; cases B <;> first | rfl | cases h
  | pair A B iha ihb | sum A B iha ihb | arr A B iha ihb =>
      intro C h
      cases C <;> first | (cases h; done) | skip
      obtain ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp h
      rw [iha _ ha, ihb _ hb]
  | list A ih => intro C h; cases C <;> first | (cases h; done) | rw [ih _ h]

theorem StepLib.eq_of_same {A B : IRTy} (l : StepLib A) (l' : StepLib B) (h : l.same l' = true) :
    (⟨A, l⟩ : AnyLib) = ⟨B, l'⟩ := by
  cases l <;> cases l' <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    first
      | rfl
      | (obtain ⟨h1, h2⟩ := h; cases IRTy.eq_of_same _ _ h1; cases IRTy.eq_of_same _ _ h2; rfl)
      | (cases h; rfl)
      | (cases IRTy.eq_of_same _ _ h; rfl)

theorem mem_of_isSeen (x : AnyLib) : ∀ seen : List AnyLib, isSeen x seen = true → x ∈ seen
  | y :: seen, h => by
      rcases (Bool.or_eq_true _ _).mp h with h | h
      · have e : x = y := StepLib.eq_of_same x.2 y.2 h
        exact e ▸ .head _
      · exact .tail _ (mem_of_isSeen x seen h)

theorem mem_addLibs : ∀ (new seen : List AnyLib) (x : AnyLib), x ∈ seen ∨ x ∈ new → x ∈ addLibs new seen
  | [], _, _, h => h.resolve_right (fun h => nomatch h)
  | y :: new, seen, x, h => by
      refine mem_addLibs new _ x ?_
      split
      · next hy =>
          rcases h with h | h
          · exact .inl h
          · cases h with
            | head => exact .inl (mem_of_isSeen _ _ hy)
            | tail _ h => exact .inr h
      · rcases h with h | h
        · exact .inl (.tail _ h)
        · cases h with
          | head => exact .inl (.head _)
          | tail _ h => exact .inr h

theorem mem_libsOf : ∀ (needs : List StepNeed) (seen : List AnyLib), (∀ x ∈ seen, x ∈ libsOf needs seen) ∧
    ∀ {A : IRTy} (l : StepLib A), .lib l ∈ needs → ∀ x ∈ l.closure, x ∈ libsOf needs seen
  | [], _ => ⟨fun _ h => h, fun _ h => nomatch h⟩
  | .named _ _ :: needs, seen => by
      obtain ⟨h1, h2⟩ := mem_libsOf needs seen
      refine ⟨h1, fun l hl => h2 l ?_⟩
      cases hl; assumption
  | .lib l0 :: needs, seen => by
      obtain ⟨h1, h2⟩ := mem_libsOf needs (addLibs l0.closure seen)
      refine ⟨fun x hx => h1 x (mem_addLibs _ _ _ (.inl hx)), fun l hl x hx => ?_⟩
      cases hl with
      | head => exact h1 x (mem_addLibs _ _ _ (.inr hx))
      | tail _ hl => exact h2 l hl x hx

theorem forM_ok {ε α : Type} {f : α → Except ε Unit} : ∀ {l : List α}, l.forM f = .ok () → ∀ x ∈ l, f x = .ok ()
  | [], _, _, hx => nomatch hx
  | a :: l, h, x, hx => by
      obtain ⟨_, ha, hl⟩ := except_ok_bind h
      cases hx with
      | head => exact ha
      | tail _ hx => exact forM_ok hl x hx

theorem ExtractedProg.checkSteps_value (hSig : SigWf S) {fuel : Nat} {N : StepNames} {p : ExtractedProg}
    (h : p.checkSteps fuel S N = .ok ()) : Value S _ (.const (N.named p.stepTerm.2)) (p.stepTerm.1.eval ()) := by
  obtain ⟨_, h1, h2⟩ := except_ok_bind h
  have ok : ∀ x ∈ (FjExpr.named (Γ := []) p.stepTerm.2 p.stepTerm.1).needs [], x.Ok S N := by
    intro x hx
    cases x with
    | lib l =>
        refine l.value_of_closure hSig (fuel := fuel) N fun y hy => ?_
        have := forM_ok h2 y ((mem_libsOf _ []).2 l hx y hy)
        split at this
        · assumption
        · cases this
    | named i e =>
        have := forM_ok h1 _ hx
        dsimp only at this
        split at this
        · assumption
        · cases this
  exact ((FjExpr.named (Γ := []) p.stepTerm.2 p.stepTerm.1).good_of_needs hSig N [] ok).1

/-! ## Applied to written-out inputs -/

theorem DataTy.steps_toTy {d n : Nat} : ∀ (D : DataTy), (D.toIR.withSteps.toTy (d := d) (n := n)) = D.toTy
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [IRTy.toTy, DataTy.toTy, steps_toTy A, steps_toTy B]
  | .sum A B => by simp [IRTy.toTy, DataTy.toTy, steps_toTy A, steps_toTy B]
  | .list A => by simp [IRTy.toTy, DataTy.toTy, steps_toTy A]

theorem value_pair (hSig : SigWf S) {A B : IRTy} {t u : Tm 0 0} {a : A.denote} {b : B.denote}
    (ha : Value S A t a) (hb : Value S B u b) : Value S (.pair A B) (.pair t u) (a, b) := by
  have hB : TyWf S [] (.snoc .nil A.toTy) (B.toTy (d := 0) (n := 1)) := B.toTy_wf (.snoc .nil (A.toTy_wf .nil))
  have hb' := hb.hasType hSig
  rw [← IRTy.toTy_tsubst1 B t] at hb'
  refine ⟨.pair (A.toTy_wf .nil) hB (ha.hasType hSig) hb', ?_, ?_⟩
  · exact ha.expand hSig (.sigma_fst_beta (A.toTy_wf .nil) hB (ha.hasType hSig) hb')
  · have := TmEq.sigma_snd_beta (A.toTy_wf .nil) hB (ha.hasType hSig) hb'
    rw [IRTy.toTy_tsubst1] at this
    exact hb.expand hSig this

theorem Rep.value (hSig : SigWf S) : ∀ {D : DataTy} {t : Tm 0 0} {h : HostTy D}, Rep D t h →
    Value S D.toIR.withSteps t (D.toSteps h)
  | _, _, _, .unit => .tt .nil
  | _, _, _, .bTrue => .refl (.true .nil)
  | _, _, _, .bFalse => .refl (.false .nil)
  | _, _, _, .zero => .refl (.zero .nil)
  | _, _, _, .succ h => .succ_cong (h.value hSig)
  | _, _, _, .pair ha hb => value_pair hSig (ha.value hSig) (hb.value hSig)
  | .sum _ _, _, _, .inl ha =>
      ⟨_, .refl (.inl (IRTy.toTy_wf .nil _) (IRTy.toTy_wf .nil _) ((ha.value hSig).hasType hSig)), ha.value hSig⟩
  | .sum _ _, _, _, .inr hb =>
      ⟨_, .refl (.inr (IRTy.toTy_wf .nil _) (IRTy.toTy_wf .nil _) ((hb.value hSig).hasType hSig)), hb.value hSig⟩
  | _, _, _, .nil => TmEq.refl (.nil (IRTy.toTy_wf .nil _))
  | .list A, _, _, .cons ha hl =>
      ⟨_, _, .refl (.cons ((ha.value hSig).hasType hSig) (Value.hasType (A := .list A.toIR.withSteps) hSig (hl.value hSig))),
        ha.value hSig, hl.value hSig⟩

/-- A term that has the value of a data type equals the term that writes the value out. -/
theorem Value.toData (hSig : SigWf S) : ∀ (D : DataTy) {t : Tm 0 0} {w : D.toIR.withSteps.denote},
    Value S D.toIR.withSteps t w → TmEq S [] .nil t (D.reify (D.ofSteps w)) D.toTy
  | .unit, _, _, h => .unit_eta h (.tt .nil)
  | .bool, _, _, h => h
  | .nat, _, _, h => h
  | .pair A B, t, (a, b), h => by
      have ha := Value.toData hSig A h.2.1
      have hb := Value.toData hSig B h.2.2
      have ht := h.1
      rw [show (IRTy.pair A.toIR.withSteps B.toIR.withSteps).toTy = (DataTy.pair A B).toTy from
        DataTy.steps_toTy (.pair A B)] at ht
      have hA := A.toTy_wf (S := S) (d := 0) (n := 0) (Φ := []) .nil
      have hB := B.toTy_wf (S := S) (d := 0) (n := 1) (Φ := []) (.snoc .nil hA)
      have h1 := (ha.hasTypes hSig).2
      have h2 := (hb.hasTypes hSig).2
      have e : ∀ u : Tm 0 0, (B.toTy (d := 0) (n := 1)).tsubst1 u = B.toTy := fun _ => DataTy.toTy_tsubst _ B
      have h2' : HasType S [] .nil (B.reify (B.ofSteps b)) (B.toTy.tsubst1 (A.reify (A.ofSteps a))) := by
        rw [e]; exact h2
      have β1 := TmEq.sigma_fst_beta hA hB h1 h2'
      have β2 := TmEq.sigma_snd_beta hA hB h1 h2'
      rw [e] at β2
      exact .sigma_eta ht (.pair hA hB h1 h2') (ha.trans β1.sym) (by rw [e]; exact hb.trans β2.sym)
  | .sum A B, _, .inl a, ⟨u, hu, ha⟩ => by
      have := Value.toData hSig A ha
      rw [show (IRTy.sum A.toIR.withSteps B.toIR.withSteps).toTy = (DataTy.sum A B).toTy from
        DataTy.steps_toTy (.sum A B)] at hu
      exact hu.trans (.inl_cong (A.toTy_wf .nil) (B.toTy_wf .nil) this)
  | .sum A B, _, .inr b, ⟨u, hu, hb⟩ => by
      have := Value.toData hSig B hb
      rw [show (IRTy.sum A.toIR.withSteps B.toIR.withSteps).toTy = (DataTy.sum A B).toTy from
        DataTy.steps_toTy (.sum A B)] at hu
      exact hu.trans (.inr_cong (A.toTy_wf .nil) (B.toTy_wf .nil) this)
  | .list A, _, xs, h => go A xs h
where
  go (A : DataTy) : ∀ (xs : List A.toIR.withSteps.denote) {t : Tm 0 0},
      ListValue S A.toIR.withSteps.toTy (Value S A.toIR.withSteps) t xs →
        TmEq S [] .nil t (reifyList A.reify (xs.map A.ofSteps)) (.list A.toTy)
    | [], _, h => A.steps_toTy ▸ h
    | _ :: xs, _, ⟨_, _, h, hx, hl⟩ => by
        rw [A.steps_toTy] at h
        exact h.trans (.cons_cong (Value.toData hSig A hx) (go A xs hl))

theorem value_applyArgs (hSig : SigWf S) (out : IRTy) : ∀ {ins : List DataTy} {t : Tm 0 0}
    {f : (stepFunTy (ins.map DataTy.toIR) out).denote} (xs : SrcArgs ins) (vals : HostArgs ins),
      Value S (stepFunTy (ins.map DataTy.toIR) out) t f → RepArgs xs vals →
        Value S (.pair .nat out.withSteps) (applyArgs t xs) (runStepFun _ f (argsSteps ins vals))
  | [], _, _, .nil, (), h, _ => h
  | _ :: _, _, _, .cons u us, (_, as), h, hx =>
      value_applyArgs hSig out us as (h.2 u _ (hx.1.value hSig)) hx.2

/-- **A function that passes the check counts the program.** For all inputs, it equals the pair of the steps
    that `feijoa extract --run --steps` prints and the result that the program returns. -/
theorem ExtractedProg.checkSteps_sound (hSig : SigWf S) {fuel : Nat} {N : StepNames} {p : ExtractedProg}
    (h : p.checkSteps fuel S N = .ok ()) (xs : SrcArgs p.sig.inputs) (vals : HostArgs p.sig.inputs)
    (hx : RepArgs xs vals) :
    TmEq S [] .nil (applyArgs (.const (N.named p.stepTerm.2)) xs)
      ((DataTy.pair .nat p.sig.output).reify (p.ir.runSteps p.sig vals)) (DataTy.pair .nat p.sig.output).toTy := by
  have hv := value_applyArgs hSig p.sig.output.toIR xs vals (checkSteps_value hSig h) hx
  rw [p.stepTerm_eval] at hv
  rw [p.stepFun_sound]
  exact Value.toData hSig (.pair .nat p.sig.output) hv

end Feijoa.Extract

import Feijoa.Extract.Residualize.Reshape
import Feijoa.Extract.Residualize.LowerDefs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

theorem expectIR_ok {n : Nat} {irΓ : List IRTy} {T : IRTy} {res : LowerRes n irΓ}
    {e : IRExpr irΓ T} (h : expectIR T res = .ok e) :
    res = { ty := res.ty, sh := res.sh, irTy := some T, expr := .kept e } := by
  cases res with
  | mk rty rsh rir rex =>
      cases rex with
      | erased => simp [expectIR] at h
      | kept e' =>
          rename_i T'
          simp only [expectIR] at h
          by_cases hT : T' = T
          · subst hT
            simp only [↓reduceDIte, Except.ok.injEq] at h
            subst h; rfl
          · simp [hT] at h

/-! ## What a part of the search can give

The proofs about the translation do not depend on what the search has found out so far, so they ask only whether some
state makes it give `a`. -/

namespace LowerM
variable {α β : Type}

/-- In some state, the search gives `a`. -/
def Gives (x : LowerM α) (a : α) : Prop := ∃ s s', x s = (.ok a, s')

@[simp] theorem not_gives_error {e : ExtractErr} {a : α} : ¬ (error e).Gives a := nofun

theorem gives_ok {a b : α} : (ok a).Gives b → a = b := fun ⟨_, _, h⟩ => Except.ok.inj (congrArg Prod.fst h)

theorem gives_lift {x : Except ExtractErr α} {a : α} : Gives (liftM x) a → x = .ok a := fun ⟨_, _, h⟩ =>
  congrArg Prod.fst h

theorem gives_of_ok {x : Except ExtractErr α} {a : α} (h : x = .ok a) : Gives (liftM x) a :=
  ⟨{}, {}, congrArg (·, _) h⟩

theorem gives_next {x : LowerM α} {f : α → LowerM β} {g : ExtractErr → LowerM β} {b : β} :
    (x.next f g).Gives b → (∃ a, x.Gives a ∧ (f a).Gives b) ∨ ∃ e, (g e).Gives b := by
  intro ⟨s, s', h⟩
  unfold next at h
  split at h
  next a s1 hx => exact .inl ⟨a, ⟨s, s1, hx⟩, s1, s', h⟩
  next e s1 _ => exact .inr ⟨e, s1, s', h⟩

theorem gives_bind {x : LowerM α} {f : α → LowerM β} {b : β} (h : (x >>= f).Gives b) :
    ∃ a, x.Gives a ∧ (f a).Gives b :=
  (gives_next h).resolve_right fun ⟨_, h⟩ => not_gives_error h

theorem gives_lift_bind {x : Except ExtractErr α} {f : α → LowerM β} {b : β} (h : (liftM x >>= f).Gives b) :
    ∃ a, x = .ok a ∧ (f a).Gives b :=
  have ⟨a, hx, h⟩ := gives_bind h; ⟨a, gives_lift hx, h⟩

theorem gives_withSearch {f : Search → LowerM α} {a : α} : (withSearch f).Gives a → ∃ s, (f s).Gives a :=
  fun ⟨s, s', h⟩ => ⟨s, s, s', h⟩

theorem gives_inBody {c : DeclId} {ls : List Lvl} {x : LowerM α} {a : α} : (x.inBody c ls).Gives a → x.Gives a := by
  intro ⟨s, s', h⟩
  unfold inBody at h
  split at h
  · cases congrArg Prod.fst h
  next hx => cases Except.ok.inj (congrArg Prod.fst h); exact ⟨_, _, hx⟩

theorem gives_attempt {chain : List DeclId} {n : Nat} {Γ : Ctx 0 n} {t : Tm 0 n} {e : Option (Expected n)} {x : LowerM α}
    {a : α} : (x.attempt chain Γ t e).Gives a → x.Gives a := by
  intro ⟨s, s', h⟩
  unfold attempt at h
  dsimp only at h
  split at h
  · cases congrArg Prod.fst h
  split at h
  · cases congrArg Prod.fst h
  split at h
  next hx => cases Except.ok.inj (congrArg Prod.fst h); exact ⟨_, _, hx⟩
  · cases congrArg Prod.fst h

theorem gives_orElse {n : Nat} {Γ : Ctx 0 n} {t : Tm 0 n} {e : Option (Expected n)} {x : LowerM (Except ExtractErr α)}
    {y : ExtractErr → LowerM α} {a : α} : (x.orElse Γ t e y).Gives a → x.Gives (.ok a) ∨ ∃ e, (y e).Gives a := by
  intro ⟨s, s', h⟩
  unfold orElse at h
  dsimp only at h
  split at h
  · exact .inr ⟨_, _, _, h⟩
  split at h
  next hx => cases Except.ok.inj (congrArg Prod.fst h); exact .inl ⟨_, _, hx⟩
  · exact .inr ⟨_, _, _, h⟩
  · cases congrArg Prod.fst h

end LowerM

/-- What a result says about its type: with an expected type, it is that type at that shape. Otherwise the shape is
    the one that `eraseShape` gives, but a function can have kept another shape of its type. -/
def Fits (S : Sig) {n : Nat} (Γ : Ctx 0 n) {irΓ : List IRTy} (expected : Option (Expected n)) (res : LowerRes n irΓ) :
    Prop :=
  match expected with
  | none => (TyWf S [] Γ res.ty → ShapeOf S Γ res.ty res.sh) ∧ (res.sh = eraseShape res.ty ∨ ∃ A B, res.ty = .pi A B)
  | some E => res.ty = E.ty ∧ res.sh = E.sh

/-- A result in the form that its type says. -/
theorem Fits.own {S : Sig} (hSig : SigWf S) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {A : Ty 0 n} {T : Option IRTy}
    {e : OptIRExpr irΓ T} : Fits S Γ none ⟨A, eraseShape A, T, e⟩ := ⟨shapeOf_self hSig, .inl rfl⟩

/-- Soundness predicate for a lowered result `res` of term `t : T_true` in context `ec`. -/
def LowerSound (S : Sig) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (T_true : Ty 0 n)
    (expected : Option (Expected n)) (res : LowerRes n irΓ) : Prop :=
  res.irTy = res.sh.toIR ∧
  TyEq S [] Γ res.ty T_true ∧
  Fits S Γ expected res ∧
  (∀ γ ρ, SubExtRel S ec γ ρ →
    ExtRelSh S (res.ty.tsubst γ) (t.tsubst γ) res.sh res.irTy (res.expr.eval ρ))

/-- `LowerSound` before `finishLower`: the shape is one of the type, but not always the one that is expected. -/
def LowerRaw (S : Sig) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (T_true : Ty 0 n) (res : LowerRes n irΓ) : Prop :=
  res.irTy = res.sh.toIR ∧
  TyEq S [] Γ res.ty T_true ∧
  (TyWf S [] Γ res.ty → ShapeOf S Γ res.ty res.sh) ∧
  (∀ γ ρ, SubExtRel S ec γ ρ →
    ExtRelSh S (res.ty.tsubst γ) (t.tsubst γ) res.sh res.irTy (res.expr.eval ρ))

theorem ShapeOf.erased {A : Ty 0 n} : ShapeOf S Γ A .erased := fun _ _ => trivial

/-- The domain of a function type has the form that a kept function takes. -/
theorem ShapeOf.dom (hSig : SigWf S) {A : Ty 0 n} {B : Ty 0 (n + 1)} {s1 s2 : EShape}
    (h : ShapeOf S Γ (.pi A B) (.piKeep s1 s2)) : ShapeOf S Γ A s1 := fun γ hγ => by
  obtain ⟨_, _, hEq, h1, _⟩ := h γ hγ
  exact h1.conv (hEq.pi_inj hSig).1.sym

/-- The type of a function's value has the form that the function gives. -/
theorem ShapeOf.app (hSig : SigWf S) {A : Ty 0 n} {B : Ty 0 (n + 1)} {u : Tm 0 n} {s s2 : EShape}
    (h : ShapeOf S Γ (.pi A B) s) (hs : s = .piDrop s2 ∨ ∃ s1, s = .piKeep s1 s2) (hu : HasType S [] Γ u A) :
    ShapeOf S Γ (B.tsubst1 u) s2 := fun γ hγ => by
  have key : ∃ A1 A2, TyEq S [] .nil ((Ty.pi A B).tsubst γ) (.pi A1 A2) ∧
      ∀ u, HasType S [] .nil u A1 → HasShape S (A2.tsubst1 u) s2 := by
    have := h γ hγ
    rcases hs with rfl | ⟨s1, rfl⟩
    · exact this
    · obtain ⟨A1, A2, hEq, _, h2⟩ := this
      exact ⟨A1, A2, hEq, h2⟩
  obtain ⟨A1, A2, hEq, h2⟩ := key
  obtain ⟨e1, e2⟩ := hEq.pi_inj hSig
  have huγ := hu.tsubst .nil hγ
  rw [ty_tsubst_tsubst1]
  exact (h2 _ (.conv huγ e1)).conv (e2.sym.tsubst1 .nil huγ)

/-- A term put for the last variable leaves the form of a type as it is. -/
theorem ShapeOf.single {A : Ty 0 n} {B : Ty 0 (n + 1)} {u : Tm 0 n} {s : EShape}
    (h : ShapeOf S (.snoc Γ A) B s) (hu : HasType S [] Γ u A) : ShapeOf S Γ (B.tsubst1 u) s := fun γ hγ => by
  rw [Ty.tsubst1, Ty.tsubst_comp]
  refine h _ fun x => ?_
  have h0 := (SubValid.single hu.ctxWf hu x).tsubst .nil hγ
  rw [Ty.tsubst_comp] at h0
  exact h0

/-- What a caller must know about the type that it expects. -/
def ExpectedOk (S : Sig) {n : Nat} (Γ : Ctx 0 n) (T_true : Ty 0 n) (expected : Option (Expected n)) : Prop :=
  ∀ E, expected = some E → T_true = E.ty ∧ (TyWf S [] Γ E.ty → ShapeOf S Γ E.ty E.sh)

section

variable {S : Sig} {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
  {t : Tm 0 n} {T_true E : Ty 0 n} {s : EShape} {res : LowerRes n irΓ}

theorem LowerSound.sh_some (h : LowerSound S ec t T_true (some ⟨E, s⟩) res) : res.sh = s := h.2.2.1.2

theorem LowerSound.ty_some (h : LowerSound S ec t T_true (some ⟨E, s⟩) res) : res.ty = E := h.2.2.1.1

theorem LowerSound.raw_none (h : LowerSound S ec t T_true none res) : LowerRaw S ec t T_true res :=
  ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.2⟩

theorem LowerSound.sh_none (h : LowerSound S ec t T_true none res) {A : Ty 0 n} (hA : res.ty = A)
    (hn : ∀ A1 A2, A ≠ .pi A1 A2) : res.sh = eraseShape A :=
  h.2.2.1.2.elim (fun h => hA ▸ h) fun ⟨_, _, h⟩ => absurd (hA.symm.trans h) (hn _ _)

theorem LowerSound.raw_some (hSig : SigWf S) (h : LowerSound S ec t T_true (some (.of E)) res) :
    LowerRaw S ec t T_true res :=
  ⟨h.1, h.2.1, fun hwf => by rw [h.sh_some, ← h.ty_some]; exact shapeOf_self hSig hwf, h.2.2.2⟩

theorem LowerSound.raw_map (hSig : SigWf S) {exp : Option (Ty 0 n)}
    (h : LowerSound S ec t T_true (exp.map .of) res) : LowerRaw S ec t T_true res := by
  cases exp with
  | none => exact h.raw_none
  | some E => exact h.raw_some hSig

theorem ExpectedOk.none : ExpectedOk S Γ T_true .none := fun _ h => nomatch h

theorem ExpectedOk.of (hSig : SigWf S) : ExpectedOk S Γ E (some (.of E)) :=
  fun _ h => by cases h; exact ⟨rfl, shapeOf_self hSig⟩

theorem ExpectedOk.subst (hSig : SigWf S) {m : Nat} (C : Ty 0 m) (σ : TSub 0 n m) :
    ExpectedOk S Γ (C.tsubst σ) (some ⟨C.tsubst σ, eraseShape C⟩) :=
  fun _ h => by cases h; exact ⟨rfl, shapeOf_subst hSig C σ⟩

theorem ExpectedOk.map (hSig : SigWf S) {exp : Option (Ty 0 n)} (h : ∀ E, exp = some E → T_true = E) :
    ExpectedOk S Γ T_true (exp.map .of) := by
  cases exp with
  | none => exact .none
  | some E => cases h E rfl; exact .of hSig

theorem LowerRes.retype_sound (hSig : SigWf S) {D : Expected n} {out : LowerRes n irΓ}
    (hRes : LowerRaw S ec t T_true res) (hD : TyEq S [] Γ T_true D.ty)
    (hShD : TyWf S [] Γ D.ty → ShapeOf S Γ D.ty D.sh) (h : res.retype D = .ok out) :
    LowerSound S ec t T_true (some D) out := by
  obtain ⟨hIr, hTyEq, hSh, hRel⟩ := hRes
  have hrD : TyEq S [] Γ res.ty D.ty := hTyEq.trans hD
  replace hSh := hSh (hrD.tyWfs hSig).1
  replace hShD := hShD (hrD.tyWfs hSig).2
  -- the relation at the new type, with the shape of the old one
  have hRelD : ∀ γ ρ, SubExtRel S ec γ ρ →
      ExtRelSh S (D.ty.tsubst γ) (t.tsubst γ) res.sh res.irTy (res.expr.eval ρ) := fun γ ρ hρ =>
    ExtRelSh.conv (hrD.tsubst .nil hρ.subValid) (hRel γ ρ hρ)
  have hShapes : ∀ γ ρ, SubExtRel S ec γ ρ → HasShape S (D.ty.tsubst γ) res.sh ∧ HasShape S (D.ty.tsubst γ) D.sh :=
    fun γ ρ hρ => ⟨(hSh γ hρ.subValid).conv (hrD.tsubst .nil hρ.subValid), hShD γ hρ.subValid⟩
  unfold LowerRes.retype at h
  split at h
  · next hEr =>
      cases h
      refine ⟨by simp only [hEr, EShape.toIR], hD.sym, ⟨rfl, rfl⟩, fun γ ρ hρ => ?_⟩
      dsimp only
      rw [hEr]
      exact (hRelD γ ρ hρ).hasType
  · split at h
    · next hAg =>
        split at h
        · next hT =>
            cases h
            refine ⟨rfl, hD.sym, ⟨rfl, rfl⟩, fun γ ρ hρ => ?_⟩
            obtain ⟨h1, h2⟩ := hShapes γ ρ hρ
            have hR := (ExtRelSh.agrees hSig hAg h1 h2 _ _ _).mp (hRelD γ ρ hρ)
            cases res with
            | mk rty rsh rir rex =>
                dsimp only at hT hR ⊢
                cases hT
                exact hR
        · cases h
    · split at h
      · cases h
      · next T e he =>
          split at h
          · next hT =>
              cases h
              refine ⟨hT.symm, hD.sym, ⟨rfl, rfl⟩, fun γ ρ hρ => ?_⟩
              obtain ⟨h1, h2⟩ := hShapes γ ρ hρ
              have hR := hRelD γ ρ hρ
              refine Recast.part_sound hSig (EShape.recast_sound hSig _) he ρ h1 h2 hR.hasType fun T0 e0 h0 => ?_
              obtain ⟨rty, rsh, rir, rex⟩ := res
              cases rex with
              | erased => cases h0
              | kept e1 => cases h0; exact hR
          · cases h

theorem LowerRes.settle_sound (hSig : SigWf S) {out : LowerRes n irΓ} (hRes : LowerRaw S ec t T_true res)
    (h : res.settle = .ok out) : LowerSound S ec t T_true (some (.of res.ty)) out :=
  LowerRes.retype_sound hSig hRes hRes.2.1.sym (shapeOf_self hSig) h

theorem finishLower_sound (hSig : SigWf S) {fin : Bool} {fuel : Nat} (expected : Option (Ty 0 n))
    (hExp : ∀ E, expected = some E → T_true = E) {out : LowerRes n irΓ}
    (hRes : LowerRaw S ec t T_true res)
    (hFin : finishLower fin fuel S Γ expected res = .ok out) :
    LowerSound S ec t T_true (expected.map .of) out := by
  unfold finishLower at hFin
  cases expected with
  | none =>
      dsimp only at hFin
      split at hFin
      · cases hFin
      · next D hN =>
          have hEq := (extNormTy_sound hSig hN (hRes.2.1.tyWfs hSig).1).1
          split at hFin
          · next _ _ _ hR =>
              cases hFin
              have h := LowerRes.retype_sound hSig hRes (hRes.2.1.sym.trans hEq) (shapeOf_self hSig) hR
              exact ⟨h.1, h.2.1, ⟨(h.raw_some hSig).2.2.1, .inl (by rw [h.sh_some, h.ty_some])⟩, h.2.2.2⟩
          · cases hFin
            obtain ⟨hIr, hTyEq, hSh, hRel⟩ := hRes
            have hwf := (hEq.tyWfs hSig).1
            exact ⟨hIr, hEq.sym.trans hTyEq, ⟨fun _ γ hγ => (hSh hwf γ hγ).conv (hEq.tsubst .nil hγ), .inr ⟨_, _, rfl⟩⟩,
              fun γ ρ hρ => .conv (hEq.tsubst .nil hρ.subValid) (hRel γ ρ hρ)⟩
          · cases hFin
  | some E =>
      cases hExp E rfl
      exact LowerRes.retype_sound hSig hRes (.refl (hRes.2.1.tyWfs hSig).2) (shapeOf_self hSig) hFin

theorem finishLower_gives (hSig : SigWf S) {fuel : Nat} (expected : Option (Ty 0 n))
    (hExp : ∀ E, expected = some E → T_true = E) {out : LowerRes n irΓ}
    (hRes : LowerRaw S ec t T_true res)
    (hFin : LowerM.Gives (liftM (finishLower fin fuel S Γ expected res)) out) :
    LowerSound S ec t T_true (expected.map .of) out :=
  finishLower_sound hSig expected hExp hRes (LowerM.gives_lift hFin)

end

theorem lowerRaw_of_tmEq {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t t' : Tm 0 n} {T_true : Ty 0 n} {res : LowerRes n irΓ}
    (heq : TmEq S [] Γ t t' T_true) (hS : LowerRaw S ec t' T_true res) :
    LowerRaw S ec t T_true res := by
  obtain ⟨hIr, hRTy, hSh, hRRel⟩ := hS
  refine ⟨hIr, hRTy, hSh, fun γ ρ hρ => ?_⟩
  have h := (heq.conv hRTy.sym).tsubst .nil hρ.subValid
  exact ExtRelSh.expand hSig (h.hasTypes hSig).1 h (hRRel γ ρ hρ)

/-- It is enough to lower a term that `t` equals. -/
theorem lowerSound_of_tmEq {S : Sig} (hSig : SigWf S)
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t t' : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Expected n)} {res : LowerRes n irΓ}
    (heq : TmEq S [] Γ t t' T_true) (hS : LowerSound S ec t' T_true exp res) :
    LowerSound S ec t T_true exp res := by
  obtain ⟨hIr, hRTy, hRExp, hRRel⟩ := hS
  refine ⟨hIr, hRTy, hRExp, fun γ ρ hρ => ?_⟩
  have h := (heq.conv hRTy.sym).tsubst .nil hρ.subValid
  exact ExtRelSh.expand hSig (h.hasTypes hSig).1 h (hRRel γ ρ hρ)

theorem tyEq_closedShift {S : Sig} {d n : Nat} {Γ : Ctx d n}
    {A B : Ty 0 0} (hΓ : CtxWf S [] Γ) (h : TyEq S [] .nil A B) :
    TyEq S [] Γ (A.closedShift (d := d) (n := n)) (B.closedShift (d := d) (n := n)) := by
  unfold Ty.closedShift
  exact (h.dsubst DSub.closed).tren hΓ (fun x => Fin.elim0 x)

theorem lowerRes_ir_extRelSh {S : Sig}
    {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
    {t : Tm 0 n} {T_true : Ty 0 n} {exp : Option (Expected n)} {res : LowerRes n irΓ}
    {T : IRTy} {e : IRExpr irΓ T}
    (hS : LowerSound S ec t T_true exp res) (hEx : expectIR T res = .ok e)
    {γ : TSub 0 0 n} {ρ : EnvIR irΓ} (hρ : SubExtRel S ec γ ρ) :
    ExtRelSh S (T_true.tsubst γ) (t.tsubst γ) res.sh (some T) (e.eval ρ) := by
  obtain ⟨_, hTyEq, _, hRel⟩ := hS
  have hEq := expectIR_ok hEx
  have hConv := ExtRelSh.conv (hTyEq.tsubst .nil hρ.subValid) (hRel γ ρ hρ)
  rw [hEq] at hConv
  exact hConv

theorem extRelSh_erased {S : Sig} {n : Nat} {A : Ty 0 0} {B : Ty 0 n} {t : Tm 0 0}
    (hEr : eraseTyOpt B = none) (ht : HasType S [] .nil t A) :
    ExtRelSh S A t (eraseShape B) none () := by
  rw [eraseShape_eq_erased_of_toIR_none hEr]; exact ht

/-- A function of a left-out argument is its value, also in the program. -/
theorem ExtRelSh.app_piDrop {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1} {t u : Tm 0 0} {s2 : EShape}
    {e : Option IRTy} {v : OptDenote e} (h : ExtRelSh S (.pi A1 A2) t (.piDrop s2) e v)
    (hu : HasType S [] .nil u A1) : ExtRelSh S (A2.tsubst1 u) (.app t u) s2 e v := by
  cases e with
  | none => exact False.elim h
  | some T => exact h.elim_piDrop hSig u hu

/-- If a program holds nothing for one term, it holds nothing for another of the same form. -/
theorem ExtRelSh.left_out {S : Sig} {A B : Ty 0 0} {t u : Tm 0 0} {s : EShape} {v v' : OptDenote none}
    (h : ExtRelSh S A t s none v) (hu : HasType S [] .nil u B) : ExtRelSh S B u s none v' := by
  cases s with
  | erased => exact hu
  | _ => exact False.elim h

end Feijoa.Extract

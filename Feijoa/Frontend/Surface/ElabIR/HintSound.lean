import Feijoa.Frontend.Surface.ElabIR.Emit
import Feijoa.Frontend.Resolve.Graph

/-!
# Surface Elaboration IR Level, Lookup & Hint Round-Trip (`Feijoa.Frontend.Surface.ElabIR.HintSound`)

Proves `slvlToELvl_toSLvl`, `lookupNameIdx_of_idxCaptureErr_none`,
`lookupLocal_val_eq_lookupNameIdx`, `coreExprToETm_etmToCoreExpr`, and
`applyBinderModes_foldr_emitNorm` for issue `#150` (strictly `[propext, Quot.sound]`,
zero `Classical.choice`).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

theorem except_bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : Except.bind m f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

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

/-! ## 1. Universe Level Emission & Zonking Round-Trip -/

private theorem eq_ofNat_of_peelSucc_zero :
    ∀ (l : ELvl) {k : Nat}, l.peelSucc = (.zero, k) → l = ELvl.ofNat k
  | .zero, _, h => by injection h with _ hk; subst hk; rfl
  | .succ inner, k, h => by
      dsimp only [ELvl.peelSucc] at h
      cases hp : inner.peelSucc with
      | mk b m =>
          rw [hp] at h
          injection h with hb hm
          subst hb; subst hm
          exact congrArg ELvl.succ (eq_ofNat_of_peelSucc_zero inner hp)
  | .lmax _ _, _, h => by injection h with hb _; cases hb
  | .lparam _, _, h => by injection h with hb _; cases hb
  | .lmeta _, _, h => by injection h with hb _; cases hb

private theorem slvlToELvl_toSLvl_go (mod : ModName) (decl : Name) (sp : Span) :
    ∀ (l : ELvl) {sl : SLvl}, ELvl.toSLvl.go mod decl sp l = .ok sl → slvlToELvl sl = l
  | .zero, _, h => by injection h with hs; subst hs; rfl
  | .lparam x, _, h => by injection h with hs; subst hs; rfl
  | .lmeta _, _, h => by cases h
  | .succ inner, sl, h => by
      dsimp only [ELvl.toSLvl.go] at h
      cases hp : inner.peelSucc with
      | mk b k =>
          rw [hp] at h
          cases b with
          | zero =>
              injection h with hs; subst hs
              dsimp only [slvlToELvl, ELvl.ofNat]
              exact congrArg ELvl.succ (eq_ofNat_of_peelSucc_zero inner hp).symm
          | succ _ | lmax _ _ | lparam _ | lmeta _ =>
              dsimp only [Bind.bind, Pure.pure, Except.pure] at h
              obtain ⟨sl0, h0, h1⟩ := except_bind_eq_ok h
              injection h1 with hs; subst hs
              dsimp only [slvlToELvl]
              exact congrArg ELvl.succ (slvlToELvl_toSLvl_go mod decl sp inner h0)
  | .lmax a b, sl, h => by
      dsimp only [ELvl.toSLvl.go, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [slvlToELvl]
      rw [slvlToELvl_toSLvl_go mod decl sp a ha, slvlToELvl_toSLvl_go mod decl sp b hb]

/-- `slvlToELvl` recovers `l.norm` for every universe level accepted by `ELvl.toSLvl` (`#150`). -/
theorem slvlToELvl_toSLvl {mod : ModName} {decl : Name} {sp : Span} {l : ELvl} {sl : SLvl}
    (h : l.toSLvl mod decl sp = .ok sl) :
    slvlToELvl sl = l.norm :=
  slvlToELvl_toSLvl_go mod decl sp l.norm h

theorem slvlToELvl_elvlToSLvlZonked {fuel : Nat} {mod : ModName} {decl : Name} {sp : Span}
    {st : ElabState} {l : ELvl} {sl : SLvl}
    (h : elvlToSLvlZonked fuel mod decl sp st l = .ok sl) :
    slvlToELvl sl = ((zonkLvl fuel st l).getD l).norm := by
  dsimp only [elvlToSLvlZonked, Bind.bind] at h
  obtain ⟨l', hZ, hTo⟩ := except_bind_eq_ok h
  cases hz : zonkLvl fuel st l with
  | outOfFuel => rw [hz] at hZ; cases hZ
  | ok z =>
      rw [hz] at hZ
      injection hZ with hEq; subst hEq
      dsimp only [BudgetRes.getD]
      exact slvlToELvl_toSLvl hTo

theorem slvlToELvl_elvlsToSLvlsZonked {fuel : Nat} {mod : ModName} {decl : Name} {sp : Span}
    {st : ElabState} :
    ∀ {ls : List ELvl} {sls : List SLvl},
      elvlsToSLvlsZonked fuel mod decl sp st ls = .ok sls →
      sls.map slvlToELvl = ls.map (fun l => ((zonkLvl fuel st l).getD l).norm) ∧
      sls.length = ls.length
  | [], _, h => by injection h with hs; subst hs; exact ⟨rfl, rfl⟩
  | l :: ls, _, h => by
      dsimp only [elvlsToSLvlsZonked, Bind.bind] at h
      obtain ⟨sl, hsl, h1⟩ := except_bind_eq_ok h
      obtain ⟨sls', hsls, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      obtain ⟨ihMap, ihLen⟩ := slvlToELvl_elvlsToSLvlsZonked hsls
      exact ⟨by simp only [List.map_cons, slvlToELvl_elvlToSLvlZonked hsl, ihMap],
             by simp only [List.length_cons, ihLen]⟩

/-! ## 2. Zero-Shadowing De Bruijn Lookup Equivalence (`idxCaptureErr` ↔ `lookupNameIdx` ↔ `lookupLocal`) -/

theorem lookupNameIdx_of_hasNameEq_false {nm : Name} :
    ∀ {names : List Name}, hasNameEq nm names = false → lookupNameIdx nm names = none
  | [], _ => rfl
  | x :: xs, h => by
      dsimp only [hasNameEq] at h
      cases hx : nameEq x nm with
      | true => rw [hx] at h; cases h
      | false =>
          rw [hx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          have ih := lookupNameIdx_of_hasNameEq_false h
          dsimp only [lookupNameIdx]
          cases nameEq nm wildcardName with
          | true => rfl
          | false => simp only [Bool.false_eq_true, ↓reduceIte, hx, ih, Option.map]

/-- `idxCaptureErr fallback names idx = none` implies `idx < names.length` and exact
    `lookupNameIdx` recovery, with **zero** `Nodup` or global `wildcardName` hypotheses (`#150`). -/
theorem lookupNameIdx_of_idxCaptureErr_none {fallback : Name} :
    ∀ {names : List Name} {idx : Nat},
      idxCaptureErr fallback names idx = none →
      idx < names.length ∧ lookupNameIdx (names.getD idx fallback) names = some idx
  | [], _, h => by cases h
  | x :: xs, 0, h => by
      dsimp only [idxCaptureErr, hasEqualPrefix] at h
      have h0 : (x :: xs)[0]? = some x := rfl
      rw [h0] at h
      dsimp only at h
      simp only [Bool.or_false] at h
      cases hw : nameEq x wildcardName with
      | true => rw [hw] at h; cases h
      | false =>
          refine ⟨Nat.zero_lt_succ _, ?_⟩
          have hGet : (x :: xs).getD 0 fallback = x := rfl
          rw [hGet]
          simp only [lookupNameIdx, hw, Bool.false_eq_true, ↓reduceIte, nameEq_true_iff.mpr rfl]
  | x :: xs, i + 1, h => by
      dsimp only [idxCaptureErr] at h
      have hElemEq : (x :: xs)[i + 1]? = xs[i]? := rfl
      rw [hElemEq] at h
      cases hXi : xs[i]? with
      | none => rw [hXi] at h; cases h
      | some nm =>
          rw [hXi] at h
          dsimp only [hasEqualPrefix] at h
          cases hw : nameEq nm wildcardName with
          | true => rw [hw] at h; cases h
          | false =>
              rw [hw] at h; simp only [Bool.false_or] at h
              cases hx : nameEq x nm with
              | true => rw [hx] at h; cases h
              | false =>
                  rw [hx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                  have hSub : idxCaptureErr fallback xs i = none := by
                    simp only [idxCaptureErr, hXi, hw, Bool.false_or]
                    cases hP : hasEqualPrefix i xs nm with
                    | false => rfl
                    | true => rw [hP] at h; cases h
                  obtain ⟨hLt, ih⟩ := lookupNameIdx_of_idxCaptureErr_none (fallback := fallback) hSub
                  have hGet1 : (x :: xs).getD (i + 1) fallback = nm := by
                    simp [List.getD, hXi]
                  have hGet0 : xs.getD i fallback = nm := by
                    simp [List.getD, hXi]
                  rw [hGet0] at ih
                  refine ⟨Nat.succ_lt_succ hLt, ?_⟩
                  rw [hGet1]
                  simp only [lookupNameIdx, hw, hx, Bool.false_eq_true, ↓reduceIte, ih, Option.map]

/-- Core `lookupLocal` and surface `lookupNameIdx` agree identically on every binder context (`#150`). -/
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

theorem lookupLocal_of_hasNameEq_false {nm : Name} {ctx : List Name}
    (h : hasNameEq nm ctx = false) : lookupLocal ctx nm = none := by
  have hIdx := lookupNameIdx_of_hasNameEq_false h
  have hEq := lookupLocal_val_eq_lookupNameIdx ctx nm
  rw [hIdx] at hEq
  cases hLoc : lookupLocal ctx nm with
  | none => rfl
  | some _ => rw [hLoc] at hEq; cases hEq

theorem lookupLocal_of_idxCaptureErr_none {fallback : Name} {ctx : List Name} {idx : Nat}
    (h : idxCaptureErr fallback ctx idx = none) :
    ∃ hLt : idx < ctx.length, lookupLocal ctx (ctx.getD idx fallback) = some ⟨idx, hLt⟩ := by
  obtain ⟨hLt, hIdx⟩ := lookupNameIdx_of_idxCaptureErr_none h
  have hEq := lookupLocal_val_eq_lookupNameIdx ctx (ctx.getD idx fallback)
  rw [hIdx] at hEq
  cases hLoc : lookupLocal ctx (ctx.getD idx fallback) with
  | none => rw [hLoc] at hEq; cases hEq
  | some finIdx =>
      rw [hLoc] at hEq
      injection hEq with hVal
      refine ⟨hLt, ?_⟩
      congr 1
      exact Fin.ext hVal

/-! ## 3. Dimension & Cofibration Checked-Emission Round-Trip -/

theorem sdimToEDim_of_edimCaptured_none {dNames : List Name} :
    ∀ {r : EDim}, edimCaptured dNames r = none → sdimToEDim dNames (edimToSDim dNames r) = some r
  | .zero, _ => rfl
  | .one, _ => rfl
  | .var i, h => by
      dsimp only [edimCaptured] at h
      obtain ⟨_, hIdx⟩ := lookupNameIdx_of_idxCaptureErr_none h
      dsimp only [edimToSDim, sdimToEDim]
      rw [hIdx]; rfl

theorem sdimToEDim_of_edimToSDimChecked {mod : ModName} {decl : Name} {sp : Span}
    {dNames : List Name} {r : EDim} {sr : SDim}
    (h : edimToSDimChecked mod decl sp dNames r = .ok sr) :
    sdimToEDim dNames sr = some r := by
  dsimp only [edimToSDimChecked] at h
  cases hc : edimCaptured dNames r with
  | some _ => rw [hc] at h; cases h
  | none =>
      rw [hc] at h
      injection h with hs; subst hs
      exact sdimToEDim_of_edimCaptured_none hc

theorem scofToECof_of_ecofCaptured_none :
    ∀ {dNames : List Name} {φ : ECof},
      ecofCaptured dNames φ = none → scofToECof dNames (ecofToSCof dNames φ) = some φ
  | dNames, .eq r s, h => by
      dsimp only [ecofCaptured] at h
      cases hr : edimCaptured dNames r with
      | some _ => rw [hr] at h; cases h
      | none =>
          rw [hr] at h
          dsimp only [ecofToSCof, scofToECof, Bind.bind, Option.bind, Pure.pure]
          rw [sdimToEDim_of_edimCaptured_none hr, sdimToEDim_of_edimCaptured_none h]
  | dNames, .or a b, h => by
      dsimp only [ecofCaptured] at h
      cases ha : ecofCaptured dNames a with
      | some _ => rw [ha] at h; cases h
      | none =>
          rw [ha] at h
          dsimp only [ecofToSCof, scofToECof, Bind.bind, Option.bind, Pure.pure]
          rw [scofToECof_of_ecofCaptured_none ha, scofToECof_of_ecofCaptured_none h]
  | dNames, .and a b, h => by
      dsimp only [ecofCaptured] at h
      cases ha : ecofCaptured dNames a with
      | some _ => rw [ha] at h; cases h
      | none =>
          rw [ha] at h
          dsimp only [ecofToSCof, scofToECof, Bind.bind, Option.bind, Pure.pure]
          rw [scofToECof_of_ecofCaptured_none ha, scofToECof_of_ecofCaptured_none h]
  | dNames, .all a, h => by
      dsimp only [ecofCaptured] at h
      dsimp only [ecofToSCof, scofToECof, Bind.bind, Option.bind, Pure.pure]
      rw [scofToECof_of_ecofCaptured_none h]

theorem scofToECof_of_ecofToSCofChecked {mod : ModName} {decl : Name} {sp : Span}
    {dNames : List Name} {φ : ECof} {sφ : SCof}
    (h : ecofToSCofChecked mod decl sp dNames φ = .ok sφ) :
    scofToECof dNames sφ = some φ := by
  dsimp only [ecofToSCofChecked] at h
  cases hc : ecofCaptured dNames φ with
  | some _ => rw [hc] at h; cases h
  | none =>
      rw [hc] at h
      injection h with hs; subst hs
      exact scofToECof_of_ecofCaptured_none hc

/-! ## 4. `coreExprToETm_etmToCoreExpr` & Hint `GlobalInfo` Reconstruction -/

/-- Canonical `ELeaf` form produced by `etmToCoreExpr` followed by `coreExprToETm`. -/
def ELeaf.emitNorm (fuel : Nat) (st : ElabState) : ELeaf → ELeaf
  | .u l => .u (((zonkLvl fuel st l).getD l).norm)
  | .cEmpty l => .cEmpty (((zonkLvl fuel st l).getD l).norm)
  | .cUnit l => .cUnit (((zonkLvl fuel st l).getD l).norm)
  | .cBool l => .cBool (((zonkLvl fuel st l).getD l).norm)
  | .cNat l => .cNat (((zonkLvl fuel st l).getD l).norm)
  | .cS1 l => .cS1 (((zonkLvl fuel st l).getD l).norm)
  | .cU l j => .cU (((zonkLvl fuel st l).getD l).norm) (((zonkLvl fuel st j).getD j).norm)
  | .gvar m? nm ls => .gvar m? nm (ls.map fun l => ((zonkLvl fuel st l).getD l).norm)
  | other => other

/-- Canonical `ETm` form produced by `etmToCoreExpr` followed by `coreExprToETm`:
    every `.pi` binder mode becomes `.explicit` (since core `CoreExpr.pi` carries no `BinderMode`,
    restored on outer telescopes by `applyBinderModes`) and every `ELvl` is zonked and normalized. -/
def ETm.emitNorm (fuel : Nat) (st : ElabState) : ETm → ETm
  | .leaf k => .leaf (k.emitNorm fuel st)
  | .unOp op a => .unOp op (a.emitNorm fuel st)
  | .binOp op a b => .binOp op (a.emitNorm fuel st) (b.emitNorm fuel st)
  | .lvar idx => .lvar idx
  | .loop r => .loop r
  | .merid a r => .merid (a.emitNorm fuel st) r
  | .squash x y r => .squash (x.emitNorm fuel st) (y.emitNorm fuel st) r
  | .pi _ x A B => .pi .explicit x (A.emitNorm fuel st) (B.emitNorm fuel st)
  | .sigma x A B => .sigma x (A.emitNorm fuel st) (B.emitNorm fuel st)
  | .pathP i A a0 a1 => .pathP i (A.emitNorm fuel st) (a0.emitNorm fuel st) (a1.emitNorm fuel st)
  | .cPi x a b => .cPi x (a.emitNorm fuel st) (b.emitNorm fuel st)
  | .cSigma x a b => .cSigma x (a.emitNorm fuel st) (b.emitNorm fuel st)
  | .cPathP i a a0 a1 => .cPathP i (a.emitNorm fuel st) (a0.emitNorm fuel st) (a1.emitNorm fuel st)
  | .id A a0 a1 => .id (A.emitNorm fuel st) (a0.emitNorm fuel st) (a1.emitNorm fuel st)
  | .cId a a0 a1 => .cId (a.emitNorm fuel st) (a0.emitNorm fuel st) (a1.emitNorm fuel st)
  | .idIn φ p => .idIn φ (p.emitNorm fuel st)
  | .quot A x y R => .quot (A.emitNorm fuel st) x y (R.emitNorm fuel st)
  | .cQuot a x y r => .cQuot (a.emitNorm fuel st) x y (r.emitNorm fuel st)
  | .quotEq a0 a1 rel r => .quotEq (a0.emitNorm fuel st) (a1.emitNorm fuel st) (rel.emitNorm fuel st) r
  | .quotTrunc x y p q r s =>
      .quotTrunc (x.emitNorm fuel st) (y.emitNorm fuel st) (p.emitNorm fuel st) (q.emitNorm fuel st) r s
  | .pushout A B C f g =>
      .pushout (A.emitNorm fuel st) (B.emitNorm fuel st) (C.emitNorm fuel st) (f.emitNorm fuel st) (g.emitNorm fuel st)
  | .cPushout a b c f g =>
      .cPushout (a.emitNorm fuel st) (b.emitNorm fuel st) (c.emitNorm fuel st) (f.emitNorm fuel st) (g.emitNorm fuel st)
  | .glueP f g c r => .glueP (f.emitNorm fuel st) (g.emitNorm fuel st) (c.emitNorm fuel st) r
  | .lam x A body => .lam x (A.emitNorm fuel st) (body.emitNorm fuel st)
  | .plam i body => .plam i (body.emitNorm fuel st)
  | .papp p r => .papp (p.emitNorm fuel st) r
  | .split φ a ψ b => .split φ (a.emitNorm fuel st) ψ (b.emitNorm fuel st)
  | .glue φ T e B => .glue φ (T.emitNorm fuel st) (e.emitNorm fuel st) (B.emitNorm fuel st)
  | .cGlue φ a e b => .cGlue φ (a.emitNorm fuel st) (e.emitNorm fuel st) (b.emitNorm fuel st)
  | .glueTm φ T e u B a =>
      .glueTm φ (T.emitNorm fuel st) (e.emitNorm fuel st) (u.emitNorm fuel st) (B.emitNorm fuel st) (a.emitNorm fuel st)
  | .unglue φ e B g => .unglue φ (e.emitNorm fuel st) (B.emitNorm fuel st) (g.emitNorm fuel st)
  | .com i A r r' φ j u b =>
      .com i (A.emitNorm fuel st) r r' φ j (u.emitNorm fuel st) (b.emitNorm fuel st)
  | .fhcom A r r' φ j u b =>
      .fhcom (A.emitNorm fuel st) r r' φ j (u.emitNorm fuel st) (b.emitNorm fuel st)
  | .coe i A r r' b => .coe i (A.emitNorm fuel st) r r' (b.emitNorm fuel st)
  | .coeSusp i A r r' b => .coeSusp i (A.emitNorm fuel st) r r' (b.emitNorm fuel st)
  | .coeTrunc i A r r' b => .coeTrunc i (A.emitNorm fuel st) r r' (b.emitNorm fuel st)
  | .coeId i A a0 a1 r r' b =>
      .coeId i (A.emitNorm fuel st) (a0.emitNorm fuel st) (a1.emitNorm fuel st) r r' (b.emitNorm fuel st)
  | .coeQuot i A x y R r r' b =>
      .coeQuot i (A.emitNorm fuel st) x y (R.emitNorm fuel st) r r' (b.emitNorm fuel st)
  | .coePushout i A B C f g r r' b =>
      .coePushout i (A.emitNorm fuel st) (B.emitNorm fuel st) (C.emitNorm fuel st)
        (f.emitNorm fuel st) (g.emitNorm fuel st) r r' (b.emitNorm fuel st)
  | .hcom A r r' φ j u b =>
      .hcom (A.emitNorm fuel st) r r' φ j (u.emitNorm fuel st) (b.emitNorm fuel st)
  | .emptyRec x C u => .emptyRec x (C.emitNorm fuel st) (u.emitNorm fuel st)
  | .boolRec x C u u0 u1 =>
      .boolRec x (C.emitNorm fuel st) (u.emitNorm fuel st) (u0.emitNorm fuel st) (u1.emitNorm fuel st)
  | .natRec x C z k r s u =>
      .natRec x (C.emitNorm fuel st) (z.emitNorm fuel st) k r (s.emitNorm fuel st) (u.emitNorm fuel st)
  | .sumRec x C a u0 b v u =>
      .sumRec x (C.emitNorm fuel st) a (u0.emitNorm fuel st) b (v.emitNorm fuel st) (u.emitNorm fuel st)
  | .listRec x C z h t' r col xs =>
      .listRec x (C.emitNorm fuel st) (z.emitNorm fuel st) h t' r (col.emitNorm fuel st) (xs.emitNorm fuel st)
  | .s1Rec x C b i l sc =>
      .s1Rec x (C.emitNorm fuel st) (b.emitNorm fuel st) i (l.emitNorm fuel st) (sc.emitNorm fuel st)
  | .suspRec x C nT sT a i m sc =>
      .suspRec x (C.emitNorm fuel st) (nT.emitNorm fuel st) (sT.emitNorm fuel st) a i (m.emitNorm fuel st) (sc.emitNorm fuel st)
  | .truncRec x C a f sq sc =>
      .truncRec x (C.emitNorm fuel st) a (f.emitNorm fuel st) (sq.emitNorm fuel st) (sc.emitNorm fuel st)
  | .idRec y p C A a0 d e =>
      .idRec y p (C.emitNorm fuel st) (A.emitNorm fuel st) (a0.emitNorm fuel st) (d.emitNorm fuel st) (e.emitNorm fuel st)
  | .quotRec x C a f eq tr sc =>
      .quotRec x (C.emitNorm fuel st) a (f.emitNorm fuel st) (eq.emitNorm fuel st) (tr.emitNorm fuel st) (sc.emitNorm fuel st)
  | .pushoutRec x M a fl b fr cp i fg sc =>
      .pushoutRec x (M.emitNorm fuel st) a (fl.emitNorm fuel st) b (fr.emitNorm fuel st) cp i (fg.emitNorm fuel st) (sc.emitNorm fuel st)
  | .emeta mid ds ts => .emeta mid ds ts

/-- Erase `.pi` binder modes to `.explicit` without touching universe levels. -/
def ETm.eraseBinderModes (t : ETm) : ETm :=
  t.emitNorm 0 {}

private theorem coreExprToETm_eleafToCoreExpr {fuel : Nat} {mod : ModName} {decl : Name} {sp : Span}
    {st : ElabState} (dNames tNames : List Name) {k : ELeaf} {s : CoreExpr}
    (hNoUnqual : ∀ nm ls, k = .gvar none nm ls → hasNameEq nm tNames = false)
    (h : eleafToCoreExpr fuel mod decl sp st k = .ok s) :
    coreExprToETm dNames tNames s = some (.leaf (k.emitNorm fuel st)) := by
  cases k with
  | empty | unit | bool | nat | s1 | tt | true | false | zero | natLit _
  | nil | base | north | south | abort =>
      injection h with hs; subst hs; rfl
  | u l | cEmpty l | cUnit l | cBool l | cNat l | cS1 l =>
      dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sl, hsl, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      dsimp only [coreExprToETm, ELeaf.emitNorm]
      rw [slvlToELvl_elvlToSLvlZonked hsl]
  | cU l j =>
      dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sl, hsl, h1⟩ := except_bind_eq_ok h
      obtain ⟨sj, hsj, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ELeaf.emitNorm]
      rw [slvlToELvl_elvlToSLvlZonked hsl, slvlToELvl_elvlToSLvlZonked hsj]
  | gvar m? nm ls =>
      cases m? with
      | none =>
          have hNo := hNoUnqual nm ls rfl
          have hNone := lookupNameIdx_of_hasNameEq_false hNo
          dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
          obtain ⟨sls, hsls, h1⟩ := except_bind_eq_ok h
          injection h1 with hs; subst hs
          dsimp only [coreExprToETm, ELeaf.emitNorm]
          rw [hNone, (slvlToELvl_elvlsToSLvlsZonked hsls).1]
          cases sls <;> rfl
      | some m =>
          dsimp only [eleafToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
          obtain ⟨sls, hsls, h1⟩ := except_bind_eq_ok h
          injection h1 with hs; subst hs
          dsimp only [coreExprToETm, ELeaf.emitNorm]
          rw [(slvlToELvl_elvlsToSLvlsZonked hsls).1]

/-- **Hint-Reconstruction Round-Trip (`#150`, strictly `[propext, Quot.sound]`):**
    Whenever `etmToCoreExpr fuel mod decl sp st dNames tNames t = .ok s`, `coreExprToETm dNames tNames s`
    succeeds and equals `some (t.emitNorm fuel st)` with zero preconditions on `dNames` or `tNames`. -/
theorem coreExprToETm_etmToCoreExpr {fuel : Nat} {mod : ModName} {decl : Name} {sp : Span}
    {st : ElabState} :
    ∀ (t : ETm) {dNames tNames : List Name} {s : CoreExpr},
      etmToCoreExpr fuel mod decl sp st dNames tNames t = .ok s →
      coreExprToETm dNames tNames s = some (t.emitNorm fuel st)
  | .leaf k, dNames, tNames, s, h => by
      cases k with
      | gvar m? nm ls =>
          cases m? with
          | none =>
              dsimp only [etmToCoreExpr] at h
              cases hHas : hasNameEq nm tNames with
              | true => rw [hHas] at h; cases h
              | false =>
                  rw [hHas] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                  exact coreExprToETm_eleafToCoreExpr dNames tNames
                    (fun _ _ hEq => by injection hEq with _ hNm _; subst hNm; exact hHas) h
          | some m =>
              exact coreExprToETm_eleafToCoreExpr dNames tNames (fun _ _ hEq => by cases hEq) h
      | empty | unit | bool | nat | s1 | u _ | cEmpty _ | cUnit _ | cBool _ | cNat _ | cS1 _
      | cU _ _ | tt | true | false | zero | natLit _ | nil | base | north | south | abort =>
          exact coreExprToETm_eleafToCoreExpr dNames tNames (fun _ _ hEq => by cases hEq) h
  | .unOp op a, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      have ihA := coreExprToETm_etmToCoreExpr a ha
      cases op <;> (dsimp only [eunOpToCoreExpr, coreExprToETm, ETm.emitNorm]; rw [ihA]; rfl)
  | .binOp op a b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      have ihA := coreExprToETm_etmToCoreExpr a ha
      have ihB := coreExprToETm_etmToCoreExpr b hb
      cases op <;> (dsimp only [ebinOpToCoreExpr, coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]; rw [ihA, ihB])
  | .lvar idx, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr] at h
      cases hCap : idxCaptureErr ['_', 'v'] tNames idx with
      | some _ => rw [hCap] at h; cases h
      | none =>
          rw [hCap] at h
          injection h with hs; subst hs
          obtain ⟨_, hIdx⟩ := lookupNameIdx_of_idxCaptureErr_none hCap
          dsimp only [coreExprToETm, ETm.emitNorm]
          rw [hIdx]
  | .loop r, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sr, hr, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm]
      rw [sdimToEDim_of_edimToSDimChecked hr]; rfl
  | .merid a r, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr a ha, sdimToEDim_of_edimToSDimChecked hr]
  | .squash x y r, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sx, hx, h1⟩ := except_bind_eq_ok h
      obtain ⟨sy, hy, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr, hr, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr x hx, coreExprToETm_etmToCoreExpr y hy, sdimToEDim_of_edimToSDimChecked hr]
  | .pi _ x A B, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sB, hB, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr B hB]
  | .sigma x A B, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sB, hB, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr B hB]
  | .pathP i A a0 a1, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr a0 ha0, coreExprToETm_etmToCoreExpr a1 ha1]
  | .cPi x a b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr a ha, coreExprToETm_etmToCoreExpr b hb]
  | .cSigma x a b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr a ha, coreExprToETm_etmToCoreExpr b hb]
  | .cPathP i a a0 a1, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr a ha, coreExprToETm_etmToCoreExpr a0 ha0, coreExprToETm_etmToCoreExpr a1 ha1]
  | .id A a0 a1, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr a0 ha0, coreExprToETm_etmToCoreExpr a1 ha1]
  | .cId a a0 a1, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      injection h3 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr a ha, coreExprToETm_etmToCoreExpr a0 ha0, coreExprToETm_etmToCoreExpr a1 ha1]
  | .idIn φ p, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sp', hp, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [scofToECof_of_ecofToSCofChecked hφ, coreExprToETm_etmToCoreExpr p hp]
  | .quot A x y R, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sR, hR, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr R hR]
  | .cQuot a x y r, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr a ha, coreExprToETm_etmToCoreExpr r hr]
  | .quotEq a0 a1 rel r, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa0, ha0, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa1, ha1, h2⟩ := except_bind_eq_ok h1
      obtain ⟨srel, hrel, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sr, hr, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr a0 ha0, coreExprToETm_etmToCoreExpr a1 ha1,
          coreExprToETm_etmToCoreExpr rel hrel, sdimToEDim_of_edimToSDimChecked hr]
  | .quotTrunc x y p q r s', dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sx, hx, h1⟩ := except_bind_eq_ok h
      obtain ⟨sy, hy, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sp', hp, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sq, hq, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sr, hr, h5⟩ := except_bind_eq_ok h4
      obtain ⟨ss, hss, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr x hx, coreExprToETm_etmToCoreExpr y hy,
          coreExprToETm_etmToCoreExpr p hp, coreExprToETm_etmToCoreExpr q hq,
          sdimToEDim_of_edimToSDimChecked hr, sdimToEDim_of_edimToSDimChecked hss]
  | .pushout A B C f g, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sB, hB, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sC, hC, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sf, hf, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sg, hg, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr B hB, coreExprToETm_etmToCoreExpr C hC,
          coreExprToETm_etmToCoreExpr f hf, coreExprToETm_etmToCoreExpr g hg]
  | .cPushout a b c f g, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sa, ha, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sc, hc, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sf, hf, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sg, hg, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr a ha, coreExprToETm_etmToCoreExpr b hb, coreExprToETm_etmToCoreExpr c hc,
          coreExprToETm_etmToCoreExpr f hf, coreExprToETm_etmToCoreExpr g hg]
  | .glueP f g c r, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sf, hf, h1⟩ := except_bind_eq_ok h
      obtain ⟨sg, hg, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sc, hc, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sr, hr, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr f hf, coreExprToETm_etmToCoreExpr g hg,
          coreExprToETm_etmToCoreExpr c hc, sdimToEDim_of_edimToSDimChecked hr]
  | .lam x A body, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr body hb]
  | .plam i body, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sb, hb, h1⟩ := except_bind_eq_ok h
      injection h1 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr body hb]
  | .papp p r, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sp', hp, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr p hp, sdimToEDim_of_edimToSDimChecked hr]
  | .split φ a ψ b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa, ha, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sψ, hψ, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [scofToECof_of_ecofToSCofChecked hφ, coreExprToETm_etmToCoreExpr a ha,
          scofToECof_of_ecofToSCofChecked hψ, coreExprToETm_etmToCoreExpr b hb]
  | .glue φ T e B, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sT, hT, h2⟩ := except_bind_eq_ok h1
      obtain ⟨se, he, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sB, hB, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [scofToECof_of_ecofToSCofChecked hφ, coreExprToETm_etmToCoreExpr T hT,
          coreExprToETm_etmToCoreExpr e he, coreExprToETm_etmToCoreExpr B hB]
  | .cGlue φ a e b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa, ha, h2⟩ := except_bind_eq_ok h1
      obtain ⟨se, he, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [scofToECof_of_ecofToSCofChecked hφ, coreExprToETm_etmToCoreExpr a ha,
          coreExprToETm_etmToCoreExpr e he, coreExprToETm_etmToCoreExpr b hb]
  | .glueTm φ T e u B a, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨sT, hT, h2⟩ := except_bind_eq_ok h1
      obtain ⟨se, he, h3⟩ := except_bind_eq_ok h2
      obtain ⟨su, hu, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sB, hB, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sa, ha, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [scofToECof_of_ecofToSCofChecked hφ, coreExprToETm_etmToCoreExpr T hT,
          coreExprToETm_etmToCoreExpr e he, coreExprToETm_etmToCoreExpr u hu,
          coreExprToETm_etmToCoreExpr B hB, coreExprToETm_etmToCoreExpr a ha]
  | .unglue φ e B g, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sφ, hφ, h1⟩ := except_bind_eq_ok h
      obtain ⟨se, he, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sB, hB, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sg, hg, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [scofToECof_of_ecofToSCofChecked hφ, coreExprToETm_etmToCoreExpr e he,
          coreExprToETm_etmToCoreExpr B hB, coreExprToETm_etmToCoreExpr g hg]
  | .com i A r r' φ j u b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sφ, hφ, h4⟩ := except_bind_eq_ok h3
      obtain ⟨su, hu, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sb, hb, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, sdimToEDim_of_edimToSDimChecked hr,
          sdimToEDim_of_edimToSDimChecked hr', scofToECof_of_ecofToSCofChecked hφ,
          coreExprToETm_etmToCoreExpr u hu, coreExprToETm_etmToCoreExpr b hb]
  | .fhcom A r r' φ j u b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sφ, hφ, h4⟩ := except_bind_eq_ok h3
      obtain ⟨su, hu, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sb, hb, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, sdimToEDim_of_edimToSDimChecked hr,
          sdimToEDim_of_edimToSDimChecked hr', scofToECof_of_ecofToSCofChecked hφ,
          coreExprToETm_etmToCoreExpr u hu, coreExprToETm_etmToCoreExpr b hb]
  | .coe i A r r' b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, sdimToEDim_of_edimToSDimChecked hr,
          sdimToEDim_of_edimToSDimChecked hr', coreExprToETm_etmToCoreExpr b hb]
  | .coeSusp i A r r' b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, sdimToEDim_of_edimToSDimChecked hr,
          sdimToEDim_of_edimToSDimChecked hr', coreExprToETm_etmToCoreExpr b hb]
  | .coeTrunc i A r r' b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sb, hb, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, sdimToEDim_of_edimToSDimChecked hr,
          sdimToEDim_of_edimToSDimChecked hr', coreExprToETm_etmToCoreExpr b hb]
  | .coeId i A a0 a1 r r' b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sa0, ha0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa1, ha1, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sr, hr, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sr', hr', h5⟩ := except_bind_eq_ok h4
      obtain ⟨sb, hb, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr a0 ha0, coreExprToETm_etmToCoreExpr a1 ha1,
          sdimToEDim_of_edimToSDimChecked hr, sdimToEDim_of_edimToSDimChecked hr',
          coreExprToETm_etmToCoreExpr b hb]
  | .coeQuot i A x y R r r' b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sR, hR, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr, hr, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sr', hr', h4⟩ := except_bind_eq_ok h3
      obtain ⟨sb, hb, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr R hR,
          sdimToEDim_of_edimToSDimChecked hr, sdimToEDim_of_edimToSDimChecked hr',
          coreExprToETm_etmToCoreExpr b hb]
  | .coePushout i A B C f g r r' b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sB, hB, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sC, hC, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sf, hf, h4⟩ := except_bind_eq_ok h3
      obtain ⟨sg, hg, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sr, hr, h6⟩ := except_bind_eq_ok h5
      obtain ⟨sr', hr', h7⟩ := except_bind_eq_ok h6
      obtain ⟨sb, hb, h8⟩ := except_bind_eq_ok h7
      injection h8 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr B hB, coreExprToETm_etmToCoreExpr C hC,
          coreExprToETm_etmToCoreExpr f hf, coreExprToETm_etmToCoreExpr g hg,
          sdimToEDim_of_edimToSDimChecked hr, sdimToEDim_of_edimToSDimChecked hr',
          coreExprToETm_etmToCoreExpr b hb]
  | .hcom A r r' φ j u b, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sA, hA, h1⟩ := except_bind_eq_ok h
      obtain ⟨sr, hr, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sr', hr', h3⟩ := except_bind_eq_ok h2
      obtain ⟨sφ, hφ, h4⟩ := except_bind_eq_ok h3
      obtain ⟨su, hu, h5⟩ := except_bind_eq_ok h4
      obtain ⟨sb, hb, h6⟩ := except_bind_eq_ok h5
      injection h6 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr A hA, sdimToEDim_of_edimToSDimChecked hr,
          sdimToEDim_of_edimToSDimChecked hr', scofToECof_of_ecofToSCofChecked hφ,
          coreExprToETm_etmToCoreExpr u hu, coreExprToETm_etmToCoreExpr b hb]
  | .emptyRec x C u, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨su, hu, h2⟩ := except_bind_eq_ok h1
      injection h2 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr u hu]
  | .boolRec x C u u0 u1, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨su, hu, h2⟩ := except_bind_eq_ok h1
      obtain ⟨su0, hu0, h3⟩ := except_bind_eq_ok h2
      obtain ⟨su1, hu1, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr u hu,
          coreExprToETm_etmToCoreExpr u0 hu0, coreExprToETm_etmToCoreExpr u1 hu1]
  | .natRec x C z k r s' u, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sz, hz, h2⟩ := except_bind_eq_ok h1
      obtain ⟨ss, hss, h3⟩ := except_bind_eq_ok h2
      obtain ⟨su, hu, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr z hz,
          coreExprToETm_etmToCoreExpr s' hss, coreExprToETm_etmToCoreExpr u hu]
  | .sumRec x C a u0 b v u, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨su0, hu0, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sv, hv, h3⟩ := except_bind_eq_ok h2
      obtain ⟨su, hu, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr u0 hu0,
          coreExprToETm_etmToCoreExpr v hv, coreExprToETm_etmToCoreExpr u hu]
  | .listRec x C z h' t' r col xs, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sz, hz, h2⟩ := except_bind_eq_ok h1
      obtain ⟨scol, hcol, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sxs, hxs, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr z hz,
          coreExprToETm_etmToCoreExpr col hcol, coreExprToETm_etmToCoreExpr xs hxs]
  | .s1Rec x C b i l sc, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sb, hb, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sl, hl, h3⟩ := except_bind_eq_ok h2
      obtain ⟨ssc, hsc, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr b hb,
          coreExprToETm_etmToCoreExpr l hl, coreExprToETm_etmToCoreExpr sc hsc]
  | .suspRec x C nT sT a i m sc, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sn, hn, h2⟩ := except_bind_eq_ok h1
      obtain ⟨ss, hss, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sm, hm, h4⟩ := except_bind_eq_ok h3
      obtain ⟨ssc, hsc, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr nT hn, coreExprToETm_etmToCoreExpr sT hss,
          coreExprToETm_etmToCoreExpr m hm, coreExprToETm_etmToCoreExpr sc hsc]
  | .truncRec x C a f sq sc, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sf, hf, h2⟩ := except_bind_eq_ok h1
      obtain ⟨ssq, hsq, h3⟩ := except_bind_eq_ok h2
      obtain ⟨ssc, hsc, h4⟩ := except_bind_eq_ok h3
      injection h4 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr f hf,
          coreExprToETm_etmToCoreExpr sq hsq, coreExprToETm_etmToCoreExpr sc hsc]
  | .idRec y p C A a0 d e, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sA, hA, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sa0, ha0, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sd, hd, h4⟩ := except_bind_eq_ok h3
      obtain ⟨se, he, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr A hA, coreExprToETm_etmToCoreExpr a0 ha0,
          coreExprToETm_etmToCoreExpr d hd, coreExprToETm_etmToCoreExpr e he]
  | .quotRec x C a f eq tr sc, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sC, hC, h1⟩ := except_bind_eq_ok h
      obtain ⟨sf, hf, h2⟩ := except_bind_eq_ok h1
      obtain ⟨seq, heq, h3⟩ := except_bind_eq_ok h2
      obtain ⟨str, htr, h4⟩ := except_bind_eq_ok h3
      obtain ⟨ssc, hsc, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr C hC, coreExprToETm_etmToCoreExpr f hf, coreExprToETm_etmToCoreExpr eq heq,
          coreExprToETm_etmToCoreExpr tr htr, coreExprToETm_etmToCoreExpr sc hsc]
  | .pushoutRec x M a fl b fr cp i fg sc, dNames, tNames, s, h => by
      dsimp only [etmToCoreExpr, Bind.bind, Pure.pure, Except.pure] at h
      obtain ⟨sM, hM, h1⟩ := except_bind_eq_ok h
      obtain ⟨sfl, hfl, h2⟩ := except_bind_eq_ok h1
      obtain ⟨sfr, hfr, h3⟩ := except_bind_eq_ok h2
      obtain ⟨sfg, hfg, h4⟩ := except_bind_eq_ok h3
      obtain ⟨ssc, hsc, h5⟩ := except_bind_eq_ok h4
      injection h5 with hs; subst hs
      dsimp only [coreExprToETm, ETm.emitNorm, Bind.bind, Option.bind, Pure.pure]
      rw [coreExprToETm_etmToCoreExpr M hM, coreExprToETm_etmToCoreExpr fl hfl, coreExprToETm_etmToCoreExpr fr hfr,
          coreExprToETm_etmToCoreExpr fg hfg, coreExprToETm_etmToCoreExpr sc hsc]
  | .emeta _ _ _, _, _, _, h => by
      cases h1 : st.sawFaceBlock <;> cases h2 : st.sawScopeEscape <;> simp [etmToCoreExpr, h1, h2] at h

/-- `l` is level-meta-free and normalized (`l.norm = l`), as produced by `zonkLvl`. -/
def ELvl.IsNorm (l : ELvl) : Prop :=
  l.hasAnyMeta = false ∧ l.norm = l

private theorem zonkLvlStep_of_noMeta (expand : ELvl → BudgetRes ELvl) (st : ElabState) :
    ∀ (l : ELvl), l.hasAnyMeta = false → zonkLvlStep expand st l = .ok l.norm
  | .zero, _ => rfl
  | .lparam _, _ => rfl
  | .lmeta _, h => by cases h
  | .succ a, h => by
      dsimp only [ELvl.hasAnyMeta] at h
      dsimp only [zonkLvlStep, ELvl.norm]
      rw [zonkLvlStep_of_noMeta expand st a h]; rfl
  | .lmax a b, h => by
      simp only [ELvl.hasAnyMeta, Bool.or_eq_false_iff] at h
      dsimp only [zonkLvlStep, ELvl.norm]
      rw [zonkLvlStep_of_noMeta expand st a h.1, zonkLvlStep_of_noMeta expand st b h.2]; rfl

theorem zonkLvl_getD_norm_of_isNorm (fuel : Nat) (st : ElabState) {l : ELvl} (h : l.IsNorm) :
    ((zonkLvl fuel st l).getD l).norm = l := by
  have hZ : zonkLvl fuel st l = .ok l := by
    cases fuel with
    | zero =>
        dsimp only [zonkLvl]
        rw [zonkLvlStep_of_noMeta _ st l h.1, h.2]
        exact congrArg BudgetRes.ok h.2
    | succ f =>
        dsimp only [zonkLvl]
        rw [zonkLvlStep_of_noMeta _ st l h.1, h.2]
        exact congrArg BudgetRes.ok h.2
  rw [hZ]; exact h.2

/-- On outer `Pi` telescopes (`globalInfosOfHint`), `applyBinderModes` restores the exact declared
    `BinderMode`s after `emitNorm` erases `.pi` modes to `.explicit` (`#150`). -/
theorem applyBinderModes_foldr_emitNorm (fuel : Nat) (st : ElabState) :
    ∀ (params : List (BinderMode × Name × ETm)) (ret : ETm),
      applyBinderModes (params.map Prod.fst)
        ((params.foldr (fun (m, x, A) acc => ETm.pi m x A acc) ret).emitNorm fuel st) =
      params.foldr (fun (m, x, A) acc => ETm.pi m x (A.emitNorm fuel st) acc) (ret.emitNorm fuel st)
  | [], _ => rfl
  | (m, x, A) :: rest, ret => by
      simp only [List.map_cons, List.foldr_cons, ETm.emitNorm, applyBinderModes]
      rw [applyBinderModes_foldr_emitNorm fuel st rest ret]

end Feijoa.Frontend.Surface

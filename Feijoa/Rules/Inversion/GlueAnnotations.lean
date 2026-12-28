module

public import Feijoa.Rules.Inversion.Presup

@[expose] public section

/-!
# `unglue` and `glue` whose annotations differ as written (`Feijoa.Rules.Inversion.GlueAnnotations`)

`unglue φ e B g` and `glueTm φ' T e' B' t a` both carry the face, the equivalence and the base type.
Conversion can make the two agree only up to judgmental equality, and the rules do not say that equal
`Glue` types have equal parts. So an evaluator compares the annotations, and this file proves that a
successful comparison is enough (issue #544, [kernel.md](../../../docs/design/kernel.md)).

The equivalences are the difficulty. `e : Equiv U B` and `e' : Equiv U' B'` have types that are not
known to be equal, since `unglue` does not record `U`, and `TmEq` relates terms at one type.
`Joinable` avoids comparing `U` with `U'`: it asks for one term that each of them equals at its own
type.
-/

namespace Feijoa.Rules

open Feijoa.Syntax

/-- `t` and `u` have a common value: some `w` equals `t` at every type of `t`, and `u` at every type
    of `u`. -/
def Joinable (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : Prop :=
  ∃ w, (∀ T, HasType S Φ Γ t T → TmEq S Φ Γ t w T) ∧ (∀ T, HasType S Φ Γ u T → TmEq S Φ Γ u w T)

theorem Joinable.refl {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (t : Tm d n) :
    Joinable S Φ Γ t t :=
  ⟨t, fun _ h => .refl h, fun _ h => .refl h⟩

/-- On a face that cannot hold, any two terms are joinable. -/
theorem Joinable.of_bot {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    (hbot : CofEntails Φ .cbot) (t u : Tm d n) : Joinable S Φ Γ t u :=
  ⟨.abort, fun _ h => .absurd hbot h (.abort hbot (h.tyWf hSig)),
    fun _ h => .absurd hbot h (.abort hbot (h.tyWf hSig))⟩

/-- Congruence of `unglue` when the equivalences are joinable. -/
theorem TmEq.unglue_cong_of_joinable {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d}
    {Γ : Ctx d n} {φ1 φ2 : Cof d} {U1 U2 B1 B2 : Ty d n} {e1 e2 g1 g2 : Tm d n}
    (hφ : CofEq Φ φ1 φ2) (hB : TyEq S Φ Γ B1 B2) (he : Joinable S (φ1 :: Φ) Γ e1 e2)
    (hU1 : TyWf S (φ1 :: Φ) Γ U1) (he1 : HasType S (φ1 :: Φ) Γ e1 (equivTy U1 B1))
    (hU2 : TyWf S (φ2 :: Φ) Γ U2) (he2 : HasType S (φ2 :: Φ) Γ e2 (equivTy U2 B2))
    (hg : TmEq S Φ Γ g1 g2 (.glue φ1 U1 e1 B1)) (hg2 : HasType S Φ Γ g2 (.glue φ2 U2 e2 B2)) :
    TmEq S Φ Γ (.unglue φ1 e1 B1 g1) (.unglue φ2 e2 B2 g2) B1 := by
  obtain ⟨w, hw1, hw2⟩ := he
  have h12 := faceEntails_cons_of_cofEq hφ
  have h21 := faceEntails_cons_of_cofEq hφ.symm
  have hw2' := (hw2 _ (he2.faceCut h21)).faceCut h12
  exact (TmEq.unglue_cong hφ hU1 hB (hw1 _ he1) hg).trans
    ((TmEq.unglue_cong (CofEq.refl Φ φ2) hU2 (.refl (hB.tyWfs hSig).2) hw2' (.refl hg2)).sym.conv hB.sym)

/-- `unglue` of `glueTm` is the base when the two faces are equal, the base types are equal, and the
    equivalences are joinable. -/
theorem TmEq.unglue_beta_of_joinable {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d}
    {Γ : Ctx d n} {φ φ' : Cof d} {U' B B' T : Ty d n} {e e' t a : Tm d n}
    (hφ : CofEq Φ φ φ') (hB : TyEq S Φ Γ B B') (he : Joinable S (φ :: Φ) Γ e e')
    (h : HasType S Φ Γ (.unglue φ e B (.glueTm φ' U' e' B' t a)) T) :
    TmEq S Φ Γ (.unglue φ e B (.glueTm φ' U' e' B' t a)) a T := by
  obtain ⟨U, hU, _, he1, hg, hT⟩ := h.inv_unglue hSig
  obtain ⟨hU', hB', he', ht, ha, hbd, _⟩ := hg.inv_glueTm hSig
  exact ((TmEq.unglue_cong_of_joinable hSig hφ hB he hU he1 hU' he' (.refl hg)
    (.glueTm hU' hB' he' ht ha hbd)).trans
      ((TmEq.unglue_beta hU' hB' he' ht ha hbd).conv hB.sym)).conv hT

end Feijoa.Rules

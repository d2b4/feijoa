import Feijoa
import Feijoa.Cost.Size
import Feijoa.Cost.CountedRun
import Feijoa.Cost.CountingPrint
import Feijoa.Cost.FailedTerms
import Feijoa.Cost.ExtractSearch
import Feijoa.Cost.LeftOut
import Feijoa.Cost.Recast
import Feijoa.Cost.Stored
import Feijoa.Cost.StructFields
import Feijoa.Cost.Steps
import Feijoa.Cost.Levels
import Feijoa.Cost.Matcher
import Feijoa.Cost.MatcherSizes
import Feijoa.Cost.MatcherStep
import Feijoa.Cost.Contexts
import Feijoa.Cost.ETmOps
import Feijoa.Cost.Unfolding
import Feijoa.Frontend.Surface.Levels
import Feijoa.Frontend.Surface.Names
import Feijoa.Cost.Evaluator
import Feijoa.Cost.ElabLet
import Feijoa.Cost.ETmSteps
import Feijoa.Cost.Tables
import Feijoa.Cost.StoredConv
import Feijoa.Cost.Trim
import Feijoa.Syntax.FastSubst.Shape
import Lean.Meta.Basic

/-!
# Feijoa Headline Theorem & Axiom Audit (`Feijoa.Audit`)

This module pins the **exact Lean type signatures** of every headline theorem
claimed in `docs/capability-map.md`, and prints their Lean axiom dependencies
via `#print axioms` for mechanical inspection by `scripts/gates/axioms.py`.

- Any accidental weakening of a theorem statement fails elaboration here.
- `scripts/gates/axioms.py` mechanically enforces:
  1. Zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` everywhere.
  2. Strictly `[propext, Quot.sound]` (zero `Classical.choice`) on every
     theorem in the constructive core (`Syntax`, `Rules`, `Kernel`, `F1 Model`,
     `Frontend` token/char core, `Extract` `CoreIR` & codecs).
  3. Any `Classical.choice` from Lean `4.36.0` UTF-8 `String` I/O boundaries
     (`ADR-05`) is isolated to explicitly audited boundary theorems.
-/

namespace Feijoa.Audit

/-! ## Fragment `F1`/`F2` — Layer 1: Dual-Scope Syntax & Substitution Algebra -/

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n),
      A.dsubst Feijoa.Syntax.DSub.id = A :=
  @Feijoa.Syntax.Ty.dsubst_id

example :
    ∀ {m k d n : Nat} (τ : Feijoa.Syntax.DSub m k) (σ : Feijoa.Syntax.DSub k d)
      (A : Feijoa.Syntax.Ty d n),
      (A.dsubst σ).dsubst τ = A.dsubst (τ.comp σ) :=
  @Feijoa.Syntax.Ty.dsubst_comp

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n),
      t.tsubst Feijoa.Syntax.TSub.id = t :=
  @Feijoa.Syntax.Tm.tsubst_id

-- Issue #100: the fused `FastSubst` shift preserves the node count exactly.
example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat)
      (hn : n + tdelta ≤ n') (A : Feijoa.Syntax.Ty d n),
      (A.shiftDT dcut ddelta hd tcut tdelta hn).size = A.size :=
  @Feijoa.Syntax.Ty.shiftDT_size_eq

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat)
      (hn : n + tdelta ≤ n') (t : Feijoa.Syntax.Tm d n),
      (t.shiftDT dcut ddelta hd tcut tdelta hn).size = t.size :=
  @Feijoa.Syntax.Tm.shiftDT_size_eq

-- Issue #387: the shape of the term substitution, pinned as definitional equations. Under a binder
-- the substitution passes on unchanged with `td + 1` (or `dd + 1`); a variable is one
-- `FastTSub.applyVar`, whose hit is one `shiftTerm dd td`, a single `shiftDT` pass. A substitution
-- that shifts once per binder computes the same terms, so the statements alone would still hold for
-- it; the check after the pins requires each proof to be `rfl`, which such a change cannot keep.
-- With the `shiftDT` cases below they replace the step counts retired in #389 (ADR-25).
section
open Feijoa.Syntax

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A B},
      Ty.tsubstFastAt s dd td hd hn (.pi A B) =
        .pi (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) :=
  @Feijoa.Syntax.Ty.tsubstFastAt_pi

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A B},
      Ty.tsubstFastAt s dd td hd hn (.sigma A B) =
        .sigma (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) :=
  @Feijoa.Syntax.Ty.tsubstFastAt_sigma

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A a0 a1},
      Ty.tsubstFastAt s dd td hd hn (.pathP A a0 a1) =
        .pathP (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Ty.tsubstFastAt_pathP

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A R},
      Ty.tsubstFastAt s dd td hd hn (.quot A R) =
        .quot (A.tsubstFastAt s dd td hd hn) (R.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) :=
  @Feijoa.Syntax.Ty.tsubstFastAt_quot

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {x},
      Tm.tsubstFastAt s dd td hd hn (.var x) =
        s.applyVar dd td hd hn x :=
  @Feijoa.Syntax.Tm.tsubstFastAt_var

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C t},
      Tm.tsubstFastAt s dd td hd hn (.emptyRec C t) =
        .emptyRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_emptyRec

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C t u0 u1},
      Tm.tsubstFastAt s dd td hd hn (.boolRec C t u0 u1) =
        .boolRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn) (u0.tsubstFastAt s dd td hd hn) (u1.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_boolRec

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C z sTerm t},
      Tm.tsubstFastAt s dd td hd hn (.natRec C z sTerm t) =
        .natRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn) (sTerm.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (t.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_natRec

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C u v t},
      Tm.tsubstFastAt s dd td hd hn (.sumRec C u v t) =
        .sumRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (u.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (v.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_sumRec

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A t},
      Tm.tsubstFastAt s dd td hd hn (.lam A t) =
        .lam (A.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_lam

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t},
      Tm.tsubstFastAt s dd td hd hn (.plam t) =
        .plam (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_plam

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A r r' φ t b},
      Tm.tsubstFastAt s dd td hd hn (.com A r r' φ t b) =
        .com (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' φ (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_com

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A r r' φ t b},
      Tm.tsubstFastAt s dd td hd hn (.fhcom A r r' φ t b) =
        .fhcom (A.tsubstFastAt s dd td hd hn) r r' φ (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_fhcom

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a b},
      Tm.tsubstFastAt s dd td hd hn (.cPi a b) =
        .cPi (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_cPi

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a b},
      Tm.tsubstFastAt s dd td hd hn (.cSigma a b) =
        .cSigma (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_cSigma

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a a0 a1},
      Tm.tsubstFastAt s dd td hd hn (.cPathP a a0 a1) =
        .cPathP (a.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_cPathP

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C z c xs},
      Tm.tsubstFastAt s dd td hd hn (.listRec C z c xs) =
        .listRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn) (c.tsubstFastAt s dd (td + 3) hd (eq_addk 3 hn)) (xs.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_listRec

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C b l x},
      Tm.tsubstFastAt s dd td hd hn (.s1Rec C b l x) =
        .s1Rec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (b.tsubstFastAt s dd td hd hn) (l.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (x.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_s1Rec

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A r r' b},
      Tm.tsubstFastAt s dd td hd hn (.coeHit A r r' b) =
        .coeHit (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' (b.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_coeHit

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C f sq x},
      Tm.tsubstFastAt s dd td hd hn (.truncRec C f sq x) =
        .truncRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (sq.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_truncRec

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A a0 C dTerm e},
      Tm.tsubstFastAt s dd td hd hn (.idRec A a0 C dTerm e) =
        .idRec (A.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn) (C.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (dTerm.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_idRec

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C f eq tr x},
      Tm.tsubstFastAt s dd td hd hn (.quotRec C f eq tr x) =
        .quotRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (eq.tsubstFastAt s dd td hd hn) (tr.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_quotRec

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a r},
      Tm.tsubstFastAt s dd td hd hn (.cQuot a r) =
        .cQuot (a.tsubstFastAt s dd td hd hn) (r.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_cQuot

example :
    ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {M fl fr fg x},
      Tm.tsubstFastAt s dd td hd hn (.pushoutRec M fl fr fg x) =
        .pushoutRec (M.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (fl.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (fr.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (fg.tsubstFastAt s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)) (x.tsubstFastAt s dd td hd hn) :=
  @Feijoa.Syntax.Tm.tsubstFastAt_pushoutRec

example :
    ∀ {d0 m0 d n : Nat} (u : Tm d0 m0) (dd td : Nat) (hd : d0 + dd = d) (hn : m0 + 1 + td = n) (x : Fin n),
      (FastTSub.single u).applyVar dd td hd hn x =
        if hlt : x.val < td then .var ⟨x.val, by omega⟩
        else if h0 : x.val = td then shiftTerm dd td hd u
        else .var ⟨x.val - 1, by omega⟩ :=
  @Feijoa.Syntax.FastTSub.applyVar_single

example :
    ∀ {d0 m0 d n : Nat} (u1 u0 : Tm d0 m0) (dd td : Nat) (hd : d0 + dd = d) (hn : m0 + 2 + td = n) (x : Fin n),
      (FastTSub.pair2 u1 u0).applyVar dd td hd hn x =
        if hlt : x.val < td then .var ⟨x.val, by omega⟩
        else if h0 : x.val = td then shiftTerm dd td hd u0
        else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
        else .var ⟨x.val - 2, by omega⟩ :=
  @Feijoa.Syntax.FastTSub.applyVar_pair2

example :
    ∀ {d0 m0 d n : Nat} (u2 u1 u0 : Tm d0 m0) (dd td : Nat) (hd : d0 + dd = d) (hn : m0 + 3 + td = n) (x : Fin n),
      (FastTSub.pair3 u2 u1 u0).applyVar dd td hd hn x =
        if hlt : x.val < td then .var ⟨x.val, by omega⟩
        else if h0 : x.val = td then shiftTerm dd td hd u0
        else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
        else if h2 : x.val = td + 2 then shiftTerm dd td hd u2
        else .var ⟨x.val - 3, by omega⟩ :=
  @Feijoa.Syntax.FastTSub.applyVar_pair3

example :
    ∀ {d0 m0 d n : Nat} (u : Tm d0 (m0 + 1)) (dd td : Nat) (hd : d0 + dd = d) (hn : m0 + 1 + td = n) (x : Fin n),
      (FastTSub.replace0 u).applyVar dd td hd hn x =
        if _hlt : x.val < td then .var ⟨x.val, by omega⟩
        else if _h0 : x.val = td then shiftTerm dd td hd u
        else .var ⟨x.val, by omega⟩ :=
  @Feijoa.Syntax.FastTSub.applyVar_replace0

example :
    ∀ {d0 m0 d n : Nat} (k : Nat) (u : Tm d0 (m0 + k + 1)) (dd td : Nat) (hd : d0 + dd = d) (hn : m0 + 1 + td = n) (x : Fin n),
      (FastTSub.head k u).applyVar dd td hd hn x =
        if hlt : x.val < td then .var ⟨x.val, by omega⟩
        else if _h0 : x.val = td then shiftTerm dd td hd u
        else .var ⟨x.val + k, by omega⟩ :=
  @Feijoa.Syntax.FastTSub.applyVar_head

example :
    ∀ {d0 m0 k d n : Nat} (args : Array (Tm d0 m0)) (hlen : args.size = k) (dd td : Nat) (hd : d0 + dd = d) (hn : m0 + k + td = n) (x : Fin n),
      (FastTSub.spine args hlen).applyVar dd td hd hn x =
        if hlt : x.val < td then .var ⟨x.val, by omega⟩
        else if hsp : x.val < td + args.size then
          shiftTerm dd td hd (args[td + args.size - 1 - x.val]'(by omega))
        else .var ⟨x.val - args.size, by omega⟩ :=
  @Feijoa.Syntax.FastTSub.applyVar_spine

example :
    ∀ {d0 m0 : Nat} (hd : d0 + 0 = d0) (u : Tm d0 m0),
      shiftTerm 0 0 hd u =
        u :=
  @Feijoa.Syntax.shiftTerm_zero_zero

example :
    ∀ {d0 m0 d : Nat} (td : Nat) (hd : d0 + 0 = d) (u : Tm d0 m0),
      shiftTerm 0 (td + 1) hd u =
        u.shiftDT 0 0 (Nat.le_of_eq hd) 0 (td + 1) (Nat.le_refl _) :=
  @Feijoa.Syntax.shiftTerm_zero_succ

example :
    ∀ {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + (dd + 1) = d) (u : Tm d0 m0),
      shiftTerm (dd + 1) td hd u =
        u.shiftDT 0 (dd + 1) (Nat.le_of_eq hd) 0 td (Nat.le_refl _) :=
  @Feijoa.Syntax.shiftTerm_succ

-- Issue #389: the cases of `shiftDT` and of the cofibration shift it calls, one per constructor.
-- Each field is shifted by one recursive call. They replace `shiftDTM_cost`, so a definition that
-- traverses a node twice fails the `rfl` check below.
example :
    ∀ {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {a},
      Cof.dshiftAt (d := d) dcut ddelta hd (.call a) =
        .call (a.dshiftAt (dcut + 1) ddelta (by omega)) :=
  @Feijoa.Syntax.Cof.dshiftAt_call

example :
    ∀ {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {r s},
      Cof.dshiftAt dcut ddelta hd (.ceq r s) =
        .ceq (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd) :=
  @Feijoa.Syntax.Cof.dshiftAt_ceq

example :
    ∀ {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {a b},
      Cof.dshiftAt dcut ddelta hd (.cor a b) =
        .cor (a.dshiftAt dcut ddelta hd) (b.dshiftAt dcut ddelta hd) :=
  @Feijoa.Syntax.Cof.dshiftAt_cor

example :
    ∀ {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {a b},
      Cof.dshiftAt dcut ddelta hd (.cand a b) =
        .cand (a.dshiftAt dcut ddelta hd) (b.dshiftAt dcut ddelta hd) :=
  @Feijoa.Syntax.Cof.dshiftAt_cand

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Ty.shiftDT dcut ddelta hd tcut tdelta hn .empty =
        .empty :=
  @Feijoa.Syntax.Ty.shiftDT_empty

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Ty.shiftDT dcut ddelta hd tcut tdelta hn .unit =
        .unit :=
  @Feijoa.Syntax.Ty.shiftDT_unit

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Ty.shiftDT dcut ddelta hd tcut tdelta hn .bool =
        .bool :=
  @Feijoa.Syntax.Ty.shiftDT_bool

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Ty.shiftDT dcut ddelta hd tcut tdelta hn .nat =
        .nat :=
  @Feijoa.Syntax.Ty.shiftDT_nat

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.sum A B) =
        .sum (A.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Ty.shiftDT_sum

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.pi A B) =
        .pi (A.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) :=
  @Feijoa.Syntax.Ty.shiftDT_pi

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.sigma A B) =
        .sigma (A.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) :=
  @Feijoa.Syntax.Ty.shiftDT_sigma

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A a0 a1},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.pathP A a0 a1) =
        .pathP (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Ty.shiftDT_pathP

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.u l) =
        .u l :=
  @Feijoa.Syntax.Ty.shiftDT_u

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.el a) =
        .el (a.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Ty.shiftDT_el

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ T e B},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.glue φ T e B) =
        .glue (φ.dshiftAt dcut ddelta hd) (T.shiftDT dcut ddelta hd tcut tdelta hn) (e.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Ty.shiftDT_glue

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.list A) =
        .list (A.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Ty.shiftDT_list

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Ty.shiftDT dcut ddelta hd tcut tdelta hn .s1 =
        .s1 :=
  @Feijoa.Syntax.Ty.shiftDT_s1

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.trunc A) =
        .trunc (A.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Ty.shiftDT_trunc

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A a0 a1},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.id A a0 a1) =
        .id (A.shiftDT dcut ddelta hd tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Ty.shiftDT_id

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A R},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.quot A R) =
        .quot (A.shiftDT dcut ddelta hd tcut tdelta hn) (R.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) :=
  @Feijoa.Syntax.Ty.shiftDT_quot

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B C f g},
      Ty.shiftDT dcut ddelta hd tcut tdelta hn (.pushout A B C f g) =
        .pushout (A.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) (C.shiftDT dcut ddelta hd tcut tdelta hn) (f.shiftDT dcut ddelta hd tcut tdelta hn) (g.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Ty.shiftDT_pushout

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {x},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.var x) =
        if _h : x.val < tcut then .var ⟨x.val, by omega⟩ else .var ⟨x.val + tdelta, by omega⟩ :=
  @Feijoa.Syntax.Tm.shiftDT_var

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {c ls},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.const c ls) =
        .const c ls :=
  @Feijoa.Syntax.Tm.shiftDT_const

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.emptyRec C t) =
        .emptyRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (t.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_emptyRec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Tm.shiftDT dcut ddelta hd tcut tdelta hn .tt =
        .tt :=
  @Feijoa.Syntax.Tm.shiftDT_tt

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Tm.shiftDT dcut ddelta hd tcut tdelta hn .true =
        .true :=
  @Feijoa.Syntax.Tm.shiftDT_true

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Tm.shiftDT dcut ddelta hd tcut tdelta hn .false =
        .false :=
  @Feijoa.Syntax.Tm.shiftDT_false

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C t u0 u1},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.boolRec C t u0 u1) =
        .boolRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (t.shiftDT dcut ddelta hd tcut tdelta hn) (u0.shiftDT dcut ddelta hd tcut tdelta hn) (u1.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_boolRec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Tm.shiftDT dcut ddelta hd tcut tdelta hn .zero =
        .zero :=
  @Feijoa.Syntax.Tm.shiftDT_zero

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {k},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.natLit k) =
        .natLit k :=
  @Feijoa.Syntax.Tm.shiftDT_natLit

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.succ t) =
        .succ (t.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_succ

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C z s t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.natRec C z s t) =
        .natRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (z.shiftDT dcut ddelta hd tcut tdelta hn) (s.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) (t.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_natRec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inl t) =
        .inl (t.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_inl

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inr t) =
        .inr (t.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_inr

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C u v t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.sumRec C u v t) =
        .sumRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (u.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (v.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (t.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_sumRec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.lam A t) =
        .lam (A.shiftDT dcut ddelta hd tcut tdelta hn) (t.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) :=
  @Feijoa.Syntax.Tm.shiftDT_lam

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {f u},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.app f u) =
        .app (f.shiftDT dcut ddelta hd tcut tdelta hn) (u.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_app

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t u},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.pair t u) =
        .pair (t.shiftDT dcut ddelta hd tcut tdelta hn) (u.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_pair

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.fst t) =
        .fst (t.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_fst

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.snd t) =
        .snd (t.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_snd

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.plam t) =
        .plam (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_plam

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {p r},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.papp p r) =
        .papp (p.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) :=
  @Feijoa.Syntax.Tm.shiftDT_papp

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Tm.shiftDT dcut ddelta hd tcut tdelta hn .abort =
        .abort :=
  @Feijoa.Syntax.Tm.shiftDT_abort

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ t ψ u},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.split φ t ψ u) =
        .split (φ.dshiftAt dcut ddelta hd) (t.shiftDT dcut ddelta hd tcut tdelta hn) (ψ.dshiftAt dcut ddelta hd) (u.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_split

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A r r' φ t b},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.com A r r' φ t b) =
        .com (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) (φ.dshiftAt dcut ddelta hd) (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_com

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A r r' φ t b},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.fhcom A r r' φ t b) =
        .fhcom (A.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) (φ.dshiftAt dcut ddelta hd) (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_fhcom

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t A},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.ann t A) =
        .ann (t.shiftDT dcut ddelta hd tcut tdelta hn) (A.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_ann

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cEmpty l) =
        .cEmpty l :=
  @Feijoa.Syntax.Tm.shiftDT_cEmpty

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cUnit l) =
        .cUnit l :=
  @Feijoa.Syntax.Tm.shiftDT_cUnit

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cBool l) =
        .cBool l :=
  @Feijoa.Syntax.Tm.shiftDT_cBool

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cNat l) =
        .cNat l :=
  @Feijoa.Syntax.Tm.shiftDT_cNat

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l j},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cU l j) =
        .cU l j :=
  @Feijoa.Syntax.Tm.shiftDT_cU

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cSum a b) =
        .cSum (a.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_cSum

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cPi a b) =
        .cPi (a.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) :=
  @Feijoa.Syntax.Tm.shiftDT_cPi

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cSigma a b) =
        .cSigma (a.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) :=
  @Feijoa.Syntax.Tm.shiftDT_cSigma

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a a0 a1},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cPathP a a0 a1) =
        .cPathP (a.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_cPathP

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ t e b},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cGlue φ t e b) =
        .cGlue (φ.dshiftAt dcut ddelta hd) (t.shiftDT dcut ddelta hd tcut tdelta hn) (e.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_cGlue

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.lift a) =
        .lift (a.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_lift

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ T e B t a},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.glueTm φ T e B t a) =
        .glueTm (φ.dshiftAt dcut ddelta hd) (T.shiftDT dcut ddelta hd tcut tdelta hn) (e.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) (t.shiftDT dcut ddelta hd tcut tdelta hn) (a.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_glueTm

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ e B g},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.unglue φ e B g) =
        .unglue (φ.dshiftAt dcut ddelta hd) (e.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) (g.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_unglue

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Tm.shiftDT dcut ddelta hd tcut tdelta hn .nil =
        .nil :=
  @Feijoa.Syntax.Tm.shiftDT_nil

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {h t},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cons h t) =
        .cons (h.shiftDT dcut ddelta hd tcut tdelta hn) (t.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_cons

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C z c xs},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.listRec C z c xs) =
        .listRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (z.shiftDT dcut ddelta hd tcut tdelta hn) (c.shiftDT dcut ddelta hd (tcut + 3) tdelta (by omega)) (xs.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_listRec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cList a) =
        .cList (a.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_cList

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n'),
      Tm.shiftDT dcut ddelta hd tcut tdelta hn .base =
        .base :=
  @Feijoa.Syntax.Tm.shiftDT_base

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {r},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.loop r) =
        .loop (r.dshiftAt dcut ddelta hd) :=
  @Feijoa.Syntax.Tm.shiftDT_loop

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C b l x},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.s1Rec C b l x) =
        .s1Rec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (b.shiftDT dcut ddelta hd tcut tdelta hn) (l.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (x.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_s1Rec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cS1 l) =
        .cS1 l :=
  @Feijoa.Syntax.Tm.shiftDT_cS1

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A r r' b},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.coeHit A r r' b) =
        .coeHit (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) (b.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_coeHit

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inTrunc a) =
        .inTrunc (a.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_inTrunc

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {x y r},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.squash x y r) =
        .squash (x.shiftDT dcut ddelta hd tcut tdelta hn) (y.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) :=
  @Feijoa.Syntax.Tm.shiftDT_squash

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C f sq x},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.truncRec C f sq x) =
        .truncRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (f.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (sq.shiftDT dcut ddelta hd tcut tdelta hn) (x.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_truncRec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cTrunc a) =
        .cTrunc (a.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_cTrunc

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ p},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.idIn φ p) =
        .idIn (φ.dshiftAt dcut ddelta hd) (p.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_idIn

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A a0 C dTerm e},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.idRec A a0 C dTerm e) =
        .idRec (A.shiftDT dcut ddelta hd tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (C.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) (dTerm.shiftDT dcut ddelta hd tcut tdelta hn) (e.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_idRec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a a0 a1},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cId a a0 a1) =
        .cId (a.shiftDT dcut ddelta hd tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_cId

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.quotIn a) =
        .quotIn (a.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_quotIn

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a0 a1 rel r},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.quotEq a0 a1 rel r) =
        .quotEq (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) (rel.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) :=
  @Feijoa.Syntax.Tm.shiftDT_quotEq

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {x y p q r s},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.quotTrunc x y p q r s) =
        .quotTrunc (x.shiftDT dcut ddelta hd tcut tdelta hn) (y.shiftDT dcut ddelta hd tcut tdelta hn) (p.shiftDT dcut ddelta hd tcut tdelta hn) (q.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd) :=
  @Feijoa.Syntax.Tm.shiftDT_quotTrunc

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C f eq tr x},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.quotRec C f eq tr x) =
        .quotRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (f.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (eq.shiftDT dcut ddelta hd tcut tdelta hn) (tr.shiftDT dcut ddelta hd tcut tdelta hn) (x.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_quotRec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a r},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cQuot a r) =
        .cQuot (a.shiftDT dcut ddelta hd tcut tdelta hn) (r.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) :=
  @Feijoa.Syntax.Tm.shiftDT_cQuot

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inlP a) =
        .inlP (a.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_inlP

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {b},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inrP b) =
        .inrP (b.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_inrP

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {f g c r},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.glueP f g c r) =
        .glueP (f.shiftDT dcut ddelta hd tcut tdelta hn) (g.shiftDT dcut ddelta hd tcut tdelta hn) (c.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) :=
  @Feijoa.Syntax.Tm.shiftDT_glueP

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {M fl fr fg x},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.pushoutRec M fl fr fg x) =
        .pushoutRec (M.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (fl.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (fr.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (fg.shiftDT (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)) (x.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_pushoutRec

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b c f g},
      Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cPushout a b c f g) =
        .cPushout (a.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) (c.shiftDT dcut ddelta hd tcut tdelta hn) (f.shiftDT dcut ddelta hd tcut tdelta hn) (g.shiftDT dcut ddelta hd tcut tdelta hn) :=
  @Feijoa.Syntax.Tm.shiftDT_cPushout

end

-- Issue #387: every substitution-shape pin above holds by `rfl`, so the kernel checked it by
-- unfolding the definitions production runs, not by an extensional argument. The negative controls
-- for this check are in scripts/test-verify-gates.sh, which runs this block on its own fixtures.
open Lean Meta in
run_meta do
  for n in [
    ``Feijoa.Syntax.Ty.tsubstFastAt_pi,
    ``Feijoa.Syntax.Ty.tsubstFastAt_sigma,
    ``Feijoa.Syntax.Ty.tsubstFastAt_pathP,
    ``Feijoa.Syntax.Ty.tsubstFastAt_quot,
    ``Feijoa.Syntax.Tm.tsubstFastAt_var,
    ``Feijoa.Syntax.Tm.tsubstFastAt_emptyRec,
    ``Feijoa.Syntax.Tm.tsubstFastAt_boolRec,
    ``Feijoa.Syntax.Tm.tsubstFastAt_natRec,
    ``Feijoa.Syntax.Tm.tsubstFastAt_sumRec,
    ``Feijoa.Syntax.Tm.tsubstFastAt_lam,
    ``Feijoa.Syntax.Tm.tsubstFastAt_plam,
    ``Feijoa.Syntax.Tm.tsubstFastAt_com,
    ``Feijoa.Syntax.Tm.tsubstFastAt_fhcom,
    ``Feijoa.Syntax.Tm.tsubstFastAt_cPi,
    ``Feijoa.Syntax.Tm.tsubstFastAt_cSigma,
    ``Feijoa.Syntax.Tm.tsubstFastAt_cPathP,
    ``Feijoa.Syntax.Tm.tsubstFastAt_listRec,
    ``Feijoa.Syntax.Tm.tsubstFastAt_s1Rec,
    ``Feijoa.Syntax.Tm.tsubstFastAt_coeHit,
    ``Feijoa.Syntax.Tm.tsubstFastAt_truncRec,
    ``Feijoa.Syntax.Tm.tsubstFastAt_idRec,
    ``Feijoa.Syntax.Tm.tsubstFastAt_quotRec,
    ``Feijoa.Syntax.Tm.tsubstFastAt_cQuot,
    ``Feijoa.Syntax.Tm.tsubstFastAt_pushoutRec,
    ``Feijoa.Syntax.FastTSub.applyVar_single,
    ``Feijoa.Syntax.FastTSub.applyVar_pair2,
    ``Feijoa.Syntax.FastTSub.applyVar_pair3,
    ``Feijoa.Syntax.FastTSub.applyVar_replace0,
    ``Feijoa.Syntax.FastTSub.applyVar_head,
    ``Feijoa.Syntax.FastTSub.applyVar_spine,
    ``Feijoa.Syntax.shiftTerm_zero_zero,
    ``Feijoa.Syntax.shiftTerm_zero_succ,
    ``Feijoa.Syntax.shiftTerm_succ,
    ``Feijoa.Syntax.Cof.dshiftAt_call,
    ``Feijoa.Syntax.Cof.dshiftAt_ceq,
    ``Feijoa.Syntax.Cof.dshiftAt_cor,
    ``Feijoa.Syntax.Cof.dshiftAt_cand,
    ``Feijoa.Syntax.Ty.shiftDT_empty,
    ``Feijoa.Syntax.Ty.shiftDT_unit,
    ``Feijoa.Syntax.Ty.shiftDT_bool,
    ``Feijoa.Syntax.Ty.shiftDT_nat,
    ``Feijoa.Syntax.Ty.shiftDT_sum,
    ``Feijoa.Syntax.Ty.shiftDT_pi,
    ``Feijoa.Syntax.Ty.shiftDT_sigma,
    ``Feijoa.Syntax.Ty.shiftDT_pathP,
    ``Feijoa.Syntax.Ty.shiftDT_u,
    ``Feijoa.Syntax.Ty.shiftDT_el,
    ``Feijoa.Syntax.Ty.shiftDT_glue,
    ``Feijoa.Syntax.Ty.shiftDT_list,
    ``Feijoa.Syntax.Ty.shiftDT_s1,
    ``Feijoa.Syntax.Ty.shiftDT_trunc,
    ``Feijoa.Syntax.Ty.shiftDT_id,
    ``Feijoa.Syntax.Ty.shiftDT_quot,
    ``Feijoa.Syntax.Ty.shiftDT_pushout,
    ``Feijoa.Syntax.Tm.shiftDT_var,
    ``Feijoa.Syntax.Tm.shiftDT_const,
    ``Feijoa.Syntax.Tm.shiftDT_emptyRec,
    ``Feijoa.Syntax.Tm.shiftDT_tt,
    ``Feijoa.Syntax.Tm.shiftDT_true,
    ``Feijoa.Syntax.Tm.shiftDT_false,
    ``Feijoa.Syntax.Tm.shiftDT_boolRec,
    ``Feijoa.Syntax.Tm.shiftDT_zero,
    ``Feijoa.Syntax.Tm.shiftDT_natLit,
    ``Feijoa.Syntax.Tm.shiftDT_succ,
    ``Feijoa.Syntax.Tm.shiftDT_natRec,
    ``Feijoa.Syntax.Tm.shiftDT_inl,
    ``Feijoa.Syntax.Tm.shiftDT_inr,
    ``Feijoa.Syntax.Tm.shiftDT_sumRec,
    ``Feijoa.Syntax.Tm.shiftDT_lam,
    ``Feijoa.Syntax.Tm.shiftDT_app,
    ``Feijoa.Syntax.Tm.shiftDT_pair,
    ``Feijoa.Syntax.Tm.shiftDT_fst,
    ``Feijoa.Syntax.Tm.shiftDT_snd,
    ``Feijoa.Syntax.Tm.shiftDT_plam,
    ``Feijoa.Syntax.Tm.shiftDT_papp,
    ``Feijoa.Syntax.Tm.shiftDT_abort,
    ``Feijoa.Syntax.Tm.shiftDT_split,
    ``Feijoa.Syntax.Tm.shiftDT_com,
    ``Feijoa.Syntax.Tm.shiftDT_fhcom,
    ``Feijoa.Syntax.Tm.shiftDT_ann,
    ``Feijoa.Syntax.Tm.shiftDT_cEmpty,
    ``Feijoa.Syntax.Tm.shiftDT_cUnit,
    ``Feijoa.Syntax.Tm.shiftDT_cBool,
    ``Feijoa.Syntax.Tm.shiftDT_cNat,
    ``Feijoa.Syntax.Tm.shiftDT_cU,
    ``Feijoa.Syntax.Tm.shiftDT_cSum,
    ``Feijoa.Syntax.Tm.shiftDT_cPi,
    ``Feijoa.Syntax.Tm.shiftDT_cSigma,
    ``Feijoa.Syntax.Tm.shiftDT_cPathP,
    ``Feijoa.Syntax.Tm.shiftDT_cGlue,
    ``Feijoa.Syntax.Tm.shiftDT_lift,
    ``Feijoa.Syntax.Tm.shiftDT_glueTm,
    ``Feijoa.Syntax.Tm.shiftDT_unglue,
    ``Feijoa.Syntax.Tm.shiftDT_nil,
    ``Feijoa.Syntax.Tm.shiftDT_cons,
    ``Feijoa.Syntax.Tm.shiftDT_listRec,
    ``Feijoa.Syntax.Tm.shiftDT_cList,
    ``Feijoa.Syntax.Tm.shiftDT_base,
    ``Feijoa.Syntax.Tm.shiftDT_loop,
    ``Feijoa.Syntax.Tm.shiftDT_s1Rec,
    ``Feijoa.Syntax.Tm.shiftDT_cS1,
    ``Feijoa.Syntax.Tm.shiftDT_coeHit,
    ``Feijoa.Syntax.Tm.shiftDT_inTrunc,
    ``Feijoa.Syntax.Tm.shiftDT_squash,
    ``Feijoa.Syntax.Tm.shiftDT_truncRec,
    ``Feijoa.Syntax.Tm.shiftDT_cTrunc,
    ``Feijoa.Syntax.Tm.shiftDT_idIn,
    ``Feijoa.Syntax.Tm.shiftDT_idRec,
    ``Feijoa.Syntax.Tm.shiftDT_cId,
    ``Feijoa.Syntax.Tm.shiftDT_quotIn,
    ``Feijoa.Syntax.Tm.shiftDT_quotEq,
    ``Feijoa.Syntax.Tm.shiftDT_quotTrunc,
    ``Feijoa.Syntax.Tm.shiftDT_quotRec,
    ``Feijoa.Syntax.Tm.shiftDT_cQuot,
    ``Feijoa.Syntax.Tm.shiftDT_inlP,
    ``Feijoa.Syntax.Tm.shiftDT_inrP,
    ``Feijoa.Syntax.Tm.shiftDT_glueP,
    ``Feijoa.Syntax.Tm.shiftDT_pushoutRec,
    ``Feijoa.Syntax.Tm.shiftDT_cPushout] do
    let some (.thmInfo i) := (← getEnv).find? n | throwError m!"{n} is not a theorem"
    let isRfl ← lambdaTelescope i.value fun _ b =>
      pure (b.isAppOfArity ``rfl 2 || b.isAppOfArity ``Eq.refl 2)
    unless isRfl do
      throwError m!"{n} is not proved by rfl: the substitution no longer unfolds to the pinned shape"
    -- Gate [4/7] requires this line for every name in `RFL_SHAPE_THEOREMS` (scripts/gates/axioms.py).
    logInfo m!"'{n}' is proved by rfl"

-- Issue #327: `tyDown0` substitutes and compares; the proofs need only this.

example :
    ∀ {d n : Nat} {A : Feijoa.Syntax.Ty (d + 1) n} {A0 : Feijoa.Syntax.Ty d n},
      Feijoa.Kernel.tyDown0 A = some A0 → A0.dshift = A :=
  @Feijoa.Kernel.dshift_tyDown0

-- Issue #124 (row 2): the structural equality that the evaluator uses is equality.

example : ∀ {d : Nat} (a b : Feijoa.Syntax.Cof d), a.beqFast b = decide (a = b) :=
  @Feijoa.Syntax.Cof.beqFast_eq

example : ∀ {d n : Nat} (A B : Feijoa.Syntax.Ty d n), A.beqFast B = decide (A = B) :=
  @Feijoa.Syntax.Ty.beqFast_eq

example : ∀ {d n : Nat} (a b : Feijoa.Syntax.Tm d n), a.beqFast b = decide (a = b) :=
  @Feijoa.Syntax.Tm.beqFast_eq

-- Issue #100: `FastSubst` term substitution yields at most `sizeBound` times the node count.
example :
    ∀ {d m n : Nat} (s : Feijoa.Syntax.FastTSub d m n) (A : Feijoa.Syntax.Ty d n),
      (A.tsubstFast s).size ≤ A.size * s.sizeBound :=
  @Feijoa.Syntax.Ty.tsubstFast_size_le

example :
    ∀ {d m n : Nat} (s : Feijoa.Syntax.FastTSub d m n) (t : Feijoa.Syntax.Tm d n),
      (t.tsubstFast s).size ≤ t.size * s.sizeBound :=
  @Feijoa.Syntax.Tm.tsubstFast_size_le

-- ADR-40: how many steps shifting and substitution take. `f.steps` is generated from the definition of
-- `f` by `count_steps`, so these bound the work of the functions that run.
section
open Feijoa.Syntax

example : ∀ {d d' : Nat} (dc dd : Nat) (hd : d + dd ≤ d') (φ : Cof d),
    Cof.dshiftAt.steps dc dd hd φ ≤ 3 * φ.size :=
  @Feijoa.Syntax.Cof.dshiftAt_steps_le

example : ∀ {d n : Nat} (A : Ty d n) {d' n' : Nat} (dc dd : Nat) (hd : d + dd ≤ d') (tc td : Nat)
    (hn : n + td ≤ n'), Ty.shiftDT.steps dc dd hd tc td hn A + 3 ≤ 4 * A.size + 3 * A.cofSize :=
  @Feijoa.Syntax.Ty.shiftDT_steps_le

example : ∀ {d n d' n' : Nat} (dc dd : Nat) (hd : d + dd ≤ d') (tc td : Nat) (hn : n + td ≤ n')
    (t : Tm d n), Tm.shiftDT.steps dc dd hd tc td hn t ≤ 4 * t.size + 3 * t.cofSize :=
  @Feijoa.Syntax.Tm.shiftDT_steps_le

example : ∀ {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d)
    (hn : n0 + td = n) (x : Fin n), FastTSub.applyVar.steps s dd td hd hn x ≤ s.weight + 2 :=
  @Feijoa.Syntax.FastTSub.applyVar_steps_le

example : ∀ {d n : Nat} (A : Ty d n) {d0 m0 n0 : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : n0 + td = n),
    Ty.tsubstFastAt.steps s dd td hd hn A + s.weight + 2 ≤ (s.weight + 3) * A.size :=
  @Feijoa.Syntax.Ty.tsubstFastAt_steps_le

example : ∀ {d n d0 m0 n0 : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d)
    (hn : n0 + td = n) (t : Tm d n), Tm.tsubstFastAt.steps s dd td hd hn t ≤ (s.weight + 3) * t.size :=
  @Feijoa.Syntax.Tm.tsubstFastAt_steps_le

example : ∀ {α : Type} (depth h : Nat) (t : Feijoa.Frontend.Trie α),
    Feijoa.Frontend.Trie.get.steps depth h t ≤ depth + 1 :=
  @Feijoa.Frontend.Trie.get_steps_le

example : ∀ {α : Type} (x : α) (depth h : Nat) (t : Feijoa.Frontend.Trie α),
    Feijoa.Frontend.Trie.insert.steps x depth h t ≤ depth + 1 :=
  @Feijoa.Frontend.Trie.insert_steps_le

example : ∀ {α κ : Type} {key : α → κ} {key_steps : α → Nat} {hash : κ → Nat} {hash_steps : κ → Nat}
    {w : Nat}, (∀ x, key_steps x + hash_steps (key x) ≤ w) → ∀ xs : List α,
      Feijoa.Frontend.Trie.ofList.steps key key_steps hash hash_steps xs ≤
        (w + Feijoa.Frontend.Trie.depth + 4) * xs.length + 1 :=
  @Feijoa.Frontend.Trie.ofList_steps_le

example : ∀ (cs : List Char) (acc : List Nat) (count : Nat),
    Feijoa.Frontend.takeDigits.steps acc count cs ≤ 2 * cs.length + 1 :=
  @Feijoa.Frontend.takeDigits_steps_le

-- Issue #629: the numeral whose digits are joined two by two is the one read digit by digit.
example : ∀ (d : Nat) (cs : List Char),
    Feijoa.Frontend.takeNatChars d cs = Feijoa.Frontend.readDigits d 1 cs :=
  Feijoa.Frontend.takeNatChars_eq

example : ∀ (e : Feijoa.Frontend.Surface.ETm) (ns : List Feijoa.Frontend.Name),
    Feijoa.Frontend.globalNames.steps e ns ≤ (ns.length + e.size + 3) * e.size :=
  @Feijoa.Frontend.globalNames_steps_le

example : ∀ {d : Nat} (φ : Cof d) {k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d),
    Cof.dsubstFastAt.steps s dd hd φ ≤ 9 * φ.size :=
  @Feijoa.Syntax.Cof.dsubstFastAt_steps_le

example : ∀ {d n : Nat} (A : Ty d n) {k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d),
    Ty.dsubstFastAt.steps s dd hd A + 12 ≤ 13 * A.size + 9 * A.cofSize :=
  @Feijoa.Syntax.Ty.dsubstFastAt_steps_le

example : ∀ {d n k0 d0 : Nat} (s : FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d) (t : Tm d n),
    Tm.dsubstFastAt.steps s dd hd t ≤ 13 * t.size + 9 * t.cofSize :=
  @Feijoa.Syntax.Tm.dsubstFastAt_steps_le

example : ∀ {d n : Nat} (A : Ty d n) (l k : Nat), Ty.used.steps l k A ≤ A.size :=
  @Feijoa.Syntax.Ty.used_steps_le

example : ∀ {d n : Nat} (l k : Nat) (t : Tm d n), Tm.used.steps l k t ≤ t.size :=
  @Feijoa.Syntax.Tm.used_steps_le

-- Issue #517: a face and its form with the disjunctions in front have the same normal form.
example : ∀ {d : Nat} (φ : Feijoa.Syntax.Cof d),
    Feijoa.Rules.cofNf (Feijoa.Kernel.cofCases φ) = Feijoa.Rules.cofNf φ :=
  @Feijoa.Kernel.cofNf_cofCases

example : ∀ {d : Nat} (φ : Feijoa.Syntax.Cof d), Feijoa.Kernel.cofCases.steps φ ≤ φ.size * φ.size :=
  @Feijoa.Kernel.cofCases_steps_le

open Feijoa.Kernel.Shared in
example : ∀ {d n k : Nat} (ρ : Env d n k) (x : Nat) (h : x < k), Env.get.steps ρ x h ≤ x + 1 :=
  @Feijoa.Kernel.Shared.Env.get_steps_le

open Feijoa.Kernel.Shared in
example : ∀ {α : Type} (t : Tree α) (key path : Nat), Tree.find.steps key path t ≤ t.height + 1 :=
  @Feijoa.Kernel.Shared.Tree.find_steps_le

open Feijoa.Kernel.Shared in
example : ∀ {α : Type} (key : Nat) (v : α) (t : Tree α) (path : Nat),
    Tree.insert.steps key v path t ≤ t.height + 1 :=
  @Feijoa.Kernel.Shared.Tree.insert_steps_le

-- The same for what the extractor runs to look up a term that it could not translate (#661).
example : ∀ (F : Feijoa.Extract.Fold) {d n : Nat} (A : Ty d n) (k : Nat),
    Ty.fold.steps F k A + 1 ≤ 5 * A.size :=
  @Feijoa.Syntax.Ty.fold_steps_le

example : ∀ (F : Feijoa.Extract.Fold) {d n : Nat} (k : Nat) (t : Tm d n),
    Tm.fold.steps F k t ≤ 5 * t.size :=
  @Feijoa.Syntax.Tm.fold_steps_le

example : ∀ {ρ ρ_steps : Nat → Nat} {w : Nat}, (∀ x, ρ_steps x ≤ w) → ∀ {d n : Nat} (A : Ty d n) (k m : Nat),
    Ty.renumber.steps ρ ρ_steps k (m := m) A + w + 2 ≤ (w + 3) * A.size :=
  @Feijoa.Syntax.Ty.renumber_steps_le

example : ∀ {ρ ρ_steps : Nat → Nat} {w : Nat}, (∀ x, ρ_steps x ≤ w) → ∀ {d n : Nat} (k m : Nat) (t : Tm d n),
    Tm.renumber.steps ρ ρ_steps k (m := m) t ≤ (w + 3) * t.size :=
  @Feijoa.Syntax.Tm.renumber_steps_le

example : ∀ (k : Nat) {d n : Nat} (t : Tm d n), Tm.shape.steps k t ≤ 3 * k + 2 :=
  @Feijoa.Syntax.Tm.shape_steps_le

example : ∀ {d n : Nat} (t : Tm d n), Tm.waits.steps t ≤ t.size :=
  @Feijoa.Syntax.Tm.waits_steps_le

example : ∀ {d n : Nat} (t : Tm d n), Tm.callee?.steps t ≤ t.size :=
  @Feijoa.Syntax.Tm.callee?_steps_le

example : ∀ {d n : Nat} (t : Tm d n), Tm.args.steps t ≤ t.size :=
  @Feijoa.Syntax.Tm.args_steps_le

example : ∀ {n : Nat} (x : Nat) (l : List (Fin n)), Feijoa.Extract.placeIn.steps x l ≤ l.length + 1 :=
  @Feijoa.Extract.placeIn_steps_le

example : ∀ (f : Feijoa.Extract.FailedTerm) (t : Feijoa.Extract.FailedTerms) (k : Nat),
    Feijoa.Extract.FailedTerms.add.steps f t k ≤ 3 * t.height + 1 :=
  @Feijoa.Extract.FailedTerms.add_steps_le

example : ∀ {p : Feijoa.Extract.FailedTerm → Bool} {p_steps : Feijoa.Extract.FailedTerm → Nat} {w : Nat},
    (∀ g, p_steps g ≤ w) → ∀ (t : Feijoa.Extract.FailedTerms) (k : Nat),
    Feijoa.Extract.FailedTerms.find?.steps p p_steps t k ≤ (w + 3) * t.height + 1 :=
  @Feijoa.Extract.FailedTerms.find?_steps_le

example : ∀ {d n m : Nat} (Γ : Ctx d m) (shift : Nat) (hm : m + shift = n) (k : Nat) (hk : k < m),
    Ctx.lookupFastAux.steps shift hm Γ k hk ≤
      4 * (Ctx.lookupFastAux shift hm Γ k hk).size + 3 * (Ctx.lookupFastAux shift hm Γ k hk).cofSize + k + 1 :=
  @Feijoa.Syntax.Ctx.lookupFastAux_steps_le

example : ∀ {n : Nat} (Γ : Ctx 0 n) (k x used room : Nat),
    Feijoa.Extract.usedFrom.steps Γ k x used room ≤ k * (2 * n + 7) + 15 * room + 1 :=
  @Feijoa.Extract.usedFrom_steps_le

-- Issue #698: these read a term up to a limit, or compare it with another. `weight` counts the nodes written out.
example : ∀ {d n : Nat} (t : Tm d n) (r : Nat), t.room r ≤ r ∧ (t.room r = 0 ∨ t.weight + t.room r ≤ r) ∧
    Tm.room.steps t r + 6 * t.room r ≤ 6 * r + 1 :=
  @Feijoa.Syntax.Tm.room_le

example : ∀ {d n : Nat} (t u : Tm d n), Tm.beqFast.steps t u ≤ 4 * u.weight :=
  @Feijoa.Syntax.Tm.beqFast_steps_le

-- Looking up a term and remembering it take a number of steps that does not depend on the size of the term.
example : ∀ (failed : Feijoa.Extract.Failed) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Feijoa.Extract.Expected n)),
    Feijoa.Extract.Failed.why?.steps failed Γ t A ≤
      (n + 45) * Feijoa.Extract.Problem.room + n * (4 * n + 13) +
        (4 * Feijoa.Extract.Problem.room + n + 10) * failed.terms.height + 261 :=
  @Feijoa.Extract.Failed.why?_steps_le

example : ∀ (failed : Feijoa.Extract.Failed) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Feijoa.Extract.Expected n))
    (why : Feijoa.Extract.ExtractErr),
    Feijoa.Extract.Failed.add.steps failed Γ t A why ≤
      (n + 45) * Feijoa.Extract.Problem.room + n * (4 * n + 13) +
        (4 * Feijoa.Extract.Problem.room + n + 10) * failed.terms.height + 261 :=
  @Feijoa.Extract.Failed.add_steps_le

-- Issues #690 and #703: the whole search. It asks for so many terms, and no problem is in a table twice.
example : ∀ (liftBool fin : Bool) (fuel : Nat) (S : Sig) (tr : Feijoa.Extract.Trail) {n : Nat} {Γ : Ctx 0 n}
    {irΓ : List Feijoa.Extract.IRTy} (ec : Feijoa.Extract.ECtx n Γ irΓ) (t : Tm 0 n) (A : Option (Feijoa.Extract.Expected n)),
    let s := (Feijoa.Extract.lowerTm liftBool fin fuel S tr ec t A {}).2
    s.asked ≤ 3 * s.parts + (9 * s.largest + 3) * s.failures + 1 ∧ s.Distinct ∧
      s.missed ≤ Feijoa.Extract.Search.maxMissed + 2 * fuel :=
  @Feijoa.Extract.lowerTm_asked_le

example : ∀ {d n : Nat} (t : Tm d n), Feijoa.Extract.isVarHeaded.steps t ≤ t.size :=
  @Feijoa.Extract.isVarHeaded_steps_le

example : ∀ {d n : Nat} (t : Tm d n), Feijoa.Extract.isRecHeaded.steps t ≤ t.size :=
  @Feijoa.Extract.isRecHeaded_steps_le

example : ∀ {d n : Nat} (t : Tm d n) (keep : Bool) (k : Nat), Feijoa.Extract.proofForm.steps keep k t ≤ 3 * t.size :=
  @Feijoa.Extract.proofForm_steps_le

example : ∀ {d n : Nat} (t : Tm d n), Feijoa.Extract.isProofCode.steps t ≤ 8 * t.size :=
  @Feijoa.Extract.isProofCode_steps_le

example : ∀ {d n : Nat} (A : Ty d n), Feijoa.Extract.isShaped.steps A ≤ 10 * A.size :=
  @Feijoa.Extract.isShaped_steps_le

example : ∀ {d n : Nat} (t : Tm d n), Feijoa.Extract.isTypeVar.steps t ≤ t.size :=
  @Feijoa.Extract.isTypeVar_steps_le

example : ∀ {d n : Nat} (A : Ty d n), Feijoa.Extract.isFixedLine.steps A ≤ 10 * A.size :=
  @Feijoa.Extract.isFixedLine_steps_le

example : ∀ {d n : Nat} (A : Ty d n), Feijoa.Extract.finIndex?.steps A ≤ 8 :=
  @Feijoa.Extract.finIndex?_steps_le

example : ∀ (fin : Bool) {d n : Nat} (A : Ty d n), Feijoa.Extract.isNormTy.steps fin A ≤ 20 * A.size :=
  @Feijoa.Extract.isNormTy_steps_le

example : ∀ {d n : Nat} (A : Ty d n), Feijoa.Extract.holdsType.steps A ≤ A.size :=
  @Feijoa.Extract.holdsType_steps_le

example : ∀ (s : Feijoa.Extract.EShape), Feijoa.Extract.EShape.hasProof.steps s ≤ s.size :=
  @Feijoa.Extract.EShape.hasProof_steps_le

example : ∀ (s : Feijoa.Extract.EShape) (inPart : Bool) (s' : Feijoa.Extract.EShape),
    Feijoa.Extract.EShape.agrees.steps inPart s s' ≤ s.size + s'.size + 1 :=
  @Feijoa.Extract.EShape.agrees_steps_le

example : ∀ (s : Feijoa.Extract.EShape), Feijoa.Extract.EShape.hasFin.steps s ≤ s.size :=
  @Feijoa.Extract.EShape.hasFin_steps_le

example : ∀ (s : Feijoa.Extract.EShape), Feijoa.Extract.EShape.hasErased.steps s ≤ s.size :=
  @Feijoa.Extract.EShape.hasErased_steps_le

example : ∀ (s : Feijoa.Extract.EShape), Feijoa.Extract.EShape.hasErasedInput.steps s ≤ s.size :=
  @Feijoa.Extract.EShape.hasErasedInput_steps_le

example : ∀ (T : Feijoa.Extract.IRTy) {Γ : List Feijoa.Extract.IRTy}, Feijoa.Extract.dflt.steps (Γ := Γ) T ≤ T.size :=
  @Feijoa.Extract.dflt_steps_le

example : ∀ (s s' : Feijoa.Extract.EShape) {T : Feijoa.Extract.IRTy}, s.toIR = some T →
    ∀ (Γ : List Feijoa.Extract.IRTy),
      Feijoa.Extract.EShape.recast.steps s.size s s' T Γ ≤ (66 * s.size + 2) * (s.size + s'.size) :=
  @Feijoa.Extract.EShape.recast_steps_le

-- and for the functions around the one that counts a program's steps (ADR-33).
example : ∀ (A : Feijoa.Extract.IRTy), Feijoa.Extract.IRTy.counted.steps A ≤ sizeOf A :=
  @Feijoa.Extract.IRTy.counted_steps_le

example : ∀ {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy} (m : Feijoa.Extract.IRMem Γ A)
    (ρ : Feijoa.Extract.EnvC Γ), Feijoa.Extract.EnvC.get.steps m ρ ≤ Γ.length :=
  @Feijoa.Extract.EnvC.get_steps_le

example : ∀ (fuel a n c : Nat), Feijoa.Extract.natPowLoopC.steps fuel a n c ≤ Nat.log2 n + 2 :=
  @Feijoa.Extract.natPowLoopC_steps_le

example : ∀ {α : Type} {s : Nat → α → Feijoa.Extract.Counted α} {s_steps : Nat → α → Nat → Nat} {w : Nat},
    (∀ i acc c, s_steps i acc c ≤ w) → ∀ (rem k : Nat) (acc : α) (c : Nat),
    Feijoa.Extract.natFoldLoopC.steps s s_steps rem k acc c ≤ rem * (w + 1) + 1 :=
  @Feijoa.Extract.natFoldLoopC_steps_le

example : ∀ {α β : Type} {f : α → List α → β → Feijoa.Extract.Counted β}
    {f_steps : α → List α → β → Nat → Nat} {w : Nat}, (∀ h t acc c, f_steps h t acc c ≤ w) →
    ∀ (l : List (α × List α)) (acc : β) (c : Nat),
    Feijoa.Extract.listFoldLoopC.steps f f_steps l acc c ≤ l.length * (w + 1) + 1 :=
  @Feijoa.Extract.listFoldLoopC_steps_le

example : ∀ (D : Feijoa.Extract.DataTy) (v : Feijoa.Extract.HostTy D),
    Feijoa.Extract.DataTy.toCounted.steps D v ≤ 2 * D.valueSize v :=
  @Feijoa.Extract.DataTy.toCounted_steps_le

example : ∀ (D : Feijoa.Extract.DataTy) (v : D.toIR.denoteC),
    Feijoa.Extract.DataTy.ofCounted.steps D v ≤ 2 * D.valueSize (D.ofCounted v) :=
  @Feijoa.Extract.DataTy.ofCounted_steps_le

-- and for the way from an extracted program to the function that counts its steps. `M` is in proportion to the
-- number of nodes of the program and the size of its largest type.
example : ∀ {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy} (e : Feijoa.Extract.IRExpr Γ A) {M : Nat}
    {Δ : List Feijoa.Extract.IRTy} (r : Feijoa.Extract.Ren Δ Γ), r.nodes + 8 * e.nodes + 100 ≤ M →
      Feijoa.Extract.IRExpr.flat.steps e r + 4 * (e.flat r).runs.nodes ≤ e.nodes * M :=
  @Feijoa.Extract.IRExpr.flat_steps_le

example : ∀ (p : Feijoa.Extract.ExtractedProg) {M : Nat}, 25 * (p.ir.nodes + p.ir.widest + 2) ≤ M →
    Feijoa.Extract.ExtractedProg.stepTerm.steps p ≤ 110 * (M * (M * M)) ∧
      (Feijoa.Extract.FjExpr.named (Γ := []) p.stepTerm.2 p.stepTerm.1).total ≤ 110 * (M * (M * M)) :=
  @Feijoa.Extract.ExtractedProg.stepTerm_steps_le

example : ∀ (p : Feijoa.Extract.ExtractedProg) {M : Nat}, 25 * (p.ir.nodes + p.ir.widest + 2) ≤ M →
    let e := Feijoa.Extract.FjExpr.named (Γ := []) p.stepTerm.2 p.stepTerm.1
    ∀ N, Feijoa.Extract.ExtractedProg.stepTerm.steps p + Feijoa.Extract.FjExpr.needs.steps e [] +
        Feijoa.Extract.coreSteps N (e.needs []) + Feijoa.Extract.libsOf.steps (e.needs []) [] ≤
      16000 * (M * (M * M)) * ((Feijoa.Extract.libsOf (e.needs []) []).length + 1) :=
  @Feijoa.Extract.ExtractedProg.checkSteps_work

example : ∀ (p : Feijoa.Extract.ExtractedProg) {M : Nat}, 25 * (p.ir.nodes + p.ir.widest + 2) ≤ M →
    let e := Feijoa.Extract.FjExpr.named (Γ := []) p.stepTerm.2 p.stepTerm.1
    Feijoa.Extract.ExtractedProg.stepTerm.steps p + Feijoa.Extract.FjExpr.needs.steps e [] +
      Feijoa.Extract.showDefs.steps (e.needs []) ≤ 4000 * (M * (M * M)) :=
  @Feijoa.Extract.ExtractedProg.showSteps_steps_le

-- A term is found exactly if its problem is in the table, and it is there after the term failed.
example : ∀ {T : Feijoa.Extract.Failed} {log : List Feijoa.Extract.Problem}, T.Holds log →
    ∀ {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Feijoa.Extract.Expected n)),
    (T.why? Γ t A).isSome = true ↔ ∃ p ∈ log, Feijoa.Extract.problem? Γ t A = some p :=
  @Feijoa.Extract.Failed.Holds.why?_iff

example : ∀ {T : Feijoa.Extract.Failed} {log : List Feijoa.Extract.Problem}, T.Holds log →
    ∀ {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Feijoa.Extract.Expected n)) (why : Feijoa.Extract.ExtractErr),
    ∃ log', (T.add Γ t A why).Holds log' ∧ (∀ p ∈ log, p ∈ log') ∧
      ∀ p, Feijoa.Extract.problem? Γ t A = some p → p ∈ log' :=
  @Feijoa.Extract.Failed.Holds.add

end

-- Issue #685: the matcher compares core with the text in a number of steps that grows with the product of their sizes,
-- also if the answer is no. `W` bounds the steps of finding the one way for a question that is no larger than `q`.
example :
    ∀ (G : Feijoa.Frontend.Surface.Numbered.Globals) (way_steps : Feijoa.Frontend.Surface.Numbered.Ask → Nat)
      (W fuel : Nat) (q : Feijoa.Frontend.Surface.Numbered.Ask),
      (∀ r : Feijoa.Frontend.Surface.Numbered.Ask, r.core.size ≤ q.core.size → r.text ≤ q.text → way_steps r ≤ W) →
      Feijoa.Frontend.Surface.Numbered.follow.steps (Feijoa.Frontend.Surface.Numbered.Ask.way G) way_steps fuel q ≤
        (W + 5) * (q.core.size * (q.text + 1)) :=
  @Feijoa.Frontend.Surface.Numbered.Ask.follow_steps_le

-- What one question costs: the mark of a `let`, and the projections that core ends in and the text writes.
section
open Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.Frontend.Surface.Numbered

example : ∀ s : List Entry, letsAround.steps s ≤ 4 * letsAround s + s.length + 1 :=
  @Feijoa.Frontend.Surface.Numbered.letsAround_steps_le

example : ∀ (l : Name) (t : ETm), keeps.steps l t ≤ t.size + l.length + 1 :=
  @Feijoa.Frontend.Surface.Numbered.keeps_steps_le

example : ∀ {step : ETm → Option (ModName × Name × ETm)} {step_steps : ETm → Nat} {W : Nat} (P : ETm → Prop),
    (∀ t, P t → step_steps t ≤ W) → (∀ t m p s, P t → step t = some (m, p, s) → P s ∧ s.size < t.size) →
    ∀ fuel t acc, P t → projNames.steps step step_steps fuel t acc ≤ (W + 1) * t.size + 1 :=
  @Feijoa.Frontend.Surface.Numbered.projNames_steps_le

example : ∀ {step : Ctx → SurfaceExpr → Writes} {step_steps : Ctx → SurfaceExpr → Nat}
    {around : Around → Nat → Option Nat} {around_steps : Around → Nat → Nat} {W A : Nat} (P : Ctx → SurfaceExpr → Prop),
    (∀ c e, P c e → step_steps c e ≤ W) → (∀ a n, around_steps a n ≤ A) →
    (∀ c e c' e' a, P c e → step c e = .ask c' e' a → P c' e') →
    ∀ fuel c e, P c e → writes.steps step step_steps around around_steps fuel c e ≤ (W + A + 1) * fuel + 1 :=
  @Feijoa.Frontend.Surface.Numbered.writes_steps_le

-- Looking up a field finds the one chain of projections that leads to it, and tells none from several.
example : ∀ (env : SurfaceMetaEnv) (field : Name) (fuel : Nat) (sMod : ModName) (sName : Name),
    searchField (FieldPlace.step env field) fuel .none [⟨sMod, sName, []⟩] =
      .of (findStructFieldPaths env field fuel sMod sName) :=
  @Feijoa.Frontend.Surface.searchField_eq

-- Each level of it costs at most what the structures above cost twice, however many ways lead to them.
example : ∀ {step : FieldPlace → FieldHits × List FieldPlace} {step_steps : FieldPlace → Nat}
    {V : FieldPlace → Prop} {S : List FieldPlace} {W P E : Nat}, FieldSpace step step_steps V S W P E →
    ∀ (fuel : Nat) (hits : FieldHits) (ps : List FieldPlace), (∀ p ∈ ps, V p) →
    (∀ p : FieldPlace, ps.countP p.sameStruct ≤ 2) → searchField.steps step step_steps fuel hits ps ≤
      ((W + ((E + 2) * (2 * S.length) + 5) * P + 4) * (2 * S.length) + 4) * fuel + 1 :=
  @Feijoa.Frontend.Surface.searchField_steps_le

end

-- The sizes of core and of the text, which the matcher works out, take linear time.
example : ∀ t : Feijoa.Frontend.Surface.ETm, Feijoa.Frontend.Surface.ETm.size.steps t + 1 ≤ 3 * t.size :=
  @Feijoa.Frontend.Surface.ETm.size_steps_le

example :
    ∀ e : Feijoa.Frontend.Surface.SurfaceExpr, Feijoa.Frontend.Surface.SurfaceExpr.size.steps e + 1 ≤ 4 * e.size :=
  @Feijoa.Frontend.Surface.SurfaceExpr.size_steps_le
#print axioms Feijoa.Frontend.Surface.Numbered.Ask.follow_steps_le
#print axioms Feijoa.Frontend.Surface.Numbered.letsAround_steps_le
#print axioms Feijoa.Frontend.Surface.Numbered.keeps_steps_le
#print axioms Feijoa.Frontend.Surface.Numbered.projNames_steps_le
#print axioms Feijoa.Frontend.Surface.Numbered.writes_steps_le
#print axioms Feijoa.Frontend.Surface.searchField_eq
#print axioms Feijoa.Frontend.Surface.searchField_steps_le
#print axioms Feijoa.Frontend.Surface.ETm.size_steps_le
#print axioms Feijoa.Frontend.Surface.SurfaceExpr.size_steps_le

-- ADR-40, issue #669: the kernel's other passes over a term, and the elaborator's. `fullSize` counts the nodes of a
-- term with those of its levels and faces. Comparing two levels takes at most quadratic time.
section
open Feijoa.Syntax Feijoa.Kernel

example : ∀ (u : Nat) (l : Lvl), Lvl.inScope.steps u l ≤ l.size :=
  @Feijoa.Syntax.Lvl.inScope_steps_le

example : ∀ {f : Nat → Lvl} {f_steps : Nat → Nat} {B : Nat} (_ : ∀ i, f_steps i ≤ B) (l : Lvl),
    Lvl.lmap.steps f f_steps l ≤ (B + 1) * l.size :=
  @Feijoa.Syntax.Lvl.lmap_steps_le

example : ∀ {f : DeclId → DeclId} {f_steps : DeclId → Nat} {B : Nat} (_ : ∀ c, f_steps c ≤ B) {d n : Nat} (A : Ty d n),
    Ty.cmap.steps f f_steps A + B ≤ (B + 1) * A.fullSize :=
  @Feijoa.Syntax.Ty.cmap_steps_le

example : ∀ {f : DeclId → DeclId} {f_steps : DeclId → Nat} {B : Nat} (_ : ∀ c, f_steps c ≤ B) {d n : Nat} (t : Tm d n),
    Tm.cmap.steps f f_steps t ≤ (B + 1) * t.fullSize :=
  @Feijoa.Syntax.Tm.cmap_steps_le

example : ∀ {f : Nat → Lvl} {f_steps : Nat → Nat} {B : Nat} (_ : ∀ i, f_steps i ≤ B) {d n : Nat} (A : Ty d n),
    Ty.lmap.steps f f_steps A + B + 1 ≤ (B + 2) * A.fullSize :=
  @Feijoa.Syntax.Ty.lmap_steps_le

example : ∀ {f : Nat → Lvl} {f_steps : Nat → Nat} {B : Nat} (_ : ∀ i, f_steps i ≤ B) {d n : Nat} (t : Tm d n),
    Tm.lmap.steps f f_steps t ≤ (B + 2) * t.fullSize :=
  @Feijoa.Syntax.Tm.lmap_steps_le

example : ∀ (u : Nat) {d n : Nat} (A : Ty d n), Ty.lvlScoped.steps u A + 1 ≤ 2 * A.fullSize :=
  @Feijoa.Syntax.Ty.lvlScoped_steps_le

example : ∀ (u : Nat) {d n : Nat} (t : Tm d n), Tm.lvlScoped.steps u t ≤ 2 * t.fullSize :=
  @Feijoa.Syntax.Tm.lvlScoped_steps_le

example : ∀ {d n : Nat} (A : Ty d n), tyDepth.steps A + 1 ≤ 2 * A.size :=
  @Feijoa.Kernel.tyDepth_steps_le

example : ∀ {d n : Nat} (t : Tm d n), tmDepth.steps t ≤ 2 * t.size :=
  @Feijoa.Kernel.tmDepth_steps_le

example : ∀ {d : Nat} {n : Nat} (Γ : Ctx d n), Ctx.dshiftFast.steps Γ ≤ Γ.weight + n + 1 :=
  @Feijoa.Syntax.Ctx.dshiftFast_steps_le

example : ∀ {d : Nat} (Φ : FaceCtx d), FaceCtx.dshiftFast.steps Φ ≤ 4 * FaceCtx.size Φ + 1 :=
  @Feijoa.Syntax.FaceCtx.dshiftFast_steps_le

example : ∀ {d n : Nat} (t : Tm d n) acc, peelApps.steps t acc ≤ t.size :=
  @Feijoa.Syntax.peelApps_steps_le

example : ∀ (a b : Lvl), Lvl.eqDec.steps a b ≤ 11 * ((a.size + b.size) * (a.size + b.size)) :=
  @Feijoa.Syntax.Lvl.eqDec_steps_le

example : ∀ as bs : List Lvl, Lvl.listEqDec.steps as bs ≤
    11 * ((Lvl.sizeList as + Lvl.sizeList bs) * (Lvl.sizeList as + Lvl.sizeList bs)) + 1 :=
  @Feijoa.Syntax.Lvl.listEqDec_steps_le

end

section
open Feijoa.Frontend.Surface

example : ∀ (t : ETm) c r, ETm.dsubst1.steps t c r + 1 ≤ 6 * t.weight :=
  @Feijoa.Frontend.Surface.ETm.dsubst1_steps_le

example : ∀ (t : ETm) c, ETm.countVar.steps t c + 1 ≤ 3 * t.size :=
  @Feijoa.Frontend.Surface.ETm.countVar_steps_le

example : ∀ (t : ETm) c i, ETm.abstractVar.steps t c i + 1 ≤ 3 * t.size :=
  @Feijoa.Frontend.Surface.ETm.abstractVar_steps_le

example : ∀ (t : ETm) i, ETm.occursMeta.steps t i + 1 ≤ 3 * t.size :=
  @Feijoa.Frontend.Surface.ETm.occursMeta_steps_le

example : ∀ (t : ETm), ETm.hasAnyMeta.steps t + 1 ≤ 3 * t.size :=
  @Feijoa.Frontend.Surface.ETm.hasAnyMeta_steps_le

end
#print axioms Feijoa.Syntax.Lvl.inScope_steps_le
#print axioms Feijoa.Syntax.Lvl.lmap_steps_le
#print axioms Feijoa.Syntax.Ty.cmap_steps_le
#print axioms Feijoa.Syntax.Tm.cmap_steps_le
#print axioms Feijoa.Syntax.Ty.lmap_steps_le
#print axioms Feijoa.Syntax.Tm.lmap_steps_le
#print axioms Feijoa.Syntax.Ty.lvlScoped_steps_le
#print axioms Feijoa.Syntax.Tm.lvlScoped_steps_le
#print axioms Feijoa.Kernel.tyDepth_steps_le
#print axioms Feijoa.Kernel.tmDepth_steps_le
#print axioms Feijoa.Syntax.Ctx.dshiftFast_steps_le
#print axioms Feijoa.Syntax.FaceCtx.dshiftFast_steps_le
#print axioms Feijoa.Syntax.peelApps_steps_le
#print axioms Feijoa.Syntax.Lvl.eqDec_steps_le
#print axioms Feijoa.Syntax.Lvl.listEqDec_steps_le
#print axioms Feijoa.Frontend.Surface.ETm.dsubst1_steps_le
#print axioms Feijoa.Frontend.Surface.ETm.countVar_steps_le
#print axioms Feijoa.Frontend.Surface.ETm.abstractVar_steps_le
#print axioms Feijoa.Frontend.Surface.ETm.occursMeta_steps_le
#print axioms Feijoa.Frontend.Surface.ETm.hasAnyMeta_steps_le

-- Issue #670: a definition that only names a type is seen through, by `linarith` in its goal and hypotheses, by
-- `rewrite` in its goal and by unification in the expected type. They say nothing about the rest of what either does.
section
open Feijoa.Frontend Feijoa.Frontend.Surface

example : ∀ {α β ε : Type} {step : α → Option α} {p : α → Except ε (Option β)} {r : β} {n : Nat} {t : α},
    firstUnfolded step p n t = .ok (some r) ↔
      ∃ k u, k ≤ n ∧ stepped step k t = some u ∧ p u = .ok (some r) ∧
        ∀ j v, j < k → stepped step j t = some v → p v = .ok none :=
  @Feijoa.Frontend.Surface.firstUnfolded_eq_ok_some_iff

example : ∀ {annotate : Bool} {globals : List GlobalInfo} {curMod : ModName} {impMods : List ModName} {b u : ETm}
    {g : GlobalInfo},
    headDef? globals curMod impMods b = some g → headDef? globals curMod impMods u = some g →
    ∀ {k n : Nat} {a : ETm}, k < n → stepped (unfoldHead? annotate globals curMod impMods) k a = some u →
      (∀ j v, j < k → stepped (unfoldHead? annotate globals curMod impMods) j a = some v →
        ∃ g', headDef? globals curMod impMods v = some g' ∧ declaredAfter g' g globals = true ∧
          (modNameEq g'.mod g.mod && nameEq g'.name g.name) = false) →
      alignHeads annotate globals curMod impMods n a b = some (u, b) :=
  @Feijoa.Frontend.Surface.alignHeads_left

example : ∀ {α β ε : Type} {step : α → Option α} {step_steps : α → Nat} {p : α → Except ε (Option β)}
    {p_steps : α → Nat} {B : Nat}, (∀ t, step_steps t ≤ B) → (∀ t, p_steps t ≤ B) →
      ∀ n t, firstUnfolded.steps step step_steps p p_steps n t ≤ (2 * B + 1) * (n + 1) :=
  @Feijoa.Frontend.Surface.firstUnfolded_steps_le

example : ∀ g1 g2 : GlobalInfo, ∀ gs, declaredAfter.steps g1 g2 gs ≤
    (g1.name.length + modNameSize g1.mod + 2 * (g2.name.length + modNameSize g2.mod) + 7) * gs.length + 1 :=
  @Feijoa.Frontend.Surface.declaredAfter_steps_le

example : ∀ {ρ : Name → Nat} {μ : Nat → Nat} {id : Nat} {l : ELvl}, (l.withoutMeta id).occursMeta id = false →
    let least := (l.withoutMeta id).value ρ μ
    l.value ρ (fun j => if j = id then least else μ j) = least ∧
      (∀ ν : Nat → Nat, (∀ j, j ≠ id → ν j = μ j) → ν id = l.value ρ ν → least ≤ ν id) :=
  @Feijoa.Frontend.Surface.ELvl.withoutMeta_least

example : ∀ (id : Nat) (l : ELvl), ELvl.withoutMeta.steps id l ≤ 2 * l.size :=
  @Feijoa.Frontend.Surface.ELvl.withoutMeta_steps_le

example : ∀ T : ETm, universesIn.steps T ≤ 3 * T.size :=
  @Feijoa.Frontend.Surface.universesIn_steps_le

end
#print axioms Feijoa.Frontend.Surface.firstUnfolded_eq_ok_some_iff
#print axioms Feijoa.Frontend.Surface.alignHeads_left
#print axioms Feijoa.Frontend.Surface.firstUnfolded_steps_le
#print axioms Feijoa.Frontend.Surface.declaredAfter_steps_le
#print axioms Feijoa.Frontend.Surface.ELvl.withoutMeta_least
#print axioms Feijoa.Frontend.Surface.ELvl.withoutMeta_steps_le
#print axioms Feijoa.Frontend.Surface.universesIn_steps_le

-- Issue #100: a successful `zonk` leaves no solved term metavariable in its result.
example :
    ∀ (fuel : Nat) (st : Feijoa.Frontend.Surface.ElabState) (t z : Feijoa.Frontend.Surface.ETm),
      Feijoa.Frontend.Surface.zonk fuel st t = .ok z →
      ∀ (id : Nat) (m : Feijoa.Frontend.Surface.MetaEntry) (sol : Feijoa.Frontend.Surface.ETm),
        Feijoa.Frontend.Surface.lookupMeta st id = some m → m.sol = some sol → z.occursMeta id = false :=
  Feijoa.Frontend.Surface.zonk_ok_zonked

-- Issue #100: `.letIn`'s tail keeps the β-redex or returns a term with no solved term metavariable.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.Surface.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.Surface.LocalEntry) (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (size : Nat) (A' eVal' body' bodyTy : Feijoa.Frontend.Surface.ETm)
      (expected? : Option Feijoa.Frontend.Surface.ETm) (bZ vZ : Feijoa.Frontend.Surface.ETm),
      Feijoa.Frontend.Surface.zonk fuel st2 body' = .ok bZ → Feijoa.Frontend.Surface.zonk fuel st2 eVal' = .ok vZ →
      (annotated = true → ∃ AZ, Feijoa.Frontend.Surface.zonk fuel st2 A' = .ok AZ) →
      (∃ nm, (Feijoa.Frontend.Surface.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal'
          body' bodyTy expected?).1 =
        .binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit nm A' bodyTy)) eVal') ∨
      ∀ (id : Nat) (m : Feijoa.Frontend.Surface.MetaEntry) (sol : Feijoa.Frontend.Surface.ETm),
        Feijoa.Frontend.Surface.lookupMeta st2 id = some m → m.sol = some sol →
        (Feijoa.Frontend.Surface.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body'
          bodyTy expected?).1.occursMeta id = false :=
  Feijoa.Frontend.Surface.finishLetIn_body_zonked

-- Issue #100: with no expected type, `.letIn`'s returned type has no solved term metavariable.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.Surface.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.Surface.LocalEntry) (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (size : Nat) (A' eVal' body' bodyTy : Feijoa.Frontend.Surface.ETm)
      (tZ vZ : Feijoa.Frontend.Surface.ETm),
      Feijoa.Frontend.Surface.zonk fuel st2 bodyTy = .ok tZ → Feijoa.Frontend.Surface.zonk fuel st2 eVal' = .ok vZ →
      ∀ (id : Nat) (m : Feijoa.Frontend.Surface.MetaEntry) (sol : Feijoa.Frontend.Surface.ETm),
        Feijoa.Frontend.Surface.lookupMeta st2 id = some m → m.sol = some sol →
        (Feijoa.Frontend.Surface.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body'
          bodyTy none).2.occursMeta id = false :=
  Feijoa.Frontend.Surface.finishLetIn_retTy_zonked

-- Issue #100: `.letIn`'s tail keeps the β-redex or adds one value copy per use in the zonked body.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.Surface.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.Surface.LocalEntry) (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (size : Nat) (A' eVal' body' bodyTy : Feijoa.Frontend.Surface.ETm)
      (expected? : Option Feijoa.Frontend.Surface.ETm) (bZ vZ AZ : Feijoa.Frontend.Surface.ETm),
      Feijoa.Frontend.Surface.zonk fuel st2 body' = .ok bZ → Feijoa.Frontend.Surface.zonk fuel st2 eVal' = .ok vZ →
      (annotated = true → Feijoa.Frontend.Surface.zonk fuel st2 A' = .ok AZ) →
      (∃ nm, (Feijoa.Frontend.Surface.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal'
          body' bodyTy expected?).1 =
        .binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit nm A' bodyTy)) eVal') ∨
      (Feijoa.Frontend.Surface.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body'
          bodyTy expected?).1.size ≤
        bZ.size + bZ.countVar 0 * (if annotated then vZ.size + AZ.size + 1 else vZ.size) :=
  Feijoa.Frontend.Surface.finishLetIn_size_le

-- Issue #98: single-pass `scanVarUsage` counts occurrences identically to `ETm.countVar`.
example :
    ∀ (whnfFuel : Nat) (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (st : Feijoa.Frontend.Surface.ElabState) (lctx : List Feijoa.Frontend.Surface.LocalEntry)
      (target : Nat) (t : Feijoa.Frontend.Surface.ETm) (exp? : Thunk (Option Feijoa.Frontend.Surface.ETm)),
      (Feijoa.Frontend.Surface.scanVarUsage whnfFuel globals st lctx target t exp?).count =
        t.countVar target :=
  Feijoa.Frontend.Surface.scanVarUsage_count_eq_countVar

-- Issue #660: a term that does not use the variable has no dependent use of it.
example :
    ∀ (whnfFuel : Nat) (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (st : Feijoa.Frontend.Surface.ElabState) (lctx : List Feijoa.Frontend.Surface.LocalEntry)
      (target : Nat) (t : Feijoa.Frontend.Surface.ETm) (exp? : Thunk (Option Feijoa.Frontend.Surface.ETm)),
      (Feijoa.Frontend.Surface.scanVarUsage whnfFuel globals st lctx target t exp?).count = 0 →
      (Feijoa.Frontend.Surface.scanVarUsage whnfFuel globals st lctx target t exp?).depUse = false :=
  Feijoa.Frontend.Surface.scanVarUsage_depUse_eq_false

-- Issue #98: on `zonk`-produced inputs (as passed by `elabSurfaceTerm`), `finishLetIn` leaves zero
-- solved term metavariables on BOTH the β-sharing branch and the zeta-expansion branch.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.Surface.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.Surface.LocalEntry) (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (size : Nat)
      (A0 v0 b0 t0 A' eVal' body' bodyTy : Feijoa.Frontend.Surface.ETm)
      (expected? : Option Feijoa.Frontend.Surface.ETm),
      Feijoa.Frontend.Surface.zonk fuel st2 A0 = .ok A' →
      Feijoa.Frontend.Surface.zonk fuel st2 v0 = .ok eVal' →
      Feijoa.Frontend.Surface.zonk fuel st2 b0 = .ok body' →
      Feijoa.Frontend.Surface.zonk fuel st2 t0 = .ok bodyTy →
      ∀ (id : Nat) (m : Feijoa.Frontend.Surface.MetaEntry) (sol : Feijoa.Frontend.Surface.ETm),
        Feijoa.Frontend.Surface.lookupMeta st2 id = some m → m.sol = some sol →
        (Feijoa.Frontend.Surface.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal'
          body' bodyTy expected?).1.occursMeta id = false :=
  Feijoa.Frontend.Surface.finishLetIn_zonked_all

-- Issue #711: the scan reads the type of a variable without the metavariables that are solved by now, if `zonk` ends
-- within its fuel on that type.
example :
    ∀ (fuel : Nat) (globals : List Feijoa.Frontend.Surface.GlobalInfo) (st : Feijoa.Frontend.Surface.ElabState)
      (lctx : List Feijoa.Frontend.Surface.LocalEntry) (target i : Nat)
      (exp? : Thunk (Option Feijoa.Frontend.Surface.ETm)) (A : Feijoa.Frontend.Surface.ETm),
      (∀ e, lctx[i]? = some e → ∃ Z, Feijoa.Frontend.Surface.zonk fuel st e.ty = .ok Z) →
      (Feijoa.Frontend.Surface.scanVarUsage fuel globals st lctx target (.lvar i) exp?).ty? = some A →
      ∀ (id : Nat) (m : Feijoa.Frontend.Surface.MetaEntry) (sol : Feijoa.Frontend.Surface.ETm),
        Feijoa.Frontend.Surface.lookupMeta st id = some m → m.sol = some sol → A.occursMeta id = false :=
  Feijoa.Frontend.Surface.scanVarUsage_var_ty_zonked

-- Issue #98: multi-use non-dependent `let` bindings take the β-sharing branch with strictly linear
-- output size `body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4`.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.Surface.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.Surface.LocalEntry) (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (size : Nat)
      (A' eVal' body' bodyTy : Feijoa.Frontend.Surface.ETm) (expected? : Option Feijoa.Frontend.Surface.ETm)
      (AZ bZ tZ : Feijoa.Frontend.Surface.ETm),
      Feijoa.Frontend.Surface.zonk fuel st2 A' = .ok AZ →
      Feijoa.Frontend.Surface.zonk fuel st2 body' = .ok bZ →
      Feijoa.Frontend.Surface.zonk fuel st2 bodyTy = .ok tZ →
      2 ≤ bZ.closeLets.countVar 0 →
      AZ.hasAnyMeta = false →
      tZ.hasAnyMeta = false →
      tZ.countVar 0 = 0 →
      st2.isOpenSince st1 bZ = false →
      (Feijoa.Frontend.Surface.scanVarUsage fuel globals st2 ({ name := x, ty := AZ, val? := none } :: lctx)
        0 bZ.closeLets (some tZ)).depUse = false →
      (match (Feijoa.Frontend.Surface.scanVarUsage fuel globals st2
        ({ name := x, ty := AZ, val? := none } :: lctx) 0 bZ.closeLets (some tZ)).ty? with
        | some tyS => tyS.countVar 0 == 0 | none => true) = true →
      (Feijoa.Frontend.Surface.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal'
        body' bodyTy expected?).1.size =
        body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4 :=
  Feijoa.Frontend.Surface.finishLetIn_shares_size_eq

-- Issue #721: a `let` is shared only if it would be with every kept `let` of its body replaced.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.Surface.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.Surface.LocalEntry) (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (size : Nat)
      (A' eVal' body' bodyTy : Feijoa.Frontend.Surface.ETm) (expected? : Option Feijoa.Frontend.Surface.ETm)
      (AZ vZ bZ tZ : Feijoa.Frontend.Surface.ETm),
      Feijoa.Frontend.Surface.zonk fuel st2 A' = .ok AZ →
      Feijoa.Frontend.Surface.zonk fuel st2 eVal' = .ok vZ →
      Feijoa.Frontend.Surface.zonk fuel st2 body' = .ok bZ →
      Feijoa.Frontend.Surface.zonk fuel st2 bodyTy = .ok tZ →
      Feijoa.Frontend.Surface.sharesLet fuel globals st2 lctx x AZ vZ tZ bZ.closeLets = false →
      (Feijoa.Frontend.Surface.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal'
        body' bodyTy expected?).1 =
        if bZ.hasAnyMeta then Feijoa.Frontend.Surface.openLet annotated x A' eVal' body' bodyTy
        else bZ.tsubst1 0 (if annotated then .binOp .ann vZ AZ else vZ) :=
  Feijoa.Frontend.Surface.finishLetIn_shares_closed

-- Issue #721: a `let` whose body has open metavariables is not substituted into their arguments.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.Surface.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.Surface.LocalEntry) (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (size : Nat)
      (A' eVal' body' bodyTy : Feijoa.Frontend.Surface.ETm) (expected? : Option Feijoa.Frontend.Surface.ETm)
      (bZ : Feijoa.Frontend.Surface.ETm),
      Feijoa.Frontend.Surface.zonk fuel st2 body' = .ok bZ →
      bZ.hasAnyMeta = true →
      (Feijoa.Frontend.Surface.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal'
        body' bodyTy expected?).1.size =
        body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4 :=
  Feijoa.Frontend.Surface.finishLetIn_open_size_eq

-- Substitution in the elaborator's terms, and closing the `let`s that were kept.
example : ∀ (t : Feijoa.Frontend.Surface.ETm) (c k : Nat),
    Feijoa.Frontend.Surface.ETm.tshift.steps t c k + 1 ≤ 3 * t.weight :=
  Feijoa.Frontend.Surface.ETm.tshift_steps_le

example : ∀ (t : Feijoa.Frontend.Surface.ETm) (c k : Nat),
    Feijoa.Frontend.Surface.ETm.dshift.steps t c k + 1 ≤ 4 * t.weight :=
  Feijoa.Frontend.Surface.ETm.dshift_steps_le

example : ∀ (t : Feijoa.Frontend.Surface.ETm) (c : Nat) (val : Feijoa.Frontend.Surface.ETm),
    Feijoa.Frontend.Surface.ETm.tsubst1.steps t c val + 1 ≤ t.weight * (11 * val.weight + 6) :=
  Feijoa.Frontend.Surface.ETm.tsubst1_steps_le

example : ∀ {M : Nat} (t : Feijoa.Frontend.Surface.ETm),
    (∀ u, Feijoa.Frontend.Surface.ETm.Within u t → u.closeLets.weight ≤ M) →
      Feijoa.Frontend.Surface.ETm.closeLets.steps t + 1 ≤ t.size * (M * (22 * M + 17) + 21) :=
  @Feijoa.Frontend.Surface.ETm.closeLets_steps_le

example :
    ∀ {k d m n : Nat} (σ : Feijoa.Syntax.DSub k d) (γ : Feijoa.Syntax.TSub d m n)
      (t : Feijoa.Syntax.Tm d n),
      (t.tsubst γ).dsubst σ = (t.dsubst σ).tsubst (Feijoa.Syntax.TSub.dsubst σ γ) :=
  @Feijoa.Syntax.Tm.tsubst_dsubst_comm

example :
    ∀ {d p m n : Nat} (δ : Feijoa.Syntax.TSub d p m) (γ : Feijoa.Syntax.TSub d m n)
      (t : Feijoa.Syntax.Tm d n),
      (t.tsubst γ).tsubst δ = t.tsubst (Feijoa.Syntax.TSub.comp δ γ) :=
  @Feijoa.Syntax.Tm.tsubst_comp

example :
    ∀ (a b : Feijoa.Syntax.Lvl),
      Feijoa.Syntax.Lvl.leDec a b = true ↔ Feijoa.Syntax.Lvl.Le a b :=
  @Feijoa.Syntax.Lvl.leDec_iff

example :
    ∀ (a b : Feijoa.Syntax.Lvl),
      Feijoa.Syntax.Lvl.eqDec a b = true ↔ Feijoa.Syntax.Lvl.Eqv a b :=
  @Feijoa.Syntax.Lvl.eqDec_iff

example :
    ∀ (a b : Feijoa.Syntax.Lvl),
      Feijoa.Syntax.Lvl.ltDec a b = true ↔ Feijoa.Syntax.Lvl.Lt a b :=
  @Feijoa.Syntax.Lvl.ltDec_iff

example :
    ∀ {a b : Feijoa.Syntax.Lvl}, ¬ Feijoa.Syntax.Lvl.Eqv a b →
      ∃ ρ : Nat → Nat, a.eval ρ ≠ b.eval ρ :=
  @Feijoa.Syntax.Lvl.exists_ne_of_not_eqv

#print axioms Feijoa.Syntax.Ty.dsubst_id
#print axioms Feijoa.Syntax.Ty.dsubst_comp
#print axioms Feijoa.Syntax.Tm.tsubst_id
#print axioms Feijoa.Syntax.Tm.tsubst_dsubst_comm
#print axioms Feijoa.Syntax.Tm.tsubst_comp
#print axioms Feijoa.Syntax.Ty.shiftDT_size_eq
#print axioms Feijoa.Syntax.Tm.shiftDT_size_eq
#print axioms Feijoa.Syntax.Ty.tsubstFastAt_pi
#print axioms Feijoa.Syntax.Ty.tsubstFastAt_sigma
#print axioms Feijoa.Syntax.Ty.tsubstFastAt_pathP
#print axioms Feijoa.Syntax.Ty.tsubstFastAt_quot
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_var
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_emptyRec
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_boolRec
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_natRec
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_sumRec
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_lam
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_plam
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_com
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_fhcom
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_cPi
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_cSigma
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_cPathP
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_listRec
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_s1Rec
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_coeHit
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_truncRec
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_idRec
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_quotRec
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_cQuot
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_pushoutRec
#print axioms Feijoa.Syntax.FastTSub.applyVar_single
#print axioms Feijoa.Syntax.FastTSub.applyVar_pair2
#print axioms Feijoa.Syntax.FastTSub.applyVar_pair3
#print axioms Feijoa.Syntax.FastTSub.applyVar_replace0
#print axioms Feijoa.Syntax.FastTSub.applyVar_head
#print axioms Feijoa.Syntax.FastTSub.applyVar_spine
#print axioms Feijoa.Syntax.shiftTerm_zero_zero
#print axioms Feijoa.Syntax.shiftTerm_zero_succ
#print axioms Feijoa.Syntax.shiftTerm_succ
#print axioms Feijoa.Syntax.Cof.dshiftAt_call
#print axioms Feijoa.Syntax.Cof.dshiftAt_ceq
#print axioms Feijoa.Syntax.Cof.dshiftAt_cor
#print axioms Feijoa.Syntax.Cof.dshiftAt_cand
#print axioms Feijoa.Syntax.Ty.shiftDT_empty
#print axioms Feijoa.Syntax.Ty.shiftDT_unit
#print axioms Feijoa.Syntax.Ty.shiftDT_bool
#print axioms Feijoa.Syntax.Ty.shiftDT_nat
#print axioms Feijoa.Syntax.Ty.shiftDT_sum
#print axioms Feijoa.Syntax.Ty.shiftDT_pi
#print axioms Feijoa.Syntax.Ty.shiftDT_sigma
#print axioms Feijoa.Syntax.Ty.shiftDT_pathP
#print axioms Feijoa.Syntax.Ty.shiftDT_u
#print axioms Feijoa.Syntax.Ty.shiftDT_el
#print axioms Feijoa.Syntax.Ty.shiftDT_glue
#print axioms Feijoa.Syntax.Ty.shiftDT_list
#print axioms Feijoa.Syntax.Ty.shiftDT_s1
#print axioms Feijoa.Syntax.Ty.shiftDT_trunc
#print axioms Feijoa.Syntax.Ty.shiftDT_id
#print axioms Feijoa.Syntax.Ty.shiftDT_quot
#print axioms Feijoa.Syntax.Ty.shiftDT_pushout
#print axioms Feijoa.Syntax.Tm.shiftDT_var
#print axioms Feijoa.Syntax.Tm.shiftDT_const
#print axioms Feijoa.Syntax.Tm.shiftDT_emptyRec
#print axioms Feijoa.Syntax.Tm.shiftDT_tt
#print axioms Feijoa.Syntax.Tm.shiftDT_true
#print axioms Feijoa.Syntax.Tm.shiftDT_false
#print axioms Feijoa.Syntax.Tm.shiftDT_boolRec
#print axioms Feijoa.Syntax.Tm.shiftDT_zero
#print axioms Feijoa.Syntax.Tm.shiftDT_natLit
#print axioms Feijoa.Syntax.Tm.shiftDT_succ
#print axioms Feijoa.Syntax.Tm.shiftDT_natRec
#print axioms Feijoa.Syntax.Tm.shiftDT_inl
#print axioms Feijoa.Syntax.Tm.shiftDT_inr
#print axioms Feijoa.Syntax.Tm.shiftDT_sumRec
#print axioms Feijoa.Syntax.Tm.shiftDT_lam
#print axioms Feijoa.Syntax.Tm.shiftDT_app
#print axioms Feijoa.Syntax.Tm.shiftDT_pair
#print axioms Feijoa.Syntax.Tm.shiftDT_fst
#print axioms Feijoa.Syntax.Tm.shiftDT_snd
#print axioms Feijoa.Syntax.Tm.shiftDT_plam
#print axioms Feijoa.Syntax.Tm.shiftDT_papp
#print axioms Feijoa.Syntax.Tm.shiftDT_abort
#print axioms Feijoa.Syntax.Tm.shiftDT_split
#print axioms Feijoa.Syntax.Tm.shiftDT_com
#print axioms Feijoa.Syntax.Tm.shiftDT_fhcom
#print axioms Feijoa.Syntax.Tm.shiftDT_ann
#print axioms Feijoa.Syntax.Tm.shiftDT_cEmpty
#print axioms Feijoa.Syntax.Tm.shiftDT_cUnit
#print axioms Feijoa.Syntax.Tm.shiftDT_cBool
#print axioms Feijoa.Syntax.Tm.shiftDT_cNat
#print axioms Feijoa.Syntax.Tm.shiftDT_cU
#print axioms Feijoa.Syntax.Tm.shiftDT_cSum
#print axioms Feijoa.Syntax.Tm.shiftDT_cPi
#print axioms Feijoa.Syntax.Tm.shiftDT_cSigma
#print axioms Feijoa.Syntax.Tm.shiftDT_cPathP
#print axioms Feijoa.Syntax.Tm.shiftDT_cGlue
#print axioms Feijoa.Syntax.Tm.shiftDT_lift
#print axioms Feijoa.Syntax.Tm.shiftDT_glueTm
#print axioms Feijoa.Syntax.Tm.shiftDT_unglue
#print axioms Feijoa.Syntax.Tm.shiftDT_nil
#print axioms Feijoa.Syntax.Tm.shiftDT_cons
#print axioms Feijoa.Syntax.Tm.shiftDT_listRec
#print axioms Feijoa.Syntax.Tm.shiftDT_cList
#print axioms Feijoa.Syntax.Tm.shiftDT_base
#print axioms Feijoa.Syntax.Tm.shiftDT_loop
#print axioms Feijoa.Syntax.Tm.shiftDT_s1Rec
#print axioms Feijoa.Syntax.Tm.shiftDT_cS1
#print axioms Feijoa.Syntax.Tm.shiftDT_coeHit
#print axioms Feijoa.Syntax.Tm.shiftDT_inTrunc
#print axioms Feijoa.Syntax.Tm.shiftDT_squash
#print axioms Feijoa.Syntax.Tm.shiftDT_truncRec
#print axioms Feijoa.Syntax.Tm.shiftDT_cTrunc
#print axioms Feijoa.Syntax.Tm.shiftDT_idIn
#print axioms Feijoa.Syntax.Tm.shiftDT_idRec
#print axioms Feijoa.Syntax.Tm.shiftDT_cId
#print axioms Feijoa.Syntax.Tm.shiftDT_quotIn
#print axioms Feijoa.Syntax.Tm.shiftDT_quotEq
#print axioms Feijoa.Syntax.Tm.shiftDT_quotTrunc
#print axioms Feijoa.Syntax.Tm.shiftDT_quotRec
#print axioms Feijoa.Syntax.Tm.shiftDT_cQuot
#print axioms Feijoa.Syntax.Tm.shiftDT_inlP
#print axioms Feijoa.Syntax.Tm.shiftDT_inrP
#print axioms Feijoa.Syntax.Tm.shiftDT_glueP
#print axioms Feijoa.Syntax.Tm.shiftDT_pushoutRec
#print axioms Feijoa.Syntax.Tm.shiftDT_cPushout
#print axioms Feijoa.Kernel.dshift_tyDown0
#print axioms Feijoa.Syntax.Cof.beqFast_eq
#print axioms Feijoa.Syntax.Ty.beqFast_eq
#print axioms Feijoa.Syntax.Tm.beqFast_eq
#print axioms Feijoa.Syntax.Ty.tsubstFast_size_le
#print axioms Feijoa.Syntax.Tm.tsubstFast_size_le
#print axioms Feijoa.Syntax.Ty.shiftDT_steps_le
#print axioms Feijoa.Syntax.Tm.shiftDT_steps_le
#print axioms Feijoa.Syntax.FastTSub.applyVar_steps_le
#print axioms Feijoa.Syntax.Ty.tsubstFastAt_steps_le
#print axioms Feijoa.Syntax.Tm.tsubstFastAt_steps_le
#print axioms Feijoa.Frontend.Trie.get_steps_le
#print axioms Feijoa.Frontend.Trie.insert_steps_le
#print axioms Feijoa.Frontend.Trie.ofList_steps_le
#print axioms Feijoa.Frontend.takeDigits_steps_le
#print axioms Feijoa.Frontend.takeNatChars_eq
#print axioms Feijoa.Frontend.globalNames_steps_le
#print axioms Feijoa.Syntax.Ty.dsubstFastAt_steps_le
#print axioms Feijoa.Syntax.Tm.dsubstFastAt_steps_le
#print axioms Feijoa.Syntax.Cof.dshiftAt_steps_le
#print axioms Feijoa.Syntax.Cof.dsubstFastAt_steps_le
#print axioms Feijoa.Syntax.Ty.used_steps_le
#print axioms Feijoa.Syntax.Tm.used_steps_le
#print axioms Feijoa.Kernel.cofNf_cofCases
#print axioms Feijoa.Kernel.cofCases_steps_le
#print axioms Feijoa.Kernel.Shared.Env.get_steps_le
#print axioms Feijoa.Kernel.Shared.Tree.find_steps_le
#print axioms Feijoa.Kernel.Shared.Tree.insert_steps_le
#print axioms Feijoa.Syntax.Ty.fold_steps_le
#print axioms Feijoa.Syntax.Tm.fold_steps_le
#print axioms Feijoa.Syntax.Ty.renumber_steps_le
#print axioms Feijoa.Syntax.Tm.renumber_steps_le
#print axioms Feijoa.Syntax.Tm.shape_steps_le
#print axioms Feijoa.Syntax.Tm.waits_steps_le
#print axioms Feijoa.Syntax.Tm.callee?_steps_le
#print axioms Feijoa.Syntax.Tm.args_steps_le
#print axioms Feijoa.Extract.placeIn_steps_le
#print axioms Feijoa.Extract.FailedTerms.add_steps_le
#print axioms Feijoa.Extract.FailedTerms.find?_steps_le
#print axioms Feijoa.Syntax.Ctx.lookupFastAux_steps_le
#print axioms Feijoa.Extract.usedFrom_steps_le
#print axioms Feijoa.Syntax.Tm.room_le
#print axioms Feijoa.Syntax.Tm.beqFast_steps_le
#print axioms Feijoa.Extract.Failed.why?_steps_le
#print axioms Feijoa.Extract.Failed.add_steps_le
#print axioms Feijoa.Extract.lowerTm_asked_le
#print axioms Feijoa.Extract.isVarHeaded_steps_le
#print axioms Feijoa.Extract.isRecHeaded_steps_le
#print axioms Feijoa.Extract.proofForm_steps_le
#print axioms Feijoa.Extract.isProofCode_steps_le
#print axioms Feijoa.Extract.isShaped_steps_le
#print axioms Feijoa.Extract.isTypeVar_steps_le
#print axioms Feijoa.Extract.isFixedLine_steps_le
#print axioms Feijoa.Extract.finIndex?_steps_le
#print axioms Feijoa.Extract.isNormTy_steps_le
#print axioms Feijoa.Extract.holdsType_steps_le
#print axioms Feijoa.Extract.EShape.hasProof_steps_le
#print axioms Feijoa.Extract.EShape.agrees_steps_le
#print axioms Feijoa.Extract.EShape.hasFin_steps_le
#print axioms Feijoa.Extract.EShape.hasErased_steps_le
#print axioms Feijoa.Extract.EShape.hasErasedInput_steps_le
#print axioms Feijoa.Extract.dflt_steps_le
#print axioms Feijoa.Extract.EShape.recast_steps_le
#print axioms Feijoa.Extract.IRTy.counted_steps_le
#print axioms Feijoa.Extract.EnvC.get_steps_le
#print axioms Feijoa.Extract.natPowLoopC_steps_le
#print axioms Feijoa.Extract.natFoldLoopC_steps_le
#print axioms Feijoa.Extract.listFoldLoopC_steps_le
#print axioms Feijoa.Extract.DataTy.toCounted_steps_le
#print axioms Feijoa.Extract.DataTy.ofCounted_steps_le
#print axioms Feijoa.Extract.IRExpr.flat_steps_le
#print axioms Feijoa.Extract.ExtractedProg.stepTerm_steps_le
#print axioms Feijoa.Extract.ExtractedProg.checkSteps_work
#print axioms Feijoa.Extract.ExtractedProg.showSteps_steps_le
#print axioms Feijoa.Extract.Failed.Holds.why?_iff
#print axioms Feijoa.Extract.Failed.Holds.add
#print axioms Feijoa.Frontend.Surface.zonk_ok_zonked
#print axioms Feijoa.Frontend.Surface.finishLetIn_body_zonked
#print axioms Feijoa.Frontend.Surface.finishLetIn_retTy_zonked
#print axioms Feijoa.Frontend.Surface.finishLetIn_size_le
#print axioms Feijoa.Frontend.Surface.scanVarUsage_count_eq_countVar
#print axioms Feijoa.Frontend.Surface.scanVarUsage_depUse_eq_false
#print axioms Feijoa.Frontend.Surface.scanVarUsage_var_ty_zonked
#print axioms Feijoa.Frontend.Surface.finishLetIn_zonked_all
#print axioms Feijoa.Frontend.Surface.finishLetIn_shares_size_eq
#print axioms Feijoa.Frontend.Surface.finishLetIn_shares_closed
#print axioms Feijoa.Frontend.Surface.finishLetIn_open_size_eq
#print axioms Feijoa.Frontend.Surface.ETm.tshift_steps_le
#print axioms Feijoa.Frontend.Surface.ETm.dshift_steps_le
#print axioms Feijoa.Frontend.Surface.ETm.tsubst1_steps_le
#print axioms Feijoa.Frontend.Surface.ETm.closeLets_steps_le
#print axioms Feijoa.Syntax.Lvl.leDec_iff
#print axioms Feijoa.Syntax.Lvl.eqDec_iff
#print axioms Feijoa.Syntax.Lvl.ltDec_iff
#print axioms Feijoa.Syntax.Lvl.exists_ne_of_not_eqv

/-! ### Issue #125: the HIT & cubical reducts off `Fin.cases`

The kernel (`Whnf`, `Conv`) builds every `com`/`coe`/`quot`/HIT reduct and eliminator premise type through `Feijoa.Syntax.FastSubst.Reducts`. Each zero-closure twin equals
the declarative reduct of `Feijoa.Syntax.Subst`, which stays the specification. -/

section
open Feijoa.Syntax

example :
    ∀ {d : Nat} (r : Dim d), r.dshiftFast = r.dshift :=
  @Feijoa.Syntax.Dim.dshiftFast_eq

example :
    ∀ {d : Nat} (a : Cof d), a.dshiftFast = a.dshift :=
  @Feijoa.Syntax.Cof.dshiftFast_eq

example :
    ∀ {d : Nat} (a : Cof (d + 1)) (r : Dim d), a.dsubst1Fast r = Cof.dsubst1 r a :=
  @Feijoa.Syntax.Cof.dsubst1Fast_eq

example :
    ∀ {d : Nat} (Φ : FaceCtx d), Φ.dshiftFast = Φ.dshift :=
  @Feijoa.Syntax.FaceCtx.dshiftFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n), A.dwk1Fast = A.dsubst DSub.wk1 :=
  @Feijoa.Syntax.Ty.dwk1Fast_eq

example :
    ∀ {d n : Nat} (t : Tm (d + 1) n), t.dwk1Fast = t.dsubst DSub.wk1 :=
  @Feijoa.Syntax.Tm.dwk1Fast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 2) n), A.dswap01Fast = A.dsubst DSub.swap01 :=
  @Feijoa.Syntax.Ty.dswap01Fast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      Tm.hcomFast A r r' φ t b = Tm.hcom A r r' φ t b :=
  @Feijoa.Syntax.Tm.hcomFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comPiReductFast A B r r' φ t b = comPiReduct A B r r' φ t b :=
  @Feijoa.Syntax.comPiReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comSigmaReductFast A B r r' φ t b = comSigmaReduct A B r r' φ t b :=
  @Feijoa.Syntax.comSigmaReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comPathPReductFast A a0 a1 r r' φ t b = comPathPReduct A a0 a1 r r' φ t b :=
  @Feijoa.Syntax.comPathPReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      fhcomFillFast A r φ t b = fhcomFill A r φ t b :=
  @Feijoa.Syntax.fhcomFillFast_eq

example :
    ∀ {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      s1RecFhcomReductFast C b l r r' φ t a = s1RecFhcomReduct C b l r r' φ t a :=
  @Feijoa.Syntax.s1RecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)),
      truncSqTyFast A C = truncSqTy A C :=
  @Feijoa.Syntax.truncSqTyFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      truncRecFhcomReductFast A C f sq r r' φ t a = truncRecFhcomReduct A C f sq r r' φ t a :=
  @Feijoa.Syntax.truncRecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
      comTruncReductFast A r r' φ u b = comTruncReduct A r r' φ u b :=
  @Feijoa.Syntax.comTruncReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
      coeTruncFhcomReductFast A r r' s s' ψ v c = coeTruncFhcomReduct A r r' s s' ψ v c :=
  @Feijoa.Syntax.coeTruncFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
      comIdReductFast A a0 a1 r r' φ u b = comIdReduct A a0 a1 r r' φ u b :=
  @Feijoa.Syntax.comIdReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n),
      coeIdIdInReductFast A a0 a1 r r' φ p = coeIdIdInReduct A a0 a1 r r' φ p :=
  @Feijoa.Syntax.coeIdIdInReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
      coeIdFhcomReductFast A a0 a1 r r' s s' ψ v c = coeIdFhcomReduct A a0 a1 r r' s s' ψ v c :=
  @Feijoa.Syntax.coeIdFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n),
      idRecIdInReductFast A a0 C dTerm φ p = idRecIdInReduct A a0 C dTerm φ p :=
  @Feijoa.Syntax.idRecIdInReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      idRecFhcomReductFast A a0 a1 C dTerm r r' φ t a = idRecFhcomReduct A a0 a1 C dTerm r r' φ t a :=
  @Feijoa.Syntax.idRecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (a : Tm d n),
      Tm.reflIdFast a = Tm.reflId a :=
  @Feijoa.Syntax.Tm.reflIdFast_eq

example :
    ∀ {d n : Nat} (A B : Ty d n) (fn b : Tm d n),
      hfiberFast A B fn b = hfiber A B fn b :=
  @Feijoa.Syntax.hfiberFast_eq

example :
    ∀ {d n : Nat} (C : Ty d n),
      isContrFast C = isContr C :=
  @Feijoa.Syntax.isContrFast_eq

example :
    ∀ {d n : Nat} (A B : Ty d n) (fn : Tm d n),
      isEquivTyFast A B fn = isEquivTy A B fn :=
  @Feijoa.Syntax.isEquivTyFast_eq

example :
    ∀ {d n : Nat} (A B : Ty d n),
      equivTyFast A B = equivTy A B :=
  @Feijoa.Syntax.equivTyFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n),
      idEquivFast A = idEquiv A :=
  @Feijoa.Syntax.idEquivFast_eq

example :
    ∀ {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n),
      glueToFiberFast α f B g = glueToFiber α f B g :=
  @Feijoa.Syntax.glueToFiberFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n),
      contrExtendFast A contr β x = contrExtend A contr β x :=
  @Feijoa.Syntax.contrExtendFast_eq

example :
    ∀ {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n) (h b : Tm d n) (β : Cof d) (g : Tm d n),
      wglueFast α T f B h b β g = wglue α T f B h b β g :=
  @Feijoa.Syntax.wglueFast_eq

example :
    ∀ {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      icomGlueFast α T f B r r' c t b = icomGlue α T f B r r' c t b :=
  @Feijoa.Syntax.icomGlueFast_eq

example :
    ∀ {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comGlueReductFast α T f B r r' c t b = comGlueReduct α T f B r r' c t b :=
  @Feijoa.Syntax.comGlueReductFast_eq

example :
    ∀ {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comUReductFast r r' α t b = comUReduct r r' α t b :=
  @Feijoa.Syntax.comUReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)),
      quotEqTyFast A R C f = quotEqTy A R C f :=
  @Feijoa.Syntax.quotEqTyFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)),
      quotSetTyFast A R C = quotSetTy A R C :=
  @Feijoa.Syntax.quotSetTyFast_eq

example :
    ∀ {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d),
      quotRecTruncReductFast C f eq tr x y p q r s = quotRecTruncReduct C f eq tr x y p q r s :=
  @Feijoa.Syntax.quotRecTruncReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      quotRecFhcomReductFast A R C f eq tr r r' φ t a = quotRecFhcomReduct A R C f eq tr r r' φ t a :=
  @Feijoa.Syntax.quotRecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n),
      coeQuotEqRLineFast A R r a0 a1 = coeQuotEqRLine A R r a0 a1 :=
  @Feijoa.Syntax.coeQuotEqRLineFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d),
      coeQuotEqReductFast A R r r' a0 a1 rel s = coeQuotEqReduct A R r r' a0 a1 rel s :=
  @Feijoa.Syntax.coeQuotEqReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d),
      coeQuotTruncReductFast A R t0 t1 x y p q r s = coeQuotTruncReduct A R t0 t1 x y p q r s :=
  @Feijoa.Syntax.coeQuotTruncReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
      comQuotReductFast A R r r' φ u b = comQuotReduct A R r r' φ u b :=
  @Feijoa.Syntax.comQuotReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
      coeQuotFhcomReductFast A R r r' s s' ψ v c = coeQuotFhcomReduct A R r r' s s' ψ v c :=
  @Feijoa.Syntax.coeQuotFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      pushoutRecFhcomReductFast A B C f g M fl fr fg r r' φ t a = pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a :=
  @Feijoa.Syntax.pushoutRecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d),
      coePushoutGlueReductFast A B C f g r r' c s = coePushoutGlueReduct A B C f g r r' c s :=
  @Feijoa.Syntax.coePushoutGlueReductFast_eq

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
      comPushoutReductFast A B C f g r r' φ u b = comPushoutReduct A B C f g r r' φ u b :=
  @Feijoa.Syntax.comPushoutReductFast_eq

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
      coePushoutFhcomReductFast A B C f g r r' s s' ψ v c = coePushoutFhcomReduct A B C f g r r' s s' ψ v c :=
  @Feijoa.Syntax.coePushoutFhcomReductFast_eq

example :
    ∀ (φ : Cof 0), Feijoa.Extract.extCofEval0 φ = Feijoa.Extract.extCofSatBool DSub.id φ :=
  @Feijoa.Extract.extCofEval0_eq

example :
    ∀ {d : Nat} (a : Cof d), Feijoa.Extract.extCofSatIdBool a = Feijoa.Extract.extCofSatBool DSub.id a :=
  @Feijoa.Extract.extCofSatIdBool_eq

example :
    ∀ {d : Nat} (k : Nat) (r : Feijoa.Syntax.Dim (d + k)),
      Feijoa.Kernel.dimDownAt k (r.subst (Feijoa.Kernel.shiftAt k)) = some r :=
  @Feijoa.Kernel.dimDownAt_shiftAt

example :
    ∀ {d : Nat} (k : Nat) (r : Feijoa.Syntax.Dim (d + k + 1)) (r' : Feijoa.Syntax.Dim (d + k)),
      Feijoa.Kernel.dimDownAt k r = some r' ↔ r'.subst (Feijoa.Kernel.shiftAt k) = r :=
  @Feijoa.Kernel.dimDownAt_eq_some_iff

end

#print axioms Feijoa.Syntax.Dim.dshiftFast_eq
#print axioms Feijoa.Syntax.Cof.dshiftFast_eq
#print axioms Feijoa.Syntax.Cof.dsubst1Fast_eq
#print axioms Feijoa.Syntax.FaceCtx.dshiftFast_eq
#print axioms Feijoa.Syntax.Ty.dwk1Fast_eq
#print axioms Feijoa.Syntax.Tm.dwk1Fast_eq
#print axioms Feijoa.Syntax.Ty.dswap01Fast_eq
#print axioms Feijoa.Syntax.Tm.hcomFast_eq
#print axioms Feijoa.Syntax.comPiReductFast_eq
#print axioms Feijoa.Syntax.comSigmaReductFast_eq
#print axioms Feijoa.Syntax.comPathPReductFast_eq
#print axioms Feijoa.Syntax.fhcomFillFast_eq
#print axioms Feijoa.Syntax.s1RecFhcomReductFast_eq
#print axioms Feijoa.Syntax.truncSqTyFast_eq
#print axioms Feijoa.Syntax.truncRecFhcomReductFast_eq
#print axioms Feijoa.Syntax.comTruncReductFast_eq
#print axioms Feijoa.Syntax.coeTruncFhcomReductFast_eq
#print axioms Feijoa.Syntax.comIdReductFast_eq
#print axioms Feijoa.Syntax.coeIdIdInReductFast_eq
#print axioms Feijoa.Syntax.coeIdFhcomReductFast_eq
#print axioms Feijoa.Syntax.idRecIdInReductFast_eq
#print axioms Feijoa.Syntax.idRecFhcomReductFast_eq
#print axioms Feijoa.Syntax.Tm.reflIdFast_eq
#print axioms Feijoa.Syntax.hfiberFast_eq
#print axioms Feijoa.Syntax.isContrFast_eq
#print axioms Feijoa.Syntax.isEquivTyFast_eq
#print axioms Feijoa.Syntax.equivTyFast_eq
#print axioms Feijoa.Syntax.idEquivFast_eq
#print axioms Feijoa.Syntax.glueToFiberFast_eq
#print axioms Feijoa.Syntax.contrExtendFast_eq
#print axioms Feijoa.Syntax.wglueFast_eq
#print axioms Feijoa.Syntax.icomGlueFast_eq
#print axioms Feijoa.Syntax.comGlueReductFast_eq
#print axioms Feijoa.Syntax.comUReductFast_eq
#print axioms Feijoa.Syntax.quotEqTyFast_eq
#print axioms Feijoa.Syntax.quotSetTyFast_eq
#print axioms Feijoa.Syntax.quotRecTruncReductFast_eq
#print axioms Feijoa.Syntax.quotRecFhcomReductFast_eq
#print axioms Feijoa.Syntax.coeQuotEqRLineFast_eq
#print axioms Feijoa.Syntax.coeQuotEqReductFast_eq
#print axioms Feijoa.Syntax.coeQuotTruncReductFast_eq
#print axioms Feijoa.Syntax.comQuotReductFast_eq
#print axioms Feijoa.Syntax.coeQuotFhcomReductFast_eq
#print axioms Feijoa.Syntax.pushoutRecFhcomReductFast_eq
#print axioms Feijoa.Syntax.coePushoutGlueReductFast_eq
#print axioms Feijoa.Syntax.comPushoutReductFast_eq
#print axioms Feijoa.Syntax.coePushoutFhcomReductFast_eq
#print axioms Feijoa.Kernel.dimDownAt_shiftAt
#print axioms Feijoa.Kernel.dimDownAt_eq_some_iff
#print axioms Feijoa.Extract.extCofEval0_eq
#print axioms Feijoa.Extract.extCofSatIdBool_eq

/-! ## Fragment `F1`/`F2` — Layer 2: Declarative Rules & Structural Stability -/

example :
    ∀ {S S' : Feijoa.Syntax.Sig} (_ : Feijoa.Rules.SigPrefix S S')
      {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
      {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Φ Γ t A → Feijoa.Rules.HasType S' Φ Γ t A :=
  @Feijoa.Rules.HasType.sigWeaken

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Φ Γ t A →
      ∀ {k : Nat} (σ : Feijoa.Syntax.DSub k d),
        Feijoa.Rules.HasType S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (A.dsubst σ) :=
  @Feijoa.Rules.HasType.dsubst

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Φ Γ t A →
      ∀ {m : Nat} {Δ : Feijoa.Syntax.Ctx d m} {ρ : Feijoa.Syntax.TRen m n},
        Feijoa.Rules.CtxWf S Φ Δ → Feijoa.Rules.RenValid Δ Γ ρ →
        Feijoa.Rules.HasType S Φ Δ (t.tren ρ) (A.tren ρ) :=
  @Feijoa.Rules.HasType.tren

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Φ Γ t A →
      ∀ {m : Nat} {Δ : Feijoa.Syntax.Ctx d m} {γ : Feijoa.Syntax.TSub d m n},
        Feijoa.Rules.CtxWf S Φ Δ → Feijoa.Rules.SubValid S Φ Δ Γ γ →
        Feijoa.Rules.HasType S Φ Δ (t.tsubst γ) (A.tsubst γ) :=
  @Feijoa.Rules.HasType.tsubst

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n}
      (ls : List Feijoa.Syntax.Lvl),
      Feijoa.Rules.HasType S Φ Γ t A →
      Feijoa.Rules.HasType S Φ (Γ.lsubst ls) (t.lsubst ls) (A.lsubst ls) :=
  @Feijoa.Rules.HasType.lsubst

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.HasType S Φ Γ t A → Feijoa.Rules.TyWf S Φ Γ A :=
  @Feijoa.Rules.HasType.tyWf

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {A B : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.TyEq S Φ Γ A B →
        Feijoa.Rules.TyWf S Φ Γ A ∧ Feijoa.Rules.TyWf S Φ Γ B :=
  @Feijoa.Rules.TyEq.tyWfs

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {t u : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.TmEq S Φ Γ t u A →
        Feijoa.Rules.HasType S Φ Γ t A ∧ Feijoa.Rules.HasType S Φ Γ u A ∧ Feijoa.Rules.TyWf S Φ Γ A :=
  @Feijoa.Rules.TmEq.presup

#print axioms Feijoa.Rules.HasType.sigWeaken
#print axioms Feijoa.Rules.HasType.dsubst
#print axioms Feijoa.Rules.HasType.tren
#print axioms Feijoa.Rules.HasType.tsubst
#print axioms Feijoa.Rules.HasType.lsubst
#print axioms Feijoa.Rules.HasType.tyWf
#print axioms Feijoa.Rules.TyEq.tyWfs
#print axioms Feijoa.Rules.TmEq.presup

/-! ## Fragment `F1`/`F2`/`F3` — Layer 3: Verified Fuel-Bounded Kernel -/

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
        {Γ : Feijoa.Syntax.Ctx d n} {A A' : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.TyWf S Φ Γ A →
        Feijoa.Kernel.whnfTy fuel S Φ Γ A = .ok A' →
        Feijoa.Rules.TyEq S Φ Γ A A' ∧ Feijoa.Rules.TyWf S Φ Γ A' :=
  @Feijoa.Kernel.whnfTy_sound

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) (unfoldConst : Bool) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
        {Γ : Feijoa.Syntax.Ctx d n} {t t' : Feijoa.Syntax.Tm d n} {T : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.HasType S Φ Γ t T →
        Feijoa.Kernel.whnfTm fuel unfoldConst S Φ Γ t = .ok t' →
        Feijoa.Rules.TmEq S Φ Γ t t' T ∧ Feijoa.Rules.HasType S Φ Γ t' T :=
  @Feijoa.Kernel.whnfTm_sound

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {A B : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.TyWf S Φ Γ A → Feijoa.Rules.TyWf S Φ Γ B →
        Feijoa.Kernel.convTy fuel S Φ Γ A B = .ok true →
        Feijoa.Rules.TyEq S Φ Γ A B :=
  @Feijoa.Kernel.convTy_sound

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {t u : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.HasType S Φ Γ t A → Feijoa.Rules.HasType S Φ Γ u A →
        Feijoa.Kernel.convTm fuel S Φ Γ t u A = .ok true →
        Feijoa.Rules.TmEq S Φ Γ t u A :=
  @Feijoa.Kernel.convTm_sound

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n},
        Feijoa.Rules.CtxWf S Φ Γ →
        ∀ (A : Feijoa.Syntax.Ty d n),
          Feijoa.Kernel.checkTyWf fuel S Φ Γ A = .ok () → Feijoa.Rules.TyWf S Φ Γ A :=
  @Feijoa.Kernel.checkTyWf_sound

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n},
        Feijoa.Rules.CtxWf S Φ Γ →
        ∀ {t : Feijoa.Syntax.Tm d n} {T : Feijoa.Syntax.Ty d n},
          Feijoa.Kernel.inferType fuel S Φ Γ t = .ok T → Feijoa.Rules.HasType S Φ Γ t T :=
  @Feijoa.Kernel.inferType_sound

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n},
        Feijoa.Rules.CtxWf S Φ Γ →
        ∀ {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
          Feijoa.Rules.TyWf S Φ Γ A →
          Feijoa.Kernel.checkType fuel S Φ Γ t A = .ok () → Feijoa.Rules.HasType S Φ Γ t A :=
  @Feijoa.Kernel.checkType_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) (d : Feijoa.Syntax.Decl),
        Feijoa.Kernel.checkDecl fuel S d = .ok () →
        Feijoa.Rules.SigWf (S.snoc d) :=
  @Feijoa.Kernel.checkDecl_sound

example :
    ∀ (fuel : Nat) {S : Feijoa.Syntax.Sig},
      Feijoa.Kernel.checkSig fuel S = .ok () → Feijoa.Rules.SigWf S :=
  @Feijoa.Kernel.checkSig_sound

#print axioms Feijoa.Kernel.whnfTy_sound
#print axioms Feijoa.Kernel.whnfTm_sound
#print axioms Feijoa.Kernel.convTy_sound
#print axioms Feijoa.Kernel.convTm_sound
#print axioms Feijoa.Kernel.checkTyWf_sound
#print axioms Feijoa.Kernel.inferType_sound
#print axioms Feijoa.Kernel.checkType_sound
#print axioms Feijoa.Kernel.checkDecl_sound
#print axioms Feijoa.Kernel.checkSig_sound

/-! ## Layer `L5`: Fuel Monotonicity & Annotated Bidirectional Completeness -/

example :
    ∀ [Feijoa.Kernel.GlueCmp] {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n) (A : Feijoa.Syntax.Ty d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.whnfTy f₁ S Φ Γ A)
          (Feijoa.Kernel.whnfTy f₂ S Φ Γ A) :=
  @Feijoa.Kernel.whnfTy_mono

example :
    ∀ [Feijoa.Kernel.GlueCmp] {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (u : Bool) (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n) (t : Feijoa.Syntax.Tm d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.whnfTm f₁ u S Φ Γ t)
          (Feijoa.Kernel.whnfTm f₂ u S Φ Γ t) :=
  @Feijoa.Kernel.whnfTm_mono

example :
    ∀ [Feijoa.Kernel.GlueCmp] {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n) (A B : Feijoa.Syntax.Ty d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.convTy f₁ S Φ Γ A B)
          (Feijoa.Kernel.convTy f₂ S Φ Γ A B) :=
  @Feijoa.Kernel.convTy_mono

example :
    ∀ [Feijoa.Kernel.GlueCmp] {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n)
        (t u : Feijoa.Syntax.Tm d n) (A : Feijoa.Syntax.Ty d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.convTm f₁ S Φ Γ t u A)
          (Feijoa.Kernel.convTm f₂ S Φ Γ t u A) :=
  @Feijoa.Kernel.convTm_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.checkSig f₁ S)
          (Feijoa.Kernel.checkSig f₂ S) :=
  @Feijoa.Kernel.checkSig_mono

-- `M10.0n`: the literal evaluator used by conversion at `Nat` is sound and fuel-monotone.
example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {t : Feijoa.Syntax.Tm d n} {r : Nat},
        Feijoa.Rules.HasType S Φ Γ t .nat →
        Feijoa.Kernel.evalNatLit fuel S Φ Γ t = .ok (some r) →
        Feijoa.Rules.TmEq S Φ Γ t (.natLit r) .nat :=
  @Feijoa.Kernel.evalNatLit_sound

example :
    ∀ [Feijoa.Kernel.GlueCmp] {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n) (t : Feijoa.Syntax.Tm d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.evalNatLit f₁ S Φ Γ t)
          (Feijoa.Kernel.evalNatLit f₂ S Φ Γ t) :=
  @Feijoa.Kernel.evalNatLit_mono

-- Computing with closed forms loses no answer that unrolling every operation gives, with the same
-- fuel or more: for the literal evaluator, and for the comparison of terms and of types.
example :
    ∀ (g : Feijoa.Kernel.GlueWay) (w : Feijoa.Kernel.HeadWay) {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n) (t : Feijoa.Syntax.Tm d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.evalNatLit (cmp := ⟨g, .unrolled, w⟩) f₁ S Φ Γ t)
          (Feijoa.Kernel.evalNatLit (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ t) :=
  @Feijoa.Kernel.evalNatLit_closed

example :
    ∀ (g : Feijoa.Kernel.GlueWay) (w : Feijoa.Kernel.HeadWay) {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n)
        (t u : Feijoa.Syntax.Tm d n) (A : Feijoa.Syntax.Ty d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.convTm (cmp := ⟨g, .unrolled, w⟩) f₁ S Φ Γ t u A)
          (Feijoa.Kernel.convTm (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ t u A) :=
  @Feijoa.Kernel.convTm_closed

example :
    ∀ (g : Feijoa.Kernel.GlueWay) (w : Feijoa.Kernel.HeadWay) {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n)
        (A B : Feijoa.Syntax.Ty d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.convTy (cmp := ⟨g, .unrolled, w⟩) f₁ S Φ Γ A B)
          (Feijoa.Kernel.convTy (cmp := ⟨g, .closed, w⟩) f₂ S Φ Γ A B) :=
  @Feijoa.Kernel.convTy_closed

-- What the check of a declaration accepts with either way of comparing annotations, either way of
-- computing numbers and either evaluator, the check that runs accepts with the same fuel.
example :
    ∀ [Feijoa.Kernel.GlueCmp] {fuel : Nat} {S : Feijoa.Syntax.Sig} {d : Feijoa.Syntax.Decl},
      Feijoa.Kernel.checkDeclWith fuel S d = .ok () → Feijoa.Kernel.checkDecl fuel S d = .ok () :=
  @Feijoa.Kernel.checkDecl_of_with

-- Computing each argument once changes no answer (ADR-36): the check of a declaration gives the same one,
-- errors included, with the evaluator that shares and with the one that does not, given enough fuel.
example : Feijoa.Kernel.checkDeclHead .shared = Feijoa.Kernel.checkDecl :=
  Feijoa.Kernel.checkDeclHead_shared

example :
    ∀ (w₁ w₂ : Feijoa.Kernel.HeadWay) (fuel : Nat) (S : Feijoa.Syntax.Sig) (d : Feijoa.Syntax.Decl),
      Feijoa.Kernel.OutcomeEv (Feijoa.Kernel.checkDeclHead w₁ fuel S d)
        fun F => Feijoa.Kernel.checkDeclHead w₂ F S d :=
  @Feijoa.Kernel.checkDeclHead_ev

example :
    ∀ {S : Feijoa.Syntax.Sig} {d : Feijoa.Syntax.Decl},
      Feijoa.Kernel.BidirDecl S d →
      ∃ fuel, Feijoa.Kernel.checkDecl fuel S d = .ok () :=
  @Feijoa.Kernel.checkDecl_complete

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Kernel.BidirSig S →
      ∃ fuel, Feijoa.Kernel.checkSig fuel S = .ok () :=
  @Feijoa.Kernel.checkSig_complete

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Kernel.BidirSig S → Feijoa.Rules.SigWf S :=
  @Feijoa.Kernel.BidirSig_sound

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Kernel.CanonSig S →
      ∃ fuel, Feijoa.Kernel.checkSig fuel S = .ok () :=
  @Feijoa.Kernel.canonSig_complete

example :
    Feijoa.Rules.HasType .nil (d := 0) [] .nil (.fst (.pair .zero .zero)) .nat :=
  Feijoa.Kernel.unannotated_beta_redex_hasType

example :
    ∀ [Feijoa.Kernel.GlueCmp] (fuel : Nat),
      Feijoa.Kernel.checkType fuel .nil (d := 0) [] .nil (.fst (.pair .zero .zero)) .nat =
        .error .cannotInfer :=
  Feijoa.Kernel.unannotated_beta_redex_uncheckable

-- `D16` (Issue #4): declarative completeness of kernel conversion for β/projection/δ redexes inside `cPi` codes.
example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig} {d n : Nat} {Γ : Feijoa.Syntax.Ctx d n}
      {l1 l2 : Feijoa.Syntax.Lvl} {a1 a2 cA : Feijoa.Syntax.Tm d n}
      {b1 b2 cB : Feijoa.Syntax.Tm d (n + 1)},
      Feijoa.Kernel.CodeBetaProjRed S l1 a1 cA →
      Feijoa.Kernel.CodeBetaProjRed S l1 a2 cA →
      Feijoa.Kernel.CodeBetaProjRed S l2 b1 cB →
      Feijoa.Kernel.CodeBetaProjRed S l2 b2 cB →
      ∃ fuel,
        Feijoa.Kernel.convTm fuel S [] Γ (.cPi a1 b1) (.cPi a2 b2) (.u (.lmax l1 l2)) = .ok true :=
  @Feijoa.Kernel.convTm_cPi_codeRed_complete

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig} {d n : Nat} {Γ : Feijoa.Syntax.Ctx d n}
      {l1 l2 : Feijoa.Syntax.Lvl} {a1 a2 cA : Feijoa.Syntax.Tm d n}
      {b1 b2 cB : Feijoa.Syntax.Tm d (n + 1)},
      Feijoa.Kernel.CodeBetaProjRed S l1 a1 cA →
      Feijoa.Kernel.CodeBetaProjRed S l1 a2 cA →
      Feijoa.Kernel.CodeBetaProjRed S l2 b1 cB →
      Feijoa.Kernel.CodeBetaProjRed S l2 b2 cB →
      ∃ fuel,
        Feijoa.Kernel.convTy fuel S [] Γ (.el (.cPi a1 b1)) (.el (.cPi a2 b2)) = .ok true :=
  @Feijoa.Kernel.convTy_el_cPi_codeRed_complete

#print axioms Feijoa.Kernel.whnfTy_mono
#print axioms Feijoa.Kernel.whnfTm_mono
#print axioms Feijoa.Kernel.convTy_mono
#print axioms Feijoa.Kernel.convTm_mono
#print axioms Feijoa.Kernel.checkSig_mono
#print axioms Feijoa.Kernel.evalNatLit_sound
#print axioms Feijoa.Kernel.evalNatLit_mono
#print axioms Feijoa.Kernel.evalNatLit_closed
#print axioms Feijoa.Kernel.convTm_closed
#print axioms Feijoa.Kernel.convTy_closed
#print axioms Feijoa.Kernel.checkDeclHead_shared
#print axioms Feijoa.Kernel.checkDeclHead_ev
#print axioms Feijoa.Kernel.checkDecl_of_with
#print axioms Feijoa.Kernel.checkDecl_complete
#print axioms Feijoa.Kernel.checkSig_complete
#print axioms Feijoa.Kernel.BidirSig_sound
#print axioms Feijoa.Kernel.canonSig_complete
#print axioms Feijoa.Kernel.unannotated_beta_redex_hasType
#print axioms Feijoa.Kernel.unannotated_beta_redex_uncheckable
#print axioms Feijoa.Kernel.convTm_cPi_codeRed_complete
#print axioms Feijoa.Kernel.convTy_el_cPi_codeRed_complete

/-! ## The Evaluator That Computes Each Argument Once (ADR-36)

`Feijoa.Kernel.Shared.whnfTy` and `whnfTm` against `Feijoa.Kernel.whnfTy` and `whnfTm`: every answer is an
answer of those with enough fuel, every answer of those is found with the same fuel, and more fuel
changes no answer. The checker and the extractor run it, through `headTy` and `headTm`
(`Feijoa/Kernel/Eval/Head.lean`). So `whnfTy_sound` and `whnfTm_sound` are about its specification, and
`checkDeclHead_shared` and `checkDeclHead_ev` above say what running it changes for the checker. -/

example :
    ∀ [Feijoa.Kernel.GlueCmp] {d n : Nat} {S : Feijoa.Syntax.Sig}
      {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n} {f : Nat} {A B : Feijoa.Syntax.Ty d n},
      Feijoa.Kernel.Shared.whnfTy f S Φ Γ A = .ok B →
        ∃ F, Feijoa.Kernel.whnfTy F S Φ Γ A = .ok B :=
  @Feijoa.Kernel.Shared.whnfTy_ok

example :
    ∀ [Feijoa.Kernel.GlueCmp] {d n : Nat} {S : Feijoa.Syntax.Sig}
      {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n} {f : Nat} {u : Bool} {t r : Feijoa.Syntax.Tm d n},
      Feijoa.Kernel.Shared.whnfTm f u S Φ Γ t = .ok r →
        ∃ F, Feijoa.Kernel.whnfTm F u S Φ Γ t = .ok r :=
  @Feijoa.Kernel.Shared.whnfTm_ok

example :
    ∀ [Feijoa.Kernel.GlueCmp] {d n : Nat} {S : Feijoa.Syntax.Sig}
      {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n} {f : Nat} {A B : Feijoa.Syntax.Ty d n},
      Feijoa.Kernel.whnfTy f S Φ Γ A = .ok B →
        Feijoa.Kernel.Shared.whnfTy f S Φ Γ A = .ok B :=
  @Feijoa.Kernel.Shared.whnfTy_of_ok

example :
    ∀ [Feijoa.Kernel.GlueCmp] {d n : Nat} {S : Feijoa.Syntax.Sig}
      {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n} {f : Nat} {u : Bool} {t r : Feijoa.Syntax.Tm d n},
      Feijoa.Kernel.whnfTm f u S Φ Γ t = .ok r →
        Feijoa.Kernel.Shared.whnfTm f u S Φ Γ t = .ok r :=
  @Feijoa.Kernel.Shared.whnfTm_of_ok

example :
    ∀ [Feijoa.Kernel.GlueCmp] {d n : Nat} {S : Feijoa.Syntax.Sig}
      {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n} {f f' : Nat}, f ≤ f' → ∀ (A : Feijoa.Syntax.Ty d n),
      Feijoa.Kernel.OutcomeLe (Feijoa.Kernel.Shared.whnfTy f S Φ Γ A)
        (Feijoa.Kernel.Shared.whnfTy f' S Φ Γ A) :=
  @Feijoa.Kernel.Shared.whnfTy_mono

example :
    ∀ [Feijoa.Kernel.GlueCmp] {d n : Nat} {S : Feijoa.Syntax.Sig}
      {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n} {f f' : Nat} {u : Bool}, f ≤ f' → ∀ (t : Feijoa.Syntax.Tm d n),
      Feijoa.Kernel.OutcomeLe (Feijoa.Kernel.Shared.whnfTm f u S Φ Γ t)
        (Feijoa.Kernel.Shared.whnfTm f' u S Φ Γ t) :=
  @Feijoa.Kernel.Shared.whnfTm_mono

#print axioms Feijoa.Kernel.Shared.whnfTy_ok
#print axioms Feijoa.Kernel.Shared.whnfTm_ok
#print axioms Feijoa.Kernel.Shared.whnfTy_of_ok
#print axioms Feijoa.Kernel.Shared.whnfTm_of_ok
#print axioms Feijoa.Kernel.Shared.whnfTy_mono
#print axioms Feijoa.Kernel.Shared.whnfTm_mono

/-! ## Fragment `F1`/`F2`/`F3` — Layer 4: Mathlib-Free Stratified Cubical PER Model, Consistency & Adequacy -/

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S → Feijoa.Model.SigOk S S :=
  @Feijoa.Model.sigWf_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (t : Feijoa.Syntax.Tm 0 0), ¬ Feijoa.Rules.HasType S [] .nil t .empty :=
  @Feijoa.Model.consistency

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil .true .false .bool :=
  @Feijoa.Model.bool_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {m n : Nat},
        Feijoa.Rules.TmEq S (d := 0) [] .nil (Feijoa.Model.ofNat m) (Feijoa.Model.ofNat n) .nat →
        m = n :=
  @Feijoa.Model.nat_injective

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t : Feijoa.Syntax.Tm 0 0}, Feijoa.Rules.HasType S [] .nil t .bool →
        ∃ b : Bool, Feijoa.Model.EvalBool S t b :=
  @Feijoa.Model.adequacy_bool

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t : Feijoa.Syntax.Tm 0 0}, Feijoa.Rules.HasType S [] .nil t .nat →
        ∃ n : Nat, Feijoa.Model.EvalNat S t n :=
  @Feijoa.Model.adequacy_nat

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t u : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.TmEq S [] .nil t u .nat →
        ∃ n : Nat, Feijoa.Model.EvalNat S t n ∧ Feijoa.Model.EvalNat S u n :=
  @Feijoa.Model.adequacy_nat_eq

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S [] .nil p (.pathP .bool .true .false) :=
  @Feijoa.Model.path_bool_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {l1 l2 : Feijoa.Syntax.Lvl}, ¬ Feijoa.Syntax.Lvl.Eqv l1 l2 →
        ¬ Feijoa.Rules.TyEq S (d := 0) [] .nil (.u l1) (.u l2) :=
  @Feijoa.Model.universe_level_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S [] .nil p (.pathP (.u 0) (.cEmpty 0) (.cBool 0)) :=
  @Feijoa.Model.path_empty_bool_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.HasType S [] .nil t (.list .nat) →
        ∃ xs : List Nat, Feijoa.Model.EvalListNat S t xs :=
  @Feijoa.Model.adequacy_list

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t u : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.TmEq S [] .nil t u (.list .nat) →
        ∃ xs : List Nat, Feijoa.Model.EvalListNat S t xs ∧ Feijoa.Model.EvalListNat S u xs :=
  @Feijoa.Model.adequacy_list_eq

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {A : Feijoa.Syntax.Ty 0 0} {h t : Feijoa.Syntax.Tm 0 0},
        ¬ Feijoa.Rules.TmEq S [] .nil .nil (.cons h t) (.list A) :=
  @Feijoa.Model.list_nil_cons_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil (.plam (.loop (.var 0))) (.plam .base)
        (.pathP .s1 .base .base) :=
  @Feijoa.Model.circle_loop_ne_refl

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP (.pathP .s1 .base .base) (.plam (.loop (.var 0))) (.plam .base)) :=
  @Feijoa.Model.circle_loop_refl_path_empty

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil (.inlP .tt) (.inrP .tt)
        (.pushout .unit .unit .empty (.lam .empty .tt) (.lam .empty .tt)) :=
  @Feijoa.Model.susp_empty_north_ne_south

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil
        Feijoa.Model.s2Surf Feijoa.Model.s2SurfRefl Feijoa.Model.s2LoopTy :=
  @Feijoa.Model.susp_s1_surf_ne_refl

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP Feijoa.Model.s2LoopTy Feijoa.Model.s2Surf Feijoa.Model.s2SurfRefl) :=
  @Feijoa.Model.susp_s1_surf_refl_path_empty

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (t : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil t (.trunc .empty) :=
  @Feijoa.Model.trunc_empty_empty

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (f : Feijoa.Syntax.Tm 0 0),
        Feijoa.Rules.HasType S (d := 0) [] .nil f (.pi (.trunc .bool) .bool) →
        Feijoa.Rules.TmEq S (d := 0) [] .nil (.app f (.inTrunc .true)) .true .bool →
        Feijoa.Rules.TmEq S (d := 0) [] .nil (.app f (.inTrunc .false)) .false .bool →
        False :=
  @Feijoa.Model.trunc_no_choice_bool

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p (.id .bool .true .false) :=
  @Feijoa.Model.id_bool_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (q : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil q
          (.id (.id .s1 .base .base) (.idIn .cbot (.plam (.loop (.var 0)))) (.reflId .base)) :=
  @Feijoa.Model.id_s1_not_uip

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {A B : Feijoa.Syntax.Ty 0 0} {a b : Feijoa.Syntax.Tm 0 0},
        ¬ Feijoa.Rules.TmEq S [] .nil (.inl a) (.inr b) (.sum A B) :=
  @Feijoa.Model.sum_inl_inr_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (τ : Feijoa.Model.ObsTy) {t : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.HasType S [] .nil t τ.toTy →
        ∃ v : τ.Host, Feijoa.Model.EvalObs S τ t v :=
  @Feijoa.Model.adequacy_obs

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (τ : Feijoa.Model.ObsTy) {t u : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.TmEq S [] .nil t u τ.toTy →
        ∃ v : τ.Host, Feijoa.Model.EvalObs S τ t v ∧ Feijoa.Model.EvalObs S τ u v :=
  @Feijoa.Model.adequacy_obs_eq

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil (.quotIn .true) (.quotIn .false) (.quot .bool .empty) :=
  @Feijoa.Model.quot_empty_rel_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP (Feijoa.Syntax.Ty.quot .nat Feijoa.Model.parityRelTy).dshift
            (.quotIn .zero) (.quotIn (.succ .zero))) :=
  @Feijoa.Model.quot_parity_zero_ne_one

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP
            (Feijoa.Syntax.Ty.pushout .unit .unit .empty (.lam .empty .tt) (.lam .empty .tt)).dshift
            (.inlP .tt) (.inrP .tt)) :=
  @Feijoa.Model.pushout_empty_inl_ne_inr

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP
            (.pathP
              (Feijoa.Syntax.Ty.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt)).dshift
              (.inlP .tt) (.inrP .tt))
            (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0)))
            (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0)))) :=
  @Feijoa.Model.pushout_bool_loop_ne_refl

#print axioms Feijoa.Model.sigWf_sound
#print axioms Feijoa.Model.consistency
#print axioms Feijoa.Model.bool_disjoint
#print axioms Feijoa.Model.nat_injective
#print axioms Feijoa.Model.adequacy_bool
#print axioms Feijoa.Model.adequacy_nat
#print axioms Feijoa.Model.adequacy_nat_eq
#print axioms Feijoa.Model.path_bool_disjoint
#print axioms Feijoa.Model.universe_level_disjoint
#print axioms Feijoa.Model.path_empty_bool_disjoint
#print axioms Feijoa.Model.adequacy_list
#print axioms Feijoa.Model.adequacy_list_eq
#print axioms Feijoa.Model.list_nil_cons_disjoint
#print axioms Feijoa.Model.circle_loop_ne_refl
#print axioms Feijoa.Model.circle_loop_refl_path_empty
#print axioms Feijoa.Model.susp_empty_north_ne_south
#print axioms Feijoa.Model.susp_s1_surf_ne_refl
#print axioms Feijoa.Model.susp_s1_surf_refl_path_empty
#print axioms Feijoa.Model.trunc_empty_empty
#print axioms Feijoa.Model.trunc_no_choice_bool
#print axioms Feijoa.Model.id_bool_disjoint
#print axioms Feijoa.Model.id_s1_not_uip
#print axioms Feijoa.Model.sum_inl_inr_disjoint
#print axioms Feijoa.Model.adequacy_obs
#print axioms Feijoa.Model.adequacy_obs_eq
#print axioms Feijoa.Model.quot_empty_rel_disjoint
#print axioms Feijoa.Model.quot_parity_zero_ne_one
#print axioms Feijoa.Model.pushout_empty_inl_ne_inr
#print axioms Feijoa.Model.pushout_bool_loop_ne_refl

/-! ## Layer 5: Checking Core Modules -/

example :
    ∀ {mods : List Feijoa.Frontend.CoreModule} {fuel : Nat}
      {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.Frontend.checkCoreModules mods fuel = .ok report →
      (∀ e1 ∈ report.syms, ∀ e2 ∈ report.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2) ∧
      (∀ e ∈ report.syms, ∃ cd ∈ report.decls,
        cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧
        cd.source.kind = e.kind ∧ report.sig.lookup e.declId = some cd.core) :=
  @Feijoa.Frontend.checkCoreModules_syms_sound

#print axioms Feijoa.Frontend.checkCoreModules_syms_sound

/-! ### Joining modules that were checked separately

No command relies on these theorems yet (docs/design/object-files.md, "What has to be proved").
The relations that their hypotheses use, and the functions `linkAll` and `linkDecls`, are pinned
with them, and so are `interfaceOf` and `viewOf`, which make a checked interface and a view. The
renumbering `cmap`, the starting state `initCheckState` and the matcher's `SurfaceModMatches` are not. -/

example :
    ∀ {T : Feijoa.Syntax.Sig} (ms : List Feijoa.Rules.SeparateModule),
      Feijoa.Rules.SigWf T → Feijoa.Rules.LinksFrom T ms →
      Feijoa.Rules.SigWf (Feijoa.Rules.linkAll T ms) :=
  @Feijoa.Rules.SigWf.linkAll

example {f : Feijoa.Syntax.DeclId → Feijoa.Syntax.DeclId} {S T : Feijoa.Syntax.Sig} :
    Feijoa.Rules.SigMaps f S T ↔
      ∀ c d, S.lookup c = some d →
        ∃ d', T.lookup (f c) = some d' ∧ d'.ty = d.ty.cmap f ∧ d'.levelParams = d.levelParams ∧
          (∀ b, d.kind = .defDecl b → d'.kind = .defDecl (b.cmap f)) :=
  Iff.rfl

example {T : Feijoa.Syntax.Sig} : Feijoa.Rules.linkAll T [] = T := rfl

example {T : Feijoa.Syntax.Sig} {m : Feijoa.Rules.SeparateModule}
    {ms : List Feijoa.Rules.SeparateModule} :
    Feijoa.Rules.linkAll T (m :: ms) =
      Feijoa.Rules.linkAll (T.appendList (m.decls.map (Feijoa.Syntax.Decl.cmap m.place))) ms :=
  rfl

example {T : Feijoa.Syntax.Sig} : Feijoa.Rules.LinksFrom T [] ↔ True := Iff.rfl

example {T : Feijoa.Syntax.Sig} {m : Feijoa.Rules.SeparateModule}
    {ms : List Feijoa.Rules.SeparateModule} :
    Feijoa.Rules.LinksFrom T (m :: ms) ↔
      Feijoa.Rules.SigWf (m.view.appendList m.decls) ∧ Feijoa.Rules.SigMaps m.place m.view T ∧
      (∀ i, i < m.decls.length → m.place (m.view.len + i) = T.len + i) ∧
      Feijoa.Rules.LinksFrom (T.appendList (m.decls.map (Feijoa.Syntax.Decl.cmap m.place))) ms :=
  Iff.rfl

example :
    ∀ {fuel : Nat} {mods : List Feijoa.Frontend.CoreModule} {lib : Feijoa.Frontend.CheckState},
      Feijoa.Frontend.Joins fuel mods Feijoa.Frontend.initCheckState mods lib →
      let report := Feijoa.Frontend.reportOfCheckState mods lib
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls mods ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ mods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.Joins.report_sound

example :
    ∀ {fuel : Nat} {mods : List Feijoa.Frontend.CoreModule} {lib : Feijoa.Frontend.CheckState},
      Feijoa.Frontend.Joins fuel mods Feijoa.Frontend.initCheckState mods lib →
      let report := Feijoa.Frontend.reportOfCheckState mods lib
      (∀ e1 ∈ report.syms, ∀ e2 ∈ report.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2) ∧
      (∀ e ∈ report.syms, ∃ cd ∈ report.decls,
        cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧
        cd.source.kind = e.kind ∧ report.sig.lookup e.declId = some cd.core) :=
  @Feijoa.Frontend.Joins.report_syms_sound

example :
    ∀ {fuel : Nat} {modsAll : List Feijoa.Frontend.CoreModule} {lib : Feijoa.Frontend.CheckState},
      Feijoa.Frontend.Joins fuel modsAll lib [] lib :=
  @Feijoa.Frontend.Joins.nil

example :
    ∀ {fuel : Nat} {modsAll : List Feijoa.Frontend.CoreModule}
      {lib lib' : Feijoa.Frontend.CheckState} {m : Feijoa.Frontend.CoreModule}
      {ms : List Feijoa.Frontend.CoreModule} {f : Feijoa.Syntax.DeclId → Feijoa.Syntax.DeclId}
      {view view' : Feijoa.Frontend.CheckState} {cds : List Feijoa.Frontend.CheckedDecl},
      m ∈ modsAll → Feijoa.Frontend.ViewOk view →
      Feijoa.Frontend.checkModDecls fuel m.name (m.imports.map Prod.snd) view m.decls =
        .ok view' →
      view'.revDecls = cds.reverse ++ view.revDecls →
      Feijoa.Frontend.Agrees f m.name (m.imports.map Prod.snd) view lib →
      Feijoa.Frontend.Joins fuel modsAll (Feijoa.Frontend.linkDecls f lib cds) ms lib' →
      Feijoa.Frontend.Joins fuel modsAll lib (m :: ms) lib' :=
  @Feijoa.Frontend.Joins.cons

example {f : Feijoa.Syntax.DeclId → Feijoa.Syntax.DeclId} {lib : Feijoa.Frontend.CheckState} :
    Feijoa.Frontend.linkDecls f lib [] = lib :=
  rfl

example {f : Feijoa.Syntax.DeclId → Feijoa.Syntax.DeclId} {lib : Feijoa.Frontend.CheckState}
    {cd : Feijoa.Frontend.CheckedDecl} {cds : List Feijoa.Frontend.CheckedDecl} :
    Feijoa.Frontend.linkDecls f lib (cd :: cds) =
      Feijoa.Frontend.linkDecls f
        { revDecls :=
            { mod := cd.mod, source := cd.source, declId := lib.sig.len, core := cd.core.cmap f,
              symsBefore := lib.syms, impMods := cd.impMods,
              assumptions := cd.assumptions.map f } :: lib.revDecls
          syms := ⟨cd.mod, cd.source.name, lib.sig.len, cd.source.kind⟩ :: lib.syms
          sig := lib.sig.snoc (cd.core.cmap f)
          ledger := (lib.sig.len, cd.assumptions.map f) :: lib.ledger
          tables := lib.tables.push _ _ } cds :=
  rfl

example {view : Feijoa.Frontend.CheckState} :
    Feijoa.Frontend.ViewOk view ↔
      Feijoa.Rules.SigWf view.sig ∧ ∀ e ∈ view.syms, e.declId < view.sig.len :=
  ⟨fun h => ⟨h.sigWf, h.symsLt⟩, fun h => ⟨h.1, h.2⟩⟩

example {f : Feijoa.Syntax.DeclId → Feijoa.Syntax.DeclId} {curMod : Feijoa.Frontend.ModName}
    {impMods : List Feijoa.Frontend.ModName} {view lib : Feijoa.Frontend.CheckState} :
    Feijoa.Frontend.Agrees f curMod impMods view lib ↔
      Feijoa.Rules.SigMaps f view.sig lib.sig ∧
      (∀ e', (e' ∈ lib.syms ∧ (e'.mod = curMod ∨ e'.mod ∈ impMods)) ↔
        ∃ e ∈ view.syms, (e.mod = curMod ∨ e.mod ∈ impMods) ∧
          { e with declId := f e.declId } = e') ∧
      (∀ c, c < view.sig.len → ∀ a,
        a ∈ Feijoa.Frontend.lookupAssumptions lib.ledger (f c) ↔
          ∃ b ∈ Feijoa.Frontend.lookupAssumptions view.ledger c, f b = a) ∧
      (∀ i, f (view.sig.len + i) = lib.sig.len + i) :=
  ⟨fun h => ⟨h.sig, h.syms, h.ledger, h.next⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

#print axioms Feijoa.Rules.SigWf.linkAll
#print axioms Feijoa.Frontend.Joins.report_sound
#print axioms Feijoa.Frontend.Joins.report_syms_sound
#print axioms Feijoa.Frontend.SeparateChecks.sound

example :
    ∀ {fuel : Nat} {mods : List Feijoa.Frontend.CoreModule}
      {Fs : List Feijoa.Frontend.CheckedInterface},
      Feijoa.Frontend.SeparateChecks fuel mods [] mods Fs →
      ∃ lib, Feijoa.Frontend.Joins fuel mods Feijoa.Frontend.initCheckState mods lib ∧
        (∀ e ∈ lib.syms, ∃ F ∈ Fs, F.name = e.mod) ∧
        ∀ {used : List Feijoa.Frontend.CheckedInterface} {view : Feijoa.Frontend.CheckState},
          (∀ F ∈ used, F ∈ Fs) → Feijoa.Frontend.viewOf used = some view →
          ∃ f, Feijoa.Frontend.Faithful f view lib ∧
            ∀ F ∈ used, ∀ e ∈ lib.syms, e.mod = F.name →
              ∃ e' ∈ view.syms, e'.mod = e.mod ∧ e'.name = e.name :=
  @Feijoa.Frontend.SeparateChecks.sound

example {fuel : Nat} {modsAll : List Feijoa.Frontend.CoreModule}
    {Fs Fs' : List Feijoa.Frontend.CheckedInterface} :
    Feijoa.Frontend.SeparateChecks fuel modsAll Fs [] Fs' ↔ Fs' = Fs :=
  ⟨fun h => match h with | .nil => rfl, fun h => h ▸ .nil⟩

example {fuel : Nat} {modsAll : List Feijoa.Frontend.CoreModule}
    {Fs Fs' : List Feijoa.Frontend.CheckedInterface} {m : Feijoa.Frontend.CoreModule}
    {ms : List Feijoa.Frontend.CoreModule} :
    Feijoa.Frontend.SeparateChecks fuel modsAll Fs (m :: ms) Fs' ↔
      ∃ used view view', m ∈ modsAll ∧ (∀ F ∈ Fs, F.name ≠ m.name) ∧
        (∀ F ∈ used, F ∈ Fs) ∧ (∀ i ∈ m.imports.map Prod.snd, ∃ F ∈ used, F.name = i) ∧
        Feijoa.Frontend.viewOf used = some view ∧
        Feijoa.Frontend.checkModDecls fuel m.name (m.imports.map Prod.snd) view m.decls =
          .ok view' ∧
        Feijoa.Frontend.SeparateChecks fuel modsAll
          (Feijoa.Frontend.interfaceOf m.name view.sig.len view' :: Fs) ms Fs' :=
  ⟨fun h => match h with
    | .cons h1 h2 h3 h4 h5 h6 h7 => ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7⟩,
   fun ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7⟩ => .cons h1 h2 h3 h4 h5 h6 h7⟩

example {f : Feijoa.Syntax.DeclId → Feijoa.Syntax.DeclId}
    {view lib : Feijoa.Frontend.CheckState} :
    Feijoa.Frontend.Faithful f view lib ↔
      (∀ e ∈ view.syms, ⟨e.mod, e.name, f e.declId, e.kind⟩ ∈ lib.syms) ∧
      (∀ c d, view.sig.lookup c = some d →
        ∃ d', lib.sig.lookup (f c) = some d' ∧ d'.iface = d.iface.cmap f) ∧
      ∀ c, c < view.sig.len → ∀ a, a ∈ Feijoa.Frontend.lookupAssumptions lib.ledger (f c) ↔
        ∃ b ∈ Feijoa.Frontend.lookupAssumptions view.ledger c, f b = a :=
  ⟨fun h => ⟨h.syms, h.sig, h.ledger⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- What an importer sees of a declaration: all of a `def` or an axiom, and only the statement of an
    opaque definition or a theorem. -/
example (A : Feijoa.Syntax.Ty 0 0) (b : Feijoa.Syntax.Tm 0 0) (u : Nat) :
    Feijoa.Syntax.Decl.iface ⟨A, .defDecl b, u⟩ = ⟨A, .defDecl b, u⟩ ∧
    Feijoa.Syntax.Decl.iface ⟨A, .axiomDecl, u⟩ = ⟨A, .axiomDecl, u⟩ ∧
    Feijoa.Syntax.Decl.iface ⟨A, .opaqueDecl b, u⟩ = ⟨A, .axiomDecl, u⟩ :=
  ⟨rfl, rfl, rfl⟩

example (Fs : List Feijoa.Frontend.CheckedInterface) :
    Feijoa.Frontend.viewOf Fs = Feijoa.Frontend.addInterfaces Feijoa.Frontend.initCheckState Fs :=
  rfl

example (view : Feijoa.Frontend.CheckState) (F : Feijoa.Frontend.CheckedInterface)
    (Fs : List Feijoa.Frontend.CheckedInterface) :
    Feijoa.Frontend.addInterfaces view [] = some view ∧
    Feijoa.Frontend.addInterfaces view (F :: Fs) =
      (if F.refs.all fun r => (Feijoa.Frontend.findId view.syms r).isSome then
        Feijoa.Frontend.addIfaceDecls F view F.decls else none).bind
          fun view' => Feijoa.Frontend.addInterfaces view' Fs :=
  ⟨rfl, rfl⟩

example (F : Feijoa.Frontend.CheckedInterface) (view : Feijoa.Frontend.CheckState)
    (d : Feijoa.Frontend.IfaceDecl) (ds : List Feijoa.Frontend.IfaceDecl) :
    Feijoa.Frontend.addIfaceDecls F view [] = some view ∧
    Feijoa.Frontend.addIfaceDecls F view (d :: ds) =
      (let syms := ⟨F.name, d.name, view.sig.len, d.kind⟩ :: view.syms
       let place? := fun c => ((F.refs ++ F.decls.map fun d => (F.name, d.name))[c]?).bind
        (Feijoa.Frontend.findId syms)
       if Feijoa.Frontend.hasDecl view.syms F.name d.name then none
       else if !(Feijoa.Frontend.declDeps d.core ++ d.axioms).all fun c => (place? c).isSome then none
       else
        let place := fun c => (place? c).getD 0
        some (⟨view.revDecls, syms, view.sig.snoc (d.core.cmap place),
          (view.sig.len, d.axioms.map place) :: view.ledger,
          view.tables.push _ _⟩ : Feijoa.Frontend.CheckState)).bind
          fun view' => Feijoa.Frontend.addIfaceDecls F view' ds :=
  ⟨rfl, rfl⟩

/-- The quick way to make a view gives the same one, and refuses the same interfaces. -/
example : ∀ (Fs : List Feijoa.Frontend.CheckedInterface),
    Feijoa.Frontend.fastViewOf Fs = Feijoa.Frontend.viewOf Fs :=
  @Feijoa.Frontend.fastViewOf_eq

#print axioms Feijoa.Frontend.fastViewOf_eq

example (syms : List Feijoa.Frontend.SymEntry)
    (r : Feijoa.Frontend.ModName × Feijoa.Frontend.Name) :
    Feijoa.Frontend.findId syms r =
      (syms.find? fun e => e.mod = r.1 ∧ e.name = r.2).map (·.declId) :=
  rfl

example (name : Feijoa.Frontend.ModName) (n : Nat) (st : Feijoa.Frontend.CheckState) :
    Feijoa.Frontend.interfaceOf name n st =
      { name
        refs := (st.syms.reverse.take n).map fun e => (e.mod, e.name)
        decls := (st.syms.reverse.drop n).map fun e =>
          { name := e.name, kind := e.kind
            core := ((st.sig.lookup e.declId).map Feijoa.Syntax.Decl.iface).getD
              ⟨.unit, .axiomDecl, 0⟩
            axioms := Feijoa.Frontend.lookupAssumptions st.ledger e.declId } } :=
  rfl

example :
    ∀ {mods : List Feijoa.Frontend.Surface.SurfaceModule}
      {cores : List Feijoa.Frontend.CoreModule} {lib : Feijoa.Frontend.Surface.SurfaceMetaEnv},
      Feijoa.Frontend.Surface.ImportsFirst mods →
      Feijoa.Frontend.Surface.MatchJoins mods mods cores lib →
      mods.length = cores.length ∧
      (∀ e ∈ lib, ∃ m ∈ mods, m.name = e.mod) ∧
      ∀ p ∈ mods.zip cores, ∃ view own,
        Feijoa.Frontend.Surface.EntriesAgree mods p.1 view lib ∧
        Feijoa.Frontend.Surface.SurfaceModMatches view p.1 p.2 (own ++ view) ∧
        (∀ e, e ∈ own ↔ e ∈ lib ∧ e.mod = p.1.name) ∧
        own.reverse.map (·.name) = p.1.decls.map (·.name) :=
  @Feijoa.Frontend.Surface.MatchJoins.sound

example {mods : List Feijoa.Frontend.Surface.SurfaceModule} {m : Feijoa.Frontend.Surface.SurfaceModule}
    {view lib : Feijoa.Frontend.Surface.SurfaceMetaEnv} :
    Feijoa.Frontend.Surface.EntriesAgree mods m view lib ↔
      ∀ e, e ∈ view ↔ e ∈ lib ∧ Feijoa.Frontend.Surface.Reaches mods m e.mod :=
  Iff.rfl

example {mods : List Feijoa.Frontend.Surface.SurfaceModule} {m : Feijoa.Frontend.Surface.SurfaceModule}
    {n : Feijoa.Frontend.ModName} :
    Feijoa.Frontend.Surface.Reaches mods m n ↔
      n ∈ m.imports.map Prod.snd ∨
      ∃ m' ∈ mods, Feijoa.Frontend.Surface.Reaches mods m m'.name ∧ n ∈ m'.imports.map Prod.snd :=
  ⟨fun h => match h with
    | .direct h => .inl h
    | .through h1 h2 h3 => .inr ⟨_, h1, h2, h3⟩,
   fun h => h.elim .direct fun ⟨_, h1, h2, h3⟩ => .through h1 h2 h3⟩

example : Feijoa.Frontend.Surface.ImportsFirst [] := .nil

example {m : Feijoa.Frontend.Surface.SurfaceModule} {rest : List Feijoa.Frontend.Surface.SurfaceModule} :
    Feijoa.Frontend.Surface.ImportsFirst (m :: rest) ↔
      (∀ r ∈ rest, r.name ≠ m.name) ∧
      (∀ i ∈ m.imports.map Prod.snd, ∃ r ∈ rest, r.name = i) ∧
      Feijoa.Frontend.Surface.ImportsFirst rest :=
  ⟨fun h => match h with | .cons h1 h2 h3 => ⟨h1, h2, h3⟩, fun h => .cons h.1 h.2.1 h.2.2⟩

example {mods : List Feijoa.Frontend.Surface.SurfaceModule} :
    Feijoa.Frontend.Surface.MatchJoins mods [] [] [] :=
  .nil

example {mods : List Feijoa.Frontend.Surface.SurfaceModule} {m : Feijoa.Frontend.Surface.SurfaceModule}
    {c : Feijoa.Frontend.CoreModule} {ms : List Feijoa.Frontend.Surface.SurfaceModule}
    {cs : List Feijoa.Frontend.CoreModule} {lib' : Feijoa.Frontend.Surface.SurfaceMetaEnv} :
    Feijoa.Frontend.Surface.MatchJoins mods (m :: ms) (c :: cs) lib' ↔
      ∃ view own lib, lib' = own ++ lib ∧
        Feijoa.Frontend.Surface.MatchJoins mods ms cs lib ∧
        Feijoa.Frontend.Surface.EntriesAgree mods m view lib ∧
        Feijoa.Frontend.Surface.checkSurfaceModMatches view m c = .ok (own ++ view) :=
  ⟨fun h => match h with | .cons h1 h2 h3 => ⟨_, _, _, rfl, h1, h2, h3⟩,
   fun ⟨_, _, _, he, h1, h2, h3⟩ => he ▸ .cons h1 h2 h3⟩

example :
    ∀ {mods : List Feijoa.Frontend.Surface.SurfaceModule}
      {cores : List Feijoa.Frontend.CoreModule} {Fs : List Feijoa.Frontend.Surface.MatchInterface},
      Feijoa.Frontend.Surface.ImportsFirst mods →
      Feijoa.Frontend.Surface.SeparateMatches mods cores Fs →
      Feijoa.Frontend.Surface.MatchJoins mods mods cores (Fs.flatMap (·.entries)) :=
  @Feijoa.Frontend.Surface.SeparateMatches.joins

example : Feijoa.Frontend.Surface.SeparateMatches [] [] [] := .nil

example {m : Feijoa.Frontend.Surface.SurfaceModule} {c : Feijoa.Frontend.CoreModule}
    {ms : List Feijoa.Frontend.Surface.SurfaceModule} {cs : List Feijoa.Frontend.CoreModule}
    {Fs' : List Feijoa.Frontend.Surface.MatchInterface} :
    Feijoa.Frontend.Surface.SeparateMatches (m :: ms) (c :: cs) Fs' ↔
      ∃ Fs used env, Feijoa.Frontend.Surface.SeparateMatches ms cs Fs ∧ (∀ F ∈ used, F ∈ Fs) ∧
        Feijoa.Frontend.Surface.coversImports (m.imports.map Prod.snd) used = true ∧
        Feijoa.Frontend.Surface.checkSurfaceModMatches (used.flatMap (·.entries)) m c = .ok env ∧
        Fs' = ⟨m.name, m.imports.map Prod.snd,
          env.take (env.length - (used.flatMap (·.entries)).length)⟩ :: Fs :=
  ⟨fun h => match h with | .cons h1 h2 h3 h4 => ⟨_, _, _, h1, h2, h3, h4, rfl⟩,
   fun ⟨_, _, _, h1, h2, h3, h4, h5⟩ => h5 ▸ .cons h1 h2 h3 h4⟩

example (need : List Feijoa.Frontend.ModName) (F : Feijoa.Frontend.Surface.MatchInterface)
    (Fs : List Feijoa.Frontend.Surface.MatchInterface) :
    Feijoa.Frontend.Surface.coversImports need [] = need.isEmpty ∧
    Feijoa.Frontend.Surface.coversImports need (F :: Fs) =
      (need.contains F.name &&
        Feijoa.Frontend.Surface.coversImports (need.filter (· != F.name) ++ F.imports) Fs) :=
  ⟨rfl, rfl⟩

#print axioms Feijoa.Frontend.Surface.MatchJoins.sound
#print axioms Feijoa.Frontend.Surface.SeparateMatches.joins

/-! The files of separate checks read back as they were written. -/

example : ∀ {f : Feijoa.Frontend.ObjectFile.CheckedFile} {b : ByteArray},
    Feijoa.Frontend.ObjectFile.encodeChecked f = some b →
      Feijoa.Frontend.ObjectFile.decodeChecked b = .ok f :=
  @Feijoa.Frontend.ObjectFile.decodeChecked_encodeChecked

example : ∀ {r : Feijoa.Frontend.ObjectFile.CheckRecord} {b : ByteArray},
    Feijoa.Frontend.ObjectFile.encodeRecord r = some b →
      Feijoa.Frontend.ObjectFile.decodeRecord b = .ok r :=
  @Feijoa.Frontend.ObjectFile.decodeRecord_encodeRecord

#print axioms Feijoa.Frontend.ObjectFile.decodeChecked_encodeChecked
#print axioms Feijoa.Frontend.ObjectFile.decodeRecord_encodeRecord

/-! ## Surface Front End (`Feijoa.Frontend.Surface`, ADR-15) -/

example :
    ∀ {mods : List Feijoa.Frontend.CoreModule} {fuel : Nat}
      {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.Frontend.checkCoreModules mods fuel = .ok report →
      report.modules = mods ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls mods ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ mods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.checkCoreModules_sound

example :
    ∀ {env env' : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {m2 : Feijoa.Frontend.Surface.SurfaceModule} {m1 : Feijoa.Frontend.CoreModule},
      Feijoa.Frontend.Surface.checkSurfaceModMatches env m2 m1 = .ok env' →
      Feijoa.Frontend.Surface.SurfaceModMatches env m2 m1 env' :=
  @Feijoa.Frontend.Surface.checkSurfaceModMatches_sound

example :
    ∀ {env env' : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {ms2 : List Feijoa.Frontend.Surface.SurfaceModule} {ms1 : List Feijoa.Frontend.CoreModule},
      Feijoa.Frontend.Surface.checkSurfaceModsMatches env ms2 ms1 = .ok env' →
      Feijoa.Frontend.Surface.SurfaceModsMatch env ms2 ms1 env' :=
  @Feijoa.Frontend.Surface.checkSurfaceModsMatches_sound

-- A module that agrees with its core is never refused.
example :
    ∀ {env env' : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {m2 : Feijoa.Frontend.Surface.SurfaceModule} {m1 : Feijoa.Frontend.CoreModule},
      Feijoa.Frontend.Surface.SurfaceModMatches env m2 m1 env' →
      Feijoa.Frontend.Surface.checkSurfaceModMatches env m2 m1 = .ok env' :=
  @Feijoa.Frontend.Surface.checkSurfaceModMatches_complete

example :
    ∀ {env env' : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {ms2 : List Feijoa.Frontend.Surface.SurfaceModule} {ms1 : List Feijoa.Frontend.CoreModule},
      Feijoa.Frontend.Surface.SurfaceModsMatch env ms2 ms1 env' →
      Feijoa.Frontend.Surface.checkSurfaceModsMatches env ms2 ms1 = .ok env' :=
  @Feijoa.Frontend.Surface.checkSurfaceModsMatches_complete

example :
    ∀ {a b : Feijoa.Frontend.SLvl},
      Feijoa.Frontend.Surface.sLvlEqv a b = true ↔
        ∀ ρ : Feijoa.Frontend.Name → Nat,
          Feijoa.Frontend.Surface.sLvlEval ρ a = Feijoa.Frontend.Surface.sLvlEval ρ b :=
  @Feijoa.Frontend.Surface.sLvlEqv_iff

-- The checker of core with numbers (ADR-31): the kernel's level has the value of the author's.
example :
    ∀ {lctx : List Feijoa.Frontend.Name} {a : Feijoa.Frontend.SLvl} {b : Feijoa.Frontend.Surface.ELvl}
      {l : Feijoa.Syntax.Lvl},
      Feijoa.Frontend.Surface.Numbered.lvlOk a b = true →
      Feijoa.Frontend.ElabLvl lctx b l →
      ∀ σ : Nat → Nat,
        l.eval σ = Feijoa.Frontend.Surface.sLvlEval
          (fun x => ((Feijoa.Frontend.lookupLocal lctx x).map fun i => σ i.val).getD 0) a :=
  @Feijoa.Frontend.Surface.Numbered.lvlOk_elabLvl

-- The comparison accepts exactly what the rules allow: nothing else, and nothing less. It takes no bound.
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx}
      {e : Feijoa.Frontend.Surface.SurfaceExpr} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.check G c e t = true ↔ Feijoa.Frontend.Surface.Numbered.Matches G c e t :=
  @Feijoa.Frontend.Surface.Numbered.check_iff

example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {a : Feijoa.Frontend.Surface.Numbered.At}
      {e : Feijoa.Frontend.Surface.SurfaceExpr} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.checkBody G a e t = true ↔ Feijoa.Frontend.Surface.Numbered.Body G a e t :=
  @Feijoa.Frontend.Surface.Numbered.checkBody_iff

-- What a name in the text can mean. `Peel t u` takes off wrappers that only core has: `El`, `lift`, an annotation.
-- The name of a variable: only the variable with that binder's number, and no declaration of that name.
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx}
      {x y : Feijoa.Frontend.Name} {l : Nat} {s : List Feijoa.Frontend.Surface.Numbered.Entry} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.Matches G c (.var x none) t →
      Feijoa.Frontend.Surface.Numbered.find x c.scope = some (.var y l, s) →
      ∃ n, Feijoa.Frontend.Surface.Numbered.Peel t (.lvar n) ∧ n < c.vars ∧ l = c.vars - 1 - n :=
  @Feijoa.Frontend.Surface.Numbered.var_only_binder
-- The name of a `let` that core replaced: only core that matches the value, read where the `let` stands (D5).
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx}
      {x y : Feijoa.Frontend.Name} {e : Feijoa.Frontend.Surface.SurfaceExpr}
      {s : List Feijoa.Frontend.Surface.Numbered.Entry} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.Matches G c (.var x none) t →
      Feijoa.Frontend.Surface.Numbered.find x c.scope = some (.val y e, s) →
      ∃ u, Feijoa.Frontend.Surface.Numbered.Peel t u ∧ Feijoa.Frontend.Surface.Numbered.Matches G (c.back s) e u :=
  @Feijoa.Frontend.Surface.Numbered.let_reads_value
-- The variable of a recursive `match`, in a branch: only the pattern.
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx}
      {x y : Feijoa.Frontend.Name} {p : Feijoa.Frontend.Surface.ETm} {v : Nat}
      {s : List Feijoa.Frontend.Surface.Numbered.Entry} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.Matches G c (.var x none) t →
      Feijoa.Frontend.Surface.Numbered.find x c.scope = some (.con y p v, s) →
      ∃ u, Feijoa.Frontend.Surface.Numbered.Peel t u ∧ v ≤ c.vars ∧ (p.tshift 0 (c.vars - v)).beq u = true :=
  @Feijoa.Frontend.Surface.Numbered.case_reads_pattern
-- `@x`: only the variable of a binder, and nothing for a replaced `let` or a matched variable.
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx} {x : Feijoa.Frontend.Name}
      {v : Feijoa.Frontend.Surface.Numbered.Entry} {s : List Feijoa.Frontend.Surface.Numbered.Entry} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.Matches G c (.noImpVar x none) t →
      Feijoa.Frontend.Surface.Numbered.find x c.scope = some (v, s) →
      ∃ y l n, v = .var y l ∧ Feijoa.Frontend.Surface.Numbered.Peel t (.lvar n) ∧ n < c.vars ∧ l = c.vars - 1 - n :=
  @Feijoa.Frontend.Surface.Numbered.noImp_only_binder
-- A name that a binder has takes no levels: nothing matches `x.{l}` or `@x.{l}`.
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx} {x : Feijoa.Frontend.Name}
      {ls : List Feijoa.Frontend.SLvl} {v : Feijoa.Frontend.Surface.Numbered.Entry × List Feijoa.Frontend.Surface.Numbered.Entry}
      {e : Feijoa.Frontend.Surface.SurfaceExpr} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.Matches G c e t → e = .var x (some ls) ∨ e = .noImpVar x (some ls) →
      Feijoa.Frontend.Surface.Numbered.find x c.scope = some v → False :=
  @Feijoa.Frontend.Surface.Numbered.bound_no_levels
-- The same names applied to an argument: only an application, part by part, and no declaration of that name.
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx} {f u : Feijoa.Frontend.Surface.SurfaceExpr}
      {x : Feijoa.Frontend.Name} {ls? : Option (List Feijoa.Frontend.SLvl)}
      {v : Feijoa.Frontend.Surface.Numbered.Entry × List Feijoa.Frontend.Surface.Numbered.Entry} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.Matches G c (.app f u) t →
      (Feijoa.Frontend.Surface.collectSurfaceApp f).1 = .var x ls? ∨ (Feijoa.Frontend.Surface.collectSurfaceApp f).1 = .noImpVar x ls? →
      Feijoa.Frontend.Surface.Numbered.find x c.scope = some v →
      ∃ f' u', Feijoa.Frontend.Surface.Numbered.Peel t (.binOp .app f' u') ∧
        Feijoa.Frontend.Surface.Numbered.Matches G c f f' ∧ Feijoa.Frontend.Surface.Numbered.Matches G c u u' :=
  @Feijoa.Frontend.Surface.Numbered.bound_applied
-- The name of a dimension: only the dimension with that binder's number.
example :
    ∀ {c : Feijoa.Frontend.Surface.Numbered.Ctx} {i : Feijoa.Frontend.Name} {r : Feijoa.Frontend.Surface.EDim},
      Feijoa.Frontend.Surface.Numbered.dimOk c (.var i) r = true →
      ∃ n, r = .var n ∧ n < c.dims ∧ Feijoa.Frontend.Surface.Numbered.findDim i c.scope = some (c.dims - 1 - n) :=
  @Feijoa.Frontend.Surface.Numbered.dim_only_binder
-- The name of a declaration that no binder has, perhaps applied: only a reference to that declaration.
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx}
      {e : Feijoa.Frontend.Surface.SurfaceExpr} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.Matches G c e t →
      Feijoa.Frontend.Surface.Numbered.IsFree G c (Feijoa.Frontend.Surface.collectSurfaceApp e).1 →
      Feijoa.Frontend.Surface.Numbered.FreeMeans G c e t :=
  @Feijoa.Frontend.Surface.Numbered.free_only_its_declaration
-- The rule for the text `El a` and core without `El`: only core that says `(t : U l)`.
example : ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx}
    {a : Feijoa.Frontend.Surface.SurfaceExpr} {t : Feijoa.Frontend.Surface.ETm}
    {gs : List Feijoa.Frontend.Surface.Numbered.Goal},
    gs ∈ Feijoa.Frontend.Surface.Numbered.other G c (.unOp .el a) t →
      ∃ t' l, t = .binOp .ann t' (.leaf (.u l)) ∧ gs = [(c, a, t')] :=
  @Feijoa.Frontend.Surface.Numbered.other_el
-- A recursive call: only the induction hypothesis of the nearest `match`, with the arguments it is for.
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx}
      {e : Feijoa.Frontend.Surface.SurfaceExpr} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.Matches G c e t → Feijoa.Frontend.Surface.Numbered.IsSelf G c e →
      Feijoa.Frontend.Surface.Numbered.SelfMeans G c e t :=
  @Feijoa.Frontend.Surface.Numbered.self_only_hypothesis

-- ADR-19 (issues #383, #385): an instance argument that the author left out is filled with a hypothesis,
-- a structure projection of an admitted fill, or a declared instance applied to admitted fills.
example :
    ∀ {G : Feijoa.Frontend.Surface.Numbered.Globals} {c : Feijoa.Frontend.Surface.Numbered.Ctx}
      {fuel : Nat} {t : Feijoa.Frontend.Surface.ETm},
      Feijoa.Frontend.Surface.Numbered.instOk G c fuel t = true →
      Feijoa.Frontend.Surface.Numbered.InstFill G c t :=
  @Feijoa.Frontend.Surface.Numbered.instOk_sound

-- Core is printed only if the names it is shown with read back as the core that was checked.
example :
    ∀ {m : Feijoa.Frontend.CoreModule} {s : String},
      Feijoa.Frontend.Surface.prettyCoreModuleChecked m = .ok s →
      s = Feijoa.Frontend.Surface.prettyCoreModule m ∧
        ∀ d ∈ m.decls, ∀ t, t = d.ty ∨ d.body = some t →
          ∃ u, Feijoa.Frontend.Surface.coreExprToETm [] [] t.named = some u ∧ u.same false t = true :=
  @Feijoa.Frontend.Surface.prettyCoreModuleChecked_named

-- Issue #98: core cubical typing and judgmental zeta-equivalence of the non-dependent shared `let` β-redex.
example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {A B : Feijoa.Syntax.Ty d n}
      {b : Feijoa.Syntax.Tm d (n + 1)} {v : Feijoa.Syntax.Tm d n},
      Feijoa.Rules.TyWf S Φ Γ A →
      Feijoa.Rules.TyWf S Φ Γ B →
      Feijoa.Rules.HasType S Φ (.snoc Γ A) b B.tshift →
      Feijoa.Rules.HasType S Φ Γ v A →
      Feijoa.Rules.HasType S Φ Γ (.app (.ann (.lam A b) (.pi A B.tshift)) v) B ∧
        Feijoa.Rules.TmEq S Φ Γ (.app (.ann (.lam A b) (.pi A B.tshift)) v) (b.tsubst1 v) B :=
  @Feijoa.Frontend.Surface.letBetaAnn_tmEq_zeta

example :
    ∀ {fuel : Nat} {surfaceMods : List Feijoa.Frontend.Surface.SurfaceModule}
      {coreMods : List Feijoa.Frontend.CoreModule}
      {env : Feijoa.Frontend.Surface.SurfaceMetaEnv} {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.Frontend.Surface.checkSurfaceValidatedModules fuel surfaceMods coreMods = .ok (env, report) →
      Feijoa.Frontend.Surface.SurfaceModsMatch [] surfaceMods coreMods env ∧
      report.modules = coreMods ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls coreMods ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ coreMods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.Surface.checkSurfaceValidatedModules_sound

example :
    ∀ {fuel : Nat} {files : Feijoa.Frontend.ModName → Option (List Char)}
      {root : Feijoa.Frontend.ModName} {mods : List Feijoa.Frontend.Surface.SurfaceModule},
      Feijoa.Frontend.Surface.loadSurfaceModuleGraph fuel files root = .ok mods →
      Feijoa.Frontend.Surface.SurfaceModuleGraphValid files root mods ∧
      (∀ m ∈ mods, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.Surface.ParsesSurfaceCharSource cs m) :=
  @Feijoa.Frontend.Surface.loadSurfaceModuleGraph_sound

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.Surface.CheckSurfaceReport},
      Feijoa.Frontend.Surface.checkSurfaceCharModules files root fuel = .ok report →
      Feijoa.Frontend.Surface.SurfaceModuleGraphValid files root report.surfaceModules ∧
      (∀ m ∈ report.surfaceModules, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.Surface.ParsesSurfaceCharSource cs m) ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
      (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.coreReport.modules ∧
       report.coreReport.sig.len = report.coreReport.decls.length) ∧
      (∀ cd ∈ report.coreReport.decls,
        report.coreReport.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.coreReport.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
       ∀ cd ∈ report.coreReport.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.coreReport.ledger cd.declId) :=
  @Feijoa.Frontend.Surface.checkSurfaceCharModules_sound

example :
    ∀ {pref suffix : List Feijoa.Frontend.CoreModule} {stPref : Feijoa.Frontend.CheckState}
      {fuel : Nat} {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.Frontend.checkModList fuel Feijoa.Frontend.initCheckState pref = .ok stPref →
      Feijoa.Frontend.checkCoreModulesFrom pref suffix stPref fuel = .ok report →
      Feijoa.Frontend.checkCoreModules (pref ++ suffix) fuel = .ok report ∧
      report.modules = pref ++ suffix ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls (pref ++ suffix) ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ pref ++ suffix, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.checkCoreModules_resume_sound

example :
    ∀ {deps : List Feijoa.Frontend.CoreModule} {m : Feijoa.Frontend.CoreModule}
      {prefDecls tailDecls : List Feijoa.Frontend.CoreDecl}
      {stDeps stDecls : Feijoa.Frontend.CheckState}
      {fuel : Nat} {report : Feijoa.Frontend.CheckCharReport},
      m.decls = prefDecls ++ tailDecls →
      Feijoa.Frontend.checkModList fuel Feijoa.Frontend.initCheckState deps = .ok stDeps →
      Feijoa.Frontend.checkModDecls fuel m.name (m.imports.map Prod.snd) stDeps prefDecls = .ok stDecls →
      Feijoa.Frontend.checkDeclPrefixFrom deps m prefDecls tailDecls stDecls fuel = .ok report →
      Feijoa.Frontend.checkCoreModules (deps ++ [m]) fuel = .ok report ∧
      report.modules = deps ++ [m] ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls (deps ++ [m]) ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m' ∈ deps ++ [m], m'.name = cd.mod ∧ cd.impMods = m'.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.checkDeclPrefix_resume_sound

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {hints : Feijoa.Frontend.ModName → Option Feijoa.Frontend.CoreModule}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.Surface.CheckSurfaceReport},
      Feijoa.Frontend.Surface.checkSurfaceCharModulesWithHints files hints root fuel = .ok report →
      Feijoa.Frontend.Surface.SurfaceModuleGraphValid files root report.surfaceModules ∧
      (∀ m ∈ report.surfaceModules, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.Surface.ParsesSurfaceCharSource cs m) ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
      (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.coreReport.modules ∧
       report.coreReport.sig.len = report.coreReport.decls.length) ∧
      (∀ cd ∈ report.coreReport.decls,
        report.coreReport.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.coreReport.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
       ∀ cd ∈ report.coreReport.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.coreReport.ledger cd.declId) :=
  @Feijoa.Frontend.Surface.checkSurfaceCharModulesWithHints_sound

-- The strict hint-assisted checker. No command runs it; the tests use it to put a chosen core module
-- in front of the validator.
example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {hints : Feijoa.Frontend.ModName → Option Feijoa.Frontend.CoreModule}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.Surface.CheckSurfaceReport},
      Feijoa.Frontend.Surface.checkSurfaceCharModulesWithHintsStrict files hints root fuel = .ok report →
      Feijoa.Frontend.Surface.SurfaceModuleGraphValid files root report.surfaceModules ∧
      (∀ m ∈ report.surfaceModules, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.Surface.ParsesSurfaceCharSource cs m) ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
      (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.coreReport.modules ∧
       report.coreReport.sig.len = report.coreReport.decls.length) ∧
      (∀ cd ∈ report.coreReport.decls,
        report.coreReport.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.coreReport.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
       ∀ cd ∈ report.coreReport.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.coreReport.ledger cd.declId) :=
  @Feijoa.Frontend.Surface.checkSurfaceCharModulesWithHintsStrict_sound

#print axioms Feijoa.Frontend.checkCoreModules_sound
#print axioms Feijoa.Frontend.checkCoreModules_resume_sound
#print axioms Feijoa.Frontend.checkDeclPrefix_resume_sound
#print axioms Feijoa.Frontend.Surface.loadSurfaceModuleGraph_sound
#print axioms Feijoa.Frontend.Surface.checkSurfaceModMatches_sound
#print axioms Feijoa.Frontend.Surface.checkSurfaceModsMatches_sound
#print axioms Feijoa.Frontend.Surface.checkSurfaceModMatches_complete
#print axioms Feijoa.Frontend.Surface.checkSurfaceModsMatches_complete
#print axioms Feijoa.Frontend.Surface.sLvlEqv_iff
#print axioms Feijoa.Frontend.Surface.Numbered.lvlOk_elabLvl
#print axioms Feijoa.Frontend.Surface.Numbered.check_iff
#print axioms Feijoa.Frontend.Surface.Numbered.checkBody_iff
#print axioms Feijoa.Frontend.Surface.Numbered.var_only_binder
#print axioms Feijoa.Frontend.Surface.Numbered.let_reads_value
#print axioms Feijoa.Frontend.Surface.Numbered.case_reads_pattern
#print axioms Feijoa.Frontend.Surface.Numbered.noImp_only_binder
#print axioms Feijoa.Frontend.Surface.Numbered.bound_no_levels
#print axioms Feijoa.Frontend.Surface.Numbered.bound_applied
#print axioms Feijoa.Frontend.Surface.Numbered.dim_only_binder
#print axioms Feijoa.Frontend.Surface.Numbered.free_only_its_declaration
#print axioms Feijoa.Frontend.Surface.Numbered.other_el
#print axioms Feijoa.Frontend.Surface.Numbered.self_only_hypothesis
#print axioms Feijoa.Frontend.Surface.Numbered.instOk_sound
#print axioms Feijoa.Frontend.Surface.prettyCoreModuleChecked_named
#print axioms Feijoa.Frontend.Surface.letBetaAnn_tmEq_zeta
#print axioms Feijoa.Frontend.Surface.checkSurfaceValidatedModules_sound
#print axioms Feijoa.Frontend.Surface.checkSurfaceCharModules_sound
#print axioms Feijoa.Frontend.Surface.checkSurfaceCharModulesWithHints_sound
#print axioms Feijoa.Frontend.Surface.checkSurfaceCharModulesWithHintsStrict_sound

/-! ## Fragment `F1`/`F2`/`F3` — Layer 6: Verified Program Extraction (`CoreIR`, Residualizer & JSON Codec) -/

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {liftBool : Bool} {A : Feijoa.Syntax.Ty 0 0}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨A, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIRWith fuel S entry liftBool = .ok prog →
        Feijoa.Extract.ExtRel S A (.const entry []) (some prog.sig.toIRTy) (prog.ir.eval ()) :=
  @Feijoa.Extract.extractToIRWith_sound_erased

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {A : Feijoa.Syntax.Ty 0 0}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨A, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIR fuel S entry = .ok prog →
        Feijoa.Extract.ExtRel S A (.const entry []) (some prog.sig.toIRTy) (prog.ir.eval ()) :=
  @Feijoa.Extract.extractToIR_sound_erased

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {liftBool : Bool} {es : Feijoa.Extract.ExportSig}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIRWith fuel S entry liftBool = .ok prog →
        ∃ (hSigEq : prog.sig = es),
          ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
            (xs_src : Feijoa.Extract.SrcArgs es.inputs),
            Feijoa.Extract.RepArgs xs_src xs_host →
            ∃ (v_src : Feijoa.Syntax.Tm 0 0),
              Feijoa.Rules.TmEq S [] .nil
                (Feijoa.Extract.applyArgs (.const entry []) xs_src) v_src es.output.toTy ∧
              Feijoa.Extract.Rep es.output v_src
                (Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) :=
  @Feijoa.Extract.extractWith_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {es : Feijoa.Extract.ExportSig}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIR fuel S entry = .ok prog →
        ∃ (hSigEq : prog.sig = es),
          ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
            (xs_src : Feijoa.Extract.SrcArgs es.inputs),
            Feijoa.Extract.RepArgs xs_src xs_host →
            ∃ (v_src : Feijoa.Syntax.Tm 0 0),
              Feijoa.Rules.TmEq S [] .nil
                (Feijoa.Extract.applyArgs (.const entry []) xs_src) v_src es.output.toTy ∧
              Feijoa.Extract.Rep es.output v_src
                (Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) :=
  @Feijoa.Extract.extract_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {liftBool : Bool} {A : Feijoa.Syntax.Ty 0 0}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨A, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIRWith fuel S entry liftBool = .ok prog →
        prog.hasErasedInputPreconds = false →
        ∀ (xs_host : Feijoa.Extract.HostArgs prog.sig.inputs)
          (xs_src : Feijoa.Extract.SrcArgs prog.sig.inputs),
          Feijoa.Extract.RepArgs xs_src xs_host →
          ∃ (t_res : Feijoa.Syntax.Tm 0 0) (B_out : Feijoa.Syntax.Ty 0 0) (sh_out : Feijoa.Extract.EShape),
            Feijoa.Extract.ApplyNoPrecond (.const entry []) xs_src t_res ∧
            sh_out.hasErasedInput = false ∧
            sh_out.toIR = some prog.sig.output.toIR ∧
            Feijoa.Extract.ExtRelSh S B_out t_res sh_out (some prog.sig.output.toIR)
              (Feijoa.Extract.evalArgs prog.sig.inputs prog.sig.output (prog.ir.eval ()) xs_host) :=
  @Feijoa.Extract.extractToIRWith_noPreconds_sound

example :
    ∀ (D : Feijoa.Extract.DataTy) (v : Feijoa.Extract.HostTy D),
      Feijoa.Extract.decodeJsonChars D (Feijoa.Extract.encodeJsonChars D v) = .ok v :=
  @Feijoa.Extract.decodeJsonChars_encodeJsonChars

example :
    ∀ (ins : List Feijoa.Extract.DataTy) (vs : Feijoa.Extract.HostArgs ins),
      Feijoa.Extract.decodeArgsChars ins (Feijoa.Extract.encodeArgsChars ins vs) = .ok vs :=
  @Feijoa.Extract.decodeArgsChars_encodeArgsChars

/-- Numbers are printed in decimal: `encodeNatAux` puts down `n % 10` and goes on with `n / 10`. -/
example :
    ∀ n : Nat, Feijoa.Extract.encodeNatChars n = Feijoa.Extract.encodeNatAux (n + 1) n [] :=
  Feijoa.Extract.encodeNatChars_eq

/-- A value keeps its meaning when it is converted to the form that another way to write its type gives. -/
example : ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
    ∀ (fuel : Nat) {s s' : Feijoa.Extract.EShape} {T : Feijoa.Extract.IRTy} {Γ : List Feijoa.Extract.IRTy}
      {T' : Feijoa.Extract.IRTy} {c : Feijoa.Extract.IRExpr (T :: Γ) T'},
      Feijoa.Extract.EShape.recast fuel s s' T Γ = some ⟨T', c⟩ →
        ∀ {A : Feijoa.Syntax.Ty 0 0} {t : Feijoa.Syntax.Tm 0 0} {v : T.denote} (ρ : Feijoa.Extract.EnvIR Γ),
          Feijoa.Extract.HasShape S A s → Feijoa.Extract.HasShape S A s' →
            Feijoa.Extract.ExtRelSh S A t s (some T) v → Feijoa.Extract.ExtRelSh S A t s' (some T') (c.eval (v, ρ)) :=
  @Feijoa.Extract.EShape.recast_sound

/-- A conversion has no loop and no call, and it is at most linear in the two shapes, so it is as fast for a large value
    as for a small one. -/
example : ∀ (fuel : Nat) {s s' : Feijoa.Extract.EShape} {T : Feijoa.Extract.IRTy} {Γ : List Feijoa.Extract.IRTy}
    {T' : Feijoa.Extract.IRTy} {c : Feijoa.Extract.IRExpr (T :: Γ) T'},
    Feijoa.Extract.EShape.recast fuel s s' T Γ = some ⟨T', c⟩ →
      ∃ n, c.loopFree = some n ∧ n ≤ 8 * (s.size + s'.size) :=
  @Feijoa.Extract.EShape.recast_loopFree

#print axioms Feijoa.Extract.EShape.recast_sound
#print axioms Feijoa.Extract.EShape.recast_loopFree
#print axioms Feijoa.Extract.extractToIRWith_sound_erased
#print axioms Feijoa.Extract.extractToIR_sound_erased
#print axioms Feijoa.Extract.extractWith_sound
#print axioms Feijoa.Extract.extract_sound
#print axioms Feijoa.Extract.extractToIRWith_noPreconds_sound
#print axioms Feijoa.Extract.decodeJsonChars_encodeJsonChars
#print axioms Feijoa.Extract.decodeArgsChars_encodeArgsChars
#print axioms Feijoa.Extract.encodeNatChars_eq

/-! ## Fragment `F1`/`F2`/`F3` — Layer 7: Top-Level `String` File-Checking & Extraction CLI Boundary (ADR-05) -/

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {root : Feijoa.CLI.ModulePath} {fuel : Nat}
      {report : Feijoa.Frontend.Surface.CheckSurfaceReport},
      Feijoa.CLI.checkSurfaceFiles files root fuel = .ok report →
      Feijoa.Frontend.Surface.SurfaceModuleGraphValid (Feijoa.CLI.filesToCharMap files)
        (Feijoa.CLI.pathToModName root) report.surfaceModules ∧
      (∀ m ∈ report.surfaceModules, ∃ src, files (Feijoa.CLI.modNameToPath m.name) = some src ∧
        Feijoa.Frontend.Surface.ParsesSurfaceCharSource src.toList m) ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
      (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.coreReport.modules ∧
       report.coreReport.sig.len = report.coreReport.decls.length) ∧
      (∀ cd ∈ report.coreReport.decls,
        report.coreReport.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.coreReport.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
       ∀ cd ∈ report.coreReport.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.coreReport.ledger cd.declId) :=
  @Feijoa.CLI.checkSurfaceFiles_sound

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {root : Feijoa.CLI.ModulePath} {entry : String}
      {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
      {out : Feijoa.CLI.ExtractSurfaceFileOutput},
      Feijoa.CLI.extractSurfaceFromFiles files root entry fuel verify allowErasedAssumptions liftBool = .ok out →
      Feijoa.Frontend.Surface.SurfaceModuleGraphValid (Feijoa.CLI.filesToCharMap files)
        (Feijoa.CLI.pathToModName root) out.surfaceReport.surfaceModules ∧
      (∀ m ∈ out.surfaceReport.surfaceModules, ∃ src, files (Feijoa.CLI.modNameToPath m.name) = some src ∧
        Feijoa.Frontend.Surface.ParsesSurfaceCharSource src.toList m) ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] out.surfaceReport.surfaceModules out.surfaceReport.coreReport.modules out.surfaceReport.metaEnv ∧
      Feijoa.Rules.SigWf out.surfaceReport.coreReport.sig ∧
      out.entryDecl ∈ out.surfaceReport.coreReport.decls ∧
      Feijoa.CLI.parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name) ∧
      out.surfaceReport.coreReport.sig.lookup out.entryDecl.declId = some out.entryDecl.core ∧
      Feijoa.Extract.ExtRel out.surfaceReport.coreReport.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
        (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
      (allowErasedAssumptions = false → out.entryDecl.assumptions = []) ∧
      (out.hasErasedInputPreconds = out.prog.hasErasedInputPreconds ∧
        (out.hasErasedInputPreconds = false →
          ∀ (xs_host : Feijoa.Extract.HostArgs out.prog.sig.inputs)
            (xs_src : Feijoa.Extract.SrcArgs out.prog.sig.inputs),
            Feijoa.Extract.RepArgs xs_src xs_host →
            ∃ (t_res : Feijoa.Syntax.Tm 0 0) (B_out : Feijoa.Syntax.Ty 0 0) (sh_out : Feijoa.Extract.EShape),
              Feijoa.Extract.ApplyNoPrecond (.const out.entryDecl.declId []) xs_src t_res ∧
              sh_out.hasErasedInput = false ∧
              sh_out.toIR = some out.prog.sig.output.toIR ∧
              Feijoa.Extract.ExtRelSh out.surfaceReport.coreReport.sig B_out t_res sh_out (some out.prog.sig.output.toIR)
                (Feijoa.Extract.evalArgs out.prog.sig.inputs out.prog.sig.output (out.prog.ir.eval ()) xs_host))) ∧
      out.leanSource = Feijoa.Extract.emitLeanModuleWith
        { entry := entry
          assumptions := out.assumptions
          hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog :=
  @Feijoa.CLI.extractSurfaceFromFiles_sound

-- `feijoa check --core`: sound whatever the core files hold, and with up-to-date files that hold the
-- core that a check from source used, the same report.
example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {core : Feijoa.Frontend.ModName → Option Feijoa.Frontend.ObjectFile.CoreFile}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.Surface.CheckSurfaceReport},
      Feijoa.CLI.checkFilesFromCore files core root fuel = .ok report →
      Feijoa.Frontend.Surface.SurfaceModuleGraphValid files root report.surfaceModules ∧
      (∀ m ∈ report.surfaceModules, ∃ cs, files m.name = some cs ∧
        Feijoa.Frontend.Surface.ParsesSurfaceCharSource cs m) ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
      (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.coreReport.modules ∧
       report.coreReport.sig.len = report.coreReport.decls.length) ∧
      (∀ cd ∈ report.coreReport.decls,
        report.coreReport.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.coreReport.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
       ∀ cd ∈ report.coreReport.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.coreReport.ledger cd.declId) ∧
      (∀ c ∈ report.coreReport.modules, ∃ f, core c.name = some f ∧ f.module = c ∧
        Feijoa.CLI.CoreCurrent files core c.name f) :=
  @Feijoa.CLI.checkFilesFromCore_sound

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {core : Feijoa.Frontend.ModName → Option Feijoa.Frontend.ObjectFile.CoreFile}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.Surface.CheckSurfaceReport},
      Feijoa.Frontend.Surface.checkSurfaceCharModules files root fuel = .ok report →
      (∀ c ∈ report.coreReport.modules, ∃ f, core c.name = some f ∧ f.module = c ∧
        Feijoa.CLI.CoreCurrent files core c.name f) →
      Feijoa.CLI.checkFilesFromCore files core root fuel = .ok report :=
  @Feijoa.CLI.checkFilesFromCore_agrees

-- An up-to-date core file records the digest of the source in `files`, and for each import that it
-- lists, the digest of the interface file that the import's own core file was written with.
example {files : Feijoa.Frontend.ModName → Option (List Char)}
    {core : Feijoa.Frontend.ModName → Option Feijoa.Frontend.ObjectFile.CoreFile}
    {m : Feijoa.Frontend.ModName} {f : Feijoa.Frontend.ObjectFile.CoreFile} :
    Feijoa.CLI.CoreCurrent files core m f ↔
      (files m).map (fun cs => Feijoa.CLI.sha256 (String.ofList cs).toUTF8) = some f.source ∧
      ∀ i ∈ f.imports, (core i.1).map (·.interface) = some i.2 :=
  Iff.rfl

-- `feijoa check-module`: what an accepted run on one module establishes. It says nothing of the
-- module's imports. `ModuleChecked` has the steps that `SeparateChecks` and `SeparateMatches` are
-- made of.
example :
    ∀ {fuel : Nat} {cs : List Char} {core : Feijoa.Frontend.ObjectFile.CoreFile}
      {supplied : List (Feijoa.Frontend.ObjectFile.CheckedFile × ByteArray)}
      {files : Feijoa.CLI.ModuleFiles},
      Feijoa.CLI.checkModule fuel cs core supplied = .ok files →
      ∃ (m : Feijoa.Frontend.Surface.SurfaceModule)
        (used : List (Feijoa.Frontend.ObjectFile.CheckedFile × ByteArray))
        (f : Feijoa.Frontend.ObjectFile.CheckedFile),
        Feijoa.Frontend.Surface.parseSurfaceChars cs = .ok m ∧
        core.source = Feijoa.CLI.sourceDigest cs ∧
        (∀ u ∈ used, u ∈ supplied) ∧
        Feijoa.Frontend.ObjectFile.ModuleChecked fuel m core.module (used.map Prod.fst) f ∧
        Feijoa.Frontend.ObjectFile.decodeChecked files.checked = .ok f ∧
        Feijoa.Frontend.ObjectFile.decodeRecord files.record = .ok
          { name := m.name, fuel, interface := core.interface, imports := core.imports
            written := Feijoa.CLI.sha256 files.checked
            read := used.map fun u => (u.1.checked.name, u.2) } :=
  @Feijoa.CLI.checkModule_sound

example {fuel : Nat} {m : Feijoa.Frontend.Surface.SurfaceModule} {c : Feijoa.Frontend.CoreModule}
    {used : List Feijoa.Frontend.ObjectFile.CheckedFile} {f : Feijoa.Frontend.ObjectFile.CheckedFile} :
    Feijoa.Frontend.ObjectFile.ModuleChecked fuel m c used f ↔
      c.name = m.name ∧ c.imports = m.imports ∧
      Feijoa.Frontend.Surface.coversImports (m.imports.map Prod.snd) (used.map (·.matcher)) = true ∧
      (∃ env,
        Feijoa.Frontend.Surface.checkSurfaceModMatches
          (Feijoa.Frontend.Surface.entriesOf (used.map (·.matcher))) m c = .ok env ∧
        f.matcher = Feijoa.Frontend.Surface.matchInterfaceOf m
          (Feijoa.Frontend.Surface.entriesOf (used.map (·.matcher))).length env) ∧
      ∃ view state,
        Feijoa.Frontend.viewOf (used.reverse.map (·.checked)) = some view ∧
        Feijoa.Frontend.checkModDecls fuel c.name (c.imports.map Prod.snd) view c.decls = .ok state ∧
        f.checked = Feijoa.Frontend.interfaceOf c.name view.sig.len state :=
  ⟨fun h => ⟨h.name, h.imports, h.covers, h.matcher, h.kernel⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

example (f : Feijoa.Frontend.ObjectFile.CheckedFile) :
    f.matcher = { name := f.checked.name, imports := f.imports, entries := f.entries } := rfl

example (Fs : List Feijoa.Frontend.Surface.MatchInterface) :
    Feijoa.Frontend.Surface.entriesOf Fs = Fs.flatMap (·.entries) := rfl

example (m : Feijoa.Frontend.Surface.SurfaceModule) (n : Nat)
    (env : Feijoa.Frontend.Surface.SurfaceMetaEnv) :
    Feijoa.Frontend.Surface.matchInterfaceOf m n env =
      { name := m.name, imports := m.imports.map Prod.snd, entries := env.take (env.length - n) } :=
  rfl

-- `feijoa join`: what an accepted join establishes, if the check records come from accepted runs of
-- `feijoa check-module` on the sources in `files` and the core files in `core`, and no two of the
-- checked interfaces involved are different files with one digest. The clauses are those of
-- `checkFilesFromCore_sound`, except that the matcher saw the entries of the modules that a module
-- reaches and no others, and that the last clause ties the names in the report to the library.
example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {core : Feijoa.Frontend.ModName → Option Feijoa.Frontend.ObjectFile.CoreFile}
      {root : Feijoa.Frontend.ModName} {pairs : List Feijoa.CLI.ModuleFiles}
      {report : Feijoa.Frontend.ObjectFile.JoinReport} {runs : List Feijoa.CLI.CheckRun},
      Feijoa.CLI.joinFiles root pairs = .ok report →
      (∀ g ∈ pairs, ∃ r ∈ runs, r.files.record = g.record ∧ r.Accepted files core) →
      Feijoa.CLI.NoCollision
        (pairs.map (·.checked) ++ runs.flatMap fun r => r.files.checked :: r.read) →
      ∃ (sources : List Feijoa.Frontend.Surface.SurfaceModule)
        (entries : Feijoa.Frontend.Surface.SurfaceMetaEnv) (rep : Feijoa.Frontend.CheckCharReport),
        Feijoa.Frontend.Surface.SurfaceModuleGraphValid files root sources ∧
        (sources.length = rep.modules.length ∧
          ∀ p ∈ sources.zip rep.modules, ∃ view own,
            Feijoa.Frontend.Surface.EntriesAgree sources p.1 view entries ∧
            Feijoa.Frontend.Surface.SurfaceModMatches view p.1 p.2 (own ++ view) ∧
            ∀ e, e ∈ own ↔ e ∈ entries ∧ e.mod = p.1.name) ∧
        (rep.decls.map (fun cd => (cd.mod, cd.source)) =
            Feijoa.Frontend.allSourceDecls rep.modules ∧
          rep.sig.len = rep.decls.length ∧
          ∀ a ∈ rep.decls, ∀ b ∈ rep.decls, a.mod = b.mod → a.source.name = b.source.name →
            a.declId = b.declId) ∧
        (∀ cd ∈ rep.decls,
          rep.sig.lookup cd.declId = some cd.core ∧
          Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
          (∃ m ∈ rep.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
        Feijoa.Rules.SigWf rep.sig ∧
        (Feijoa.Frontend.AssumptionsSound rep.sig rep.ledger ∧
          ∀ cd ∈ rep.decls,
            cd.assumptions = Feijoa.Frontend.lookupAssumptions rep.ledger cd.declId) ∧
        (∀ c ∈ rep.modules, ∃ f, core c.name = some f ∧ f.module = c ∧
          Feijoa.CLI.CoreCurrent files core c.name f) ∧
        (report.modules = sources.map (·.name) ∧
          (∀ cd ∈ rep.decls, ∃ d ∈ report.decls, d.Describes rep.decls cd) ∧
          ∀ d ∈ report.decls, ∃ cd ∈ rep.decls, d.Describes rep.decls cd) :=
  @Feijoa.CLI.joinFiles_sound

-- The run was given checked interfaces that read back from the files in `r.read`, each with the
-- digest of its file. It accepted, and wrote `r.files`.
example {files : Feijoa.Frontend.ModName → Option (List Char)}
    {core : Feijoa.Frontend.ModName → Option Feijoa.Frontend.ObjectFile.CoreFile}
    {r : Feijoa.CLI.CheckRun} :
    r.Accepted files core ↔
      (∀ m, Feijoa.Frontend.Surface.parseSurfaceChars r.source = .ok m →
        files m.name = some r.source) ∧
      core r.core.module.name = some r.core ∧
      ∃ supplied, (∀ u ∈ supplied, ∃ b ∈ r.read, Feijoa.CLI.checkedInput b = .ok u) ∧
        Feijoa.CLI.checkModule r.fuel r.source r.core supplied = .ok r.files :=
  ⟨fun h => ⟨h.source, h.core, h.accepted⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

example (b : ByteArray) :
    Feijoa.CLI.checkedInput b =
      (Feijoa.Frontend.ObjectFile.decodeChecked b).map fun f => (f, Feijoa.CLI.sha256 b) := rfl

example (bs : List ByteArray) :
    Feijoa.CLI.NoCollision bs ↔
      ∀ a ∈ bs, ∀ b ∈ bs, Feijoa.CLI.sha256 a = Feijoa.CLI.sha256 b → a = b := Iff.rfl

-- What a line of the report says about a declaration: its module, name and kind, and the names of
-- exactly the axioms that the library records for it.
example (decls : List Feijoa.Frontend.CheckedDecl) (d : Feijoa.Frontend.ObjectFile.ReportedDecl)
    (cd : Feijoa.Frontend.CheckedDecl) :
    d.Describes decls cd ↔
      d.mod = cd.mod ∧ d.name = cd.source.name ∧ d.kind = cd.source.kind ∧
      ∀ a, a ∈ d.axioms ↔
        ∃ b ∈ decls, b.declId ∈ cd.assumptions ∧ (b.mod, b.source.name) = a := Iff.rfl

#print axioms Feijoa.CLI.checkSurfaceFiles_sound
#print axioms Feijoa.CLI.checkModule_sound
#print axioms Feijoa.CLI.joinFiles_sound
#print axioms Feijoa.CLI.checkFilesFromCore_sound
#print axioms Feijoa.CLI.checkFilesFromCore_agrees
#print axioms Feijoa.CLI.extractSurfaceFromFiles_sound

-- Issue #216: `feijoa extract --run` prints `encodeJsonChars` of `evalArgs` applied to
-- `IRExpr.eval` of the program its extraction returned. `Main.lean` passes the result of
-- `extractSurfaceFromFiles`, so `r = .ok out` is the hypothesis of the theorem above. Generic in `r`,
-- it stays off the `String` boundary (no `Classical.choice`).
example :
    ∀ {α ε : Type} {progOf : α → Feijoa.Extract.ExtractedProg} {r : Except ε α}
      {input : List Char} {out : α} {s : List Char},
      Feijoa.CLI.runExtracted progOf r input = .ok (out, s) →
      r = .ok out ∧
      ∃ vals : Feijoa.Extract.HostArgs (progOf out).sig.inputs,
        Feijoa.Extract.decodeArgsChars (progOf out).sig.inputs input = .ok vals ∧
        s = Feijoa.Extract.encodeJsonChars (progOf out).sig.output
          (Feijoa.Extract.evalArgs (progOf out).sig.inputs (progOf out).sig.output
            ((progOf out).ir.eval ()) vals) :=
  @Feijoa.CLI.runExtracted_ok

#print axioms Feijoa.CLI.runExtracted_ok

-- ADR-33: `feijoa extract --run --steps` succeeds and fails as `--run` does and has the same result,
-- and the count beside it is that of `IRExpr.runSteps` on the decoded arguments.
example :
    ∀ {α ε : Type} (progOf : α → Feijoa.Extract.ExtractedProg) (r : Except ε α) (input : List Char),
      (Feijoa.CLI.runExtractedSteps progOf r input).map (fun o => (o.1, o.2.1)) =
        Feijoa.CLI.runExtracted progOf r input ∧
      ∀ {out : α} {s : List Char} {n : Nat},
        Feijoa.CLI.runExtractedSteps progOf r input = .ok (out, s, n) →
        ∃ vals : Feijoa.Extract.HostArgs (progOf out).sig.inputs,
          Feijoa.Extract.decodeArgsChars (progOf out).sig.inputs input = .ok vals ∧
          n = ((progOf out).ir.runSteps (progOf out).sig vals).1 :=
  @Feijoa.CLI.runExtractedSteps_eq

#print axioms Feijoa.CLI.runExtractedSteps_eq

-- ADR-33: the pass that writes a counting program keeps the steps and the result of each run, and so do the
-- definitions of the module that `feijoa extract --steps-module` writes.
example :
    ∀ (p : Feijoa.Extract.ExtractedProg) (vals : Feijoa.Extract.HostArgs p.sig.inputs),
      p.ir.runSteps p.sig vals =
        ((p.stepFun.eval () (Feijoa.Extract.argsSteps _ vals)).1,
          p.sig.output.ofSteps (p.stepFun.eval () (Feijoa.Extract.argsSteps _ vals)).2) :=
  @Feijoa.Extract.ExtractedProg.stepFun_sound

example :
    ∀ (p : Feijoa.Extract.ExtractedProg)
      (args : Feijoa.Extract.EnvS (p.sig.inputs.map Feijoa.Extract.DataTy.toIR)),
      Feijoa.Extract.runStepFun _ (p.stepTerm.1.eval ()) args = p.stepFun.eval () args :=
  @Feijoa.Extract.ExtractedProg.stepTerm_eval

#print axioms Feijoa.Extract.ExtractedProg.stepFun_sound
#print axioms Feijoa.Extract.ExtractedProg.stepTerm_eval

-- ADR-33: when `feijoa extract --counted-by` succeeds, the function `counter` of the project, applied to any
-- arguments, equals the pair of the steps that `--run --steps` prints for them and the result of the program.
-- So a theorem that bounds `fst (counter x)` bounds the steps of the extracted program.
example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String} {root : Feijoa.CLI.ModulePath} {entry counter : String}
      {fuel : Nat} {allowErasedAssumptions liftBool : Bool} {out : Feijoa.CLI.ExtractSurfaceFileOutput},
      Feijoa.CLI.countedByFromFiles files root entry counter fuel allowErasedAssumptions liftBool = .ok out →
      Feijoa.CLI.extractSurfaceFromFiles files root entry fuel false allowErasedAssumptions liftBool = .ok out ∧
      ∃ mod name sym, Feijoa.CLI.parseQualifiedEntry counter = some (mod, name) ∧
        Feijoa.CLI.lookupEntrySym out.surfaceReport.coreReport.syms mod name = some sym ∧
        ∀ (xs : Feijoa.Extract.SrcArgs out.prog.sig.inputs) (vals : Feijoa.Extract.HostArgs out.prog.sig.inputs),
          Feijoa.Extract.RepArgs xs vals →
          Feijoa.Rules.TmEq out.surfaceReport.coreReport.sig [] .nil (Feijoa.Extract.applyArgs (.const sym.declId) xs)
            ((Feijoa.Extract.DataTy.pair .nat out.prog.sig.output).reify (out.prog.ir.runSteps out.prog.sig vals))
            (Feijoa.Extract.DataTy.pair .nat out.prog.sig.output).toTy :=
  @Feijoa.CLI.countedByFromFiles_sound

-- The check itself, on a signature and with no names in it. It uses no choice; the theorem above does, because
-- Lean's own `String` functions do.
example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {N : Feijoa.Extract.StepNames} {p : Feijoa.Extract.ExtractedProg}, p.checkSteps fuel S N = .ok () →
      ∀ (xs : Feijoa.Extract.SrcArgs p.sig.inputs) (vals : Feijoa.Extract.HostArgs p.sig.inputs),
        Feijoa.Extract.RepArgs xs vals →
        Feijoa.Rules.TmEq S [] .nil (Feijoa.Extract.applyArgs (.const (N.named p.stepTerm.2)) xs)
          ((Feijoa.Extract.DataTy.pair .nat p.sig.output).reify (p.ir.runSteps p.sig vals))
          (Feijoa.Extract.DataTy.pair .nat p.sig.output).toTy :=
  @Feijoa.Extract.ExtractedProg.checkSteps_sound

#print axioms Feijoa.CLI.countedByFromFiles_sound
#print axioms Feijoa.Extract.ExtractedProg.checkSteps_sound

-- Issue #411: the pure part of every extracted program's `main`. The emitted `main` is one call to
-- `exportedMain` (`Runtime.lean`, embedded verbatim), which runs `runExportedChars` on `exportSig`
-- and `exported`; `evalExtracted` above runs it on `prog.ir.run ()`, which equals `prog.ir.eval ()`. A success is the encoded
-- `evalArgs` result on the decoded arguments, and an error is exactly a decoding error.
example :
    ∀ {es : Feijoa.Extract.ExportSig} {f : es.toIRTy.denote} {input s : List Char},
      Feijoa.Extract.runExportedChars es f input = .ok s ↔
        ∃ vals : Feijoa.Extract.HostArgs es.inputs,
          Feijoa.Extract.decodeArgsChars es.inputs input = .ok vals ∧
          s = Feijoa.Extract.encodeJsonChars es.output
            (Feijoa.Extract.evalArgs es.inputs es.output f vals) :=
  @Feijoa.Extract.runExportedChars_ok

example :
    ∀ {es : Feijoa.Extract.ExportSig} {f : es.toIRTy.denote} {input : List Char}
      {e : Feijoa.Extract.CodecErr},
      Feijoa.Extract.runExportedChars es f input = .error e ↔
        Feijoa.Extract.decodeArgsChars es.inputs input = .error e :=
  @Feijoa.Extract.runExportedChars_error

example : ∀ (prog : Feijoa.Extract.ExtractedProg) (input : List Char),
    Feijoa.CLI.evalExtracted prog input =
      Feijoa.Extract.runExportedChars prog.sig (prog.ir.eval ()) input :=
  fun _ _ => by simp only [CLI.evalExtracted, Extract.IRExpr.run_eq]

-- `--run` evaluates with `IRExpr.run`, which keeps less on the stack (#627).
example : ∀ {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy} (e : Feijoa.Extract.IRExpr Γ A)
      (ρ : Feijoa.Extract.EnvIR Γ),
    e.run ρ = e.eval ρ :=
  @Feijoa.Extract.IRExpr.run_eq

#print axioms Feijoa.Extract.IRExpr.run_eq
#print axioms Feijoa.Extract.runExportedChars_ok
#print axioms Feijoa.Extract.runExportedChars_error

-- Issue #386: `runExtracted_ok` composed with the extraction theorems on the calls `Main.lean`
-- makes. A success prints the encoded `IRExpr.eval` result of a program that the extraction of the
-- same files and entry returned, related to the entry's source constant by `ExtRel`. The
-- statements name the `String` boundary functions, so they carry `Classical.choice` (allowlisted
-- by the owner, ADR-05).
example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String} {root : Feijoa.CLI.ModulePath}
      {entry : String} {fuel : Nat} {allowErasedAssumptions liftBool : Bool}
      {input : List Char} {out : Feijoa.CLI.ExtractSurfaceFileOutput} {s : List Char},
      Feijoa.CLI.runExtracted (fun o => o.prog)
        (Feijoa.CLI.extractSurfaceFromFiles files root entry fuel false allowErasedAssumptions liftBool)
        input = .ok (out, s) →
      Feijoa.CLI.extractSurfaceFromFiles files root entry fuel false allowErasedAssumptions liftBool
        = .ok out ∧
      Feijoa.Extract.ExtRel out.surfaceReport.coreReport.sig out.entryDecl.core.ty
        (.const out.entryDecl.declId []) (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
      ∃ vals : Feijoa.Extract.HostArgs out.prog.sig.inputs,
        Feijoa.Extract.decodeArgsChars out.prog.sig.inputs input = .ok vals ∧
        s = Feijoa.Extract.encodeJsonChars out.prog.sig.output
          (Feijoa.Extract.evalArgs out.prog.sig.inputs out.prog.sig.output
            (out.prog.ir.eval ()) vals) :=
  @Feijoa.CLI.runExtracted_extractSurfaceFromFiles_sound

#print axioms Feijoa.CLI.runExtracted_extractSurfaceFromFiles_sound

-- Issue #204: every exit of `feijoa check` goes through `CheckOutcome.exitCode`, whose codes are
-- exactly the documented ones (`docs/testing.md` §2).
example : ∀ (o : Feijoa.CLI.CheckOutcome), o.exitCode = 0 ↔ o = .accepted :=
  Feijoa.CLI.CheckOutcome.exitCode_eq_zero_iff

example : ∀ (o : Feijoa.CLI.CheckOutcome), o.exitCode = 1 ↔ o = .rejected :=
  Feijoa.CLI.CheckOutcome.exitCode_eq_one_iff

example : ∀ (o : Feijoa.CLI.CheckOutcome), o.exitCode = 2 ↔ o = .usageError ∨ o = .ioError :=
  Feijoa.CLI.CheckOutcome.exitCode_eq_two_iff

example : ∀ (o : Feijoa.CLI.CheckOutcome), o.exitCode = 3 ↔ o = .resourceLimit :=
  Feijoa.CLI.CheckOutcome.exitCode_eq_three_iff

example :
    ∀ (d : Feijoa.CLI.Diagnostic), d.severity = .error →
      (Feijoa.CLI.CheckOutcome.ofDiag d).exitCode = d.exitCode :=
  Feijoa.CLI.CheckOutcome.ofDiag_exitCode

#print axioms Feijoa.CLI.CheckOutcome.exitCode_eq_zero_iff
#print axioms Feijoa.CLI.CheckOutcome.exitCode_eq_one_iff
#print axioms Feijoa.CLI.CheckOutcome.exitCode_eq_two_iff
#print axioms Feijoa.CLI.CheckOutcome.exitCode_eq_three_iff
#print axioms Feijoa.CLI.CheckOutcome.ofDiag_exitCode

/-! ## Fragment `F2` — Layer 1: Cartesian Cofibrations & Entailment Decider (`Feijoa.Kernel.Cof`) -/

example :
    ∀ {d : Nat} (θ : Feijoa.Rules.DimUnifier d) (C : List (Feijoa.Rules.DimEqn d)),
      (Feijoa.Rules.cofSolveFast θ C).map Feijoa.Rules.DimUnifier.toDSub =
        Feijoa.Rules.cofSolve θ.toDSub C :=
  @Feijoa.Rules.cofSolveFast_map_toDSub

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      Feijoa.Kernel.entailsFast d Φ a = Feijoa.Kernel.entailsSpec d Φ a :=
  @Feijoa.Kernel.entailsFast_eq

example :
    ∀ {d : Nat} (Ds : List (List (List (Feijoa.Rules.DimEqn d)))),
      Feijoa.Kernel.consistentChoices Ds =
        (Feijoa.Kernel.choices Ds).filter fun C =>
          (Feijoa.Kernel.cofSolve Feijoa.Syntax.DSub.id C).isSome :=
  @Feijoa.Kernel.consistentChoices_eq

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d),
      Feijoa.Kernel.faceSubsts d Φ =
        (Feijoa.Kernel.consistentChoices (Φ.map Feijoa.Kernel.cofNf)).filterMap
          (Feijoa.Kernel.cofSolve Feijoa.Syntax.DSub.id) :=
  @Feijoa.Rules.faceSubsts_eq

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      Feijoa.Kernel.entailsDec d Φ a = true → Feijoa.Rules.CofEntails Φ a :=
  @Feijoa.Kernel.entailsDec_sound

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      Feijoa.Rules.CofEntails Φ a → Feijoa.Kernel.entailsDec d Φ a = true :=
  @Feijoa.Kernel.entailsDec_complete

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      Feijoa.Kernel.CofModels Φ a ↔ Feijoa.Rules.CofEntails Φ a :=
  @Feijoa.Kernel.models_iff_entails

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a b : Feijoa.Syntax.Cof d),
      Feijoa.Kernel.cofEqDec d Φ a b = true → Feijoa.Rules.CofEq Φ a b :=
  @Feijoa.Kernel.cofEqDec_sound

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a b : Feijoa.Syntax.Cof d),
      Feijoa.Rules.CofEq Φ a b → Feijoa.Kernel.cofEqDec d Φ a b = true :=
  @Feijoa.Kernel.cofEqDec_complete

#print axioms Feijoa.Rules.cofSolveFast_map_toDSub
#print axioms Feijoa.Kernel.entailsFast_eq
#print axioms Feijoa.Kernel.consistentChoices_eq
#print axioms Feijoa.Rules.faceSubsts_eq
#print axioms Feijoa.Kernel.entailsDec_sound
#print axioms Feijoa.Kernel.entailsDec_complete
#print axioms Feijoa.Kernel.models_iff_entails
#print axioms Feijoa.Kernel.cofEqDec_sound
#print axioms Feijoa.Kernel.cofEqDec_complete

/-! ## End-to-End Semantic Extraction Bridge (`Feijoa.Bridge`, `M9.4`) -/

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {liftBool : Bool}
        {es : Feijoa.Extract.ExportSig} {body : Feijoa.Syntax.Tm 0 0}
        {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIRWith fuel S entry liftBool = .ok prog →
        ∃ (hSigEq : prog.sig = es),
          ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
            (xs_src : Feijoa.Extract.SrcArgs es.inputs),
            Feijoa.Extract.RepArgs xs_src xs_host →
            let outHost :=
              Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host
            Feijoa.Model.EvalObs S (Feijoa.Bridge.dataTyToObs es.output)
              (Feijoa.Extract.applyArgs (.const entry []) xs_src)
              (Feijoa.Bridge.hostToObs es.output outHost) ∧
            ∀ (w : (Feijoa.Bridge.dataTyToObs es.output).Host),
              Feijoa.Model.EvalObs S (Feijoa.Bridge.dataTyToObs es.output)
                (Feijoa.Extract.applyArgs (.const entry []) xs_src) w →
              w = Feijoa.Bridge.hostToObs es.output outHost :=
  @Feijoa.Bridge.extractWith_semantic_adequacy

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {rep : Feijoa.Frontend.Surface.CheckSurfaceReport}
      {entry : Feijoa.Syntax.DeclId} {liftBool : Bool}
      {es : Feijoa.Extract.ExportSig} {body : Feijoa.Syntax.Tm 0 0}
      {prog : Feijoa.Extract.ExtractedProg},
      Feijoa.Frontend.Surface.checkSurfaceCharModules files root fuel = .ok rep →
      Feijoa.Rules.AssumptionFree rep.coreReport.sig →
      rep.coreReport.sig.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩ →
      Feijoa.Extract.extractToIRWith fuel rep.coreReport.sig entry liftBool = .ok prog →
      Feijoa.Frontend.Surface.SurfaceModuleGraphValid files root rep.surfaceModules ∧
      (∀ m ∈ rep.surfaceModules, ∃ cs, files m.name = some cs ∧
        Feijoa.Frontend.Surface.ParsesSurfaceCharSource cs m) ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] rep.surfaceModules rep.coreReport.modules rep.metaEnv ∧
      Feijoa.Rules.SigWf rep.coreReport.sig ∧
      ∃ (hSigEq : prog.sig = es),
        ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
          (xs_src : Feijoa.Extract.SrcArgs es.inputs),
          Feijoa.Extract.RepArgs xs_src xs_host →
          let outHost :=
            Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host
          Feijoa.Model.EvalObs rep.coreReport.sig (Feijoa.Bridge.dataTyToObs es.output)
            (Feijoa.Extract.applyArgs (.const entry []) xs_src)
            (Feijoa.Bridge.hostToObs es.output outHost) ∧
          ∀ (w : (Feijoa.Bridge.dataTyToObs es.output).Host),
            Feijoa.Model.EvalObs rep.coreReport.sig (Feijoa.Bridge.dataTyToObs es.output)
              (Feijoa.Extract.applyArgs (.const entry []) xs_src) w →
            w = Feijoa.Bridge.hostToObs es.output outHost :=
  @Feijoa.Bridge.extractSurfaceCharModules_semantic_adequacy

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {root : Feijoa.CLI.ModulePath} {entry : String}
      {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
      {es : Feijoa.Extract.ExportSig} {out : Feijoa.CLI.ExtractSurfaceFileOutput},
      Feijoa.CLI.extractSurfaceFromFiles files root entry fuel verify allowErasedAssumptions liftBool = .ok out →
      Feijoa.Rules.AssumptionFree out.surfaceReport.coreReport.sig →
      out.entryDecl.core.ty = es.toCoreTy →
      Feijoa.Frontend.Surface.SurfaceModuleGraphValid (Feijoa.CLI.filesToCharMap files)
        (Feijoa.CLI.pathToModName root) out.surfaceReport.surfaceModules ∧
      (∀ m ∈ out.surfaceReport.surfaceModules, ∃ src, files (Feijoa.CLI.modNameToPath m.name) = some src ∧
        Feijoa.Frontend.Surface.ParsesSurfaceCharSource src.toList m) ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] out.surfaceReport.surfaceModules out.surfaceReport.coreReport.modules out.surfaceReport.metaEnv ∧
      Feijoa.Rules.SigWf out.surfaceReport.coreReport.sig ∧
      Feijoa.CLI.parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name) ∧
      out.leanSource = Feijoa.Extract.emitLeanModuleWith
        { entry := entry
          assumptions := out.assumptions
          hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog ∧
      ∃ (hSigEq : out.prog.sig = es),
        ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
          (xs_src : Feijoa.Extract.SrcArgs es.inputs),
          Feijoa.Extract.RepArgs xs_src xs_host →
          let outHost :=
            Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ out.prog.ir).eval ()) xs_host
          Feijoa.Model.EvalObs out.surfaceReport.coreReport.sig (Feijoa.Bridge.dataTyToObs es.output)
            (Feijoa.Extract.applyArgs (.const out.entryDecl.declId []) xs_src)
            (Feijoa.Bridge.hostToObs es.output outHost) ∧
          ∀ (w : (Feijoa.Bridge.dataTyToObs es.output).Host),
            Feijoa.Model.EvalObs out.surfaceReport.coreReport.sig (Feijoa.Bridge.dataTyToObs es.output)
              (Feijoa.Extract.applyArgs (.const out.entryDecl.declId []) xs_src) w →
            w = Feijoa.Bridge.hostToObs es.output outHost :=
  @Feijoa.Bridge.extractSurfaceFromFiles_semantic_adequacy

#print axioms Feijoa.Bridge.extractWith_semantic_adequacy
#print axioms Feijoa.Bridge.extractSurfaceCharModules_semantic_adequacy
#print axioms Feijoa.Bridge.extractSurfaceFromFiles_semantic_adequacy

/-! ## LSP Protocol & Module-Header Specifications (Issues #24, #29) -/

example :
    ∀ (s : String),
      Feijoa.LSP.percentDecode (Feijoa.LSP.percentEncodePath s) = s :=
  @Feijoa.LSP.percentDecode_percentEncodePath

example :
    ∀ (p : System.FilePath),
      p.toString.startsWith "/" = true →
      Feijoa.LSP.uriToFilePath (Feijoa.LSP.filePathToUri p) = p :=
  @Feijoa.LSP.uriToFilePath_filePathToUri

example :
    ∀ (src : String) (m : Feijoa.Frontend.Surface.SurfaceModule),
      Feijoa.Frontend.Surface.parseSurfaceChars src.toList = .ok m →
      Feijoa.LSP.extractModulePathQuick src = none ∨
      Feijoa.LSP.extractModulePathQuick src = some (Feijoa.CLI.modNameToPath m.name) :=
  @Feijoa.LSP.extractModulePathQuick_agrees_parseSurfaceChars

example :
    ∀ (src : String) (m : Feijoa.Frontend.Surface.SurfaceModule),
      Feijoa.Frontend.Surface.parseSurfaceChars src.toList = .ok m →
      Feijoa.LSP.headerModulePath src = some (Feijoa.CLI.modNameToPath m.name) :=
  @Feijoa.LSP.headerModulePath_agrees_parseSurfaceChars

#print axioms Feijoa.LSP.percentDecode_percentEncodePath
#print axioms Feijoa.LSP.uriToFilePath_filePathToUri
#print axioms Feijoa.LSP.extractModulePathQuick_agrees_parseSurfaceChars
#print axioms Feijoa.LSP.headerModulePath_agrees_parseSurfaceChars

-- Issue #207: the stdio frame header reader is a pure scanner with a thin `IO` loop. The scanner
-- takes the line check as a parameter; production passes `headerLineValid`, which accepts ASCII
-- lines (`headerLineValid_ascii`).
example :
    ∀ (n : Nat), Feijoa.LSP.decimalValue (Feijoa.LSP.natDecimalBytes n) = some n :=
  Feijoa.LSP.decimalValue_natDecimalBytes

example :
    ∀ (valid : List UInt8 → Bool), (∀ l : List UInt8, (∀ b ∈ l, b < 128) → valid l = true) →
      ∀ (body : ByteArray),
      (Feijoa.LSP.natDecimalBytes body.size).length + 20 ≤ Feijoa.LSP.maxHeaderBytes →
      ∃ ls, Feijoa.LSP.scanHeader valid Feijoa.LSP.HeaderScan.init
          (Feijoa.LSP.lspFrameOf body).data.toList = .done ls ∧
        Feijoa.LSP.parseContentLength ls = .ok body.size :=
  Feijoa.LSP.scanHeader_lspFrameOf

example :
    ∀ (hs : List (List UInt8)), (∀ l ∈ hs, Feijoa.LSP.headerName l ≠ Feijoa.LSP.contentLengthName) →
      ∃ e, Feijoa.LSP.parseContentLength hs = .error e :=
  Feijoa.LSP.parseContentLength_missing

example :
    ∀ (valid : List UInt8 → Bool) (bs : List UInt8), Feijoa.LSP.maxHeaderBytes ≤ bs.length →
      (∀ ls, Feijoa.LSP.scanHeader valid Feijoa.LSP.HeaderScan.init bs ≠ .done ls) →
      ∃ e, Feijoa.LSP.scanHeader valid Feijoa.LSP.HeaderScan.init bs = .malformed e :=
  Feijoa.LSP.scanHeader_limit

example :
    ∀ (valid : List UInt8 → Bool) (bs : List UInt8), (∀ b ∈ bs, b ≠ 10) →
      Feijoa.LSP.maxHeaderBytes ≤ bs.length →
      Feijoa.LSP.scanHeader valid Feijoa.LSP.HeaderScan.init bs = .malformed .tooLong :=
  Feijoa.LSP.scanHeader_long_line

-- The server's header loop is `readHeaderFrom` over a standard-input byte source; over a list it
-- computes `scanHeader` and leaves `scanHeaderRest` unread (issue #207).
example :
    ∀ (valid : List UInt8 → Bool) (fuel : Nat) (s : Feijoa.LSP.HeaderScan) (bytes : List UInt8),
      Feijoa.LSP.maxHeaderBytes ≤ s.total + fuel →
      Id.run ((Feijoa.LSP.readHeaderFrom Feijoa.LSP.popByte valid fuel s).run bytes) =
        (Feijoa.LSP.scanHeader valid s bytes, Feijoa.LSP.scanHeaderRest valid s bytes) :=
  Feijoa.LSP.readHeaderFrom_scanHeader

#print axioms Feijoa.LSP.decimalValue_natDecimalBytes
#print axioms Feijoa.LSP.scanHeader_lspFrameOf
#print axioms Feijoa.LSP.parseContentLength_missing
#print axioms Feijoa.LSP.scanHeader_limit
#print axioms Feijoa.LSP.scanHeader_long_line
#print axioms Feijoa.LSP.readHeaderFrom_scanHeader

/-! ## Surface Cofibration Emission, α-Equivalence & Pigeonhole Fresh-Name Specifications (Issues #20, #21, #29) -/

example :
    ∀ (dNames : List Feijoa.Frontend.Name) (φ : Feijoa.Frontend.Surface.ECof),
      dNames.Nodup →
      (∀ d ∈ dNames, d ≠ Feijoa.Frontend.wildcardName) →
      Feijoa.Frontend.Surface.ecofBound dNames.length φ = true →
      Feijoa.Frontend.Surface.scofToECof dNames (Feijoa.Frontend.Surface.ecofToSCof dNames φ) = some φ :=
  @Feijoa.Frontend.Surface.scofToECof_ecofToSCof

example :
    ∀ (dNames : List Feijoa.Frontend.Name) (φ φ' : Feijoa.Frontend.SCof)
      (e : Feijoa.Frontend.Surface.ECof),
      Feijoa.Frontend.Surface.scofToECof dNames φ = some e →
      Feijoa.Frontend.Surface.scofToECof dNames φ' = some e →
      Feijoa.Frontend.Surface.scofAlphaEq [] φ φ' = true :=
  @Feijoa.Frontend.Surface.scofAlphaEq_complete

example :
    ∀ (mk : Nat → Feijoa.Frontend.Name) (_ : ∀ a b, mk a = mk b → a = b)
      (lctx : List Feijoa.Frontend.Surface.LocalEntry)
      (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (extraAvoid : List Feijoa.Frontend.Name),
      let nm := Feijoa.Frontend.Surface.pickFreshGenName mk lctx globals extraAvoid
      (∀ le ∈ lctx, le.name ≠ nm) ∧
      (∀ g ∈ globals, g.name ≠ nm) ∧
      nm ∉ extraAvoid :=
  @Feijoa.Frontend.Surface.pickFreshGenName_fresh

example :
    ∀ (lctx : List Feijoa.Frontend.Surface.LocalEntry)
      (globals : List Feijoa.Frontend.Surface.GlobalInfo)
      (extraAvoid : List Feijoa.Frontend.Name),
      let nm := Feijoa.Frontend.Surface.pickFreshWildName lctx globals extraAvoid
      (∀ le ∈ lctx, le.name ≠ nm) ∧
      (∀ g ∈ globals, g.name ≠ nm) ∧
      nm ∉ extraAvoid ∧
      nm ≠ Feijoa.Frontend.wildcardName :=
  @Feijoa.Frontend.Surface.pickFreshWildName_fresh

#print axioms Feijoa.Frontend.Surface.scofToECof_ecofToSCof
#print axioms Feijoa.Frontend.Surface.scofAlphaEq_complete
#print axioms Feijoa.Frontend.Surface.pickFreshGenName_fresh
#print axioms Feijoa.Frontend.Surface.pickFreshWildName_fresh

/-! ## Surface Elaborator Budget Monotonicity Specifications (Issue #21) -/

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (st : Feijoa.Frontend.Surface.ElabState) (l v : Feijoa.Frontend.Surface.ELvl),
        Feijoa.Frontend.Surface.zonkLvl f₁ st l = .ok v →
        Feijoa.Frontend.Surface.zonkLvl f₂ st l = .ok v :=
  @Feijoa.Frontend.Surface.zonkLvl_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (st : Feijoa.Frontend.Surface.ElabState) (t v : Feijoa.Frontend.Surface.ETm),
        Feijoa.Frontend.Surface.zonk f₁ st t = .ok v →
        Feijoa.Frontend.Surface.zonk f₂ st t = .ok v :=
  @Feijoa.Frontend.Surface.zonk_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (globals : List Feijoa.Frontend.Surface.GlobalInfo)
        (curMod : Feijoa.Frontend.ModName)
        (impMods : List Feijoa.Frontend.ModName)
        (st : Feijoa.Frontend.Surface.ElabState)
        (lctx : List Feijoa.Frontend.Surface.LocalEntry)
        (t v : Feijoa.Frontend.Surface.ETm),
        Feijoa.Frontend.Surface.eWhnf f₁ globals curMod impMods st lctx t = .ok v →
        Feijoa.Frontend.Surface.eWhnf f₂ globals curMod impMods st lctx t = .ok v :=
  @Feijoa.Frontend.Surface.eWhnf_mono

#print axioms Feijoa.Frontend.Surface.zonkLvl_mono
#print axioms Feijoa.Frontend.Surface.zonk_mono
#print axioms Feijoa.Frontend.Surface.eWhnf_mono

/-! ## Unified Import Resolution Specifications (Issue #30) -/

example :
    ∀ {Dir Path RealPath Mod : Type} [DecidableEq Mod]
      (candidates : Dir → Mod → List Path)
      (headerOf : String → Option Mod)
      (files : Path → Option (Feijoa.CLI.FileEntry RealPath))
      (dir : Dir) (mp : Mod) (p : Path) (e : Feijoa.CLI.FileEntry RealPath),
      Feijoa.CLI.dirOffer candidates headerOf files dir mp = some (p, e) ↔
        ∃ pre suf, candidates dir mp = pre ++ p :: suf ∧
          files p = some e ∧
          (e.content?.bind headerOf = some mp ∨ e.content?.bind headerOf = none) ∧
          (∀ q ∈ pre, files q = none ∨
            ∃ e' hMod, files q = some e' ∧ e'.content?.bind headerOf = some hMod ∧ hMod ≠ mp) :=
  @Feijoa.CLI.dirOffer_spec

example :
    ∀ {Dir Path RealPath Mod : Type} [DecidableEq RealPath] [DecidableEq Mod]
      (candidates : Dir → Mod → List Path)
      (headerOf : String → Option Mod)
      (roots : List Dir) (fallbackDir? : Option Dir)
      (files : Path → Option (Feijoa.CLI.FileEntry RealPath)) (mp : Mod),
      (∃ o1 o2, Feijoa.CLI.resolveImport candidates headerOf roots fallbackDir? files mp = .ambiguous mp o1 o2) ↔
        ∃ r1 ∈ roots, ∃ r2 ∈ roots, ∃ p1 e1 p2 e2,
          Feijoa.CLI.dirOffer candidates headerOf files r1 mp = some (p1, e1) ∧
          Feijoa.CLI.dirOffer candidates headerOf files r2 mp = some (p2, e2) ∧
          e1.realPath ≠ e2.realPath :=
  @Feijoa.CLI.resolveImport_ambiguous_iff

example :
    ∀ {Dir Path RealPath Mod : Type} [DecidableEq RealPath] [DecidableEq Mod]
      (candidates : Dir → Mod → List Path)
      (headerOf : String → Option Mod)
      (roots₁ roots₂ : List Dir) (fallbackDir? : Option Dir)
      (files : Path → Option (Feijoa.CLI.FileEntry RealPath)) (mp : Mod),
      (∀ r, r ∈ roots₁ ↔ r ∈ roots₂) →
      (∀ p₁ p₂ e₁ e₂, files p₁ = some e₁ → files p₂ = some e₂ →
        e₁.realPath = e₂.realPath → e₁.content? = e₂.content?) →
      let res₁ := Feijoa.CLI.resolveImport candidates headerOf roots₁ fallbackDir? files mp
      let res₂ := Feijoa.CLI.resolveImport candidates headerOf roots₂ fallbackDir? files mp
      (∀ rp c,
        (∃ p e, res₁ = .offered p e ∧ e.realPath = rp ∧ e.content? = c) ↔
        (∃ p e, res₂ = .offered p e ∧ e.realPath = rp ∧ e.content? = c)) ∧
      ((∃ o1 o2, res₁ = .ambiguous mp o1 o2) ↔ (∃ o1 o2, res₂ = .ambiguous mp o1 o2)) ∧
      (res₁ = .missing ↔ res₂ = .missing) ∧
      ((∃ p e, res₁ = .nonOfferFallback p e) ↔ (∃ p e, res₂ = .nonOfferFallback p e)) :=
  @Feijoa.CLI.resolveImport_root_order_indep

example :
    ∀ {Dir Path RealPath Mod : Type} [DecidableEq RealPath] [DecidableEq Mod]
      (candidates : Dir → Mod → List Path)
      (headerOf : String → Option Mod)
      (roots : List Dir) (fb₁ fb₂ : Option Dir)
      (files : Path → Option (Feijoa.CLI.FileEntry RealPath)) (mp : Mod),
      (∃ r ∈ roots, (Feijoa.CLI.dirOffer candidates headerOf files r mp).isSome = true) →
      Feijoa.CLI.resolveImport candidates headerOf roots fb₁ files mp =
      Feijoa.CLI.resolveImport candidates headerOf roots fb₂ files mp :=
  @Feijoa.CLI.resolveImport_fallback_only_when_no_root_offers

#print axioms Feijoa.CLI.dirOffer_spec
#print axioms Feijoa.CLI.resolveImport_ambiguous_iff
#print axioms Feijoa.CLI.resolveImport_root_order_indep
#print axioms Feijoa.CLI.resolveImport_fallback_only_when_no_root_offers

/-! ## Literal Evaluator & Conversion Hook Completeness (`M10.0n`, Issue #14) -/

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig} {t : Feijoa.Syntax.Tm 0 0} {v d i : Nat},
      Feijoa.Kernel.LitEval S t v d i →
      ∀ {fuel budget : Nat}, d ≤ fuel → i ≤ budget →
        ∃ b', Feijoa.Kernel.litAll S [] .nil fuel budget t = .ok (some (v, b')) :=
  @Feijoa.Kernel.litAll_complete

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig} {t : Feijoa.Syntax.Tm 0 0} {v d i : Nat},
      Feijoa.Kernel.LitEval S t v d i →
      ∀ {fuel : Nat}, d ≤ fuel → i ≤ Feijoa.Kernel.litBudget fuel →
        Feijoa.Kernel.evalNatLit fuel S [] .nil t = .ok (some v) :=
  @Feijoa.Kernel.evalNatLit_complete

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig} {t u : Feijoa.Syntax.Tm 0 0} {a b dt it du iu : Nat},
      Feijoa.Kernel.LitEval S t a dt it →
      Feijoa.Kernel.LitEval S u b du iu →
      (Feijoa.Kernel.hasLitArg t = true ∨ Feijoa.Kernel.hasLitArg u = true) →
      ∀ {fuel : Nat}, dt ≤ fuel → du ≤ fuel →
        it ≤ Feijoa.Kernel.litBudget fuel → iu ≤ Feijoa.Kernel.litBudget fuel →
        ∀ (k : Unit → Feijoa.Kernel.CheckOutcome Bool),
          Feijoa.Kernel.convNatLit fuel S [] .nil t u k = .ok (decide (a = b)) :=
  @Feijoa.Kernel.convNatLit_complete

example :
    ∀ [Feijoa.Kernel.GlueCmp] {S : Feijoa.Syntax.Sig} {ctm : Feijoa.Kernel.ConvTmFn} {cneut : Feijoa.Kernel.ConvNeutFn}
      {t u : Feijoa.Syntax.Tm 0 0} {a b dt it du iu : Nat},
      Feijoa.Kernel.LitEval S t a dt it →
      Feijoa.Kernel.LitEval S u b du iu →
      (Feijoa.Kernel.hasLitArg t = true ∨ Feijoa.Kernel.hasLitArg u = true) →
      ∀ {fuel : Nat}, dt ≤ fuel → du ≤ fuel →
        it ≤ Feijoa.Kernel.litBudget fuel → iu ≤ Feijoa.Kernel.litBudget fuel →
        Feijoa.Kernel.convTmDirectCore fuel S ctm cneut [] .nil t u .nat = .ok (decide (a = b)) :=
  @Feijoa.Kernel.convTmDirectCore_nat_lit_complete

#print axioms Feijoa.Kernel.litAll_complete
#print axioms Feijoa.Kernel.evalNatLit_complete
#print axioms Feijoa.Kernel.convNatLit_complete
#print axioms Feijoa.Kernel.convTmDirectCore_nat_lit_complete

/-! ## Surface Named Structures Specification (`M10.3`) -/

example :
    ∀ (avoid : List Feijoa.Frontend.Name),
      Feijoa.Frontend.Surface.pickFreshSelfName avoid ∉ avoid :=
  @Feijoa.Frontend.Surface.pickFreshSelfName_fresh

example :
    ∀ (sd : Feijoa.Frontend.Surface.SurfaceStructDecl),
      (Feijoa.Frontend.Surface.expandStructDecl sd).map (·.name) =
        sd.name :: Feijoa.Frontend.Surface.structMkName sd.name ::
          (sd.parents.map (fun p => Feijoa.Frontend.Surface.structProjName sd.name p.fieldName) ++
           sd.fields.map (fun f => Feijoa.Frontend.Surface.structProjName sd.name f.name)) :=
  @Feijoa.Frontend.Surface.expandStructDecl_names

example :
    ∀ (sd : Feijoa.Frontend.Surface.SurfaceStructDecl),
      ∃ d rest, Feijoa.Frontend.Surface.expandStructDecl sd = d :: rest ∧
        d.kind = .defDecl ∧
        d.name = sd.name ∧
        d.levelParams = sd.levelParams ∧
        d.params = sd.params ∧
        d.retTy = sd.retTy ∧
        d.structMeta? = some
          { paramCount := sd.params.length
            parents := sd.parents.map (fun p => ⟨p.fieldName, p.parentMod?, p.parentName⟩)
            ownFields := sd.fields.map (·.name) } :=
  @Feijoa.Frontend.Surface.expandStructDecl_head

example :
    ∀ (sd : Feijoa.Frontend.Surface.SurfaceStructDecl),
      ∀ d ∈ (Feijoa.Frontend.Surface.expandStructDecl sd).drop 2,
        d.params.map (·.mode) =
          sd.params.map (fun _ => Feijoa.Frontend.Surface.BinderMode.implicit) ++ [.explicit] :=
  @Feijoa.Frontend.Surface.expandStructDecl_proj_modes

#print axioms Feijoa.Frontend.Surface.pickFreshSelfName_fresh
#print axioms Feijoa.Frontend.Surface.expandStructDecl_names
#print axioms Feijoa.Frontend.Surface.expandStructDecl_head
#print axioms Feijoa.Frontend.Surface.expandStructDecl_proj_modes

/-! ## Surface Sections Specification (`M10.3s`) -/

example :
    ∀ (vars : List Feijoa.Frontend.Surface.SurfaceParam) (isDirect : Feijoa.Frontend.Name → Bool),
      (Feijoa.Frontend.Surface.selectSectionVars vars isDirect).Sublist vars :=
  @Feijoa.Frontend.Surface.selectSectionVars_sublist

example :
    ∀ {vars : List Feijoa.Frontend.Surface.SurfaceParam} {isDirect : Feijoa.Frontend.Name → Bool}
      {p : Feijoa.Frontend.Surface.SurfaceParam},
      p ∈ vars → isDirect p.name = true →
      p ∈ Feijoa.Frontend.Surface.selectSectionVars vars isDirect :=
  @Feijoa.Frontend.Surface.selectSectionVars_direct_mem

example :
    ∀ {vars xs ys zs : List Feijoa.Frontend.Surface.SurfaceParam} {isDirect : Feijoa.Frontend.Name → Bool}
      {p q : Feijoa.Frontend.Surface.SurfaceParam},
      vars = xs ++ p :: ys ++ q :: zs →
      vars.Nodup →
      q ∈ Feijoa.Frontend.Surface.selectSectionVars vars isDirect →
      Feijoa.Frontend.Surface.surfaceVarFree p.name q.ty = true →
      p ∈ Feijoa.Frontend.Surface.selectSectionVars vars isDirect :=
  @Feijoa.Frontend.Surface.selectSectionVars_dep_mem

example :
    ∀ {ctx : Feijoa.Frontend.Surface.SectionCtx} {d d' : Feijoa.Frontend.Surface.SurfaceDecl},
      Feijoa.Frontend.Surface.expandSectionDecl ctx d = .ok d' →
      let selVars := Feijoa.Frontend.Surface.selectSectionVars ctx.vars (Feijoa.Frontend.Surface.declDirectVar ctx d)
      let selUnivs := Feijoa.Frontend.Surface.selectSectionUnivs ctx.univs (Feijoa.Frontend.Surface.declDirectUniv ctx selVars d)
      d'.kind = d.kind ∧
      d'.name = d.name ∧
      d'.levelParams = selUnivs ++ d.levelParams ∧
      d'.params = selVars ++ d.params ∧
      d'.retTy = d.retTy ∧
      d'.body = d.body ∧
      d'.structMeta? = d.structMeta? :=
  @Feijoa.Frontend.Surface.expandSectionDecl_spec

example :
    ∀ (ctx : Feijoa.Frontend.Surface.SectionCtx) (d : Feijoa.Frontend.Surface.SurfaceDecl)
      (b1 b2 : Option Feijoa.Frontend.Surface.SurfaceExpr) {d1 : Feijoa.Frontend.Surface.SurfaceDecl},
      Feijoa.Frontend.Surface.expandSectionDecl ctx { d with body := b1 } = .ok d1 →
      ∃ d2, Feijoa.Frontend.Surface.expandSectionDecl ctx { d with body := b2 } = .ok d2 ∧
        d2.kind = d1.kind ∧
        d2.name = d1.name ∧
        d2.levelParams = d1.levelParams ∧
        d2.params = d1.params ∧
        d2.retTy = d1.retTy ∧
        d2.body = b2 :=
  @Feijoa.Frontend.Surface.expandSectionDecl_body_irrelevant

#print axioms Feijoa.Frontend.Surface.selectSectionVars_sublist
#print axioms Feijoa.Frontend.Surface.selectSectionVars_direct_mem
#print axioms Feijoa.Frontend.Surface.selectSectionVars_dep_mem
#print axioms Feijoa.Frontend.Surface.expandSectionDecl_spec
#print axioms Feijoa.Frontend.Surface.expandSectionDecl_body_irrelevant

/-! ## Surface Selective, Hiding, Qualified & Aliased Import Controls (`Phase 11.4`) -/

example :
    ∀ {α : Type} {entryMod : α → Feijoa.Frontend.ModName}
      {entryName : α → Feijoa.Frontend.Name} {entries : List α}
      {curMod : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.Surface.SurfaceImportSpec} {x : Feijoa.Frontend.Name} {e : α},
      e ∈ entries → entryMod e = curMod → entryName e = x →
      ∃ e', Feijoa.Frontend.Surface.resolveVisibleUnqual entryMod entryName entries curMod specs x = .localHit e' :=
  @Feijoa.Frontend.Surface.resolveVisibleUnqual_curMod_wins

example :
    ∀ {α : Type} {entryMod : α → Feijoa.Frontend.ModName}
      {entryName : α → Feijoa.Frontend.Name} {entries : List α}
      {curMod : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.Surface.SurfaceImportSpec} {x : Feijoa.Frontend.Name} {e : α},
      Feijoa.Frontend.Surface.resolveVisibleUnqual entryMod entryName entries curMod specs x = .importedHit e →
      entryName e = x ∧
      Feijoa.Frontend.Surface.allowsImportName specs (entryMod e) x = true ∧
      (∀ e' ∈ entries, entryName e' = x → entryMod e' ≠ curMod) ∧
      (∀ e' ∈ entries, entryName e' = x →
        Feijoa.Frontend.Surface.allowsImportName specs (entryMod e') x = true →
        entryMod e' = entryMod e) :=
  @Feijoa.Frontend.Surface.resolveVisibleUnqual_importedHit_sound

example :
    ∀ {α : Type} {entryMod : α → Feijoa.Frontend.ModName}
      {entryName : α → Feijoa.Frontend.Name} {entries : List α}
      {curMod m : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.Surface.SurfaceImportSpec} {x : Feijoa.Frontend.Name} {e : α},
      Feijoa.Frontend.Surface.allowsImportName specs m x = false →
      Feijoa.Frontend.Surface.resolveVisibleUnqual entryMod entryName entries curMod specs x = .importedHit e →
      entryMod e ≠ m :=
  @Feijoa.Frontend.Surface.resolveVisibleUnqual_blocked_never_importedHit

example :
    ∀ {env : Feijoa.Frontend.Surface.SurfaceMetaEnv} {curMod : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.Surface.SurfaceImportSpec} {x : Feijoa.Frontend.Name}
      {e : Feijoa.Frontend.Surface.SurfaceMetaEntry},
      e ∈ env → e.mod = curMod → e.name = x →
      ∃ e', Feijoa.Frontend.Surface.resolveMetaUnqual env curMod specs x = .inCurMod e' :=
  @Feijoa.Frontend.Surface.resolveMetaUnqual_curMod_wins

example :
    ∀ {env : Feijoa.Frontend.Surface.SurfaceMetaEnv} {curMod : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.Surface.SurfaceImportSpec} {x : Feijoa.Frontend.Name}
      {e : Feijoa.Frontend.Surface.SurfaceMetaEntry},
      Feijoa.Frontend.Surface.resolveMetaUnqual env curMod specs x = .uniqueImport e →
      e.name = x ∧
      Feijoa.Frontend.Surface.allowsImportName specs e.mod x = true ∧
      (∀ e' ∈ env, e'.name = x → e'.mod ≠ curMod) ∧
      (∀ e' ∈ env, e'.name = x →
        Feijoa.Frontend.Surface.allowsImportName specs e'.mod x = true → e'.mod = e.mod) :=
  @Feijoa.Frontend.Surface.resolveMetaUnqual_uniqueImport_sound

example :
    ∀ {env : Feijoa.Frontend.Surface.SurfaceMetaEnv} {curMod m : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.Surface.SurfaceImportSpec} {x : Feijoa.Frontend.Name}
      {e : Feijoa.Frontend.Surface.SurfaceMetaEntry},
      Feijoa.Frontend.Surface.allowsImportName specs m x = false →
      Feijoa.Frontend.Surface.resolveMetaUnqual env curMod specs x = .uniqueImport e →
      e.mod ≠ m :=
  @Feijoa.Frontend.Surface.resolveMetaUnqual_blocked_never_unique

example :
    ∀ {specs : List Feijoa.Frontend.Surface.SurfaceImportSpec} {m : Feijoa.Frontend.ModName}
      {x : Feijoa.Frontend.Name},
      (∀ s ∈ specs, s.filter = .qualified) →
      Feijoa.Frontend.Surface.allowsImportName specs m x = false :=
  @Feijoa.Frontend.Surface.allowsImportName_all_qualified

example :
    ∀ {curMod : Feijoa.Frontend.ModName} {specs : List Feijoa.Frontend.Surface.SurfaceImportSpec}
      {aliases : List (Feijoa.Frontend.ModName × Feijoa.Frontend.ModName)},
      Feijoa.Frontend.Surface.buildModAliasesChecked curMod specs = .ok aliases →
      ∀ p ∈ aliases, ∀ q ∈ aliases, p.1 = q.1 → p.2 = q.2 :=
  @Feijoa.Frontend.Surface.buildModAliasesChecked_consistent

#print axioms Feijoa.Frontend.Surface.resolveVisibleUnqual_curMod_wins
#print axioms Feijoa.Frontend.Surface.resolveVisibleUnqual_importedHit_sound
#print axioms Feijoa.Frontend.Surface.resolveVisibleUnqual_blocked_never_importedHit
#print axioms Feijoa.Frontend.Surface.resolveMetaUnqual_curMod_wins
#print axioms Feijoa.Frontend.Surface.resolveMetaUnqual_uniqueImport_sound
#print axioms Feijoa.Frontend.Surface.resolveMetaUnqual_blocked_never_unique
#print axioms Feijoa.Frontend.Surface.allowsImportName_all_qualified
#print axioms Feijoa.Frontend.Surface.buildModAliasesChecked_consistent

/-! ## RFC 8259 JSON Round-Trip (Issue #139) -/

example :
    ∀ (v : Feijoa.CLI.JsonVal) (maxItems : Nat),
      v.wf = true → v.minFuel ≤ maxItems →
      Feijoa.CLI.parseJson v.render maxItems = .ok v :=
  @Feijoa.CLI.parseJson_render

#print axioms Feijoa.CLI.parseJson_render

/-! ## Stage 1 Complete 0-Dimensional Cofibration Satisfaction & Refutation (Issue #147) -/

example :
    ∀ {φ : Feijoa.Syntax.Cof 0},
      Feijoa.Extract.extCofEval0 φ = true →
      Feijoa.Rules.CofEntails (d := 0) [] φ :=
  @Feijoa.Extract.extCofEval0_sound

example :
    ∀ {φ : Feijoa.Syntax.Cof 0},
      Feijoa.Rules.CofEntails (d := 0) [] φ →
      Feijoa.Extract.extCofEval0 φ = true :=
  @Feijoa.Extract.extCofEval0_complete

example :
    ∀ {φ : Feijoa.Syntax.Cof 0},
      Feijoa.Extract.isRefutable0 φ = true →
      Feijoa.Rules.CofEntails (d := 0) [φ] .cbot :=
  @Feijoa.Extract.isRefutable0_sound

example :
    ∀ {φ : Feijoa.Syntax.Cof 0},
      Feijoa.Rules.CofEntails (d := 0) [φ] .cbot →
      Feijoa.Extract.isRefutable0 φ = true :=
  @Feijoa.Extract.isRefutable0_complete

#print axioms Feijoa.Extract.extCofEval0_sound
#print axioms Feijoa.Extract.extCofEval0_complete
#print axioms Feijoa.Extract.isRefutable0_sound
#print axioms Feijoa.Extract.isRefutable0_complete

/-! ## Stage 3 Typed `EnvNames` Binder-Freshness & Linear Accumulator Equivalence (Issue #151) -/

example :
    ∀ {depth d' : Nat} {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy}
      {names : Feijoa.Extract.EnvNames Γ},
      Feijoa.Extract.EnvNames.FreshBelow depth names →
      depth ≤ d' →
      ∀ (m : Feijoa.Extract.IRMem Γ A),
        Feijoa.Extract.lookupVarName names m ≠ Feijoa.Extract.freshVarName d' :=
  @Feijoa.Extract.lookupVarName_ne_fresh_ge

example :
    ∀ {depth : Nat} {Γ : List Feijoa.Extract.IRTy} {A₁ A₂ : Feijoa.Extract.IRTy}
      {names : Feijoa.Extract.EnvNames Γ},
      Feijoa.Extract.EnvNames.FreshBelow depth names →
      ∀ {m₁ : Feijoa.Extract.IRMem Γ A₁} {m₂ : Feijoa.Extract.IRMem Γ A₂},
        Feijoa.Extract.lookupVarName names m₁ = Feijoa.Extract.lookupVarName names m₂ →
        m₁.idx = m₂.idx :=
  @Feijoa.Extract.lookupVarName_idx_injective

example :
    ∀ {depth : Nat} {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy}
      {names : Feijoa.Extract.EnvNames Γ},
      Feijoa.Extract.EnvNames.FreshBelow depth names →
      ∀ (e : Feijoa.Extract.IRExpr Γ A),
        Feijoa.Extract.AllSubenvsFresh depth names e :=
  @Feijoa.Extract.emitIRExpr_allSubenvsFresh

example :
    ∀ {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy}
      (e : Feijoa.Extract.IRExpr Γ A),
      Feijoa.Extract.emitIRExprAST e = Feijoa.Extract.emitIRExprASTSpec e :=
  @Feijoa.Extract.emitIRExprAST_eq_spec

example :
    ∀ (depth : Nat) {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy}
      (names : Feijoa.Extract.EnvNames Γ) (e : Feijoa.Extract.IRExpr Γ A),
      Feijoa.Extract.emitIRExpr depth names e =
        Feijoa.Extract.emitIRExprSpec depth names e :=
  @Feijoa.Extract.emitIRExpr_eq_spec

#print axioms Feijoa.Extract.lookupVarName_ne_fresh_ge
#print axioms Feijoa.Extract.lookupVarName_idx_injective
#print axioms Feijoa.Extract.emitIRExpr_allSubenvsFresh
#print axioms Feijoa.Extract.emitIRExprAST_eq_spec
#print axioms Feijoa.Extract.emitIRExpr_eq_spec

/-! ## Incremental LSP Prefix-Checking & Accepting-Snapshot Soundness (Issue #138) -/

example :
    ∀ {d1 d2 : Feijoa.Frontend.Surface.SurfaceDecl},
      Feijoa.Frontend.Surface.SurfaceDecl.beqNoSpan d1 d2 = true →
      d1.eraseSpan = d2.eraseSpan :=
  @Feijoa.LSP.SurfaceDecl.beqNoSpan_eq

example :
    ∀ {ss1 ss2 : List Feijoa.Frontend.Surface.SurfaceImportSpec},
      Feijoa.Frontend.Surface.SurfaceImportSpecs.beqNoSpan ss1 ss2 = true →
      ss1.map Feijoa.Frontend.Surface.SurfaceImportSpec.eraseSpan =
        ss2.map Feijoa.Frontend.Surface.SurfaceImportSpec.eraseSpan :=
  @Feijoa.LSP.SurfaceImportSpecs.beqNoSpan_eq

example :
    ∀ {env : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {curMod : Feijoa.Frontend.ModName}
      {ss1 ss2 : List Feijoa.Frontend.Surface.SurfaceImportSpec}
      {d1 d2 : Feijoa.Frontend.Surface.SurfaceDecl} {sd : Feijoa.Frontend.CoreDecl},
      ss1.map Feijoa.Frontend.Surface.SurfaceImportSpec.eraseSpan =
        ss2.map Feijoa.Frontend.Surface.SurfaceImportSpec.eraseSpan →
      d1.eraseSpan = d2.eraseSpan →
      Feijoa.Frontend.Surface.checkSurfaceDeclMatches env curMod ss1 d1 sd = .ok () →
      Feijoa.Frontend.Surface.checkSurfaceDeclMatches env curMod ss2 d2 sd = .ok () :=
  @Feijoa.LSP.checkSurfaceDeclMatches_congr

example :
    ∀ {objects : List Feijoa.LSP.ElabMemo} {fuel : Nat}
      {deps : List Feijoa.Frontend.Surface.SurfaceModule}
      {coreDeps : List Feijoa.Frontend.CoreModule} {metaEnv : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {globals : List Feijoa.Frontend.Surface.GlobalInfo} {st : Feijoa.Frontend.CheckState},
      Feijoa.LSP.checkDepsPrefix objects fuel deps = .ok (coreDeps, metaEnv, globals, st) →
      Feijoa.Frontend.Surface.checkSurfaceModsMatches [] deps coreDeps = .ok metaEnv ∧
      Feijoa.Frontend.checkModList fuel Feijoa.Frontend.initCheckState coreDeps = .ok st ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] deps coreDeps metaEnv ∧
      Feijoa.Frontend.checkCoreModules coreDeps fuel = .ok (Feijoa.Frontend.reportOfCheckState coreDeps st) ∧
      Feijoa.Rules.SigWf st.sig :=
  @Feijoa.LSP.checkDepsPrefix_sound

example :
    ∀ {fuel : Nat} {surfaceDeps : List Feijoa.Frontend.Surface.SurfaceModule}
      {coreDeps : List Feijoa.Frontend.CoreModule}
      {metaEnvDeps metaEnvStart metaEnvEnd : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {stDeps stStart stEnd : Feijoa.Frontend.CheckState}
      {rootMod : Feijoa.Frontend.Surface.SurfaceModule} {curMod : Feijoa.Frontend.ModName}
      {impSpecs : List Feijoa.Frontend.Surface.SurfaceImportSpec}
      {prefSurfaceDecls tailSurfaceDecls : List Feijoa.Frontend.Surface.SurfaceDecl}
      {prefCoreDecls : List Feijoa.Frontend.CoreDecl}
      {globalsStart globalsEnd : List Feijoa.Frontend.Surface.GlobalInfo}
      {newCks : List Feijoa.LSP.DeclCheckpoint},
      Feijoa.Frontend.Surface.checkSurfaceModsMatches [] surfaceDeps coreDeps = .ok metaEnvDeps →
      Feijoa.Frontend.checkModList fuel Feijoa.Frontend.initCheckState coreDeps = .ok stDeps →
      rootMod.name = curMod →
      rootMod.effectiveImportSpecs = impSpecs →
      impSpecs.map (·.mod) = rootMod.imports.map Prod.snd →
      rootMod.decls = prefSurfaceDecls ++ tailSurfaceDecls →
      Feijoa.Frontend.Surface.checkSurfaceDeclsMatches curMod impSpecs metaEnvDeps prefSurfaceDecls prefCoreDecls =
        .ok metaEnvStart →
      Feijoa.Frontend.checkModDecls fuel curMod (impSpecs.map (·.mod)) stDeps prefCoreDecls = .ok stStart →
      Feijoa.LSP.checkDeclsIncremental fuel curMod impSpecs globalsStart metaEnvStart stStart tailSurfaceDecls [] =
        .allOk newCks globalsEnd metaEnvEnd stEnd →
      let curCoreMod : Feijoa.Frontend.CoreModule :=
        { name := rootMod.name, imports := rootMod.imports, decls := prefCoreDecls ++ newCks.map (·.coreDecl) }
      let fullRep := Feijoa.Frontend.reportOfCheckState (coreDeps ++ [curCoreMod]) stEnd
      Feijoa.Frontend.Surface.checkSurfaceValidatedModules fuel (surfaceDeps ++ [rootMod]) (coreDeps ++ [curCoreMod]) =
        .ok (metaEnvEnd, fullRep) ∧
      Feijoa.Frontend.Surface.SurfaceModsMatch [] (surfaceDeps ++ [rootMod]) fullRep.modules metaEnvEnd ∧
      (fullRep.decls.map (fun cd => (cd.mod, cd.source)) = Feijoa.Frontend.allSourceDecls fullRep.modules ∧
       fullRep.sig.len = fullRep.decls.length) ∧
      (∀ cd ∈ fullRep.decls,
        fullRep.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ fullRep.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf fullRep.sig ∧
      (Feijoa.Frontend.AssumptionsSound fullRep.sig fullRep.ledger ∧
       ∀ cd ∈ fullRep.decls, cd.assumptions = Feijoa.Frontend.lookupAssumptions fullRep.ledger cd.declId) :=
  @Feijoa.LSP.checkDeclsIncremental_allOk_sound

example :
    ∀ {objects : List Feijoa.LSP.ElabMemo} {st : Feijoa.LSP.ServerState} {uri : String}
      {version? : Option Nat} {text : String} {diag : Feijoa.CLI.Diagnostic},
      Feijoa.LSP.ServerStateInv objects st →
      let out := Feijoa.LSP.recordPreCheckDiagnostic st uri version? text diag
      Feijoa.LSP.ServerStateInv objects out.1 ∧
      (Feijoa.LSP.findSnapshot out.1 uri).map (·.checkedOk) = some false :=
  @Feijoa.LSP.recordPreCheckDiagnostic_preserves_inv

example :
    ∀ {objects : List Feijoa.LSP.ElabMemo} {disk : Feijoa.LSP.WorkspaceDiskMap}
      {st : Feijoa.LSP.ServerState}
      {uri : String} {version? : Option Nat} {text : String},
      Feijoa.LSP.ServerStateInv objects st →
      let (st', _) := Feijoa.LSP.analyzeDocument disk st uri version? text
      Feijoa.LSP.ServerStateInv objects st' ∧
      ((Feijoa.LSP.findSnapshot st' uri).map (·.checkedOk) = some true →
        ∃ (rootMod : Feijoa.Frontend.Surface.SurfaceModule)
          (surfaceMods : List Feijoa.Frontend.Surface.SurfaceModule)
          (coreMods : List Feijoa.Frontend.CoreModule)
          (metaEnv : Feijoa.Frontend.Surface.SurfaceMetaEnv)
          (report : Feijoa.Frontend.CheckCharReport),
          let files := Feijoa.CLI.filesToCharMap (Feijoa.LSP.effectiveFilesFor disk st uri version? text rootMod.name)
          Feijoa.Frontend.Surface.ParsesSurfaceCharSource text.toList rootMod ∧
          rootMod ∈ surfaceMods ∧
          Feijoa.Frontend.Surface.SurfaceModuleGraphValid files rootMod.name surfaceMods ∧
          (∀ m ∈ surfaceMods, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.Surface.ParsesSurfaceCharSource cs m) ∧
          Feijoa.Frontend.Surface.checkSurfaceValidatedModules st.fuel surfaceMods coreMods = .ok (metaEnv, report) ∧
          Feijoa.Frontend.Surface.SurfaceModsMatch [] surfaceMods report.modules metaEnv ∧
          (report.decls.map (fun cd => (cd.mod, cd.source)) = Feijoa.Frontend.allSourceDecls report.modules ∧
           report.sig.len = report.decls.length) ∧
          (∀ cd ∈ report.decls,
            report.sig.lookup cd.declId = some cd.core ∧
            Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
            (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
          Feijoa.Rules.SigWf report.sig ∧
          (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
           ∀ cd ∈ report.decls, cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId)) :=
  @Feijoa.LSP.analyzeDocument_checkedOk_sound

example :
    ∀ {objects : List Feijoa.LSP.ElabMemo} {disk : Feijoa.LSP.WorkspaceDiskMap}
      {st : Feijoa.LSP.ServerState}
      {msg : Feijoa.CLI.JsonVal},
      Feijoa.LSP.ServerStateInv objects st →
      let (st', _) := Feijoa.LSP.handleMessage disk st msg
      Feijoa.LSP.ServerStateInv objects st' ∧
      (∀ snap ∈ st'.docSnapshots, snap.checkedOk = true → Feijoa.LSP.AcceptedSnapshotSound snap) :=
  @Feijoa.LSP.handleMessage_checkedOk_sound

example :
    ∀ {objects : List Feijoa.LSP.ElabMemo} {disk : Feijoa.LSP.WorkspaceDiskMap}
      {st : Feijoa.LSP.ServerState}
      {rawBody : String},
      Feijoa.LSP.ServerStateInv objects st →
      let (st', _) := Feijoa.LSP.handleRawMessage disk st rawBody
      Feijoa.LSP.ServerStateInv objects st' ∧
      (∀ snap ∈ st'.docSnapshots, snap.checkedOk = true → Feijoa.LSP.AcceptedSnapshotSound snap) :=
  @Feijoa.LSP.handleRawMessage_checkedOk_sound

example :
    ∀ {fuel : Nat} {curMod : Feijoa.Frontend.ModName} {impSpecs : List Feijoa.Frontend.Surface.SurfaceImportSpec}
      {ds : List Feijoa.Frontend.Surface.SurfaceDecl} {globals globalsEnd : List Feijoa.Frontend.Surface.GlobalInfo}
      {metaEnv metaEnvEnd : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {st stEnd : Feijoa.Frontend.CheckState} {sds : List Feijoa.Frontend.CoreDecl}
      (revCks : List Feijoa.LSP.DeclCheckpoint),
      Feijoa.Frontend.Surface.elabSurfaceDecls fuel curMod impSpecs globals ds = .ok (sds, globalsEnd) →
      Feijoa.Frontend.Surface.checkSurfaceDeclsMatches curMod impSpecs metaEnv ds sds = .ok metaEnvEnd →
      Feijoa.Frontend.checkModDecls fuel curMod (impSpecs.map (·.mod)) st sds = .ok stEnd →
      ∃ cks, Feijoa.LSP.checkDeclsIncremental fuel curMod impSpecs globals metaEnv st ds revCks =
        .allOk cks globalsEnd metaEnvEnd stEnd :=
  @Feijoa.LSP.checkDeclsIncremental_complete

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)} {root : Feijoa.Frontend.ModName}
      {fuel : Nat} {r : Feijoa.Frontend.Surface.CheckSurfaceReport},
      Feijoa.Frontend.Surface.checkSurfaceCharModules files root fuel = .ok r →
      ∃ (deps : List Feijoa.Frontend.Surface.SurfaceModule) (rootMod : Feijoa.Frontend.Surface.SurfaceModule)
        (coreDeps : List Feijoa.Frontend.CoreModule) (metaEnvDeps : Feijoa.Frontend.Surface.SurfaceMetaEnv)
        (globalsDeps : List Feijoa.Frontend.Surface.GlobalInfo) (stDeps : Feijoa.Frontend.CheckState),
        Feijoa.Frontend.Surface.loadSurfaceModuleGraph (fuel + 64) files root = .ok (deps ++ [rootMod]) ∧
        rootMod.name = root ∧
        Feijoa.LSP.checkDepsPrefix [] fuel deps = .ok (coreDeps, metaEnvDeps, globalsDeps, stDeps) ∧
        Feijoa.Frontend.Surface.checkImportSpecNames rootMod.name globalsDeps rootMod.effectiveImportSpecs = .ok () ∧
        ∃ cks globalsEnd metaEnvEnd stEnd,
          Feijoa.LSP.checkDeclsIncremental fuel rootMod.name rootMod.effectiveImportSpecs
            globalsDeps metaEnvDeps stDeps rootMod.decls [] = .allOk cks globalsEnd metaEnvEnd stEnd :=
  @Feijoa.LSP.checkSurfaceCharModules_coldPath

example :
    ∀ {objects : List Feijoa.LSP.ElabMemo} {disk : Feijoa.LSP.WorkspaceDiskMap}
      {st : Feijoa.LSP.ServerState}
      {uri : String} {version? : Option Nat} {text : String} {root : Feijoa.Frontend.ModName}
      {r : Feijoa.Frontend.Surface.CheckSurfaceReport},
      Feijoa.LSP.ObjectsWritten objects →
      Feijoa.LSP.ServerStateInv objects st →
      (∀ e ∈ st.declPrefixCache, Feijoa.Frontend.modNameEq e.mod root = true → e.checkpoints = []) →
      Feijoa.Frontend.Surface.checkSurfaceCharModules
        (Feijoa.CLI.filesToCharMap (Feijoa.LSP.effectiveFilesFor disk st uri version? text root))
        root st.fuel = .ok r →
      (Feijoa.LSP.findSnapshot (Feijoa.LSP.analyzeDocument disk st uri version? text).1 uri).map
        (·.checkedOk) = some true :=
  @Feijoa.LSP.analyzeDocument_checkedOk_complete_cold

/-! Issue #416: resuming from stored declaration checkpoints accepts what batch accepts -/

example :
    ∀ {fuel : Nat} {curMod : Feijoa.Frontend.ModName}
      {ss impSpecs : List Feijoa.Frontend.Surface.SurfaceImportSpec}
      {metaEnvDeps metaEnvCk metaEnvEnd : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {globalsDeps globalsCk globalsEnd : List Feijoa.Frontend.Surface.GlobalInfo}
      {stDeps stCk stEnd : Feijoa.Frontend.CheckState}
      {ds : List Feijoa.Frontend.Surface.SurfaceDecl} {sds : List Feijoa.Frontend.CoreDecl}
      {pre rest : List Feijoa.LSP.DeclCheckpoint},
      Feijoa.LSP.CheckpointsValid fuel curMod ss metaEnvDeps stDeps (pre ++ rest) metaEnvCk stCk →
      Feijoa.LSP.CheckpointsElab fuel curMod ss globalsDeps (pre ++ rest) globalsCk →
      ss.map Feijoa.Frontend.Surface.SurfaceImportSpec.eraseSpan =
        impSpecs.map Feijoa.Frontend.Surface.SurfaceImportSpec.eraseSpan →
      Feijoa.Frontend.Surface.elabSurfaceDecls fuel curMod impSpecs globalsDeps ds = .ok (sds, globalsEnd) →
      Feijoa.Frontend.Surface.checkSurfaceDeclsMatches curMod impSpecs metaEnvDeps ds sds =
        .ok metaEnvEnd →
      Feijoa.Frontend.checkModDecls fuel curMod (impSpecs.map (·.mod)) stDeps sds = .ok stEnd →
      pre.map (·.surfaceDecl.eraseSpan) = (ds.take pre.length).map Feijoa.Frontend.Surface.SurfaceDecl.eraseSpan →
      ∃ cks stEnd', Feijoa.LSP.checkDeclsIncremental fuel curMod impSpecs
        (match pre.getLast? with | some ck => ck.globalsAfter | none => globalsDeps)
        (match pre.getLast? with | some ck => ck.metaEnvAfter | none => metaEnvDeps)
        (match pre.getLast? with | some ck => ck.checkStateAfter | none => stDeps)
        (ds.drop pre.length) [] = .allOk cks globalsEnd metaEnvEnd stEnd' ∧
        Feijoa.LSP.eraseStateSpans stEnd' = Feijoa.LSP.eraseStateSpans stEnd :=
  @Feijoa.LSP.checkDeclsIncremental_warm_complete

/-! After an import changes, elaborations kept from the last check give the same outcome as
    elaborating everything again -/

example : Feijoa.LSP.ElabMemoInv = fun objects e =>
    Feijoa.LSP.elabModuleWith objects e.fuel e.seen e.surface = .ok (e.core, e.added) := rfl

example (fuel : Nat) (seen : List Feijoa.Frontend.Surface.GlobalInfo)
    (m : Feijoa.Frontend.Surface.SurfaceModule) :
    Feijoa.LSP.elabModuleWith [] fuel seen m =
      (Feijoa.Frontend.Surface.elabSurfaceModule fuel seen m).map
        fun (core, globals') => (core, globals'.take m.decls.length) := rfl

example :
    ∀ {objects : List Feijoa.LSP.ElabMemo} {fuel : Nat} {memo : List Feijoa.LSP.ElabMemo}
      {blocks : List Feijoa.Frontend.Surface.ElabBlock} {mods : List Feijoa.Frontend.Surface.SurfaceModule},
      (∀ e ∈ memo, Feijoa.LSP.ElabMemoInv objects e) →
      (∀ e ∈ (Feijoa.LSP.elabDepModulesMemo objects fuel memo blocks mods).1, Feijoa.LSP.ElabMemoInv objects e) ∧
        (Feijoa.LSP.elabDepModulesMemo objects fuel memo blocks mods).2.2 =
          Feijoa.LSP.elabDepModulesWithGlobals objects fuel blocks mods :=
  @Feijoa.LSP.elabDepModulesMemo_eq

/-! `feijoa lsp` starts in a state of which the theorems about it hold, whatever its object files
    hold. Files that hold what the elaborator gives change no answer about the imports. -/

example :
    ∀ (fuel : Nat) (objects : List Feijoa.LSP.ElabMemo),
      Feijoa.LSP.ServerStateInv objects (Feijoa.LSP.startServerState fuel objects) :=
  @Feijoa.LSP.startServerState_inv

/-! Its loop keeps a `Session`, which holds a state together with the proof that the server reaches it. -/

example :
    ∀ {objects : List Feijoa.LSP.ElabMemo} (s : Feijoa.LSP.Session objects),
      Feijoa.LSP.ServerStateInv objects s.st :=
  @Feijoa.LSP.Session.inv

example : Feijoa.LSP.ObjectsFaithful = fun objects =>
    ∀ e ∈ objects, Feijoa.LSP.ElabMemoInv [] e := rfl

example :
    ∀ {objects : List Feijoa.LSP.ElabMemo}, Feijoa.LSP.ObjectsFaithful objects →
      ∀ (fuel : Nat) (deps : List Feijoa.Frontend.Surface.SurfaceModule),
        Feijoa.LSP.checkDepsPrefix objects fuel deps = Feijoa.LSP.checkDepsPrefix [] fuel deps :=
  @Feijoa.LSP.checkDepsPrefix_faithful

-- And they do hold it, if `feijoa elaborate` wrote them and no two different files or sources
-- among those that it and the server read have the same digest.
example :
    ∀ {objects : List Feijoa.LSP.ElabMemo},
      Feijoa.LSP.ObjectsWritten objects → Feijoa.LSP.ObjectsFaithful objects :=
  @Feijoa.LSP.ObjectsWritten.faithful

example : Feijoa.LSP.ObjectsWritten [] := Feijoa.LSP.ObjectsWritten.nil

example (objects : List Feijoa.LSP.ElabMemo) :
    Feijoa.LSP.ObjectsWritten objects ↔
      ∃ files sources, Feijoa.CLI.NoCollision files ∧
        (∀ a ∈ sources, ∀ b ∈ sources, Feijoa.CLI.sourceDigest a = Feijoa.CLI.sourceDigest b → a = b) ∧
        ∀ e ∈ objects, ∃ interfaces c cs,
        Feijoa.LSP.ReadFrom files interfaces ∧ Feijoa.LSP.CoreWritten files sources c ∧ cs ∈ sources ∧
        Feijoa.LSP.elabOfObject interfaces c cs = some e := Iff.rfl

example (files : List ByteArray) (sources : List (List Char)) (c : Feijoa.Frontend.ObjectFile.CoreFile) :
    Feijoa.LSP.CoreWritten files sources c ↔
      ∃ fuel interfaces cs same program interface core,
        Feijoa.LSP.ReadFrom files interfaces ∧ cs ∈ sources ∧ interface ∈ files ∧
        Feijoa.CLI.objectFiles fuel interfaces cs same program = .ok (interface, core) ∧
        Feijoa.Frontend.ObjectFile.decodeCore core = .ok c := Iff.rfl

example (files : List ByteArray) (interfaces : List (Feijoa.Frontend.ObjectFile.Interface × ByteArray)) :
    Feijoa.LSP.ReadFrom files interfaces ↔
      ∀ x ∈ interfaces, ∃ b ∈ files,
        Feijoa.Frontend.ObjectFile.decodeInterface b = .ok x.1 ∧ x.2 = Feijoa.CLI.sha256 b := Iff.rfl

example :
    ∀ {fuel : Nat} {curMod : Feijoa.Frontend.ModName}
      {impSpecs : List Feijoa.Frontend.Surface.SurfaceImportSpec} {known : List Feijoa.LSP.DeclCheckpoint}
      {globals gEnd : List Feijoa.Frontend.Surface.GlobalInfo} {metaEnv : Feijoa.Frontend.Surface.SurfaceMetaEnv}
      {st : Feijoa.Frontend.CheckState} {ds : List Feijoa.Frontend.Surface.SurfaceDecl}
      {revCks : List Feijoa.LSP.DeclCheckpoint},
      Feijoa.LSP.CheckpointsElab fuel curMod impSpecs globals known gEnd →
      Feijoa.LSP.checkDeclsKnown fuel curMod impSpecs known globals metaEnv st ds revCks =
        Feijoa.LSP.checkDeclsIncremental fuel curMod impSpecs globals metaEnv st ds revCks :=
  @Feijoa.LSP.checkDeclsKnown_eq

/-! Issue #439: checking ignores declaration spans, so reused checkpoints of moved declarations
    agree with batch -/

example :
    ∀ {syms : List Feijoa.Frontend.SymEntry} {curMod : Feijoa.Frontend.ModName}
      {impMods : List Feijoa.Frontend.ModName} {sd : Feijoa.Frontend.CoreDecl}
      {d : Feijoa.Syntax.Decl} (s : Feijoa.Frontend.Span),
      Feijoa.Frontend.elabDecl syms curMod impMods sd = .ok d →
      Feijoa.Frontend.elabDecl syms curMod impMods { sd with span := s } = .ok d :=
  @Feijoa.LSP.elabDecl_respan

example :
    ∀ {fuel : Nat} {curMod : Feijoa.Frontend.ModName} {impMods : List Feijoa.Frontend.ModName}
      {st1 st2 st1' : Feijoa.Frontend.CheckState} {sds1 sds2 : List Feijoa.Frontend.CoreDecl},
      Feijoa.LSP.eraseStateSpans st1 = Feijoa.LSP.eraseStateSpans st2 →
      sds1.map Feijoa.LSP.eraseCoreDeclSpan = sds2.map Feijoa.LSP.eraseCoreDeclSpan →
      Feijoa.Frontend.checkModDecls fuel curMod impMods st1 sds1 = .ok st1' →
      ∃ st2', Feijoa.Frontend.checkModDecls fuel curMod impMods st2 sds2 = .ok st2' ∧
        Feijoa.LSP.eraseStateSpans st1' = Feijoa.LSP.eraseStateSpans st2' :=
  @Feijoa.LSP.checkModDecls_eraseSpans

example :
    ∀ {curMod : Feijoa.Frontend.ModName} {ss : List Feijoa.Frontend.Surface.SurfaceImportSpec}
      {env envEnd : Feijoa.Frontend.Surface.SurfaceMetaEnv} {ds1 ds2 : List Feijoa.Frontend.Surface.SurfaceDecl}
      {sds1 sds2 : List Feijoa.Frontend.CoreDecl},
      ds1.map Feijoa.Frontend.Surface.SurfaceDecl.eraseSpan = ds2.map Feijoa.Frontend.Surface.SurfaceDecl.eraseSpan →
      sds1.map Feijoa.LSP.eraseCoreDeclSpan = sds2.map Feijoa.LSP.eraseCoreDeclSpan →
      Feijoa.Frontend.Surface.checkSurfaceDeclsMatches curMod ss env ds1 sds1 = .ok envEnd →
      Feijoa.Frontend.Surface.checkSurfaceDeclsMatches curMod ss env ds2 sds2 = .ok envEnd :=
  @Feijoa.LSP.checkSurfaceDeclsMatches_eraseSpans

example :
    ∀ {fuel : Nat} {mod : Feijoa.Frontend.ModName} {ss : List Feijoa.Frontend.Surface.SurfaceImportSpec}
      {globals : List Feijoa.Frontend.Surface.GlobalInfo} {d1 d2 : Feijoa.Frontend.Surface.SurfaceDecl}
      {sd : Feijoa.Frontend.CoreDecl} {gi : Feijoa.Frontend.Surface.GlobalInfo},
      d1.eraseSpan = d2.eraseSpan →
      Feijoa.Frontend.Surface.elabSurfaceDecl fuel mod ss globals d1 = .ok (sd, gi) →
      Feijoa.Frontend.Surface.elabSurfaceDecl fuel mod ss globals d2 = .ok ({ sd with span := d2.span }, gi) :=
  @Feijoa.LSP.elabSurfaceDecl_respan

example :
    ∀ {fuel : Nat} {mod : Feijoa.Frontend.ModName} {ss : List Feijoa.Frontend.Surface.SurfaceImportSpec}
      {g gEnd : List Feijoa.Frontend.Surface.GlobalInfo} {ds1 ds2 : List Feijoa.Frontend.Surface.SurfaceDecl}
      {sds1 : List Feijoa.Frontend.CoreDecl},
      ds1.map Feijoa.Frontend.Surface.SurfaceDecl.eraseSpan = ds2.map Feijoa.Frontend.Surface.SurfaceDecl.eraseSpan →
      Feijoa.Frontend.Surface.elabSurfaceDecls fuel mod ss g ds1 = .ok (sds1, gEnd) →
      ∃ sds2, Feijoa.Frontend.Surface.elabSurfaceDecls fuel mod ss g ds2 = .ok (sds2, gEnd) ∧
        sds1.map Feijoa.LSP.eraseCoreDeclSpan = sds2.map Feijoa.LSP.eraseCoreDeclSpan :=
  @Feijoa.LSP.elabSurfaceDecls_eraseSpans

#print axioms Feijoa.LSP.SurfaceDecl.beqNoSpan_eq
#print axioms Feijoa.LSP.SurfaceImportSpecs.beqNoSpan_eq
#print axioms Feijoa.LSP.checkSurfaceDeclMatches_congr
#print axioms Feijoa.LSP.checkDepsPrefix_sound
#print axioms Feijoa.LSP.checkDeclsIncremental_allOk_sound
#print axioms Feijoa.LSP.recordPreCheckDiagnostic_preserves_inv
#print axioms Feijoa.LSP.analyzeDocument_checkedOk_sound
#print axioms Feijoa.LSP.handleMessage_checkedOk_sound
#print axioms Feijoa.LSP.handleRawMessage_checkedOk_sound
#print axioms Feijoa.LSP.Session.inv
#print axioms Feijoa.LSP.checkDeclsIncremental_complete
#print axioms Feijoa.LSP.checkSurfaceCharModules_coldPath
#print axioms Feijoa.LSP.analyzeDocument_checkedOk_complete_cold
#print axioms Feijoa.LSP.checkDeclsIncremental_warm_complete
#print axioms Feijoa.LSP.elabDepModulesMemo_eq
#print axioms Feijoa.LSP.checkDeclsKnown_eq
#print axioms Feijoa.LSP.checkDepsPrefix_faithful
#print axioms Feijoa.LSP.ObjectsWritten.faithful
#print axioms Feijoa.LSP.elabDecl_respan
#print axioms Feijoa.LSP.checkModDecls_eraseSpans
#print axioms Feijoa.LSP.checkSurfaceDeclsMatches_eraseSpans
#print axioms Feijoa.LSP.elabSurfaceDecl_respan
#print axioms Feijoa.LSP.elabSurfaceDecls_eraseSpans

/-! ## Issue #150: `ElabIR` Binder-Hygiene / Hint-Reconstruction Specs -/

example :
    ∀ (ctx : List Feijoa.Frontend.Name) (nm : Feijoa.Frontend.Name),
      (Feijoa.Frontend.lookupLocal ctx nm).map Fin.val = Feijoa.Frontend.Surface.lookupNameIdx nm ctx :=
  @Feijoa.Frontend.Surface.lookupLocal_val_eq_lookupNameIdx

#print axioms Feijoa.Frontend.Surface.lookupLocal_val_eq_lookupNameIdx

/-! ## Issue #221: Per-Document LSP Transitive Import Resolution & Batch Parity -/

example :
    ∀ {Mod Key Path RealPath Uri Err : Type} [DecidableEq Key]
      (keyOf : Mod → Key) (limit : Nat)
      (resolve₁ resolve₂ : Key → Feijoa.CLI.ResolveImportResult Path RealPath Key)
      (readContent₁ readContent₂ : Key → Path → Option String → Except Err String)
      (parseImps : String → List Mod)
      (mkUri : RealPath → Uri)
      (mkAmbigErr : Mod → Path → Path → Err)
      (mkLimitErr : Nat → Mod → Err)
      (Reach : Key → Prop),
      (∀ k, Reach k → resolve₁ k = resolve₂ k) →
      (∀ k p oc, Reach k → readContent₁ k p oc = readContent₂ k p oc) →
      (∀ k path entry content, Reach k →
        (resolve₁ k = .offered path entry ∨ resolve₁ k = .nonOfferFallback path entry) →
        readContent₁ k path entry.content? = .ok content →
        ∀ imp ∈ parseImps content, Reach (keyOf imp)) →
      ∀ (rem : Nat) (worklist : List Mod) (seen : List Key) (loaded : List (Key × (Uri × String))),
        (∀ imp ∈ worklist, Reach (keyOf imp)) →
        Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve₁ readContent₁ parseImps mkUri
          mkAmbigErr mkLimitErr rem worklist seen loaded =
        Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve₂ readContent₂ parseImps mkUri
          mkAmbigErr mkLimitErr rem worklist seen loaded :=
  @Feijoa.CLI.loadTransitiveImportsFrom_unreached_congr

example :
    ∀ {Mod Key Path RealPath Uri Err : Type} [DecidableEq Key]
      (keyOf : Mod → Key) (limit rem : Nat)
      (resolve : Key → Feijoa.CLI.ResolveImportResult Path RealPath Key)
      (readContent : Key → Path → Option String → Except Err String)
      (parseImps : String → List Mod)
      (mkUri : RealPath → Uri)
      (mkAmbigErr : Mod → Path → Path → Err)
      (mkLimitErr : Nat → Mod → Err)
      {worklist : List Mod} {seen : List Key} {loaded : List (Key × (Uri × String))}
      {imp : Mod} {rest : List Mod} {ambMod : Key}
      {p1 p2 : Path} {e1 e2 : Feijoa.CLI.FileEntry RealPath},
      Feijoa.CLI.dropSeenImportsBy keyOf seen worklist = imp :: rest →
      resolve (keyOf imp) = .ambiguous ambMod (p1, e1) (p2, e2) →
      Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve readContent parseImps mkUri
        mkAmbigErr mkLimitErr (rem + 1) worklist seen loaded =
      .error (mkAmbigErr imp p1 p2) :=
  @Feijoa.CLI.loadTransitiveImportsFrom_ambiguous_head

example :
    ∀ {Mod Key Path RealPath Uri Err : Type} [DecidableEq Key]
      (keyOf : Mod → Key) (limit rem : Nat)
      (resolve : Key → Feijoa.CLI.ResolveImportResult Path RealPath Key)
      (readContent : Key → Path → Option String → Except Err String)
      (parseImps : String → List Mod)
      (mkUri : RealPath → Uri)
      (mkAmbigErr : Mod → Path → Path → Err)
      (mkLimitErr : Nat → Mod → Err)
      (imps : List Mod) (rootKey : Key) (rootVal : Uri × String),
      let lspRes := Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve readContent parseImps
        mkUri mkAmbigErr mkLimitErr rem imps [rootKey] []
      let batchRes := Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve readContent parseImps
        mkUri mkAmbigErr mkLimitErr rem imps [rootKey] [(rootKey, rootVal)]
      batchRes = lspRes.map (· ++ [(rootKey, rootVal)]) ∧
        ∀ loaded, lspRes = .ok loaded →
          ∀ k, ((loaded ++ [(rootKey, rootVal)]).find? (fun p => decide (p.1 = k))).map (fun p => p.2.2) =
            (if k = rootKey then some rootVal.2
             else (loaded.find? (fun p => decide (p.1 = k))).map (fun p => p.2.2)) :=
  @Feijoa.CLI.loadTransitiveImportsFrom_batch_lsp_agrees

#print axioms Feijoa.CLI.loadTransitiveImportsFrom_unreached_congr
#print axioms Feijoa.CLI.loadTransitiveImportsFrom_ambiguous_head
#print axioms Feijoa.CLI.loadTransitiveImportsFrom_batch_lsp_agrees

example : ∀ (F : Feijoa.Extract.Fold) (k : Nat),
    ∃ t : Feijoa.Syntax.Tm 0 0, t.StoredIn (k + 1) ∧ 2 ^ k ≤ Feijoa.Syntax.Tm.fold.steps F 0 t :=
  @Feijoa.Syntax.Tm.size_not_bounded_by_stored
#print axioms Feijoa.Syntax.Tm.size_not_bounded_by_stored

/-! ## The comparison with a table (ADR-44, #677): the same answers, and few steps -/

example :
    ∀ [Feijoa.Kernel.GlueCmp] (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d)
      (Γ : Feijoa.Syntax.Ctx d n) (A B : Feijoa.Syntax.Ty d n),
      Feijoa.Kernel.OutcomeLe (Feijoa.Kernel.convTyWith true fuel S Φ Γ A B) (Feijoa.Kernel.convTy fuel S Φ Γ A B) :=
  @Feijoa.Kernel.convTyWith_le_convTy

example :
    ∀ [Feijoa.Kernel.GlueCmp] (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d)
      (Γ : Feijoa.Syntax.Ctx d n) (t u : Feijoa.Syntax.Tm d n) (A : Feijoa.Syntax.Ty d n),
      Feijoa.Kernel.OutcomeLe (Feijoa.Kernel.convTmWith true fuel S Φ Γ t u A)
        (Feijoa.Kernel.convTm fuel S Φ Γ t u A) :=
  @Feijoa.Kernel.convTmWith_le_convTm

example :
    ∀ [Feijoa.Kernel.GlueCmp] (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d)
      (Γ : Feijoa.Syntax.Ctx d n) (A B : Feijoa.Syntax.Ty d n),
      Feijoa.Kernel.OutcomeEv (Feijoa.Kernel.convTy fuel S Φ Γ A B) fun F =>
        Feijoa.Kernel.convTyWith true F S Φ Γ A B :=
  @Feijoa.Kernel.convTy_ev_convTyWith

example :
    ∀ [Feijoa.Kernel.GlueCmp] (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d)
      (Γ : Feijoa.Syntax.Ctx d n) (t u : Feijoa.Syntax.Tm d n) (A : Feijoa.Syntax.Ty d n),
      Feijoa.Kernel.OutcomeEv (Feijoa.Kernel.convTm fuel S Φ Γ t u A) fun F =>
        Feijoa.Kernel.convTmWith true F S Φ Γ t u A :=
  @Feijoa.Kernel.convTm_ev_convTmWith

example :
    ∀ [Feijoa.Kernel.GlueCmp] (fuel : Nat) (S : Feijoa.Syntax.Sig) (q : Feijoa.Kernel.Question),
      let T := (q.stored fuel S Feijoa.Kernel.Stored.start).2
      T.answers.questions.Nodup ∧
        T.limit * T.limit ≤ 4194304 + 1024 * T.steps ∧
        T.steps ≤ Feijoa.Kernel.Stored.paid T.answers.questions + Feijoa.Kernel.Stored.freeAnswers +
          T.large * T.large / 256 + T.again + fuel :=
  @Feijoa.Kernel.Question.stored_steps_le

example : ∀ q : Feijoa.Kernel.Question, Feijoa.Kernel.Question.hash.steps q ≤ 7 * q.nodes + 12 :=
  @Feijoa.Kernel.Question.hash_steps_le

example : ∀ (k : Nat) (q : Feijoa.Kernel.Question),
    Feijoa.Kernel.Question.trim.steps k q ≤ (q.vars + 16) * k + 8 * q.vars + 32 :=
  @Feijoa.Kernel.Question.trim_steps_le

example : ∀ {k : Nat} {q : Feijoa.Kernel.Question}, q.trim k = none → k ≤ q.nodes :=
  @Feijoa.Kernel.Question.le_nodes_of_trim

example : ∀ {k : Nat} {q q' : Feijoa.Kernel.Question}, q.trim k = some q' →
    Feijoa.Kernel.Question.hash.steps q' ≤ 7 * k + 12 :=
  @Feijoa.Kernel.Question.hash_steps_of_trim

example :
    ∀ [cmp : Feijoa.Kernel.GlueCmp], cmp.head = .terms → ∀ (S : Feijoa.Syntax.Sig) (fuel : Nat) (fast : Bool),
      Feijoa.Kernel.CallsOk (fun Φ Γ A B => Feijoa.Kernel.convTyWith fast fuel S Φ Γ A B)
        (fun Φ Γ t u A => Feijoa.Kernel.convTmWith fast fuel S Φ Γ t u A)
        (fun Φ Γ t u => Feijoa.Kernel.convNeutWith fast fuel S Φ Γ t u) :=
  @Feijoa.Kernel.conv_tren

example :
    ∀ [cmp : Feijoa.Kernel.GlueCmp], cmp.head = .terms → ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig)
      {k : Nat} {q q' : Feijoa.Kernel.Question} (e : q.trim k = some q'),
      q.direct fuel S = q.trim_answer e ▸ q'.direct fuel S :=
  @Feijoa.Kernel.Question.trim_direct

#print axioms Feijoa.Kernel.convTyWith_le_convTy
#print axioms Feijoa.Kernel.convTmWith_le_convTm
#print axioms Feijoa.Kernel.convTy_ev_convTyWith
#print axioms Feijoa.Kernel.convTm_ev_convTmWith
#print axioms Feijoa.Kernel.Question.stored_steps_le
#print axioms Feijoa.Kernel.Question.hash_steps_le
#print axioms Feijoa.Kernel.Question.trim_steps_le
#print axioms Feijoa.Kernel.Question.le_nodes_of_trim
#print axioms Feijoa.Kernel.Question.hash_steps_of_trim
#print axioms Feijoa.Kernel.conv_tren
#print axioms Feijoa.Kernel.Question.trim_direct

end Feijoa.Audit

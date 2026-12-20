module

public import Feijoa.Syntax.FastSubst.Defs

@[expose] public section

/-!
# The shape of the term substitution and the shift (issues #387, #389)

`FastTSub.applyVar` is the variable case of `{Ty,Tm}.tsubstFastAt`. Each equation below states, for
one substitution that carries terms, what it does to a variable under `dd` dimension and `td` term
binders: a bound variable stays as it is, and a hit is exactly one `shiftTerm dd td`, one pass that
moves the substituted term under all `td` binders at once. `Feijoa/Audit.lean` pins these together
with the binder equations of `tsubstFastAt` below and the cases of `shiftTerm` in `FastSubst/Sound.lean`,
and checks that each is proved by `rfl`. A definitional proof is what makes them a guard on the
cost: a substitution that shifts once per binder computes the same terms, so an extensional proof
of these statements would still go through, but it does not unfold to `shiftTerm dd td`.

Issue #389 retired the step-counted sources and their step counts (ADR-25). The equations below, all checked
to be `rfl`, are what remains of those counts: the binder and variable cases of `tsubstFastAt` (one
shift per substituted term) and every case of `shiftDT` (one pass per node).
-/

namespace Feijoa.Syntax

theorem FastTSub.applyVar_single {d0 m0 d n : Nat} (u : Tm d0 m0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 1 + td = n) (x : Fin n) :
    (FastTSub.single u).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if h0 : x.val = td then shiftTerm dd td hd u
      else .var ⟨x.val - 1, by omega⟩ := rfl

theorem FastTSub.applyVar_pair2 {d0 m0 d n : Nat} (u1 u0 : Tm d0 m0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 2 + td = n) (x : Fin n) :
    (FastTSub.pair2 u1 u0).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if h0 : x.val = td then shiftTerm dd td hd u0
      else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
      else .var ⟨x.val - 2, by omega⟩ := rfl

theorem FastTSub.applyVar_pair3 {d0 m0 d n : Nat} (u2 u1 u0 : Tm d0 m0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 3 + td = n) (x : Fin n) :
    (FastTSub.pair3 u2 u1 u0).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if h0 : x.val = td then shiftTerm dd td hd u0
      else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
      else if h2 : x.val = td + 2 then shiftTerm dd td hd u2
      else .var ⟨x.val - 3, by omega⟩ := rfl

theorem FastTSub.applyVar_replace0 {d0 m0 d n : Nat} (u : Tm d0 (m0 + 1)) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 1 + td = n) (x : Fin n) :
    (FastTSub.replace0 u).applyVar dd td hd hn x =
      if _hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if _h0 : x.val = td then shiftTerm dd td hd u
      else .var ⟨x.val, by omega⟩ := rfl

theorem FastTSub.applyVar_head {d0 m0 d n : Nat} (k : Nat) (u : Tm d0 (m0 + k + 1)) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 1 + td = n) (x : Fin n) :
    (FastTSub.head k u).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if _h0 : x.val = td then shiftTerm dd td hd u
      else .var ⟨x.val + k, by omega⟩ := rfl

theorem FastTSub.applyVar_spine {d0 m0 k d n : Nat} (args : Array (Tm d0 m0))
    (hlen : args.size = k) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + k + td = n) (x : Fin n) :
    (FastTSub.spine args hlen).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if hsp : x.val < td + args.size then
        shiftTerm dd td hd (args[td + args.size - 1 - x.val]'(by omega))
      else .var ⟨x.val - args.size, by omega⟩ := rfl

/-! ## The binder and variable cases of `tsubstFastAt` (issue #387)

Each binder case passes the substitution on unchanged under `td + k` term or `dd + 1` dimension
binders, and the variable case is one `FastTSub.applyVar`. These were `FastSubst/Sound.lean`'s
equation lemmas while `tsubstFastAt` ran a step-counted source; they moved here when it became
plain recursion (#389). -/

theorem Ty.tsubstFastAt_pi {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A B} :
    Ty.tsubstFastAt s dd td hd hn (.pi A B) =
      .pi (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Ty.tsubstFastAt_sigma {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A B} :
    Ty.tsubstFastAt s dd td hd hn (.sigma A B) =
      .sigma (A.tsubstFastAt s dd td hd hn) (B.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Ty.tsubstFastAt_pathP {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A a0 a1} :
    Ty.tsubstFastAt s dd td hd hn (.pathP A a0 a1) =
      .pathP (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) := rfl

theorem Ty.tsubstFastAt_quot {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A R} :
    Ty.tsubstFastAt s dd td hd hn (.quot A R) =
      .quot (A.tsubstFastAt s dd td hd hn) (R.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) := rfl

theorem Tm.tsubstFastAt_var {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {x} :
    Tm.tsubstFastAt s dd td hd hn (.var x) =
      s.applyVar dd td hd hn x := rfl

theorem Tm.tsubstFastAt_emptyRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C t} :
    Tm.tsubstFastAt s dd td hd hn (.emptyRec C t) =
      .emptyRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_boolRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C t u0 u1} :
    Tm.tsubstFastAt s dd td hd hn (.boolRec C t u0 u1) =
      .boolRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn) (u0.tsubstFastAt s dd td hd hn) (u1.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_natRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C z sTerm t} :
    Tm.tsubstFastAt s dd td hd hn (.natRec C z sTerm t) =
      .natRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn) (sTerm.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_sumRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C u v t} :
    Tm.tsubstFastAt s dd td hd hn (.sumRec C u v t) =
      .sumRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (u.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (v.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (t.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_lam {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A t} :
    Tm.tsubstFastAt s dd td hd hn (.lam A t) =
      .lam (A.tsubstFastAt s dd td hd hn) (t.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Tm.tsubstFastAt_plam {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {t} :
    Tm.tsubstFastAt s dd td hd hn (.plam t) =
      .plam (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) := rfl

theorem Tm.tsubstFastAt_com {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A r r' φ t b} :
    Tm.tsubstFastAt s dd td hd hn (.com A r r' φ t b) =
      .com (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' φ (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_fhcom {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A r r' φ t b} :
    Tm.tsubstFastAt s dd td hd hn (.fhcom A r r' φ t b) =
      .fhcom (A.tsubstFastAt s dd td hd hn) r r' φ (t.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (b.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cPi {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a b} :
    Tm.tsubstFastAt s dd td hd hn (.cPi a b) =
      .cPi (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Tm.tsubstFastAt_cSigma {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a b} :
    Tm.tsubstFastAt s dd td hd hn (.cSigma a b) =
      .cSigma (a.tsubstFastAt s dd td hd hn) (b.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) := rfl

theorem Tm.tsubstFastAt_cPathP {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a a0 a1} :
    Tm.tsubstFastAt s dd td hd hn (.cPathP a a0 a1) =
      .cPathP (a.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (a0.tsubstFastAt s dd td hd hn) (a1.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_listRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C z c xs} :
    Tm.tsubstFastAt s dd td hd hn (.listRec C z c xs) =
      .listRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (z.tsubstFastAt s dd td hd hn) (c.tsubstFastAt s dd (td + 3) hd (eq_addk 3 hn)) (xs.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_s1Rec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C b l x} :
    Tm.tsubstFastAt s dd td hd hn (.s1Rec C b l x) =
      .s1Rec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (b.tsubstFastAt s dd td hd hn) (l.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) (x.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_suspRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C nTerm sTerm m x} :
    Tm.tsubstFastAt s dd td hd hn (.suspRec C nTerm sTerm m x) =
      .suspRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (nTerm.tsubstFastAt s dd td hd hn) (sTerm.tsubstFastAt s dd td hd hn) (m.tsubstFastAt s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)) (x.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_coeHit {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A r r' b} :
    Tm.tsubstFastAt s dd td hd hn (.coeHit A r r' b) =
      .coeHit (A.tsubstFastAt s (dd + 1) td (eq_addk 1 hd) hn) r r' (b.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_truncRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C f sq x} :
    Tm.tsubstFastAt s dd td hd hn (.truncRec C f sq x) =
      .truncRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (sq.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_idRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {A a0 C dTerm e} :
    Tm.tsubstFastAt s dd td hd hn (.idRec A a0 C dTerm e) =
      .idRec (A.tsubstFastAt s dd td hd hn) (a0.tsubstFastAt s dd td hd hn) (C.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) (dTerm.tsubstFastAt s dd td hd hn) (e.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_quotRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {C f eq tr x} :
    Tm.tsubstFastAt s dd td hd hn (.quotRec C f eq tr x) =
      .quotRec (C.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (f.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (eq.tsubstFastAt s dd td hd hn) (tr.tsubstFastAt s dd td hd hn) (x.tsubstFastAt s dd td hd hn) := rfl

theorem Tm.tsubstFastAt_cQuot {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {a r} :
    Tm.tsubstFastAt s dd td hd hn (.cQuot a r) =
      .cQuot (a.tsubstFastAt s dd td hd hn) (r.tsubstFastAt s dd (td + 2) hd (eq_addk 2 hn)) := rfl

theorem Tm.tsubstFastAt_pushoutRec {d0 m0 n0 d n : Nat} (s : FastTSub d0 m0 n0) (dd td : Nat) (hd : d0 + dd = d) (hn : n0 + td = n) {M fl fr fg x} :
    Tm.tsubstFastAt s dd td hd hn (.pushoutRec M fl fr fg x) =
      .pushoutRec (M.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (fl.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (fr.tsubstFastAt s dd (td + 1) hd (eq_addk 1 hn)) (fg.tsubstFastAt s (dd + 1) (td + 1) (eq_addk 1 hd) (eq_addk 1 hn)) (x.tsubstFastAt s dd td hd hn) := rfl

/-! ## The cases of `shiftDT` and `Cof.dshiftAt` (issue #389)

One equation per constructor: each field is shifted by exactly one recursive call, with the cutoff
raised under a binder, and the result is rebuilt with the same constructor. A definition that
traverses a field twice, say `(f.shiftDT …).shiftDT 0 0 _ 0 0 _` in the `app` case, computes the
same terms but no longer unfolds to these right-hand sides, so the `rfl` check in
`Feijoa/Audit.lean` rejects it. Together they replace `shiftDTM_cost`, which counted one step per
node and cofibration node until the step counts were retired. `Cof.dshiftAt_call` is in
`FastSubst/Sound.lean`, whose proofs use it. -/

theorem Cof.dshiftAt_ceq {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {r s} :
    Cof.dshiftAt dcut ddelta hd (.ceq r s) =
      .ceq (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd) := rfl

theorem Cof.dshiftAt_cor {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {a b} :
    Cof.dshiftAt dcut ddelta hd (.cor a b) =
      .cor (a.dshiftAt dcut ddelta hd) (b.dshiftAt dcut ddelta hd) := rfl

theorem Cof.dshiftAt_cand {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') {a b} :
    Cof.dshiftAt dcut ddelta hd (.cand a b) =
      .cand (a.dshiftAt dcut ddelta hd) (b.dshiftAt dcut ddelta hd) := rfl

theorem Ty.shiftDT_empty {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn .empty =
      .empty := rfl

theorem Ty.shiftDT_unit {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn .unit =
      .unit := rfl

theorem Ty.shiftDT_bool {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn .bool =
      .bool := rfl

theorem Ty.shiftDT_nat {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn .nat =
      .nat := rfl

theorem Ty.shiftDT_sum {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.sum A B) =
      .sum (A.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_pi {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.pi A B) =
      .pi (A.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Ty.shiftDT_sigma {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.sigma A B) =
      .sigma (A.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Ty.shiftDT_pathP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A a0 a1} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.pathP A a0 a1) =
      .pathP (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_u {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.u l) =
      .u l := rfl

theorem Ty.shiftDT_el {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.el a) =
      .el (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_glue {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ T e B} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.glue φ T e B) =
      .glue (φ.dshiftAt dcut ddelta hd) (T.shiftDT dcut ddelta hd tcut tdelta hn) (e.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_list {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.list A) =
      .list (A.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_s1 {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn .s1 =
      .s1 := rfl

theorem Ty.shiftDT_susp {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.susp A) =
      .susp (A.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_trunc {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.trunc A) =
      .trunc (A.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_id {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A a0 a1} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.id A a0 a1) =
      .id (A.shiftDT dcut ddelta hd tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Ty.shiftDT_quot {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A R} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.quot A R) =
      .quot (A.shiftDT dcut ddelta hd tcut tdelta hn) (R.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) := rfl

theorem Ty.shiftDT_pushout {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A B C f g} :
    Ty.shiftDT dcut ddelta hd tcut tdelta hn (.pushout A B C f g) =
      .pushout (A.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) (C.shiftDT dcut ddelta hd tcut tdelta hn) (f.shiftDT dcut ddelta hd tcut tdelta hn) (g.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_var {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {x} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.var x) =
      if _h : x.val < tcut then .var ⟨x.val, by omega⟩ else .var ⟨x.val + tdelta, by omega⟩ := rfl

theorem Tm.shiftDT_const {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {c ls} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.const c ls) =
      .const c ls := rfl

theorem Tm.shiftDT_emptyRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.emptyRec C t) =
      .emptyRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_tt {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn .tt =
      .tt := rfl

theorem Tm.shiftDT_true {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn .true =
      .true := rfl

theorem Tm.shiftDT_false {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn .false =
      .false := rfl

theorem Tm.shiftDT_boolRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C t u0 u1} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.boolRec C t u0 u1) =
      .boolRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (t.shiftDT dcut ddelta hd tcut tdelta hn) (u0.shiftDT dcut ddelta hd tcut tdelta hn) (u1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_zero {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn .zero =
      .zero := rfl

theorem Tm.shiftDT_natLit {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {k} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.natLit k) =
      .natLit k := rfl

theorem Tm.shiftDT_succ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.succ t) =
      .succ (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_natRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C z s t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.natRec C z s t) =
      .natRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (z.shiftDT dcut ddelta hd tcut tdelta hn) (s.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_inl {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inl t) =
      .inl (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_inr {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inr t) =
      .inr (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_sumRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C u v t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.sumRec C u v t) =
      .sumRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (u.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (v.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_lam {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.lam A t) =
      .lam (A.shiftDT dcut ddelta hd tcut tdelta hn) (t.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Tm.shiftDT_app {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {f u} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.app f u) =
      .app (f.shiftDT dcut ddelta hd tcut tdelta hn) (u.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_pair {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t u} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.pair t u) =
      .pair (t.shiftDT dcut ddelta hd tcut tdelta hn) (u.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_fst {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.fst t) =
      .fst (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_snd {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.snd t) =
      .snd (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_plam {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.plam t) =
      .plam (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) := rfl

theorem Tm.shiftDT_papp {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {p r} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.papp p r) =
      .papp (p.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_abort {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn .abort =
      .abort := rfl

theorem Tm.shiftDT_split {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ t ψ u} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.split φ t ψ u) =
      .split (φ.dshiftAt dcut ddelta hd) (t.shiftDT dcut ddelta hd tcut tdelta hn) (ψ.dshiftAt dcut ddelta hd) (u.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_com {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A r r' φ t b} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.com A r r' φ t b) =
      .com (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) (φ.dshiftAt dcut ddelta hd) (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_fhcom {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A r r' φ t b} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.fhcom A r r' φ t b) =
      .fhcom (A.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) (φ.dshiftAt dcut ddelta hd) (t.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_ann {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {t A} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.ann t A) =
      .ann (t.shiftDT dcut ddelta hd tcut tdelta hn) (A.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cEmpty {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cEmpty l) =
      .cEmpty l := rfl

theorem Tm.shiftDT_cUnit {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cUnit l) =
      .cUnit l := rfl

theorem Tm.shiftDT_cBool {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cBool l) =
      .cBool l := rfl

theorem Tm.shiftDT_cNat {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cNat l) =
      .cNat l := rfl

theorem Tm.shiftDT_cU {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l j} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cU l j) =
      .cU l j := rfl

theorem Tm.shiftDT_cSum {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cSum a b) =
      .cSum (a.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cPi {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cPi a b) =
      .cPi (a.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Tm.shiftDT_cSigma {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cSigma a b) =
      .cSigma (a.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) := rfl

theorem Tm.shiftDT_cPathP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a a0 a1} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cPathP a a0 a1) =
      .cPathP (a.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cGlue {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ t e b} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cGlue φ t e b) =
      .cGlue (φ.dshiftAt dcut ddelta hd) (t.shiftDT dcut ddelta hd tcut tdelta hn) (e.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_lift {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.lift a) =
      .lift (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_glueTm {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ T e B t a} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.glueTm φ T e B t a) =
      .glueTm (φ.dshiftAt dcut ddelta hd) (T.shiftDT dcut ddelta hd tcut tdelta hn) (e.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) (t.shiftDT dcut ddelta hd tcut tdelta hn) (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_unglue {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ e B g} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.unglue φ e B g) =
      .unglue (φ.dshiftAt dcut ddelta hd) (e.shiftDT dcut ddelta hd tcut tdelta hn) (B.shiftDT dcut ddelta hd tcut tdelta hn) (g.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_nil {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn .nil =
      .nil := rfl

theorem Tm.shiftDT_cons {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {h t} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cons h t) =
      .cons (h.shiftDT dcut ddelta hd tcut tdelta hn) (t.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_listRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C z c xs} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.listRec C z c xs) =
      .listRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (z.shiftDT dcut ddelta hd tcut tdelta hn) (c.shiftDT dcut ddelta hd (tcut + 3) tdelta (by omega)) (xs.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cList {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cList a) =
      .cList (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_base {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn .base =
      .base := rfl

theorem Tm.shiftDT_loop {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {r} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.loop r) =
      .loop (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_s1Rec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C b l x} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.s1Rec C b l x) =
      .s1Rec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (b.shiftDT dcut ddelta hd tcut tdelta hn) (l.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cS1 {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {l} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cS1 l) =
      .cS1 l := rfl

theorem Tm.shiftDT_north {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn .north =
      .north := rfl

theorem Tm.shiftDT_south {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn .south =
      .south := rfl

theorem Tm.shiftDT_merid {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a r} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.merid a r) =
      .merid (a.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_suspRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C nTerm sTerm m x} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.suspRec C nTerm sTerm m x) =
      .suspRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (nTerm.shiftDT dcut ddelta hd tcut tdelta hn) (sTerm.shiftDT dcut ddelta hd tcut tdelta hn) (m.shiftDT (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)) (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_coeHit {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A r r' b} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.coeHit A r r' b) =
      .coeHit (A.shiftDT (dcut + 1) ddelta (by omega) tcut tdelta hn) (r.dshiftAt dcut ddelta hd) (r'.dshiftAt dcut ddelta hd) (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cSusp {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cSusp a) =
      .cSusp (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_inTrunc {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inTrunc a) =
      .inTrunc (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_squash {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {x y r} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.squash x y r) =
      .squash (x.shiftDT dcut ddelta hd tcut tdelta hn) (y.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_truncRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C f sq x} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.truncRec C f sq x) =
      .truncRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (f.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (sq.shiftDT dcut ddelta hd tcut tdelta hn) (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cTrunc {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cTrunc a) =
      .cTrunc (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_idIn {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {φ p} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.idIn φ p) =
      .idIn (φ.dshiftAt dcut ddelta hd) (p.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_idRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {A a0 C dTerm e} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.idRec A a0 C dTerm e) =
      .idRec (A.shiftDT dcut ddelta hd tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (C.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) (dTerm.shiftDT dcut ddelta hd tcut tdelta hn) (e.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cId {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a a0 a1} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cId a a0 a1) =
      .cId (a.shiftDT dcut ddelta hd tcut tdelta hn) (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_quotIn {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.quotIn a) =
      .quotIn (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_quotEq {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a0 a1 rel r} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.quotEq a0 a1 rel r) =
      .quotEq (a0.shiftDT dcut ddelta hd tcut tdelta hn) (a1.shiftDT dcut ddelta hd tcut tdelta hn) (rel.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_quotTrunc {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {x y p q r s} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.quotTrunc x y p q r s) =
      .quotTrunc (x.shiftDT dcut ddelta hd tcut tdelta hn) (y.shiftDT dcut ddelta hd tcut tdelta hn) (p.shiftDT dcut ddelta hd tcut tdelta hn) (q.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) (s.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_quotRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {C f eq tr x} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.quotRec C f eq tr x) =
      .quotRec (C.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (f.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (eq.shiftDT dcut ddelta hd tcut tdelta hn) (tr.shiftDT dcut ddelta hd tcut tdelta hn) (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cQuot {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a r} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cQuot a r) =
      .cQuot (a.shiftDT dcut ddelta hd tcut tdelta hn) (r.shiftDT dcut ddelta hd (tcut + 2) tdelta (by omega)) := rfl

theorem Tm.shiftDT_inlP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inlP a) =
      .inlP (a.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_inrP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {b} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.inrP b) =
      .inrP (b.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_glueP {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {f g c r} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.glueP f g c r) =
      .glueP (f.shiftDT dcut ddelta hd tcut tdelta hn) (g.shiftDT dcut ddelta hd tcut tdelta hn) (c.shiftDT dcut ddelta hd tcut tdelta hn) (r.dshiftAt dcut ddelta hd) := rfl

theorem Tm.shiftDT_pushoutRec {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {M fl fr fg x} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.pushoutRec M fl fr fg x) =
      .pushoutRec (M.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (fl.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (fr.shiftDT dcut ddelta hd (tcut + 1) tdelta (by omega)) (fg.shiftDT (dcut + 1) ddelta (by omega) (tcut + 1) tdelta (by omega)) (x.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

theorem Tm.shiftDT_cPushout {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat) (hn : n + tdelta ≤ n') {a b c f g} :
    Tm.shiftDT dcut ddelta hd tcut tdelta hn (.cPushout a b c f g) =
      .cPushout (a.shiftDT dcut ddelta hd tcut tdelta hn) (b.shiftDT dcut ddelta hd tcut tdelta hn) (c.shiftDT dcut ddelta hd tcut tdelta hn) (f.shiftDT dcut ddelta hd tcut tdelta hn) (g.shiftDT dcut ddelta hd tcut tdelta hn) := rfl

end Feijoa.Syntax

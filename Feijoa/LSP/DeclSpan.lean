import Feijoa.LSP.Sound

/-!
# Checking Ignores Declaration Spans (`Feijoa.LSP.DeclSpan`, Issue #439)

The LSP server reuses a stored declaration checkpoint when the declaration is unchanged up to its
span (`matchDeclPrefix` compares with `SurfaceDecl.beqNoSpan`), and keeps the checkpoint's old span. A
declaration moves when a line is added above it or its indentation changes, so after such an edit
the server resumes from a state that differs from batch's in declaration spans. This file proves
that every step of checking a declaration gives the same result whatever its span, so that the
warm-path completeness theorem (`Feijoa.LSP.CompleteWarm`) covers moved declarations.

1. **Core elaboration (`elabDecl`):** the span reaches only errors, by structural induction over
   `CoreExpr` (`elabDecl_respan`).
2. **Kernel checking (`checkModDecls`):** it reads the check state's symbols, signature and
   ledger, never the `CoreDecl` that `CheckedDecl.source` keeps, so check states equal up to those
   sources (`eraseStateSpans`) stay so (`checkModDecls_eraseSpans`).
3. **Validation (`checkSurfaceDeclsMatches`):** spans reach only errors
   (`checkSurfaceDeclsMatches_eraseSpans`).
4. **Surface elaboration (`elabSurfaceDecls`):** `elabSurfaceDecl` elaborates `d.eraseSpan` and puts the span
   back afterwards, so its result depends on the span only in the `CoreDecl`'s own span field
   (`elabSurfaceDecl_respan`, `elabSurfaceDecls_eraseSpans`).

Every theorem here prints `[propext, Quot.sound]` or less.
-/

namespace Feijoa.LSP
open Feijoa.Syntax Feijoa.Frontend Feijoa.Frontend.Surface

/-! ## 1. Core Elaboration -/

private theorem toOption_bind {ε α β : Type} (x : Except ε α) (f : α → Except ε β) :
    (x >>= f).toOption = x.toOption.bind (fun a => (f a).toOption) := by
  cases x <;> rfl

private theorem toOption_ok {ε α : Type} (a : α) : (Except.ok a : Except ε α).toOption = some a :=
  rfl

private theorem toOption_error {ε α : Type} (e : ε) :
    (Except.error e : Except ε α).toOption = none := rfl

private theorem ok_of_toOption {ε α : Type} {x y : Except ε α} {a : α}
    (hEq : x.toOption = y.toOption) (h : x = .ok a) : y = .ok a := by
  subst h
  cases y with
  | error e => cases hEq
  | ok b => cases hEq; rfl

private theorem elabDim_span (dctx : List Name) (sp sp' : Span) (sr : SDim) :
    (elabDim dctx sp sr).toOption = (elabDim dctx sp' sr).toOption := by
  cases sr <;> simp only [elabDim] <;> split <;> simp [toOption_ok, toOption_error]

private theorem elabCof_span (sp sp' : Span) : ∀ (dctx : List Name) (s : SCof),
    (elabCof dctx sp s).toOption = (elabCof dctx sp' s).toOption
  | dctx, .eq _ _ => by simp only [elabCof, toOption_bind, elabDim_span dctx sp sp']
  | dctx, .or a b => by
      simp only [elabCof, toOption_bind, elabCof_span sp sp' dctx a, elabCof_span sp sp' dctx b]
  | dctx, .and a b => by
      simp only [elabCof, toOption_bind, elabCof_span sp sp' dctx a, elabCof_span sp sp' dctx b]
  | dctx, .all i a => by simp only [elabCof, toOption_bind, elabCof_span sp sp' (i :: dctx) a]

private theorem elabLvl_span (lctx : List Name) (sp sp' : Span) : ∀ (s : SLvl),
    (elabLvl lctx sp s).toOption = (elabLvl lctx sp' s).toOption
  | .nat _ => rfl
  | .var _ => by simp only [elabLvl]; split <;> simp [toOption_ok, toOption_error]
  | .succ a => by simp only [elabLvl, toOption_bind, elabLvl_span lctx sp sp' a]
  | .lmax a b => by
      simp only [elabLvl, toOption_bind, elabLvl_span lctx sp sp' a, elabLvl_span lctx sp sp' b]

private theorem elabLvls_span (lctx : List Name) (sp sp' : Span) : ∀ (s : List SLvl),
    (elabLvls lctx sp s).toOption = (elabLvls lctx sp' s).toOption
  | [] => rfl
  | a :: as => by
      simp only [elabLvls, toOption_bind, elabLvl_span lctx sp sp' a, elabLvls_span lctx sp sp' as]

private theorem resolveGlobal_span (syms : List SymEntry) (curMod : ModName)
    (impMods : List ModName) (sp sp' : Span) (x : Name) :
    (resolveGlobal syms curMod impMods sp x).toOption =
      (resolveGlobal syms curMod impMods sp' x).toOption := by
  unfold resolveGlobal; split <;> (try split) <;> rfl

private theorem resolveQualGlobal_span (syms : List SymEntry) (curMod : ModName)
    (impMods : List ModName) (sp sp' : Span) (m : ModName) (x : Name) :
    (resolveQualGlobal syms curMod impMods sp m x).toOption =
      (resolveQualGlobal syms curMod impMods sp' m x).toOption := by
  unfold resolveQualGlobal; split <;> (try split) <;> rfl

private theorem checkDistinctNames_span (sp sp' : Span) : ∀ (xs : List Name),
    (checkDistinctNames sp xs).toOption = (checkDistinctNames sp' xs).toOption
  | [] => rfl
  | x :: xs => by
      simp only [checkDistinctNames]
      split
      · rfl
      · exact checkDistinctNames_span sp sp' xs

private theorem elabTyTm_span (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (lctx : List Name) (sp sp' : Span) (se : CoreExpr) : ∀ (dctx tctx : List Name),
    (elabTy syms curMod impMods lctx sp dctx tctx se).toOption =
        (elabTy syms curMod impMods lctx sp' dctx tctx se).toOption ∧
      (elabTm syms curMod impMods lctx sp dctx tctx se).toOption =
        (elabTm syms curMod impMods lctx sp' dctx tctx se).toOption := by
  induction se with
  | var x sls =>
      intro dctx tctx
      refine ⟨by simp [elabTy, toOption_error], ?_⟩
      simp only [elabTm]
      split
      · split <;> rfl
      · simp only [toOption_bind, resolveGlobal_span syms curMod impMods sp sp',
          elabLvls_span lctx sp sp']
  | qvar m x sls =>
      intro dctx tctx
      refine ⟨by simp [elabTy, toOption_error], ?_⟩
      simp only [elabTm, toOption_bind, resolveQualGlobal_span syms curMod impMods sp sp',
        elabLvls_span lctx sp sp']
  | _ =>
      intro dctx tctx
      constructor <;>
      simp only [elabTy, elabTm, toOption_bind, toOption_ok, toOption_error,
        elabDim_span _ sp sp', elabCof_span sp sp', elabLvl_span lctx sp sp', *]

/-- **Core elaboration ignores the declaration span (issue #439):** `elabDecl` accepts a
    declaration with any other span and gives the same core declaration. -/
theorem elabDecl_respan {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {sd : CoreDecl} {d : Decl} (s : Span) (h : elabDecl syms curMod impMods sd = .ok d) :
    elabDecl syms curMod impMods { sd with span := s } = .ok d := by
  refine ok_of_toOption ?_ h
  cases sd with | mk sp k nm lps ty body =>
  have hTy := fun dctx tctx se => (elabTyTm_span syms curMod impMods lps sp s se dctx tctx).1
  have hTm := fun dctx tctx se => (elabTyTm_span syms curMod impMods lps sp s se dctx tctx).2
  cases k <;> cases body <;>
    simp only [elabDecl, toOption_bind, toOption_error, checkDistinctNames_span sp s, hTy, hTm]

/-! ## 2. Kernel Checking -/

/-- `sd` with its span erased. -/
def eraseCoreDeclSpan (sd : CoreDecl) : CoreDecl := { sd with span := ⟨0, 0⟩ }

/-- `cd` with the span of its source declaration erased. -/
def eraseCheckedSpan (cd : CheckedDecl) : CheckedDecl :=
  { cd with source := eraseCoreDeclSpan cd.source }

/-- `st` with the spans of its checked declarations' sources erased. The kernel never reads those
    sources (`checkOneDecl` reads the symbols, signature and ledger), so two check states equal
    up to them check the same declarations alike (`checkModDecls_eraseSpans`). -/
def eraseStateSpans (st : CheckState) : CheckState :=
  { st with revDecls := st.revDecls.map eraseCheckedSpan }

@[simp] theorem eraseCoreDeclSpan_respan (sd : CoreDecl) (s : Span) :
    eraseCoreDeclSpan { sd with span := s } = eraseCoreDeclSpan sd := rfl

theorem checkOneDecl_eraseSpans {fuel : Nat} {curMod : ModName} {impMods : List ModName}
    {st1 st2 st1' : CheckState} {sd1 sd2 : CoreDecl}
    (hSt : eraseStateSpans st1 = eraseStateSpans st2) (hSd : eraseCoreDeclSpan sd1 = eraseCoreDeclSpan sd2)
    (h : checkOneDecl fuel curMod impMods st1 sd1 = .ok st1') :
    ∃ st2', checkOneDecl fuel curMod impMods st2 sd2 = .ok st2' ∧
      eraseStateSpans st1' = eraseStateSpans st2' := by
  cases sd1 with | mk sp1 k nm lps ty body =>
  cases sd2 with | mk sp2 k2 nm2 lps2 ty2 body2 =>
  simp only [eraseCoreDeclSpan, CoreDecl.mk.injEq, true_and] at hSd
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hSd
  cases st1 with | mk rev1 syms sig ledger =>
  cases st2 with | mk rev2 syms2 sig2 ledger2 =>
  simp only [eraseStateSpans, CheckState.mk.injEq] at hSt
  obtain ⟨hRev, rfl, rfl, rfl⟩ := hSt
  unfold checkOneDecl at h ⊢
  dsimp only at h ⊢
  rw [elabDecl_visibleSyms] at h ⊢
  split at h
  · cases h
  · split
    · contradiction
    obtain ⟨c, hC, h1⟩ := except_bind_ok h
    have hE2 : elabDecl syms curMod impMods ⟨sp2, k, nm, lps, ty, body⟩ = .ok c :=
      elabDecl_respan sp2 (except_mapError_ok hC)
    rw [hE2]
    simp only [Except.mapError, bind, Except.bind] at h1 ⊢
    split at h1
    · cases h1
    · cases h1
    · cases h1
      refine ⟨_, rfl, ?_⟩
      simp only [eraseStateSpans, List.map_cons, hRev, eraseCheckedSpan, eraseCoreDeclSpan]

/-- **Kernel checking ignores declaration spans (issue #439):** from check states equal up to the
    spans of their checked declarations' sources, declarations equal up to their spans check alike,
    and the end states are equal up to those spans. -/
theorem checkModDecls_eraseSpans {fuel : Nat} {curMod : ModName} {impMods : List ModName} :
    ∀ {st1 st2 st1' : CheckState} {sds1 sds2 : List CoreDecl},
      eraseStateSpans st1 = eraseStateSpans st2 →
      sds1.map eraseCoreDeclSpan = sds2.map eraseCoreDeclSpan →
      checkModDecls fuel curMod impMods st1 sds1 = .ok st1' →
      ∃ st2', checkModDecls fuel curMod impMods st2 sds2 = .ok st2' ∧
        eraseStateSpans st1' = eraseStateSpans st2'
  | _, st2, _, [], [], hSt, _, h => by
      simp only [checkModDecls, Except.ok.injEq] at h
      subst h
      exact ⟨st2, rfl, hSt⟩
  | _, _, _, [], _ :: _, _, hSds, _ => by cases hSds
  | _, _, _, _ :: _, [], _, hSds, _ => by cases hSds
  | _, _, _, sd1 :: sds1, sd2 :: sds2, hSt, hSds, h => by
      simp only [List.map_cons, List.cons.injEq] at hSds
      simp only [checkModDecls] at h ⊢
      obtain ⟨stA, hA, hRest⟩ := except_bind_ok h
      obtain ⟨stB, hB, hEq⟩ := checkOneDecl_eraseSpans hSt hSds.1 hA
      obtain ⟨st2', hC, hEq'⟩ := checkModDecls_eraseSpans hEq hSds.2 hRest
      exact ⟨st2', by simp only [hB, hC, bind, Except.bind], hEq'⟩

/-! ## 3. Validation -/

theorem checkSurfaceDeclMatches_respan {fuel : Nat} {env : SurfaceMetaEnv} {curMod : ModName}
    {ss : List SurfaceImportSpec} {d1 d2 : SurfaceDecl} {sd1 sd2 : CoreDecl}
    (hDecl : d1.eraseSpan = d2.eraseSpan) (hSd : eraseCoreDeclSpan sd1 = eraseCoreDeclSpan sd2)
    (h : checkSurfaceDeclMatches fuel env curMod ss d1 sd1 = .ok ()) :
    checkSurfaceDeclMatches fuel env curMod ss d2 sd2 = .ok () := by
  have h2 := checkSurfaceDeclMatches_congr rfl hDecl h
  cases sd1 with | mk sp1 k nm lps ty body =>
  cases sd2 with | mk sp2 k2 nm2 lps2 ty2 body2 =>
  simp only [eraseCoreDeclSpan, CoreDecl.mk.injEq, true_and] at hSd
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hSd
  exact h2

/-- **Validation ignores declaration spans (issue #439).** -/
theorem checkSurfaceDeclsMatches_eraseSpans {fuel : Nat} {curMod : ModName} {ss : List SurfaceImportSpec} :
    ∀ {env envEnd : SurfaceMetaEnv} {ds1 ds2 : List SurfaceDecl} {sds1 sds2 : List CoreDecl},
      ds1.map SurfaceDecl.eraseSpan = ds2.map SurfaceDecl.eraseSpan →
      sds1.map eraseCoreDeclSpan = sds2.map eraseCoreDeclSpan →
      checkSurfaceDeclsMatches fuel curMod ss env ds1 sds1 = .ok envEnd →
      checkSurfaceDeclsMatches fuel curMod ss env ds2 sds2 = .ok envEnd
  | _, _, [], [], [], [], _, _, h => h
  | _, _, [], _ :: _, _, _, hDs, _, _ => by cases hDs
  | _, _, _ :: _, [], _, _, hDs, _, _ => by cases hDs
  | _, _, _, _, [], _ :: _, _, hSds, _ => by cases hSds
  | _, _, _, _, _ :: _, [], _, hSds, _ => by cases hSds
  | _, _, [], [], _ :: _, _ :: _, _, _, h => by cases h
  | _, _, d1 :: ds1, d2 :: ds2, [], [], _, _, h => by cases h
  | env, _, d1 :: ds1, d2 :: ds2, sd1 :: sds1, sd2 :: sds2, hDs, hSds, h => by
      simp only [List.map_cons, List.cons.injEq] at hDs hSds
      simp only [checkSurfaceDeclsMatches] at h ⊢
      obtain ⟨u, hU, hRest⟩ := except_bind_ok h
      cases u
      have hOne := checkSurfaceDeclMatches_respan hDs.1 hSds.1 hU
      have hRest' := checkSurfaceDeclsMatches_eraseSpans hDs.2 hSds.2 hRest
      have hD := hDs.1
      cases d1 with | mk sp1 k nm lps ps ret b sm ii =>
      cases d2 with | mk sp2 k2 nm2 lps2 ps2 ret2 b2 sm2 ii2 =>
      simp only [SurfaceDecl.eraseSpan, SurfaceDecl.mk.injEq, true_and] at hD
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hD
      simp only [hOne, bind, Except.bind]
      exact hRest'

/-! ## 4. Surface Elaboration -/

/-- **Surface elaboration ignores the declaration span (issue #439):** if `elabSurfaceDecl` accepts `d`,
    it accepts every declaration equal to `d` up to its span, with the same `CoreDecl` up to that
    span and the same globals entry. `elabSurfaceDecl` elaborates `d.eraseSpan`, so this holds by
    construction. -/
theorem elabSurfaceDecl_respan {fuel : Nat} {mod : ModName} {ss : List SurfaceImportSpec}
    {globals : List GlobalInfo} {d1 d2 : SurfaceDecl} {sd : CoreDecl} {gi : GlobalInfo}
    (hDecl : d1.eraseSpan = d2.eraseSpan)
    (h : elabSurfaceDecl fuel mod ss globals d1 = .ok (sd, gi)) :
    elabSurfaceDecl fuel mod ss globals d2 = .ok ({ sd with span := d2.span }, gi) := by
  unfold elabSurfaceDecl at h ⊢
  rw [← hDecl]
  cases hRun : elabWithSameHeadFallback
      (fun eager => elabSurfaceDeclCore fuel mod ss globals d1.eraseSpan eager) with
  | error e => rw [hRun] at h; cases h
  | ok v =>
      rw [hRun] at h
      obtain ⟨sd0, gi0⟩ := v
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- `elabSurfaceDecls` on declarations equal up to their spans gives the same globals and `CoreDecl`s
    equal up to their spans. -/
theorem elabSurfaceDecls_eraseSpans {fuel : Nat} {mod : ModName} {ss : List SurfaceImportSpec} :
    ∀ {g gEnd : List GlobalInfo} {ds1 ds2 : List SurfaceDecl} {sds1 : List CoreDecl},
      ds1.map SurfaceDecl.eraseSpan = ds2.map SurfaceDecl.eraseSpan →
      elabSurfaceDecls fuel mod ss g ds1 = .ok (sds1, gEnd) →
      ∃ sds2, elabSurfaceDecls fuel mod ss g ds2 = .ok (sds2, gEnd) ∧
        sds1.map eraseCoreDeclSpan = sds2.map eraseCoreDeclSpan
  | g, _, [], [], _, _, h => by
      simp only [elabSurfaceDecls, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, rfl⟩
  | _, _, [], _ :: _, _, hDs, _ => by cases hDs
  | _, _, _ :: _, [], _, hDs, _ => by cases hDs
  | g, _, d1 :: ds1, d2 :: ds2, _, hDs, h => by
      simp only [List.map_cons, List.cons.injEq] at hDs
      simp only [elabSurfaceDecls] at h
      obtain ⟨⟨sd, gi⟩, hD, h1⟩ := except_bind_ok h
      obtain ⟨⟨more, g'⟩, hRest, h2⟩ := except_bind_ok h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨more2, hRest2, hMore⟩ := elabSurfaceDecls_eraseSpans hDs.2 hRest
      refine ⟨{ sd with span := d2.span } :: more2, ?_, ?_⟩
      · simp only [elabSurfaceDecls, elabSurfaceDecl_respan hDs.1 hD, hRest2, bind, Except.bind]
      · simp only [List.map_cons, eraseCoreDeclSpan_respan, hMore]

end Feijoa.LSP

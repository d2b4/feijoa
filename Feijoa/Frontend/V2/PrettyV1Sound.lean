import Feijoa.Frontend.V2.PrettyV1.LexSound
import Feijoa.Frontend.V2.PrettyV1.ParseSound
import Feijoa.Frontend.V2.PrettyV1Check.Defs

/-!
# `PrettyV1` Module & Character Round-Trip (`Feijoa.Frontend.V2.PrettyV1Sound`)

Proves declaration, import, and module token-stream parsing (`parseModuleTokens_prettySModuleItems`)
and composes it with `lexChars_prettySModuleChars` (`PrettyV1.LexSound`) to certify that every
well-formed `V1` surface module (`PrettyWf m = true`) round-trips through `parseChars` up to
source spans (`eraseModSpans`), strictly within `[propext, Quot.sound]` (`0` `Classical.choice`,
issue `#150`).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

local macro "by_fuel" : term =>
  `(by (try simp only [List.length_cons, List.length_append, List.length_nil] at *); omega)

local macro "step_tok" : tactic =>
  `(tactic| (try dsimp only [parseExprStep, parseF3Expr?, expectTok, expectIdent, Bind.bind, Except.bind];
             try simp only [↓reduceIte];
             try dsimp only [expectTok, expectIdent, Bind.bind, Except.bind];
             try simp only [↓reduceIte];
             try dsimp only [Bind.bind, Except.bind]))

/-! ## 1. Declarations, Imports & Module Token Round-Trip -/

theorem parseDecl_ppSDeclItemsAux (d : SDecl) (fuel : Nat) {ts rem : List Tok}
    (hd : prettySDeclWf d = true)
    (hK : HasKinds ts (toksOfItems (ppSDeclItemsAux d [])))
    (hRem : NonExprCont rem)
    (hF : 4 * ts.length ≤ fuel) :
    (∃ ks, toksOfItems (ppSDeclItemsAux d []) = declKindTok d.kind :: ks) ∧
    1 ≤ ts.length ∧
    ∃ d', parseDecl fuel (ts ++ rem) = .ok (d', rem) ∧ { d' with span := ⟨0, 0⟩ } = { d with span := ⟨0, 0⟩ } := by
  simp only [prettySDeclWf, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨hNm, hLps⟩, hTyWf⟩, hBodyWf⟩ := hd
  have hTyParses := (sexprParses_of_wf d.ty hTyWf).2
  cases hk : d.kind <;> cases hb : d.body <;> rw [hk, hb] at hBodyWf <;> try contradiction
  · -- defDecl, some b
    rename_i b; dsimp only at hBodyWf
    have hBParses := (sexprParses_of_wf b hBodyWf).2
    have hEq : toksOfItems (ppSDeclItemsAux d []) =
        [.kwDef, .ident d.name] ++ toksOfItems (ppSLvlParamsItemsAux d.levelParams []) ++
        [.colon] ++ toksExpr d.ty ++ [.colonEq] ++ toksExpr b := by
      unfold ppSDeclItemsAux
      simp [hk, hb, declKindTok, toksExpr, ppSLvlParamsItemsAux_cons, ppSExprItemsAux_cons, List.append_assoc]
    refine ⟨⟨_, by rw [hEq]; rfl⟩, ?_, ?_⟩
    · rw [HasKinds_length hK, hEq]; simp
    · rw [hEq] at hK
      simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
      obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨spNm, s2, rfl, h2⟩ := HasKinds_cons h1
      obtain ⟨tsLps, s3, rfl, hKLps, h3⟩ := HasKinds_append h2
      obtain ⟨spCol, s4, rfl, h4⟩ := HasKinds_cons h3
      obtain ⟨tsTy, s5, rfl, hKTy, h5⟩ := HasKinds_append h4
      obtain ⟨spCe, tsB, rfl, hKB⟩ := HasKinds_cons h5
      have hLpsOk := parseOptLvlParams_ppSLvlParamsItemsAux d.levelParams fuel
        (rem := { kind := .colon, span := spCol } :: (tsTy ++ ({ kind := .colonEq, span := spCe } :: (tsB ++ rem))))
        hKLps nofun (by_fuel)
      refine ⟨{ d with span := spKw }, ?_, by cases d; simp only at hk hb; subst hk; subst hb; rfl⟩
      simp only [List.cons_append, List.append_assoc, parseDecl, expectIdent, Bind.bind, Except.bind]
      rw [hLpsOk]; step_tok
      rw [hTyParses.2 fuel hKTy (nonExprCont_colonEq spCe _) (by_fuel)]; step_tok
      rw [hBParses.2 fuel hKB hRem (by_fuel)]
      cases d; simp only at hk hb; subst hk; subst hb; rfl
  · -- opaqueDecl, some b
    rename_i b; dsimp only at hBodyWf
    have hBParses := (sexprParses_of_wf b hBodyWf).2
    have hEq : toksOfItems (ppSDeclItemsAux d []) =
        [.kwOpaque, .ident d.name] ++ toksOfItems (ppSLvlParamsItemsAux d.levelParams []) ++
        [.colon] ++ toksExpr d.ty ++ [.colonEq] ++ toksExpr b := by
      unfold ppSDeclItemsAux
      simp [hk, hb, declKindTok, toksExpr, ppSLvlParamsItemsAux_cons, ppSExprItemsAux_cons, List.append_assoc]
    refine ⟨⟨_, by rw [hEq]; rfl⟩, ?_, ?_⟩
    · rw [HasKinds_length hK, hEq]; simp
    · rw [hEq] at hK
      simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
      obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨spNm, s2, rfl, h2⟩ := HasKinds_cons h1
      obtain ⟨tsLps, s3, rfl, hKLps, h3⟩ := HasKinds_append h2
      obtain ⟨spCol, s4, rfl, h4⟩ := HasKinds_cons h3
      obtain ⟨tsTy, s5, rfl, hKTy, h5⟩ := HasKinds_append h4
      obtain ⟨spCe, tsB, rfl, hKB⟩ := HasKinds_cons h5
      have hLpsOk := parseOptLvlParams_ppSLvlParamsItemsAux d.levelParams fuel
        (rem := { kind := .colon, span := spCol } :: (tsTy ++ ({ kind := .colonEq, span := spCe } :: (tsB ++ rem))))
        hKLps nofun (by_fuel)
      refine ⟨{ d with span := spKw }, ?_, by cases d; simp only at hk hb; subst hk; subst hb; rfl⟩
      simp only [List.cons_append, List.append_assoc, parseDecl, expectIdent, Bind.bind, Except.bind]
      rw [hLpsOk]; step_tok
      rw [hTyParses.2 fuel hKTy (nonExprCont_colonEq spCe _) (by_fuel)]; step_tok
      rw [hBParses.2 fuel hKB hRem (by_fuel)]
      cases d; simp only at hk hb; subst hk; subst hb; rfl
  · -- theoremDecl, some b
    rename_i b; dsimp only at hBodyWf
    have hBParses := (sexprParses_of_wf b hBodyWf).2
    have hEq : toksOfItems (ppSDeclItemsAux d []) =
        [.kwTheorem, .ident d.name] ++ toksOfItems (ppSLvlParamsItemsAux d.levelParams []) ++
        [.colon] ++ toksExpr d.ty ++ [.colonEq] ++ toksExpr b := by
      unfold ppSDeclItemsAux
      simp [hk, hb, declKindTok, toksExpr, ppSLvlParamsItemsAux_cons, ppSExprItemsAux_cons, List.append_assoc]
    refine ⟨⟨_, by rw [hEq]; rfl⟩, ?_, ?_⟩
    · rw [HasKinds_length hK, hEq]; simp
    · rw [hEq] at hK
      simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
      obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨spNm, s2, rfl, h2⟩ := HasKinds_cons h1
      obtain ⟨tsLps, s3, rfl, hKLps, h3⟩ := HasKinds_append h2
      obtain ⟨spCol, s4, rfl, h4⟩ := HasKinds_cons h3
      obtain ⟨tsTy, s5, rfl, hKTy, h5⟩ := HasKinds_append h4
      obtain ⟨spCe, tsB, rfl, hKB⟩ := HasKinds_cons h5
      have hLpsOk := parseOptLvlParams_ppSLvlParamsItemsAux d.levelParams fuel
        (rem := { kind := .colon, span := spCol } :: (tsTy ++ ({ kind := .colonEq, span := spCe } :: (tsB ++ rem))))
        hKLps nofun (by_fuel)
      refine ⟨{ d with span := spKw }, ?_, by cases d; simp only at hk hb; subst hk; subst hb; rfl⟩
      simp only [List.cons_append, List.append_assoc, parseDecl, expectIdent, Bind.bind, Except.bind]
      rw [hLpsOk]; step_tok
      rw [hTyParses.2 fuel hKTy (nonExprCont_colonEq spCe _) (by_fuel)]; step_tok
      rw [hBParses.2 fuel hKB hRem (by_fuel)]
      cases d; simp only at hk hb; subst hk; subst hb; rfl
  · -- axiomDecl, none
    have hEq : toksOfItems (ppSDeclItemsAux d []) =
        [.kwAxiom, .ident d.name] ++ toksOfItems (ppSLvlParamsItemsAux d.levelParams []) ++
        [.colon] ++ toksExpr d.ty := by
      unfold ppSDeclItemsAux
      simp [hk, hb, declKindTok, toksExpr, ppSLvlParamsItemsAux_cons, List.append_assoc]
    refine ⟨⟨_, by rw [hEq]; rfl⟩, ?_, ?_⟩
    · rw [HasKinds_length hK, hEq]; simp
    · rw [hEq] at hK
      simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
      obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨spNm, s2, rfl, h2⟩ := HasKinds_cons h1
      obtain ⟨tsLps, s3, rfl, hKLps, h3⟩ := HasKinds_append h2
      obtain ⟨spCol, tsTy, rfl, hKTy⟩ := HasKinds_cons h3
      have hLpsOk := parseOptLvlParams_ppSLvlParamsItemsAux d.levelParams fuel
        (rem := { kind := .colon, span := spCol } :: (tsTy ++ rem))
        hKLps nofun (by_fuel)
      refine ⟨{ d with span := spKw }, ?_, by cases d; simp only at hk hb; subst hk; subst hb; rfl⟩
      simp only [List.cons_append, List.append_assoc, parseDecl, expectIdent, Bind.bind, Except.bind]
      rw [hLpsOk]; step_tok
      rw [hTyParses.2 fuel hKTy hRem (by_fuel)]
      cases d; simp only at hk hb; subst hk; subst hb; rfl

theorem ppSDeclItemsAux_head {d : SDecl} :
    ∃ ks, toksOfItems (ppSDeclItemsAux d []) = declKindTok d.kind :: ks :=
  ⟨_, by unfold ppSDeclItemsAux; simp; rfl⟩

theorem parseDecls_ppSDeclsItemsAux :
    ∀ (ds : List SDecl) (exprFuel declFuel : Nat) {ts : List Tok},
      ds.all prettySDeclWf = true →
      HasKinds ts (toksOfItems (ppSDeclsItemsAux ds [])) →
      4 * ts.length ≤ exprFuel →
      ds.length ≤ declFuel →
      ∃ ds', parseDecls exprFuel declFuel ts = .ok ds' ∧
        ds'.map (fun d => { d with span := ⟨0, 0⟩ }) = ds.map (fun d => { d with span := ⟨0, 0⟩ })
  | [], exprFuel, declFuel, ts, _, hK, _, _ => by
      rw [HasKinds_nil hK]
      cases declFuel <;> exact ⟨[], rfl, rfl⟩
  | [d], exprFuel, declFuel, ts, hds, hK, hEF, hDF => by
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hds
      obtain ⟨f, rfl⟩ : ∃ f, declFuel = f + 1 := ⟨declFuel - 1, by_fuel⟩
      have hK' : HasKinds ts (toksOfItems (ppSDeclItemsAux d [])) := hK
      obtain ⟨⟨ks, hHead⟩, _, ⟨d', hDOk, hDEq⟩⟩ :=
        parseDecl_ppSDeclItemsAux d exprFuel (rem := []) hds hK' trivial hEF
      rw [List.append_nil] at hDOk
      rw [hHead] at hK'
      obtain ⟨sp0, ts', rfl, _⟩ := HasKinds_cons hK'
      simp only [parseDecls, Bind.bind, Except.bind, hDOk]
      have hEmpty : parseDecls exprFuel f [] = .ok [] := by cases f <;> rfl
      rw [hEmpty]
      exact ⟨[d'], rfl, by simp [hDEq]⟩
  | d :: d2 :: rest, exprFuel, declFuel, ts, hds, hK, hEF, hDF => by
      simp only [List.all_cons, Bool.and_eq_true] at hds
      have hRestWf : (d2 :: rest).all prettySDeclWf = true := by simp [hds.2.1, hds.2.2]
      have hSplit : toksOfItems (ppSDeclsItemsAux (d :: d2 :: rest) []) =
          toksOfItems (ppSDeclItemsAux d []) ++ toksOfItems (ppSDeclsItemsAux (d2 :: rest) []) := by
        simp only [ppSDeclsItemsAux]
        rw [ppSDeclItemsAux_append d _, toksOfItems_append, toksOfItems_nl2]
      rw [hSplit] at hK
      obtain ⟨tsD, tsRest, rfl, hKD, hKRest⟩ := HasKinds_append hK
      obtain ⟨f, rfl⟩ : ∃ f, declFuel = f + 1 := ⟨declFuel - 1, by_fuel⟩
      have hHead2 : ∃ ks2, toksOfItems (ppSDeclsItemsAux (d2 :: rest) []) = declKindTok d2.kind :: ks2 := by
        cases rest with
        | nil => exact ppSDeclItemsAux_head
        | cons d3 rs =>
            obtain ⟨ks, hH⟩ := ppSDeclItemsAux_head (d := d2)
            refine ⟨ks ++ toksOfItems (ppSDeclsItemsAux (d3 :: rs) []), ?_⟩
            simp only [ppSDeclsItemsAux]
            rw [ppSDeclItemsAux_append d2 _, toksOfItems_append, toksOfItems_nl2, hH, List.cons_append]
      obtain ⟨ks2, hH2⟩ := hHead2
      have hKR' := hKRest; rw [hH2] at hKR'
      obtain ⟨sp2, tsR', rfl, _⟩ := HasKinds_cons hKR'
      have hNonExpr : NonExprCont ({ kind := declKindTok d2.kind, span := sp2 } :: tsR') :=
        nonExprCont_declKind d2.kind sp2 tsR'
      obtain ⟨⟨ks1, hH1⟩, _, ⟨d', hDOk, hDEq⟩⟩ :=
        parseDecl_ppSDeclItemsAux d exprFuel hds.1 hKD hNonExpr (by_fuel)
      obtain ⟨ds', hRestOk, hDsEq⟩ :=
        parseDecls_ppSDeclsItemsAux (d2 :: rest) exprFuel f hRestWf hKRest (by_fuel) (by_fuel)
      have hKD' := hKD; rw [hH1] at hKD'
      obtain ⟨sp1, tsD', rfl, _⟩ := HasKinds_cons hKD'
      simp only [List.cons_append] at hDOk ⊢
      simp only [parseDecls, Bind.bind, Except.bind, hDOk, hRestOk]
      exact ⟨d' :: ds', rfl, by simp [hDEq, hDsEq]⟩

theorem parseImports_ppSImportsItemsAux :
    ∀ (imps : List (Span × ModName)) (nameFuel impFuel : Nat) {ts rem : List Tok},
      imps.all (fun p => validV1ModName p.2) = true →
      HasKinds ts (toksOfItems (ppSImportsItemsAux imps [])) →
      (match rem with | [] => True | t :: _ => t.kind ≠ .kwImport ∧ NonDotCont (t :: [])) →
      ts.length ≤ nameFuel →
      imps.length + 1 ≤ impFuel →
      ∃ imps', parseImports nameFuel impFuel (ts ++ rem) = .ok (imps', rem) ∧
        imps'.map (fun p => ((⟨0, 0⟩ : Span), p.2)) = imps.map (fun p => ((⟨0, 0⟩ : Span), p.2))
  | [], _, impFuel, ts, rem, _, hK, hRem, _, hIF => by
      rw [HasKinds_nil hK, List.nil_append]
      obtain ⟨f, rfl⟩ : ∃ f, impFuel = f + 1 := ⟨impFuel - 1, by_fuel⟩
      cases rem with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons t rest => exact ⟨[], by simp [parseImports, hRem.1], rfl⟩
  | (spOrig, imp) :: rest, nameFuel, impFuel, ts, rem, himps, hK, hRem, hNF, hIF => by
      simp only [List.all_cons, Bool.and_eq_true] at himps
      have hEq : toksOfItems (ppSImportsItemsAux ((spOrig, imp) :: rest) []) =
          .kwImport :: (toksOfItems (ppModNameItemsAux imp []) ++ toksOfItems (ppSImportsItemsAux rest [])) := by
        simp only [ppSImportsItemsAux]
        rw [ppModNameItemsAux_append imp _, toksOfItems_tok, toksOfItems_sp, toksOfItems_append, toksOfItems_nl]
      rw [hEq] at hK
      obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨tsMod, tsRest, rfl, hKMod, hKRest⟩ := HasKinds_append h1
      obtain ⟨f, rfl⟩ : ∃ f, impFuel = f + 1 := ⟨impFuel - 1, by_fuel⟩
      have hNonDot : NonDotCont (tsRest ++ rem) := by
        cases rest with
        | nil =>
            rw [HasKinds_nil hKRest, List.nil_append]
            cases rem with
            | nil => trivial
            | cons t _ => exact hRem.2
        | cons p2 rs2 =>
            have hEq2 : toksOfItems (ppSImportsItemsAux (p2 :: rs2) []) =
                .kwImport :: toksOfItems (ppModNameItemsAux p2.2 (.nl :: ppSImportsItemsAux rs2 [])) := rfl
            rw [hEq2] at hKRest
            obtain ⟨_, _, rfl, _⟩ := HasKinds_cons hKRest
            exact nofun
      obtain ⟨_, hModOk⟩ := parseModName_ppModNameItemsAux nameFuel himps.1 hKMod hNonDot (by_fuel)
      obtain ⟨imps', ihRest, hEqMap⟩ :=
        parseImports_ppSImportsItemsAux rest nameFuel f (rem := rem) himps.2 hKRest hRem (by_fuel) (by_fuel)
      simp only [List.cons_append, List.append_assoc, parseImports, ↓reduceIte, Bind.bind, Except.bind]
      rw [hModOk]; dsimp only [Bind.bind, Except.bind]
      rw [ihRest]
      exact ⟨(spKw, imp) :: imps', rfl, by simp [hEqMap]⟩

private theorem declsRem_of_hasKinds :
    ∀ {ds : List SDecl} {ts : List Tok},
      HasKinds ts (toksOfItems (ppSDeclsItemsAux ds [])) →
      (match ts with | [] => True | t :: _ => t.kind ≠ .kwImport ∧ NonDotCont (t :: []))
  | _, [], _ => trivial
  | [], _ :: _, hK => False.elim (by cases (HasKinds_nil hK))
  | d :: rest, t :: ts', hK => by
      have hH : ∃ ks, toksOfItems (ppSDeclsItemsAux (d :: rest) []) = declKindTok d.kind :: ks := by
        cases rest with
        | nil => exact ppSDeclItemsAux_head
        | cons d2 rs =>
            obtain ⟨ks, h0⟩ := ppSDeclItemsAux_head (d := d)
            refine ⟨ks ++ toksOfItems (ppSDeclsItemsAux (d2 :: rs) []), ?_⟩
            simp only [ppSDeclsItemsAux]
            rw [ppSDeclItemsAux_append d _, toksOfItems_append, toksOfItems_nl2, h0, List.cons_append]
      obtain ⟨ks, hH⟩ := hH
      rw [hH] at hK
      obtain ⟨_, _, hEq, _⟩ := HasKinds_cons hK
      injection hEq with hT _
      subst hT
      cases d.kind <;> exact ⟨nofun, nofun⟩

/-- **Parser Round-Trip for `PrettyV1` (`#150`, strictly `[propext]`):**
    Every `m : SModule` satisfying `PrettyWf m = true` parses cleanly from any token stream
    matching `(prettySModuleItems m).filterMap V1EmitItem.tok?` within `parseModuleTokens`'s
    fuel budget `4 * toks.length + 8`, recovering `m` up to source spans (`eraseModSpans`). -/
theorem parseModuleTokens_prettySModuleItems {m : SModule} {toks : List Tok}
    (hWf : PrettyWf m = true)
    (hKinds : HasKinds toks (toksOfItems (prettySModuleItems m))) :
    ∃ m' : SModule, parseModuleTokens toks = .ok m' ∧ eraseModSpans m' = eraseModSpans m := by
  simp only [PrettyWf, Bool.and_eq_true] at hWf
  obtain ⟨⟨hMod, hImps⟩, hDecls⟩ := hWf
  have hModToks : toksOfItems (prettySModuleItems m) =
      .kwModule :: (toksOfItems (ppModNameItemsAux m.name []) ++
        (toksOfItems (ppSImportsItemsAux m.imports []) ++ toksOfItems (ppSDeclsItemsAux m.decls []))) := by
    unfold prettySModuleItems
    cases hEmpty : m.imports.isEmpty with
    | true =>
        have hNil : m.imports = [] := List.isEmpty_iff.mp hEmpty
        rw [hNil]
        simp only [↓reduceIte, ppSImportsItemsAux, toksOfItems_tok, toksOfItems_sp]
        rw [ppModNameItemsAux_append m.name _, toksOfItems_append, toksOfItems_nl2,
            ppSDeclsItemsAux_append m.decls _, toksOfItems_append, toksOfItems_nl]
        simp
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, toksOfItems_tok, toksOfItems_sp]
        rw [ppModNameItemsAux_append m.name _, toksOfItems_append, toksOfItems_nl2,
            ppSImportsItemsAux_append m.imports _, toksOfItems_append, toksOfItems_nl,
            ppSDeclsItemsAux_append m.decls _, toksOfItems_append, toksOfItems_nl]
        simp
  rw [hModToks] at hKinds
  obtain ⟨spMod, s1, rfl, h1⟩ := HasKinds_cons hKinds
  obtain ⟨tsMod, s2, rfl, hKMod, h2⟩ := HasKinds_append h1
  obtain ⟨tsImps, tsDecls, rfl, hKImps, hKDecls⟩ := HasKinds_append h2
  have hImpsLen : m.imports.length ≤ tsImps.length := by
    rw [HasKinds_length hKImps]
    have hGen : ∀ imps, imps.length ≤ (toksOfItems (ppSImportsItemsAux imps [])).length := by
      intro imps; induction imps with
      | nil => decide
      | cons p rest ih =>
          simp only [ppSImportsItemsAux]
          rw [ppModNameItemsAux_append p.2 _, toksOfItems_tok, toksOfItems_sp, toksOfItems_append, toksOfItems_nl]
          simp only [List.length_cons, List.length_append]
          omega
    exact hGen m.imports
  have hDeclsLen : m.decls.length ≤ tsDecls.length := by
    rw [HasKinds_length hKDecls]
    have hGen : ∀ ds, ds.length ≤ (toksOfItems (ppSDeclsItemsAux ds [])).length := by
      intro ds; induction ds with
      | nil => decide
      | cons d rest ih =>
          cases rest with
          | nil =>
              obtain ⟨ks, hH⟩ := ppSDeclItemsAux_head (d := d)
              simp [ppSDeclsItemsAux, hH]
          | cons d2 rs =>
              obtain ⟨ks, hH⟩ := ppSDeclItemsAux_head (d := d)
              simp only [ppSDeclsItemsAux]
              rw [ppSDeclItemsAux_append d _, toksOfItems_append, toksOfItems_nl2, hH]
              simp only [List.length_cons, List.length_append] at ih ⊢
              omega
    exact hGen m.decls
  have hDeclsRem := declsRem_of_hasKinds hKDecls
  have hModRem : NonDotCont (tsImps ++ tsDecls) := by
    cases hIs : m.imports with
    | nil =>
        have hKI' := hKImps; rw [hIs] at hKI'
        rw [HasKinds_nil hKI', List.nil_append]
        cases tsDecls with
        | nil => trivial
        | cons t _ => exact hDeclsRem.2
    | cons p rest =>
        have hEqI : toksOfItems (ppSImportsItemsAux m.imports []) =
            .kwImport :: toksOfItems (ppModNameItemsAux p.2 (.nl :: ppSImportsItemsAux rest [])) := by
          rw [hIs]; rfl
        have hKI' := hKImps; rw [hEqI] at hKI'
        obtain ⟨_, _, rfl, _⟩ := HasKinds_cons hKI'
        exact nofun
  have hModOk := (parseModName_ppModNameItemsAux
    (4 * ({ kind := TokKind.kwModule, span := spMod } :: (tsMod ++ (tsImps ++ tsDecls))).length + 8)
    (rem := tsImps ++ tsDecls) hMod hKMod hModRem (by_fuel)).2
  obtain ⟨imps', hImpsOk, hImpsEq⟩ :=
    parseImports_ppSImportsItemsAux m.imports
      (4 * ({ kind := TokKind.kwModule, span := spMod } :: (tsMod ++ (tsImps ++ tsDecls))).length + 8)
      (4 * ({ kind := TokKind.kwModule, span := spMod } :: (tsMod ++ (tsImps ++ tsDecls))).length + 8)
      (rem := tsDecls) hImps hKImps hDeclsRem (by_fuel) (by_fuel)
  obtain ⟨decls', hDeclsOk, hDeclsEq⟩ :=
    parseDecls_ppSDeclsItemsAux m.decls
      (4 * ({ kind := TokKind.kwModule, span := spMod } :: (tsMod ++ (tsImps ++ tsDecls))).length + 8)
      (4 * ({ kind := TokKind.kwModule, span := spMod } :: (tsMod ++ (tsImps ++ tsDecls))).length + 8)
      hDecls hKDecls (by_fuel) (by_fuel)
  refine ⟨{ name := m.name, imports := imps', decls := decls' }, ?_, ?_⟩
  · unfold parseModuleTokens
    step_tok
    rw [hModOk]; dsimp only [Bind.bind, Except.bind]
    rw [hImpsOk]; dsimp only [Bind.bind, Except.bind]
    rw [hDeclsOk]
  · simp [eraseModSpans, hImpsEq, hDeclsEq]

/-! ## 2. End-to-End `List Char` Round-Trip (`parseChars`) -/

/-- **End-to-End `PrettyV1` Character Round-Trip (`#150`, strictly `[propext, Quot.sound]`):**
    Every `m : SModule` satisfying `PrettyWf m = true` prints via `prettySModuleChars` to a
    `List Char` that `parseChars` lexes and parses back to `m` up to source positions. -/
theorem parseChars_prettySModuleChars {m : SModule} (hWf : PrettyWf m = true) :
    ∃ m' : SModule, parseChars (prettySModuleChars m) = .ok m' ∧ eraseModSpans m' = eraseModSpans m := by
  obtain ⟨toks, hLex, hKinds⟩ := lexChars_prettySModuleChars hWf
  obtain ⟨m', hParse, hEq⟩ := parseModuleTokens_prettySModuleItems hWf hKinds
  exact ⟨m', by simp [parseChars, hLex, Bind.bind, Except.bind, hParse], hEq⟩

/-- **Checked `List Char` Emission Round-Trip (`#150`, strictly `[propext, Quot.sound]`):**
    Whenever `prettySModuleCheckedChars m = .ok cs`, `cs = prettySModuleChars m` and `parseChars cs`
    reads it back as `m` up to source positions — via `parseChars_prettySModuleChars` on the
    `O(|AST|)` `PrettyWf m = true` fast path and via the fallback parser check when `PrettyWf m = false`. -/
theorem prettySModuleCheckedChars_roundTrip {m : SModule} {cs : List Char}
    (h : prettySModuleCheckedChars m = .ok cs) :
    cs = prettySModuleChars m ∧
      ∃ m', parseChars cs = .ok m' ∧ eraseModSpans m' = eraseModSpans m := by
  unfold prettySModuleCheckedChars at h
  dsimp only at h
  cases hWf : PrettyWf m with
  | true =>
      simp only [hWf, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, parseChars_prettySModuleChars hWf⟩
  | false =>
      simp only [hWf, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : parseChars (prettySModuleChars m) with
      | error _ => rw [hp] at h; cases h
      | ok m' =>
          rw [hp] at h
          by_cases hEq : eraseModSpans m' = eraseModSpans m
          · simp only [hEq, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact ⟨rfl, m', hp, hEq⟩
          · simp only [hEq, ↓reduceIte] at h
            cases h

end Feijoa.Frontend.V2

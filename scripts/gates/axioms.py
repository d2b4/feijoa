"""The axiom policy: python3 scripts/gates/axioms.py AUDIT_LOG, from the repository root.

AUDIT_LOG is what Lean prints for Feijoa/Audit.lean. A relative path starts at FEIJOA_BUILD. As a
Bazel test this is //:axioms_test.
"""

import os, pathlib, re, sys

out = pathlib.Path(os.environ.get("FEIJOA_BUILD", "."), sys.argv[1]).read_text()
if re.search(r'(?m)\berror(\([^)]*\))?:', out):
    print("ERROR: Feijoa/Audit.lean produced errors", file=sys.stderr)
    sys.exit(1)
if re.search(r'(?m)\bwarning:', out):
    print("ERROR: Feijoa/Audit.lean produced warnings", file=sys.stderr)
    sys.exit(1)

# Theorems explicitly permitted to carry Lean 4.36.0 Init UTF-8 String Classical.choice (ADR-05).
CLASSICAL_BOUNDARY_ALLOWLIST = {
    "Feijoa.CLI.checkSurfaceFiles_sound",
    "Feijoa.CLI.extractSurfaceFromFiles_sound",
    # `feijoa extract --run` composed with the theorem above; owner decision 2026-12-19 (issue #386)
    "Feijoa.CLI.runExtracted_extractSurfaceFromFiles_sound",
    # `feijoa extract --counted-by`, composed with `extractSurfaceFromFiles_sound` (ADR-33); the check that it
    # wraps, `ExtractedProg.checkSteps_sound`, is pinned without choice
    "Feijoa.CLI.countedByFromFiles_sound",
    # M9.4 End-to-End Semantic Extraction Bridge (CLI String wrapper only)
    "Feijoa.Bridge.extractSurfaceFromFiles_semantic_adequacy",
    # LSP String/UTF-8 boundary theorems (Issues #24, #29, #138)
    "Feijoa.LSP.percentDecode_percentEncodePath",
    "Feijoa.LSP.uriToFilePath_filePathToUri",
    "Feijoa.LSP.extractModulePathQuick_agrees_parseSurfaceChars",
    "Feijoa.LSP.headerModulePath_agrees_parseSurfaceChars",
    "Feijoa.LSP.recordPreCheckDiagnostic_preserves_inv",
    "Feijoa.LSP.analyzeDocument_checkedOk_sound",
    "Feijoa.LSP.handleMessage_checkedOk_sound",
    "Feijoa.LSP.handleRawMessage_checkedOk_sound",
    "Feijoa.LSP.Session.inv",
    # Cold completeness of the server's checked verdict; owner decision 2026-12-18 (issue #205)
    "Feijoa.LSP.analyzeDocument_checkedOk_complete_cold",
    # CLI JSON String/UTF-8 codec theorem (Issue #139)
    "Feijoa.CLI.parseJson_render",
}

# Issue #387: the shape of the term substitution as definitional equations: binder cases of
# tsubstFastAt, its variable case, applyVar's hits and shiftTerm's cases. They name only the plain
# functions; with the cases of shiftDT and Cof.dshiftAt (#389) they replace the retired step
# counts (ADR-25). They are headline theorems, and the `run_meta` check in
# Feijoa/Audit.lean must report each one as proved by rfl: a per-binder shift computes the same
# terms, so the statements alone would admit it and only the rfl requirement rules it out.
RFL_SHAPE_THEOREMS = {
    "Feijoa.Syntax.Ty.tsubstFastAt_pi",
    "Feijoa.Syntax.Ty.tsubstFastAt_sigma",
    "Feijoa.Syntax.Ty.tsubstFastAt_pathP",
    "Feijoa.Syntax.Ty.tsubstFastAt_quot",
    "Feijoa.Syntax.Tm.tsubstFastAt_var",
    "Feijoa.Syntax.Tm.tsubstFastAt_emptyRec",
    "Feijoa.Syntax.Tm.tsubstFastAt_boolRec",
    "Feijoa.Syntax.Tm.tsubstFastAt_natRec",
    "Feijoa.Syntax.Tm.tsubstFastAt_sumRec",
    "Feijoa.Syntax.Tm.tsubstFastAt_lam",
    "Feijoa.Syntax.Tm.tsubstFastAt_plam",
    "Feijoa.Syntax.Tm.tsubstFastAt_com",
    "Feijoa.Syntax.Tm.tsubstFastAt_fhcom",
    "Feijoa.Syntax.Tm.tsubstFastAt_cPi",
    "Feijoa.Syntax.Tm.tsubstFastAt_cSigma",
    "Feijoa.Syntax.Tm.tsubstFastAt_cPathP",
    "Feijoa.Syntax.Tm.tsubstFastAt_listRec",
    "Feijoa.Syntax.Tm.tsubstFastAt_s1Rec",
    "Feijoa.Syntax.Tm.tsubstFastAt_coeHit",
    "Feijoa.Syntax.Tm.tsubstFastAt_truncRec",
    "Feijoa.Syntax.Tm.tsubstFastAt_idRec",
    "Feijoa.Syntax.Tm.tsubstFastAt_quotRec",
    "Feijoa.Syntax.Tm.tsubstFastAt_cQuot",
    "Feijoa.Syntax.Tm.tsubstFastAt_pushoutRec",
    "Feijoa.Syntax.FastTSub.applyVar_single",
    "Feijoa.Syntax.FastTSub.applyVar_pair2",
    "Feijoa.Syntax.FastTSub.applyVar_pair3",
    "Feijoa.Syntax.FastTSub.applyVar_replace0",
    "Feijoa.Syntax.FastTSub.applyVar_head",
    "Feijoa.Syntax.FastTSub.applyVar_spine",
    "Feijoa.Syntax.shiftTerm_zero_zero",
    "Feijoa.Syntax.shiftTerm_zero_succ",
    "Feijoa.Syntax.shiftTerm_succ",
    "Feijoa.Syntax.Cof.dshiftAt_call",
    "Feijoa.Syntax.Cof.dshiftAt_ceq",
    "Feijoa.Syntax.Cof.dshiftAt_cor",
    "Feijoa.Syntax.Cof.dshiftAt_cand",
    "Feijoa.Syntax.Ty.shiftDT_empty",
    "Feijoa.Syntax.Ty.shiftDT_unit",
    "Feijoa.Syntax.Ty.shiftDT_bool",
    "Feijoa.Syntax.Ty.shiftDT_nat",
    "Feijoa.Syntax.Ty.shiftDT_sum",
    "Feijoa.Syntax.Ty.shiftDT_pi",
    "Feijoa.Syntax.Ty.shiftDT_sigma",
    "Feijoa.Syntax.Ty.shiftDT_pathP",
    "Feijoa.Syntax.Ty.shiftDT_u",
    "Feijoa.Syntax.Ty.shiftDT_el",
    "Feijoa.Syntax.Ty.shiftDT_glue",
    "Feijoa.Syntax.Ty.shiftDT_list",
    "Feijoa.Syntax.Ty.shiftDT_s1",
    "Feijoa.Syntax.Ty.shiftDT_trunc",
    "Feijoa.Syntax.Ty.shiftDT_id",
    "Feijoa.Syntax.Ty.shiftDT_quot",
    "Feijoa.Syntax.Ty.shiftDT_pushout",
    "Feijoa.Syntax.Tm.shiftDT_var",
    "Feijoa.Syntax.Tm.shiftDT_const",
    "Feijoa.Syntax.Tm.shiftDT_emptyRec",
    "Feijoa.Syntax.Tm.shiftDT_tt",
    "Feijoa.Syntax.Tm.shiftDT_true",
    "Feijoa.Syntax.Tm.shiftDT_false",
    "Feijoa.Syntax.Tm.shiftDT_boolRec",
    "Feijoa.Syntax.Tm.shiftDT_zero",
    "Feijoa.Syntax.Tm.shiftDT_natLit",
    "Feijoa.Syntax.Tm.shiftDT_succ",
    "Feijoa.Syntax.Tm.shiftDT_natRec",
    "Feijoa.Syntax.Tm.shiftDT_inl",
    "Feijoa.Syntax.Tm.shiftDT_inr",
    "Feijoa.Syntax.Tm.shiftDT_sumRec",
    "Feijoa.Syntax.Tm.shiftDT_lam",
    "Feijoa.Syntax.Tm.shiftDT_app",
    "Feijoa.Syntax.Tm.shiftDT_pair",
    "Feijoa.Syntax.Tm.shiftDT_fst",
    "Feijoa.Syntax.Tm.shiftDT_snd",
    "Feijoa.Syntax.Tm.shiftDT_plam",
    "Feijoa.Syntax.Tm.shiftDT_papp",
    "Feijoa.Syntax.Tm.shiftDT_abort",
    "Feijoa.Syntax.Tm.shiftDT_split",
    "Feijoa.Syntax.Tm.shiftDT_com",
    "Feijoa.Syntax.Tm.shiftDT_fhcom",
    "Feijoa.Syntax.Tm.shiftDT_ann",
    "Feijoa.Syntax.Tm.shiftDT_cEmpty",
    "Feijoa.Syntax.Tm.shiftDT_cUnit",
    "Feijoa.Syntax.Tm.shiftDT_cBool",
    "Feijoa.Syntax.Tm.shiftDT_cNat",
    "Feijoa.Syntax.Tm.shiftDT_cU",
    "Feijoa.Syntax.Tm.shiftDT_cSum",
    "Feijoa.Syntax.Tm.shiftDT_cPi",
    "Feijoa.Syntax.Tm.shiftDT_cSigma",
    "Feijoa.Syntax.Tm.shiftDT_cPathP",
    "Feijoa.Syntax.Tm.shiftDT_cGlue",
    "Feijoa.Syntax.Tm.shiftDT_lift",
    "Feijoa.Syntax.Tm.shiftDT_glueTm",
    "Feijoa.Syntax.Tm.shiftDT_unglue",
    "Feijoa.Syntax.Tm.shiftDT_nil",
    "Feijoa.Syntax.Tm.shiftDT_cons",
    "Feijoa.Syntax.Tm.shiftDT_listRec",
    "Feijoa.Syntax.Tm.shiftDT_cList",
    "Feijoa.Syntax.Tm.shiftDT_base",
    "Feijoa.Syntax.Tm.shiftDT_loop",
    "Feijoa.Syntax.Tm.shiftDT_s1Rec",
    "Feijoa.Syntax.Tm.shiftDT_cS1",
    "Feijoa.Syntax.Tm.shiftDT_coeHit",
    "Feijoa.Syntax.Tm.shiftDT_inTrunc",
    "Feijoa.Syntax.Tm.shiftDT_squash",
    "Feijoa.Syntax.Tm.shiftDT_truncRec",
    "Feijoa.Syntax.Tm.shiftDT_cTrunc",
    "Feijoa.Syntax.Tm.shiftDT_idIn",
    "Feijoa.Syntax.Tm.shiftDT_idRec",
    "Feijoa.Syntax.Tm.shiftDT_cId",
    "Feijoa.Syntax.Tm.shiftDT_quotIn",
    "Feijoa.Syntax.Tm.shiftDT_quotEq",
    "Feijoa.Syntax.Tm.shiftDT_quotTrunc",
    "Feijoa.Syntax.Tm.shiftDT_quotRec",
    "Feijoa.Syntax.Tm.shiftDT_cQuot",
    "Feijoa.Syntax.Tm.shiftDT_inlP",
    "Feijoa.Syntax.Tm.shiftDT_inrP",
    "Feijoa.Syntax.Tm.shiftDT_glueP",
    "Feijoa.Syntax.Tm.shiftDT_pushoutRec",
    "Feijoa.Syntax.Tm.shiftDT_cPushout",
}

# Required headline theorem inventory (omitting any entry fails Gate [4/7]).
REQUIRED_THEOREMS = RFL_SHAPE_THEOREMS | {
    # Issue #623: the evaluator that computes each argument once agrees with the one it replaces (ADR-36)
    "Feijoa.Kernel.Shared.whnfTy_ok",
    "Feijoa.Kernel.Shared.whnfTm_ok",
    "Feijoa.Kernel.Shared.whnfTy_of_ok",
    "Feijoa.Kernel.Shared.whnfTm_of_ok",
    "Feijoa.Kernel.Shared.whnfTy_mono",
    "Feijoa.Kernel.Shared.whnfTm_mono",
    "Feijoa.Kernel.checkDeclHead_shared",
    "Feijoa.Kernel.checkDeclHead_ev",
    # Issue #207: the pure LSP frame header scanner
    "Feijoa.LSP.decimalValue_natDecimalBytes",
    "Feijoa.LSP.scanHeader_lspFrameOf",
    "Feijoa.LSP.parseContentLength_missing",
    "Feijoa.LSP.scanHeader_limit",
    "Feijoa.LSP.scanHeader_long_line",
    "Feijoa.LSP.readHeaderFrom_scanHeader",
    # Issue #204: `feijoa check` exit status from a typed outcome
    "Feijoa.CLI.CheckOutcome.exitCode_eq_zero_iff",
    "Feijoa.CLI.CheckOutcome.exitCode_eq_one_iff",
    "Feijoa.CLI.CheckOutcome.exitCode_eq_two_iff",
    "Feijoa.CLI.CheckOutcome.exitCode_eq_three_iff",
    "Feijoa.CLI.CheckOutcome.ofDiag_exitCode",
    # F1/F2/F5b Syntax
    "Feijoa.Syntax.Ty.dsubst_id",
    "Feijoa.Syntax.Ty.dsubst_comp",
    "Feijoa.Syntax.Tm.tsubst_id",
    "Feijoa.Syntax.Tm.tsubst_dsubst_comm",
    "Feijoa.Syntax.Tm.tsubst_comp",
    # Cost (issue #100): proved about the production FastSubst shift and substitution, and zonk
    "Feijoa.Syntax.Ty.shiftDT_size_eq",
    "Feijoa.Syntax.Tm.shiftDT_size_eq",
    "Feijoa.Syntax.Ty.tsubstFast_size_le",
    "Feijoa.Syntax.Tm.tsubstFast_size_le",
    # Step counts of the same functions (ADR-40), generated by `count_steps`
    "Feijoa.Syntax.Ty.shiftDT_steps_le",
    "Feijoa.Syntax.Tm.shiftDT_steps_le",
    "Feijoa.Syntax.FastTSub.applyVar_steps_le",
    "Feijoa.Syntax.Ty.tsubstFastAt_steps_le",
    "Feijoa.Syntax.Tm.tsubstFastAt_steps_le",
    "Feijoa.Frontend.Trie.get_steps_le",
    "Feijoa.Frontend.Trie.insert_steps_le",
    "Feijoa.Frontend.Trie.ofList_steps_le",
    "Feijoa.Frontend.takeDigits_steps_le",
    "Feijoa.Frontend.takeNatChars_eq",
    "Feijoa.Frontend.globalNames_steps_le",
    "Feijoa.Syntax.Ty.dsubstFastAt_steps_le",
    "Feijoa.Syntax.Tm.dsubstFastAt_steps_le",
    "Feijoa.Syntax.Cof.dshiftAt_steps_le",
    "Feijoa.Syntax.Cof.dsubstFastAt_steps_le",
    "Feijoa.Frontend.Surface.Numbered.Ask.follow_steps_le",
    "Feijoa.Frontend.Surface.Numbered.letsAround_steps_le",
    "Feijoa.Frontend.Surface.Numbered.keeps_steps_le",
    "Feijoa.Frontend.Surface.Numbered.projNames_steps_le",
    "Feijoa.Frontend.Surface.Numbered.writes_steps_le",
    "Feijoa.Frontend.Surface.searchField_eq",
    "Feijoa.Frontend.Surface.searchField_steps_le",
    "Feijoa.Frontend.Surface.ETm.size_steps_le",
    "Feijoa.Frontend.Surface.SurfaceExpr.size_steps_le",
    "Feijoa.Syntax.Ty.used_steps_le",
    "Feijoa.Syntax.Tm.used_steps_le",
    "Feijoa.Kernel.cofNf_cofCases",
    "Feijoa.Kernel.cofCases_steps_le",
    "Feijoa.Kernel.Shared.Env.get_steps_le",
    "Feijoa.Kernel.Shared.Tree.find_steps_le",
    "Feijoa.Kernel.Shared.Tree.insert_steps_le",
    # and of looking up a term that the extractor could not translate
    "Feijoa.Syntax.Ty.fold_steps_le",
    "Feijoa.Syntax.Tm.fold_steps_le",
    "Feijoa.Syntax.Tm.size_not_bounded_by_stored",
    "Feijoa.Syntax.Ty.renumber_steps_le",
    "Feijoa.Syntax.Tm.renumber_steps_le",
    "Feijoa.Syntax.Tm.shape_steps_le",
    "Feijoa.Syntax.Tm.waits_steps_le",
    "Feijoa.Syntax.Tm.callee?_steps_le",
    "Feijoa.Syntax.Tm.args_steps_le",
    "Feijoa.Extract.placeIn_steps_le",
    "Feijoa.Extract.FailedTerms.add_steps_le",
    "Feijoa.Extract.FailedTerms.find?_steps_le",
    "Feijoa.Syntax.Ctx.lookupFastAux_steps_le",
    "Feijoa.Extract.usedFrom_steps_le",
    # and of the whole search for a translation
    "Feijoa.Syntax.Tm.room_le",
    "Feijoa.Syntax.Tm.beqFast_steps_le",
    "Feijoa.Extract.Failed.why?_steps_le",
    "Feijoa.Extract.Failed.add_steps_le",
    "Feijoa.Extract.lowerTm_asked_le",
    # and of the functions around the counter of a program's steps (ADR-33)
    "Feijoa.Extract.IRTy.counted_steps_le",
    "Feijoa.Extract.EnvC.get_steps_le",
    "Feijoa.Extract.natPowLoopC_steps_le",
    "Feijoa.Extract.natFoldLoopC_steps_le",
    "Feijoa.Extract.listFoldLoopC_steps_le",
    "Feijoa.Extract.DataTy.toCounted_steps_le",
    "Feijoa.Extract.DataTy.ofCounted_steps_le",
    # and of the way from an extracted program to the function that counts its steps (ADR-33)
    "Feijoa.Extract.IRExpr.flat_steps_le",
    "Feijoa.Extract.ExtractedProg.stepTerm_steps_le",
    "Feijoa.Extract.ExtractedProg.checkSteps_work",
    "Feijoa.Extract.ExtractedProg.showSteps_steps_le",
    # a term that the extractor could not translate is found again
    "Feijoa.Extract.Failed.Holds.why?_iff",
    "Feijoa.Extract.Failed.Holds.add",
    # and of small functions of the kernel and the elaborator
    "Feijoa.Syntax.Lvl.inScope_steps_le",
    "Feijoa.Syntax.Lvl.lmap_steps_le",
    "Feijoa.Syntax.Ty.cmap_steps_le",
    "Feijoa.Syntax.Tm.cmap_steps_le",
    "Feijoa.Syntax.Ty.lmap_steps_le",
    "Feijoa.Syntax.Tm.lmap_steps_le",
    "Feijoa.Syntax.Ty.lvlScoped_steps_le",
    "Feijoa.Syntax.Tm.lvlScoped_steps_le",
    "Feijoa.Kernel.tyDepth_steps_le",
    "Feijoa.Kernel.tmDepth_steps_le",
    "Feijoa.Syntax.Ctx.dshiftFast_steps_le",
    "Feijoa.Syntax.FaceCtx.dshiftFast_steps_le",
    "Feijoa.Syntax.peelApps_steps_le",
    "Feijoa.Syntax.Lvl.eqDec_steps_le",
    "Feijoa.Syntax.Lvl.listEqDec_steps_le",
    "Feijoa.Frontend.Surface.ETm.tshift_steps_le",
    "Feijoa.Frontend.Surface.ETm.dshift_steps_le",
    "Feijoa.Frontend.Surface.ETm.dsubst1_steps_le",
    "Feijoa.Frontend.Surface.ETm.tsubst1_steps_le",
    "Feijoa.Frontend.Surface.ETm.countVar_steps_le",
    "Feijoa.Frontend.Surface.ETm.abstractVar_steps_le",
    "Feijoa.Frontend.Surface.ETm.occursMeta_steps_le",
    "Feijoa.Frontend.Surface.ETm.hasAnyMeta_steps_le",
    "Feijoa.Frontend.Surface.firstUnfolded_eq_ok_some_iff",
    "Feijoa.Frontend.Surface.alignHeads_left",
    "Feijoa.Frontend.Surface.firstUnfolded_steps_le",
    "Feijoa.Frontend.Surface.declaredAfter_steps_le",
    "Feijoa.Frontend.Surface.ELvl.withoutMeta_least",
    "Feijoa.Frontend.Surface.ELvl.withoutMeta_steps_le",
    "Feijoa.Frontend.Surface.universesIn_steps_le",
    "Feijoa.Frontend.Surface.zonk_ok_zonked",
    "Feijoa.Frontend.Surface.finishLetIn_body_zonked",
    "Feijoa.Frontend.Surface.finishLetIn_retTy_zonked",
    "Feijoa.Frontend.Surface.finishLetIn_size_le",
    "Feijoa.Frontend.Surface.scanVarUsage_count_eq_countVar",
    "Feijoa.Frontend.Surface.scanVarUsage_depUse_eq_false",
    "Feijoa.Frontend.Surface.scanVarUsage_var_ty_zonked",
    "Feijoa.Frontend.Surface.finishLetIn_zonked_all",
    "Feijoa.Frontend.Surface.finishLetIn_shares_size_eq",
    "Feijoa.Kernel.convTyWith_le_convTy",
    "Feijoa.Kernel.convTmWith_le_convTm",
    "Feijoa.Kernel.convTy_ev_convTyWith",
    "Feijoa.Kernel.convTm_ev_convTmWith",
    "Feijoa.Kernel.Question.stored_steps_le",
    "Feijoa.Kernel.Question.hash_steps_le",
    "Feijoa.Kernel.Question.trim_steps_le",
    "Feijoa.Kernel.Question.le_nodes_of_trim",
    "Feijoa.Kernel.Question.hash_steps_of_trim",
    "Feijoa.Kernel.conv_tren",
    "Feijoa.Kernel.Question.trim_direct",
    "Feijoa.Frontend.Surface.finishLetIn_shares_closed",
    "Feijoa.Frontend.Surface.finishLetIn_open_size_eq",
    "Feijoa.Frontend.Surface.ETm.closeLets_steps_le",
    "Feijoa.Syntax.Lvl.leDec_iff",
    "Feijoa.Syntax.Lvl.eqDec_iff",
    "Feijoa.Syntax.Lvl.ltDec_iff",
    "Feijoa.Syntax.Lvl.exists_ne_of_not_eqv",
    # F1/F2/F5b Rules
    "Feijoa.Rules.HasType.sigWeaken",
    "Feijoa.Rules.HasType.dsubst",
    "Feijoa.Rules.HasType.tren",
    "Feijoa.Rules.HasType.tsubst",
    "Feijoa.Rules.HasType.lsubst",
    "Feijoa.Rules.HasType.tyWf",
    "Feijoa.Rules.TyEq.tyWfs",
    "Feijoa.Rules.TmEq.presup",
    # F1/F2/F3 Kernel
    "Feijoa.Kernel.whnfTy_sound",
    "Feijoa.Kernel.whnfTm_sound",
    "Feijoa.Kernel.convTy_sound",
    "Feijoa.Kernel.convTm_sound",
    "Feijoa.Kernel.checkTyWf_sound",
    "Feijoa.Kernel.inferType_sound",
    "Feijoa.Kernel.checkType_sound",
    "Feijoa.Kernel.checkDecl_sound",
    "Feijoa.Kernel.checkSig_sound",
    "Feijoa.Rules.cofSolveFast_map_toDSub",
    "Feijoa.Kernel.entailsFast_eq",
    "Feijoa.Kernel.consistentChoices_eq",
    "Feijoa.Rules.faceSubsts_eq",
    "Feijoa.Kernel.entailsDec_sound",
    "Feijoa.Kernel.entailsDec_complete",
    "Feijoa.Kernel.models_iff_entails",
    "Feijoa.Kernel.cofEqDec_sound",
    "Feijoa.Kernel.cofEqDec_complete",
    # L5 Kernel fuel monotonicity & annotated bidirectional completeness
    "Feijoa.Kernel.whnfTy_mono",
    "Feijoa.Kernel.whnfTm_mono",
    "Feijoa.Kernel.convTy_mono",
    "Feijoa.Kernel.convTm_mono",
    "Feijoa.Kernel.checkSig_mono",
    "Feijoa.Kernel.evalNatLit_sound",
    "Feijoa.Kernel.evalNatLit_mono",
    "Feijoa.Kernel.checkDecl_complete",
    "Feijoa.Kernel.checkSig_complete",
    "Feijoa.Kernel.BidirSig_sound",
    "Feijoa.Kernel.canonSig_complete",
    "Feijoa.Kernel.unannotated_beta_redex_hasType",
    "Feijoa.Kernel.unannotated_beta_redex_uncheckable",
    "Feijoa.Kernel.convTm_cPi_codeRed_complete",
    "Feijoa.Kernel.convTy_el_cPi_codeRed_complete",
    # F1/F2/F3 Model
    "Feijoa.Model.sigWf_sound",
    "Feijoa.Model.consistency",
    "Feijoa.Model.bool_disjoint",
    "Feijoa.Model.nat_injective",
    "Feijoa.Model.adequacy_bool",
    "Feijoa.Model.adequacy_nat",
    "Feijoa.Model.adequacy_nat_eq",
    "Feijoa.Model.path_bool_disjoint",
    "Feijoa.Model.universe_level_disjoint",
    "Feijoa.Model.path_empty_bool_disjoint",
    "Feijoa.Model.adequacy_list",
    "Feijoa.Model.adequacy_list_eq",
    "Feijoa.Model.list_nil_cons_disjoint",
    "Feijoa.Model.circle_loop_ne_refl",
    "Feijoa.Model.circle_loop_refl_path_empty",
    "Feijoa.Model.susp_empty_north_ne_south",
    "Feijoa.Model.susp_s1_surf_ne_refl",
    "Feijoa.Model.susp_s1_surf_refl_path_empty",
    "Feijoa.Model.trunc_empty_empty",
    "Feijoa.Model.trunc_no_choice_bool",
    "Feijoa.Model.id_bool_disjoint",
    "Feijoa.Model.id_s1_not_uip",
    "Feijoa.Model.sum_inl_inr_disjoint",
    "Feijoa.Model.adequacy_obs",
    "Feijoa.Model.adequacy_obs_eq",
    "Feijoa.Model.quot_empty_rel_disjoint",
    "Feijoa.Model.quot_parity_zero_ne_one",
    "Feijoa.Model.pushout_empty_inl_ne_inr",
    "Feijoa.Model.pushout_bool_loop_ne_refl",
    # Checking core modules
    "Feijoa.Frontend.checkCoreModules_sound",
    "Feijoa.Frontend.checkCoreModules_syms_sound",
    "Feijoa.Frontend.checkCoreModules_resume_sound",
    "Feijoa.Frontend.checkDeclPrefix_resume_sound",
    # Joining separately checked modules
    "Feijoa.Rules.SigWf.linkAll",
    "Feijoa.Frontend.Joins.report_sound",
    "Feijoa.Frontend.Joins.report_syms_sound",
    "Feijoa.Frontend.SeparateChecks.sound",
    "Feijoa.Frontend.fastViewOf_eq",
    "Feijoa.Frontend.Surface.MatchJoins.sound",
    "Feijoa.Frontend.Surface.SeparateMatches.joins",
    "Feijoa.Frontend.ObjectFile.decodeChecked_encodeChecked",
    "Feijoa.Frontend.ObjectFile.decodeRecord_encodeRecord",
    "Feijoa.CLI.checkModule_sound",
    "Feijoa.CLI.joinFiles_sound",
    # Surface front end (ADR-15) & Hint-Assisted Checking
    "Feijoa.Frontend.Surface.loadSurfaceModuleGraph_sound",
    "Feijoa.Frontend.Surface.checkSurfaceModMatches_sound",
    "Feijoa.Frontend.Surface.checkSurfaceModsMatches_sound",
    "Feijoa.Frontend.Surface.checkSurfaceModMatches_complete",
    "Feijoa.Frontend.Surface.checkSurfaceModsMatches_complete",
    "Feijoa.Frontend.Surface.sLvlEqv_iff",
    "Feijoa.Frontend.Surface.Numbered.lvlOk_elabLvl",
    "Feijoa.Frontend.Surface.Numbered.check_iff",
    "Feijoa.Frontend.Surface.Numbered.checkBody_iff",
    "Feijoa.Frontend.Surface.Numbered.var_only_binder",
    "Feijoa.Frontend.Surface.Numbered.let_reads_value",
    "Feijoa.Frontend.Surface.Numbered.case_reads_pattern",
    "Feijoa.Frontend.Surface.Numbered.noImp_only_binder",
    "Feijoa.Frontend.Surface.Numbered.bound_no_levels",
    "Feijoa.Frontend.Surface.Numbered.bound_applied",
    "Feijoa.Frontend.Surface.Numbered.dim_only_binder",
    "Feijoa.Frontend.Surface.Numbered.free_only_its_declaration",
    "Feijoa.Frontend.Surface.Numbered.other_el",
    "Feijoa.Frontend.Surface.Numbered.self_only_hypothesis",
    "Feijoa.Frontend.Surface.Numbered.instOk_sound",
    "Feijoa.Frontend.Surface.prettyCoreModuleChecked_named",
    "Feijoa.Frontend.Surface.letBetaAnn_tmEq_zeta",
    "Feijoa.Frontend.Surface.checkSurfaceValidatedModules_sound",
    "Feijoa.Frontend.Surface.checkSurfaceCharModules_sound",
    "Feijoa.Frontend.Surface.checkSurfaceCharModulesWithHints_sound",
    # The strict hint-assisted checker (2026-11-26 review, defect D6), which the tests run
    "Feijoa.Frontend.Surface.checkSurfaceCharModulesWithHintsStrict_sound",
    # F1/F2/F3 Extract
    "Feijoa.Extract.extractToIRWith_sound_erased",
    "Feijoa.Extract.extractToIR_sound_erased",
    "Feijoa.Extract.extractWith_sound",
    "Feijoa.Extract.extract_sound",
    "Feijoa.Extract.extractToIRWith_noPreconds_sound",
    "Feijoa.Extract.decodeJsonChars_encodeJsonChars",
    "Feijoa.Extract.decodeArgsChars_encodeArgsChars",
    # CLI boundary
    "Feijoa.CLI.checkSurfaceFiles_sound",
    # `feijoa check --core`
    "Feijoa.CLI.checkFilesFromCore_sound",
    "Feijoa.CLI.checkFilesFromCore_agrees",
    "Feijoa.CLI.extractSurfaceFromFiles_sound",
    # `feijoa extract --run` (issue #216): the in-process evaluation of an extracted entry
    "Feijoa.CLI.runExtracted_ok",
    # `feijoa extract --run --steps` (ADR-33)
    "Feijoa.CLI.runExtractedSteps_eq",
    # `feijoa extract --steps-module` and `--counted-by` (ADR-33)
    "Feijoa.Extract.ExtractedProg.stepFun_sound",
    "Feijoa.Extract.ExtractedProg.stepTerm_eval",
    "Feijoa.Extract.ExtractedProg.checkSteps_sound",
    "Feijoa.CLI.countedByFromFiles_sound",
    # Issue #411: the pure part of every extracted program's `main`, which `evalExtracted` also runs
    "Feijoa.Extract.runExportedChars_ok",
    "Feijoa.Extract.runExportedChars_error",
    # Issue #386: `runExtracted_ok` composed with the extraction theorem on the call Main.lean makes
    "Feijoa.CLI.runExtracted_extractSurfaceFromFiles_sound",
    # M9.4 End-to-End Semantic Extraction Bridge
    "Feijoa.Bridge.extractWith_semantic_adequacy",
    "Feijoa.Bridge.extractSurfaceCharModules_semantic_adequacy",
    "Feijoa.Bridge.extractSurfaceFromFiles_semantic_adequacy",
    # LSP URI & module-header boundary theorems (Issues #24, #29)
    "Feijoa.LSP.percentDecode_percentEncodePath",
    "Feijoa.LSP.uriToFilePath_filePathToUri",
    "Feijoa.LSP.extractModulePathQuick_agrees_parseSurfaceChars",
    "Feijoa.LSP.headerModulePath_agrees_parseSurfaceChars",
    # Surface cofibration round-trip, alpha-equivalence & pigeonhole freshness (Issues #20, #21, #29)
    "Feijoa.Frontend.Surface.scofToECof_ecofToSCof",
    "Feijoa.Frontend.Surface.scofAlphaEq_complete",
    "Feijoa.Frontend.Surface.pickFreshGenName_fresh",
    "Feijoa.Frontend.Surface.pickFreshWildName_fresh",
    # Elaborator fuel monotonicity (Issue #21)
    "Feijoa.Frontend.Surface.zonkLvl_mono",
    "Feijoa.Frontend.Surface.zonk_mono",
    "Feijoa.Frontend.Surface.eWhnf_mono",
    # Unified import resolution specifications (Issue #30)
    "Feijoa.CLI.dirOffer_spec",
    "Feijoa.CLI.resolveImport_ambiguous_iff",
    "Feijoa.CLI.resolveImport_root_order_indep",
    "Feijoa.CLI.resolveImport_fallback_only_when_no_root_offers",
    # Literal evaluator & conversion hook completeness (M10.0n, Issue #14)
    "Feijoa.Kernel.litAll_complete",
    "Feijoa.Kernel.evalNatLit_complete",
    "Feijoa.Kernel.convNatLit_complete",
    "Feijoa.Kernel.convTmDirectCore_nat_lit_complete",
    # Named structures specification (M10.3)
    "Feijoa.Frontend.Surface.pickFreshSelfName_fresh",
    "Feijoa.Frontend.Surface.expandStructDecl_names",
    "Feijoa.Frontend.Surface.expandStructDecl_head",
    "Feijoa.Frontend.Surface.expandStructDecl_proj_modes",
    # Sections specification (M10.3s)
    "Feijoa.Frontend.Surface.selectSectionVars_sublist",
    "Feijoa.Frontend.Surface.selectSectionVars_direct_mem",
    "Feijoa.Frontend.Surface.selectSectionVars_dep_mem",
    "Feijoa.Frontend.Surface.expandSectionDecl_spec",
    "Feijoa.Frontend.Surface.expandSectionDecl_body_irrelevant",
    # Import controls & parametric visibility specifications (Phase 11.4 & Issue #148)
    "Feijoa.Frontend.Surface.resolveVisibleUnqual_curMod_wins",
    "Feijoa.Frontend.Surface.resolveVisibleUnqual_importedHit_sound",
    "Feijoa.Frontend.Surface.resolveVisibleUnqual_blocked_never_importedHit",
    "Feijoa.Frontend.Surface.resolveMetaUnqual_curMod_wins",
    "Feijoa.Frontend.Surface.resolveMetaUnqual_uniqueImport_sound",
    "Feijoa.Frontend.Surface.resolveMetaUnqual_blocked_never_unique",
    "Feijoa.Frontend.Surface.allowsImportName_all_qualified",
    "Feijoa.Frontend.Surface.buildModAliasesChecked_consistent",
    # CLI JSON round-trip (Issue #139)
    "Feijoa.CLI.parseJson_render",
    # Stage 1 complete 0-dim cofibration satisfaction & refutation (Issue #147)
    "Feijoa.Extract.extCofEval0_sound",
    "Feijoa.Extract.extCofEval0_complete",
    "Feijoa.Extract.isRefutable0_sound",
    "Feijoa.Extract.isRefutable0_complete",
    # Stage 3 typed EnvNames binder-freshness & linear accumulator equivalence (Issue #151)
    "Feijoa.Extract.lookupVarName_ne_fresh_ge",
    "Feijoa.Extract.lookupVarName_idx_injective",
    "Feijoa.Extract.emitIRExpr_allSubenvsFresh",
    "Feijoa.Extract.emitIRExprAST_eq_spec",
    "Feijoa.Extract.emitIRExpr_eq_spec",
    # Incremental LSP prefix-checking & accepting-snapshot soundness (Issue #138)
    "Feijoa.LSP.SurfaceDecl.beqNoSpan_eq",
    "Feijoa.LSP.SurfaceImportSpecs.beqNoSpan_eq",
    "Feijoa.LSP.checkSurfaceDeclMatches_congr",
    "Feijoa.LSP.checkDepsPrefix_sound",
    "Feijoa.LSP.checkDeclsIncremental_allOk_sound",
    "Feijoa.LSP.recordPreCheckDiagnostic_preserves_inv",
    "Feijoa.LSP.analyzeDocument_checkedOk_sound",
    "Feijoa.LSP.handleMessage_checkedOk_sound",
    "Feijoa.LSP.handleRawMessage_checkedOk_sound",
    # Issues #612, #667: the invariant, which the theorems above assume, in every state of the server's loop
    "Feijoa.LSP.Session.inv",
    # Issue #205: batch acceptance gives every step of the server's cold path
    "Feijoa.LSP.checkDeclsIncremental_complete",
    "Feijoa.LSP.checkSurfaceCharModules_coldPath",
    "Feijoa.LSP.analyzeDocument_checkedOk_complete_cold",
    # Issue #416: resuming from stored declaration checkpoints accepts what batch accepts
    "Feijoa.LSP.checkDeclsIncremental_warm_complete",
    # After an import changes, elaborations kept from the last check give the same outcome
    "Feijoa.LSP.elabDepModulesMemo_eq",
    "Feijoa.LSP.checkDeclsKnown_eq",
    # Object files that hold what the elaborator gives change no answer about the imports
    "Feijoa.LSP.checkDepsPrefix_faithful",
    # Files that `feijoa elaborate` wrote do hold that
    "Feijoa.LSP.ObjectsWritten.faithful",
    # Issue #439: checking ignores declaration spans
    "Feijoa.LSP.elabDecl_respan",
    "Feijoa.LSP.checkModDecls_eraseSpans",
    "Feijoa.LSP.checkSurfaceDeclsMatches_eraseSpans",
    "Feijoa.LSP.elabSurfaceDecl_respan",
    "Feijoa.LSP.elabSurfaceDecls_eraseSpans",
    # Issue #150: ElabIR binder-hygiene / hint-reconstruction specs
    "Feijoa.Frontend.Surface.lookupLocal_val_eq_lookupNameIdx",
    # Issue #221: per-document LSP transitive import resolution & batch parity
    "Feijoa.CLI.loadTransitiveImportsFrom_unreached_congr",
    "Feijoa.CLI.loadTransitiveImportsFrom_ambiguous_head",
    "Feijoa.CLI.loadTransitiveImportsFrom_batch_lsp_agrees",
}

# Every pure function that `Main.lean` calls on an *accepting* path, mapped to the pinned theorem
# about that exact function. The audit used to be keyed to a theorem inventory only, so it pinned
# a sibling of a checker that the command line actually ran (2026-11-26 review, defect D6).
PRODUCTION_ENTRY_THEOREMS = {
    "checkSurfaceFiles": "Feijoa.CLI.checkSurfaceFiles_sound",
    "checkFilesFromCore": "Feijoa.CLI.checkFilesFromCore_sound",
    # `feijoa check-module` exits 0 on one module, whose imports it does not check.
    "checkModule": "Feijoa.CLI.checkModule_sound",
    # `feijoa join` exits 0 on files. The theorem assumes that accepted checks wrote the records.
    "joinFiles": "Feijoa.CLI.joinFiles_sound",
    "extractSurfaceFromFiles": "Feijoa.CLI.extractSurfaceFromFiles_sound",
    # `feijoa extract --run` (issue #216) prints this function's result with exit 0.
    "runExtracted": "Feijoa.CLI.runExtracted_ok",
    # The same with `--steps` (ADR-33).
    "runExtractedSteps": "Feijoa.CLI.runExtractedSteps_eq",
    # `feijoa extract --counted-by` (ADR-33) reports this function's success.
    "countedByFromFiles": "Feijoa.CLI.countedByFromFiles_sound",
}
# Entry points that never report acceptance on their own (goal display re-checks via checkSurfaceFiles).
NON_ACCEPTING_ENTRY_POINTS = {"inspectSurfaceFileGoals"}
# Main.lean must not name a hinted checker (`Surface.checkSurfaceCharModulesWithHints`,
# `Surface.checkSurfaceCharModulesWithHintsStrict`, …). A hint that passes the validator can still choose what is
# checked (issues #154, #225). The raw source is searched, comments and strings included, so no
# spelling of the call escapes the rule.
HINTED_CHECKER_RE = re.compile(r'[A-Za-z0-9_.]*WithHints[A-Za-z0-9_]*')
ENTRY_POINT_RE = re.compile(
    r'\b((?:check|extract|inspect|counted)[A-Za-z0-9]*File[A-Za-z0-9]*|checkModule|joinFiles|(?:run|eval)Extracted[A-Za-z0-9]*)\b'
)

# Every LSP server/IO checking or dispatch entry point in `Feijoa/LSP/{Server,IO}.lean`, mapped to
# its pinned soundness / invariant-preservation theorem (Issue #138).
LSP_ENTRY_THEOREMS = {
    "handleMessage": "Feijoa.LSP.handleMessage_checkedOk_sound",
    "handleRawMessage": "Feijoa.LSP.handleRawMessage_checkedOk_sound",
    "recordPreCheckDiagnostic": "Feijoa.LSP.recordPreCheckDiagnostic_preserves_inv",
    "analyzeDocument": "Feijoa.LSP.analyzeDocument_checkedOk_sound",
    "checkDepsPrefix": "Feijoa.LSP.checkDepsPrefix_sound",
    "checkDeclsIncremental": "Feijoa.LSP.checkDeclsIncremental_allOk_sound",
    "elabDepModulesMemo": "Feijoa.LSP.elabDepModulesMemo_eq",
    "checkDeclsKnown": "Feijoa.LSP.checkDeclsKnown_eq",
    "startServerState": "Feijoa.LSP.Session.inv",
}
LSP_ENTRY_RE = re.compile(
    r'\b((?:handleMessage|handleRawMessage|recordPreCheckDiagnostic|analyzeDocument|checkDepsPrefix|checkDeclsIncremental|elabDepModulesMemo|checkDeclsKnown|startServerState)[A-Za-z0-9_]*)\b'
)

# Lean 4.36 has no Lean.ofReduceBool or Lean.trustCompiler: native evaluation adds an axiom with a
# `_native` name component, which the check below reports as native evaluation (issue #202).
banned_always = {"sorryAx"}

entries = []
for m in re.finditer(r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", out, flags=re.S):
    name = m.group(1)
    if m.group(2).startswith("does not"):
        axioms = []
    else:
        axioms = [a.strip() for a in m.group(3).split(",") if a.strip()]
    entries.append((name, axioms))

if not entries:
    print("ERROR: No #print axioms entries found in Feijoa/Audit.lean output", file=sys.stderr)
    sys.exit(1)

# Parse Feijoa/Audit.lean directly to verify 1-to-1 explicit `example : ... :=` signature pins.
audit_src = pathlib.Path("Feijoa/Audit.lean").read_text()
# Each `example : ... :=` block ends with a standalone `@?Feijoa.<path>` proof term line.
pinned_set = set(re.findall(r':=\s*\n\s*@?(Feijoa\.[A-Za-z0-9_.?\'!]+)(?![A-Za-z0-9_.?\'!])', audit_src))
printed_names = [name for name, _ in entries]
printed_set = set(printed_names)

errors = []
for req in sorted(REQUIRED_THEOREMS):
    if req not in printed_set:
        errors.append(f"required headline theorem missing from #print axioms: {req}")
    if req not in pinned_set:
        errors.append(f"required headline theorem missing explicit signature pin: {req}")

# Issue #387: Feijoa/Audit.lean's `run_meta` check logs "'<name>' is proved by rfl" for each theorem
# it accepted. A name dropped from its list, or the check deleted, would otherwise pass unnoticed.
rfl_checked = set(re.findall(r"'([^']+)' is proved by rfl", out))
for req in sorted(RFL_SHAPE_THEOREMS):
    if req not in rfl_checked:
        errors.append(f"substitution-shape theorem not checked to be proved by rfl in Feijoa/Audit.lean: {req}")

for name in printed_names:
    if name not in pinned_set:
        errors.append(f"{name} has #print axioms but no matching `example : ... :=` signature pin")

# Production entry points: each one called from Main.lean needs a pinned theorem about itself.
main_path = pathlib.Path("Main.lean")
if not main_path.exists():
    errors.append("Main.lean not found: cannot audit production entry points")
else:
    main_src = main_path.read_text()
    main_code = "\n".join(l.split("--", 1)[0] for l in main_src.splitlines())
    for name in sorted(set(HINTED_CHECKER_RE.findall(main_src))):
        errors.append(f"Main.lean names the hinted checker '{name}': a hint can choose what is checked "
                      "(issues #154, #225); the verified check calls checkSurfaceFiles")
    for fn in sorted(set(ENTRY_POINT_RE.findall(main_code))):
        if fn in NON_ACCEPTING_ENTRY_POINTS:
            continue
        thm = PRODUCTION_ENTRY_THEOREMS.get(fn)
        if thm is None:
            errors.append(f"Main.lean calls entry point '{fn}' with no theorem in PRODUCTION_ENTRY_THEOREMS")
            continue
        if thm not in REQUIRED_THEOREMS:
            errors.append(f"entry point '{fn}': theorem {thm} is not in REQUIRED_THEOREMS")
        if not re.search(r'Feijoa\.CLI\.' + re.escape(fn) + r'\b', audit_src):
            errors.append(f"entry point '{fn}': Feijoa/Audit.lean has no pin stating a property of Feijoa.CLI.{fn}")

# LSP server & IO entry points (Issue #138): each one in Server.lean / IO.lean needs a pinned theorem.
for rel_lsp in ("Feijoa/LSP/Server.lean", "Feijoa/LSP/IO.lean"):
    lsp_path = pathlib.Path(rel_lsp)
    if not lsp_path.exists():
        errors.append(f"{rel_lsp} not found: cannot audit LSP entry points")
        continue
    lsp_code = "\n".join(l.split("--", 1)[0] for l in lsp_path.read_text().splitlines())
    for fn in sorted(set(LSP_ENTRY_RE.findall(lsp_code))):
        thm = LSP_ENTRY_THEOREMS.get(fn)
        if thm is None:
            errors.append(f"{rel_lsp} defines or calls LSP entry point '{fn}' with no theorem in LSP_ENTRY_THEOREMS")
            continue
        if thm not in REQUIRED_THEOREMS:
            errors.append(f"LSP entry point '{fn}': theorem {thm} is not in REQUIRED_THEOREMS")
        if not re.search(r'Feijoa\.LSP\.' + re.escape(fn) + r'\b', audit_src):
            errors.append(f"LSP entry point '{fn}': Feijoa/Audit.lean has no pin stating a property of Feijoa.LSP.{fn}")

# Those theorems speak of a running server because its loop keeps a `Session`, whose type rules out a
# state that the server can't reach (issues #612, #667). So the loop must have one, and use its functions.
io_path = pathlib.Path("Feijoa/LSP/IO.lean")
if io_path.exists():
    io_code = "\n".join(l.split("--", 1)[0] for l in io_path.read_text().splitlines())
    if io_code.count("let mut session : Session objects := .start cfg.fuel objects\n") != 1:
        errors.append("Feijoa/LSP/IO.lean: the server's loop must keep `let mut session : Session objects`")
    for fn in sorted(set(LSP_ENTRY_RE.findall(io_code))):
        errors.append(f"Feijoa/LSP/IO.lean uses '{fn}' directly; the loop calls the functions of `Session`")

for name, axioms in entries:
    for ax in axioms:
        if ax in banned_always:
            errors.append(f"{name} uses forbidden axiom {ax}")
        elif "_native" in ax.split("."):
            errors.append(f"{name} uses native-evaluation axiom {ax}, which trusts the Lean compiler")
        elif ax == "Classical.choice" and name not in CLASSICAL_BOUNDARY_ALLOWLIST:
            errors.append(f"{name} uses Classical.choice outside audited boundary allowlist")
        elif ax not in {"propext", "Quot.sound", "Classical.choice"}:
            errors.append(f"{name} uses unexpected axiom {ax}")

if errors:
    print("AXIOM & SIGNATURE AUDIT FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

# "Headline theorems" are the REQUIRED_THEOREMS. No document states their number, because every
# pull request that adds a theorem would then edit the same line. The printed theorems are every
# `#print axioms` line, required or not (issue #310).
print(f"    OK: Audited {len(entries)} printed theorems ({len(REQUIRED_THEOREMS)} required headline theorems, "
      f"{len(pinned_set & printed_set)}/{len(printed_set)} signature-pinned, 0 forbidden axioms)")

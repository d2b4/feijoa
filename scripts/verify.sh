#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

source scripts/bazel-env.sh

echo "==> [1/7] Checking Lean toolchain matches lean-toolchain"
expected_tc=$(tr -d '[:space:]' < lean-toolchain)
expected_ver="${expected_tc##*:v}"
actual_ver=$(lean --version)
# Match the exact version token: a release candidate such as 4.36.0-rc1 must not pass for 4.36.0.
if [[ "$actual_ver" != *"version ${expected_ver},"* ]]; then
  echo "ERROR: lean --version ($actual_ver) does not match lean-toolchain ($expected_tc)" >&2
  exit 1
fi
echo "    OK: $actual_ver"

echo "==> [2/7] Building the mainline targets (Feijoa, feijoa, FeijoaCost), with warnings as errors"
bash scripts/bazel.sh build //:Feijoa //:feijoa //:FeijoaCost
# Every compilation must have the option that makes a warning an error, or a warning would pass here.
bash scripts/bazel.sh aquery 'mnemonic(LeanCompile, deps(//:lean_env))' 2> /dev/null | python3 -c '
import re, sys
actions = [a for a in re.split(r"(?m)^(?=action )", sys.stdin.read()) if "Mnemonic: LeanCompile" in a]
lax = [a.splitlines()[0] for a in actions if "-DwarningAsError=true" not in a]
if lax or not actions:
    sys.exit(f"ERROR: {len(lax)} of {len(actions)} Lean compilations let warnings pass: {lax[:5]}")
print(f"    OK: warnings are errors in all {len(actions)} Lean compilations")
'

echo "==> [3/7] Running unit and negative test suite (//:unit_tests)"
bash scripts/bazel.sh test //:unit_tests

echo "==> [4/7] Building and auditing Feijoa/Audit.lean (#print axioms)"
audit_out=$(LEAN_PATH="$FEIJOA_BUILD" lean Feijoa/Audit.lean 2>&1)
echo "$audit_out"
python3 - "$audit_out" <<'PY'
import pathlib, re, sys

out = sys.argv[1]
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
    "Feijoa.Syntax.Tm.tsubstFastAt_suspRec",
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
    "Feijoa.Syntax.Ty.shiftDT_susp",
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
    "Feijoa.Syntax.Tm.shiftDT_north",
    "Feijoa.Syntax.Tm.shiftDT_south",
    "Feijoa.Syntax.Tm.shiftDT_merid",
    "Feijoa.Syntax.Tm.shiftDT_suspRec",
    "Feijoa.Syntax.Tm.shiftDT_coeHit",
    "Feijoa.Syntax.Tm.shiftDT_cSusp",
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
    # F0 baseline
    "Feijoa.Cubical.Expr.reduce_correct",
    "Feijoa.Cubical.Checked.endpoints_correct",
    "Feijoa.Cubical.Checked.extract_correct",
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
    "Feijoa.Frontend.Surface.zonk_ok_zonked",
    "Feijoa.Frontend.Surface.finishLetIn_body_zonked",
    "Feijoa.Frontend.Surface.finishLetIn_retTy_zonked",
    "Feijoa.Frontend.Surface.finishLetIn_size_le",
    "Feijoa.Frontend.Surface.scanVarUsage_count_eq_countVar",
    "Feijoa.Frontend.Surface.finishLetIn_zonked_all",
    "Feijoa.Frontend.Surface.finishLetIn_shares_size_eq",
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
    "Feijoa.Model.pathLine_nontrivial",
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
    # Surface front end (ADR-15) & Hint-Assisted Checking
    "Feijoa.Frontend.Surface.loadSurfaceModuleGraph_sound",
    "Feijoa.Frontend.Surface.checkSurfaceModMatches_sound",
    "Feijoa.Frontend.Surface.checkSurfaceModsMatches_sound",
    "Feijoa.Frontend.Surface.surfaceMatches_preserves_binding",
    "Feijoa.Frontend.Surface.sLvlEqv_iff",
    "Feijoa.Frontend.Surface.sLvlEqv_elabLvl",
    "Feijoa.Frontend.Surface.checkSurfaceModsMatches_preserves_binding",
    "Feijoa.Frontend.Surface.letBetaAnn_tmEq_zeta",
    "Feijoa.Frontend.Surface.checkSurfaceMatches_letBetaAnn_preserves_binding",
    "Feijoa.Frontend.Surface.surfaceDimOccurs_bound_self",
    "Feijoa.Frontend.Surface.checkSurfaceMatches_letZeta_boundDim_preserves_binding",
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
    # Extraction-vs-kernel weak-head simulation specifications (Issue #15)
    "Feijoa.Bridge.whnfTm_sim_extWhnfTm",
    "Feijoa.Bridge.whnfTy_sim_extWhnfTy",
    "Feijoa.Bridge.kernF2Norm_extNormTy",
    "Feijoa.Bridge.whnfTy_f2_extNormTy",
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
    # Issue #205: batch acceptance gives every step of the server's cold path
    "Feijoa.LSP.checkDeclsIncremental_complete",
    "Feijoa.LSP.checkSurfaceCharModules_coldPath",
    "Feijoa.LSP.analyzeDocument_checkedOk_complete_cold",
    # Issue #416: resuming from stored declaration checkpoints accepts what batch accepts
    "Feijoa.LSP.checkDeclsIncremental_warm_complete",
    # Issue #439: checking ignores declaration spans
    "Feijoa.LSP.elabDecl_respan",
    "Feijoa.LSP.checkModDecls_eraseSpans",
    "Feijoa.LSP.checkSurfaceDeclsMatches_eraseSpans",
    "Feijoa.LSP.elabSurfaceDecl_respan",
    "Feijoa.LSP.elabSurfaceDecls_eraseSpans",
    # Issue #150: ElabIR binder-hygiene / hint-reconstruction specs
    "Feijoa.Frontend.Surface.lookupLocal_val_eq_lookupNameIdx",
    "Feijoa.Frontend.Surface.coreExprToETm_etmToCoreExpr",
    "Feijoa.Frontend.Surface.etmToCoreExpr_elabTy_binding",
    "Feijoa.Frontend.Surface.etmToCoreExpr_elabTm_binding",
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
    "extractSurfaceFromFiles": "Feijoa.CLI.extractSurfaceFromFiles_sound",
    # `feijoa extract --run` (issue #216) prints this function's result with exit 0.
    "runExtracted": "Feijoa.CLI.runExtracted_ok",
}
# Entry points that never report acceptance on their own (goal display re-checks via checkSurfaceFiles).
NON_ACCEPTING_ENTRY_POINTS = {"inspectSurfaceFileGoals"}
# Main.lean must not name a hinted checker (`Surface.checkSurfaceCharModulesWithHints`,
# `Surface.checkSurfaceCharModulesWithHintsStrict`, …). A hint that passes the validator can still choose what is
# checked (issues #154, #225). The raw source is searched, comments and strings included, so no
# spelling of the call escapes the rule.
HINTED_CHECKER_RE = re.compile(r'[A-Za-z0-9_.]*WithHints[A-Za-z0-9_]*')
ENTRY_POINT_RE = re.compile(
    r'\b((?:check|extract|inspect)[A-Za-z0-9]*File[A-Za-z0-9]*|(?:run|eval)Extracted[A-Za-z0-9]*)\b'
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
}
LSP_ENTRY_RE = re.compile(
    r'\b((?:handleMessage|handleRawMessage|recordPreCheckDiagnostic|analyzeDocument|checkDepsPrefix|checkDeclsIncremental)[A-Za-z0-9_]*)\b'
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

# The capability map repeats the headline count; keep it equal to the inventory (defect D11).
cap_path = pathlib.Path("docs/capability-map.md")
if not cap_path.exists():
    errors.append("docs/capability-map.md not found: cannot check the stated headline theorem count")
else:
    stated = re.findall(r'`(\d+)/(\d+)` headline theorems', cap_path.read_text())
    if not stated:
        errors.append("docs/capability-map.md does not state '`N/N` headline theorems'")
    for a, b in stated:
        if int(a) != len(REQUIRED_THEOREMS) or int(b) != len(REQUIRED_THEOREMS):
            errors.append(
                f"docs/capability-map.md states {a}/{b} headline theorems; REQUIRED_THEOREMS has {len(REQUIRED_THEOREMS)}")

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

# "Headline theorems" are the REQUIRED_THEOREMS, the count docs/capability-map.md states; the
# printed theorems are every `#print axioms` line, required or not (issue #310).
print(f"    OK: Audited {len(entries)} printed theorems ({len(REQUIRED_THEOREMS)} required headline theorems, "
      f"{len(pinned_set & printed_set)}/{len(printed_set)} signature-pinned, 0 forbidden axioms)")
PY

echo "==> [5/7] Scanning verified mainline modules for hygiene and full layer DAG"
python3 - <<'PY'
import json, pathlib, re, subprocess, sys

root = pathlib.Path(".")
errors = []

CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")

# Lean 4.36 syntaxes whose interpolated-string argument (`interpolatedStr(term)`) directly follows
# the keyword. Inside such a string, `{...}` is code up to the matching `}`: string literals and
# comments there are lexed as code, so `s!"{"\""}"` and `s!"{"--"}"` cannot desynchronise the
# scan (Issue #36). Every other string literal is plain, where `{` is an ordinary character.
INTERP_PREFIXES = ("s!", "m!", "f!", "println!", "throwError", "dbg_trace",
                   "reportIssue!", "reportDbgIssue!", "reportEMatchIssue!")
# Lean 4.36 syntaxes that take an interpolated string after other arguments, and the parser alias
# that would define new ones. The scan cannot tell which string literal they apply to, so a
# mainline file may not use them (`throwError` / `m!` cover the same messages).
unclassifiable_interp_re = re.compile(
    r"(?<![A-Za-z0-9_'!?.])(throwErrorAt|throwNamedErrorAt|throwNamedError|logNamedErrorAt"
    r"|logNamedError|logNamedWarningAt|logNamedWarning|interpolatedStr)\b"
    r"|(?<![A-Za-z0-9_'!?])(Macro\.trace|trace_goal|trace)\[")

def _is_ident_char(c: str) -> bool:
    return c.isalnum() or c in "_'!?."

def _follows_interp_prefix(out) -> bool:
    # `out` holds the code emitted so far, with comments already removed, so the previous token
    # is found across whitespace and comments (`s! /- c -/ "{x}"` is interpolated too).
    tail = []
    seen = 0
    for chunk in reversed(out):
        tail.append(chunk)
        seen += len(chunk.strip())
        if seen > 24:
            break
    code = "".join(reversed(tail)).rstrip()
    for p in INTERP_PREFIXES:
        if code.endswith(p) and (len(code) == len(p) or not _is_ident_char(code[-len(p) - 1])):
            return True
    return False

def _skip_block_comment(src: str, i: int, out) -> int:
    # `src[i:i+2] == "/-"`; Lean block comments nest. A comment separates tokens, so it is replaced
    # by a space (`id/-c-/sorry` is `id sorry`, not `idsorry`); newlines are kept for line numbers.
    n = len(src)
    depth = 1
    i += 2
    out.append(" ")
    while i < n and depth > 0:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif src.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return i

def _lex_string(src: str, i: int, out, interp: bool) -> int:
    # `src[i] == '"'`. The content is dropped (newlines kept). In an interpolated string, each
    # `{...}` is lexed as code and emitted, so what it contains is scanned like any other code.
    n = len(src)
    out.append('"')
    i += 1
    while i < n:
        c = src[i]
        if c == "\\" and i + 1 < n:
            if src[i + 1] == "\n":
                out.append("\n")
            i += 2
        elif c == '"':
            out.append('"')
            return i + 1
        elif interp and c == "{":
            out.append("{")
            i = _lex_code(src, i + 1, out, in_interp=True)
        else:
            if c == "\n":
                out.append("\n")
            i += 1
    return i

def _lex_code(src: str, i: int, out, in_interp: bool = False) -> int:
    # Lex code from `i`, emitting it with comments and string contents removed. With `in_interp`,
    # stop after the `}` that closes the enclosing interpolation and return the index after it.
    n = len(src)
    depth = 0
    while i < n:
        c = src[i]
        if src.startswith("/-", i):
            i = _skip_block_comment(src, i, out)
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        elif c == "r" and not (i > 0 and _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                raw_end = '"' + ("#" * (j - (i + 1)))
                out.append('""')
                i = j + 1
                while i < n and not src.startswith(raw_end, i):
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
                if i < n:
                    i += len(raw_end)
            else:
                out.append(c)
                i += 1
        elif c == "«":
            # An escaped identifier `«...»` may contain any character but `»`, including quotes,
            # braces and comment markers, none of which is a delimiter there (`def «"» := 1` and
            # `s!"{let «}» := 1; ...}"` are valid Lean). Its word characters are kept, so the regexes
            # still see the words in it; everything else becomes a space. The identifier ends at
            # `»` (`«a»b` is two tokens). Without a closing `»`, `«` is an ordinary character.
            j = src.find("»", i + 1)
            if j < 0:
                out.append(c)
                i += 1
            else:
                body = src[i + 1:j]
                out.append("«" + "".join(ch if (ch.isalnum() or ch in "_.\n") else " " for ch in body) + "»")
                i = j + 1
        elif c == '"':
            i = _lex_string(src, i, out, _follows_interp_prefix(out))
        elif c == "'":
            prev = src[i - 1] if i > 0 else " "
            m = None if _is_ident_char(prev) and prev != "." else CHAR_LIT_RE.match(src, i)
            if m:
                out.append("' '")
                i = m.end()
            else:
                out.append(c)
                i += 1
        elif in_interp and c == "{":
            depth += 1
            out.append(c)
            i += 1
        elif in_interp and c == "}":
            out.append(c)
            i += 1
            if depth == 0:
                return i
            depth -= 1
        else:
            out.append(c)
            i += 1
    return i

def strip_comments_and_strings(src: str) -> str:
    # Remove nested block comments /- ... -/, line comments -- ..., the contents of string
    # literals "..." and raw strings r#"..."#, and character literals such as '"' (which must NOT
    # open a string: before the 2026-11-26 review a quote character literal hid everything up to
    # the next quote from this scan). The code inside an interpolated string's `{...}` is kept.
    out = []
    _lex_code(src, 0, out)
    return "".join(out)

mainline_files = []
for p in [pathlib.Path("Feijoa.lean"), pathlib.Path("Main.lean")]:
    if p.exists():
        mainline_files.append(p)
for p in sorted(pathlib.Path("Feijoa").rglob("*.lean")):
    if "Experiments" in p.parts or p == pathlib.Path("Feijoa/Experiments.lean"):
        continue
    mainline_files.append(p)

# Layer DAG contract (docs/organization.md): allowed imported layers per owning layer.
ALLOWED_LAYER_IMPORTS = {
    "Cubical":  {"Cubical"},
    "Syntax":   {"Syntax"},
    "Rules":    {"Syntax", "Rules"},
    "Kernel":   {"Syntax", "Rules", "Kernel"},
    "Model":    {"Syntax", "Rules", "Model"},
    "Extract":  {"Syntax", "Rules", "Extract"},
    "Frontend": {"Syntax", "Rules", "Kernel", "Frontend"},
    "CLI":      {"Syntax", "Rules", "Kernel", "Frontend", "Extract", "CLI"},
    "LSP":      {"Syntax", "Rules", "Kernel", "Frontend", "Extract", "CLI", "LSP"},
    "Bridge":   {"Syntax", "Rules", "Kernel", "Model", "Frontend", "Extract", "CLI", "Bridge"},
    # Cost measures and proofs (issue #100): only Feijoa/Audit.lean imports them. `Extract` since
    # issue #124 (row 2), for the extraction reducer's counted sources.
    "Cost":     {"Syntax", "Rules", "Kernel", "Frontend", "Extract", "Cost"},
}
# Roots that build the `feijoa` binary must never pull in the cost proofs.
NO_COST_ROOTS = {pathlib.Path("Feijoa.lean"), pathlib.Path("Main.lean")}

def file_layer(p: pathlib.Path):
    parts = p.parts
    if len(parts) >= 2 and parts[0] == "Feijoa":
        stem = parts[1][:-5] if parts[1].endswith(".lean") else parts[1]
        if stem in ALLOWED_LAYER_IMPORTS:
            return stem
    return None

banned_re = re.compile(
    r'\b(sorry|admit|axiom|partial|unsafe|native_decide|implemented_by|extern|csimp|opaque'
    r'|ofReduceBool|trustCompiler|lcProof|unsafeCast|bv_decide)\b')
# Compiler-trusting or kernel-skipping forms that are not single keywords.
banned_form_res = [
    (re.compile(r'\+\s*native\b'), "'+native' (compiler-trusting decision procedure)"),
    (re.compile(r'\bskipKernelTC\b'), "'debug.skipKernelTC' (skips the kernel)"),
]
# Only resource options may be set in mainline files.
ALLOWED_OPTIONS = {"maxHeartbeats", "maxRecDepth"}
set_option_re = re.compile(r'\bset_option\s+([A-Za-z0-9_.]+)')
# Second net, independent of the stripper: attribute syntax for a runtime replacement is rejected
# even inside a comment or string, so a future stripper bug cannot hide one. Prose may still name
# the keywords; only the `@[...]` form is matched.
raw_escape_re = re.compile(r'@\[[^\]\n]*\b(implemented_by|extern|csimp)\b')

# Imports are read by Lean's own header parser (`lean --deps-json`, the one the build uses for the
# import graph), not by a regex: before issue #332 a line regex saw only the first of
# `import A import B` and none of a `module` file's `public import`, `meta import` or
# `import all`. All files go to one `lean` call; a file Lean cannot read fails the gate.
IMPORTS = {}
def load_imports(paths):
    todo = sorted({p for p in paths if p not in IMPORTS})
    for k in range(0, len(todo), 256):
        chunk = todo[k:k + 256]
        r = subprocess.run(["lean", "--deps-json", *map(str, chunk)], capture_output=True, text=True)
        try:
            results = json.loads(r.stdout)["imports"] if r.returncode == 0 else None
        except (ValueError, KeyError, TypeError):
            results = None
        if results is None or len(results) != len(chunk):
            print(f"HYGIENE / DAG SCAN FAILED: lean --deps-json did not report the imports of {len(chunk)} "
                  f"file(s) (exit {r.returncode}):\n{r.stdout}{r.stderr}", file=sys.stderr)
            sys.exit(1)
        for p, res in zip(chunk, results):
            header = res.get("result") or {}
            if res.get("errors") or "imports" not in header:
                errors.append(f"{p}: lean --deps-json could not read the import header: {res.get('errors')}")
            IMPORTS[p] = [i["module"] for i in header.get("imports", [])]
def imports_of(p: pathlib.Path):
    load_imports([p])
    return IMPORTS[p]
load_imports(mainline_files + [r for r in NO_COST_ROOTS if r.exists()])

# The binary's import graph (from Feijoa.lean and Main.lean, through any module) must not reach the
# cost proofs (issue #100), however indirectly.
def module_file(mod: str):
    p = pathlib.Path(*mod.split(".")).with_suffix(".lean")
    return p if p.exists() else None
for root in sorted(NO_COST_ROOTS):
    if not root.exists():
        continue
    seen, stack = set(), [(root, [str(root)])]
    while stack:
        f, path = stack.pop()
        if f in seen:
            continue
        seen.add(f)
        for imp in imports_of(f):
            if imp == "Feijoa.Cost" or imp.startswith("Feijoa.Cost."):
                errors.append(f"{root}: imports {imp} (via {' -> '.join(path)}); the cost proofs are for Feijoa/Audit.lean only")
            elif imp.startswith("Feijoa") or imp == "Main":
                nf = module_file(imp)
                if nf is not None:
                    stack.append((nf, path + [imp]))

for lf in mainline_files:
    raw = lf.read_text()
    cleaned = strip_comments_and_strings(raw)
    owner_layer = file_layer(lf)
    for imp in imports_of(lf):
        if imp == "Feijoa.Experiments" or imp.startswith("Feijoa.Experiments."):
            errors.append(f"{lf}: mainline module imports {imp}")
        if owner_layer is not None and imp.startswith("Feijoa."):
            target_layer = imp.split(".")[1]
            if target_layer not in ALLOWED_LAYER_IMPORTS[owner_layer]:
                errors.append(
                    f"{lf}: layer DAG violation ({owner_layer} cannot import {imp}; allowed: {sorted(ALLOWED_LAYER_IMPORTS[owner_layer])})"
                )
        elif owner_layer is not None and imp == "Feijoa":
            errors.append(f"{lf}: layer DAG violation ({owner_layer} cannot import root Feijoa)")
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        for m in banned_re.finditer(line):
            errors.append(f"{lf}:{lineno}: forbidden keyword '{m.group(1)}'")
        for form_re, label in banned_form_res:
            if form_re.search(line):
                errors.append(f"{lf}:{lineno}: forbidden form {label}")
        for m in set_option_re.finditer(line):
            if m.group(1) not in ALLOWED_OPTIONS:
                errors.append(f"{lf}:{lineno}: option '{m.group(1)}' is not in the mainline allowlist")
        for m in unclassifiable_interp_re.finditer(line):
            errors.append(
                f"{lf}:{lineno}: forbidden form '{m.group(1) or m.group(2)}' (takes an interpolated "
                "string the hygiene scan cannot locate; use throwError or s!/m!)")
    for lineno, line in enumerate(raw.splitlines(), 1):
        m = raw_escape_re.search(line)
        if m:
            errors.append(f"{lf}:{lineno}: escape hatch in raw text '{m.group(0).strip()}'")

if errors:
    print("HYGIENE / DAG SCAN FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

print(f"    OK: Scanned {len(mainline_files)} mainline Lean files (0 hygiene/DAG violations)")
PY
feijoa_audit() { LEAN_PATH="$FEIJOA_BUILD" "$FEIJOA_BUILD/bin/feijoa-audit" "$@"; }
if [ "${FEIJOA_AUDIT_REPLAY:-0}" = "1" ]; then
    env_audit_out=$(feijoa_audit --replay)
else
    env_audit_out=$(feijoa_audit)
fi
echo "$env_audit_out"
# The main module of each program, except the tools and the extracted demonstration.
program_mains=$(bash scripts/bazel.sh query --noshow_progress \
  'labels(main, kind(lean_binary, //:all) except set(//:feijoa-audit //:fj-check //:fj-goals //:wind_pos3))' 2> /dev/null)
python3 - --check-audit-coverage "$env_audit_out" "$program_mains" <<'PY'
import json, pathlib, re, subprocess, sys

audit_out = sys.argv[2]
m = re.search(r'(?m)^\s*OK: Audited \d+ compiled constants in (.+?) \(0 violations\)\s*$', audit_out)
if not m:
    print("ENV AUDIT COVERAGE FAILED: could not parse audited module list from feijoa-audit output", file=sys.stderr)
    sys.exit(1)
audited = {s.strip() for s in m.group(1).split(",") if s.strip()}

# It must load the roots of the mainline with the main module of each program, every cost module, and
# through their imports every other module under Feijoa/ but the experiments, which nothing may import.
def name(p: pathlib.Path) -> str:
    return ".".join(p.with_suffix("").parts)

programs = {label.split(":")[-1] for label in sys.argv[3].split()}
if "Main" not in programs:
    print(f"ENV AUDIT COVERAGE FAILED: Main is not among the main modules of the programs: {sorted(programs)}", file=sys.stderr)
    sys.exit(1)
roots = {"Feijoa", "Feijoa.Audit"} | programs
sources = {name(p): p for p in sorted(pathlib.Path("Feijoa").rglob("*.lean")) if "Experiments" not in p.parts}
cost = {m for m in sources if m.startswith("Feijoa.Cost.")}
errors = [f"feijoa-audit default run did not load '{m}'" for m in sorted((roots | cost) - audited)]
if not cost:
    errors.append("found no module under Feijoa/Cost")

sources |= {m: pathlib.Path(f"{m}.lean") for m in ("Feijoa", "Main")}
names = list(sources)
r = subprocess.run(["lean", "--deps-json", *map(str, sources.values())], capture_output=True, text=True)
if r.returncode != 0:
    print(f"ENV AUDIT COVERAGE FAILED: lean --deps-json (exit {r.returncode}):\n{r.stderr}", file=sys.stderr)
    sys.exit(1)
imports = {m: [i["module"] for i in res["result"]["imports"]] for m, res in zip(names, json.loads(r.stdout)["imports"], strict=True)}
loaded, todo = set(), list(audited)
while todo:
    if (m := todo.pop()) not in loaded:
        loaded.add(m)
        todo += imports.get(m, [])
errors += [f"feijoa-audit default run does not reach '{m}'; import it from Feijoa.lean" for m in sorted(sources.keys() - loaded)
           if m not in cost and m not in roots]

if errors:
    print("ENV AUDIT COVERAGE FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)
PY
# The build makes feijoa, and so every result of a .fj target, only if Lean accepted the proofs that its
# checker is sound (docs/design/specification.md). Building the proofs above does not show that, so this
# asks whether the step that links a program reads them. For //:feijoa-unproved the answer must be no,
# which tests the question.
links_after_proofs() {
    bash scripts/bazel.sh aquery --noshow_progress \
      "inputs('.*/Feijoa/Audit\\.olean', mnemonic('LeanLink', $1))" 2> /dev/null | { grep '^action ' || true; }
}
waits=$(links_after_proofs //:feijoa)
[ -n "$waits" ] || { echo "PROOF DEPENDENCY FAILED: //:feijoa is built without waiting for //:Feijoa.Audit" >&2; exit 1; }
waits=$(links_after_proofs //:feijoa-unproved)
[ -z "$waits" ] || { echo "PROOF DEPENDENCY FAILED: //:feijoa-unproved waits for //:Feijoa.Audit" >&2; exit 1; }
users=$(bash scripts/bazel.sh query --noshow_progress \
  'same_pkg_direct_rdeps(//:feijoa-unproved)' 2> /dev/null) # Other packages can't see it.
[ -z "$users" ] || { echo "PROOF DEPENDENCY FAILED: these targets use //:feijoa-unproved:" $users >&2; exit 1; }
echo "    OK: //:feijoa waits for //:Feijoa.Audit, and no target uses //:feijoa-unproved"
# The call-by-value trap gate (#388): the probe's default-mode findings from the kernel,
# validator and elaborator roots must match the pinned `cbvProbeAllow` in tools/EnvAudit.lean.
# With it, the self-tests of these gates (scripts/test-verify-gates.sh). Bazel reuses a pass of either
# if none of its inputs changed since.
bash scripts/bazel.sh test --test_output=errors //:cbv_probe_test //:verify_gates_test

echo "==> [6/7] Running native extraction integration test (tests/extraction.sh) and boundary/parity tests (tests/boundaries.sh)"
# Each script is two tests, one of which sees lib/. Bazel reuses a pass if no input of the test changed since.
bash scripts/bazel.sh test --test_output=errors \
  //:extraction_test //:extraction_library_test //:boundaries_test //:boundaries_library_test

echo "==> [7/7] Checking git diff hygiene, Markdown links/anchors, Python bridge syntax, and the library gate self-test"
git diff --check
python3 - --check-docs <<'PY'
import pathlib, re, sys, urllib.parse

root = pathlib.Path(".").resolve()

def github_slug(heading: str) -> str:
    s = re.sub(r'\[([^\]]+)\]\([^)]*\)', r'\1', heading)
    s = s.replace('`', '')
    s = s.strip().lower()
    out = []
    for ch in s:
        if ch.isalnum() or ch in ('_', '-', ' '):
            out.append('-' if ch == ' ' else ch)
    return ''.join(out)

def iter_non_fenced_lines(text: str):
    fence_char = None
    fence_len = 0
    for lineno, line in enumerate(text.splitlines(), 1):
        m = re.match(r'^\s*(`{3,}|~{3,})(.*)$', line)
        if m:
            tok = m.group(1)
            rest = m.group(2)
            if fence_char is None:
                fence_char = tok[0]
                fence_len = len(tok)
                continue
            elif tok[0] == fence_char and len(tok) >= fence_len and rest.strip() == "":
                fence_char = None
                fence_len = 0
                continue
        if fence_char is None:
            yield lineno, line

def collect_anchors(md_path: pathlib.Path):
    anchors = set()
    counts = {}
    for _, line in iter_non_fenced_lines(md_path.read_text(encoding='utf-8')):
        m = re.match(r'^#{1,6}\s+(.*?)\s*#*\s*$', line)
        if m:
            base = github_slug(m.group(1))
            n = counts.get(base, 0)
            counts[base] = n + 1
            anchors.add(base if n == 0 else f"{base}-{n}")
    return anchors

md_files = sorted(
    p for p in pathlib.Path(".").rglob("*.md")
    if ".bazel" not in p.parts and ".git" not in p.parts
)
anchor_cache = {p.resolve(): collect_anchors(p) for p in md_files}
errors = []
inline_link_re = re.compile(r'!?\[[^\]]*\]\(([^)\s]+)(?:\s+"[^"]*")?\)')
ref_def_re = re.compile(r'^\s*\[[^\]]+\]:\s*(\S+)')

for md in md_files:
    for lineno, line in iter_non_fenced_lines(md.read_text(encoding='utf-8')):
        targets = []
        m_ref = ref_def_re.match(line)
        if m_ref:
            targets.append(m_ref.group(1).strip('<>'))
        else:
            cleaned = re.sub(r'`[^`]*`', '', line)
            for m in inline_link_re.finditer(cleaned):
                targets.append(m.group(1))
        for raw in targets:
            if raw.startswith(('http://', 'https://', 'mailto:')):
                continue
            if '#' in raw:
                target_part, anchor = raw.split('#', 1)
                anchor = urllib.parse.unquote(anchor)
            else:
                target_part, anchor = raw, None
            target = (md.parent / target_part).resolve() if target_part else md.resolve()
            if target != root and root not in target.parents:
                errors.append(f"{md}:{lineno}: link escapes repository root '{raw}'")
            elif not target.exists():
                errors.append(f"{md}:{lineno}: dead link target '{raw}'")
            elif anchor is not None and target.suffix == '.md':
                known = anchor_cache.get(target)
                if known is None:
                    known = collect_anchors(target)
                    anchor_cache[target] = known
                if anchor not in known:
                    errors.append(f"{md}:{lineno}: broken anchor '#{anchor}' in '{raw}'")

# A proof-of-concept report is evidence for a plan gate. It must say whether its code can be
# replayed (a commit that holds it) or was not retained, so a project report is never mistaken
# for a reproducible result (2026-11-26 review, defect D11).
for poc in sorted(pathlib.Path("docs/experiments").glob("poc*.md")) if pathlib.Path("docs/experiments").is_dir() else []:
    if not re.search(r'(?m)^- \*\*Replay:\*\*', poc.read_text(encoding='utf-8')):
        errors.append(f"{poc}: missing '- **Replay:**' line (commit holding the spike, or 'not retained')")

# Since #331 a new research-log entry or ADR is its own file, with no shared list or summary table
# for two pull requests to collide on. So nothing else stops two of them from taking one ADR number:
# check the names and that every ADR number, in decisions.md or in decisions/, is used once.
entry_slug = r'[a-z0-9]+(?:-[a-z0-9]+)*\.md'
rl_dir = pathlib.Path("docs/research-log")
for f in sorted(rl_dir.iterdir()) if rl_dir.is_dir() else []:
    if f.name != "README.md" and not re.fullmatch(r'\d{4}-\d{2}-\d{2}-' + entry_slug, f.name):
        errors.append(f"{f}: research-log entry not named 'YYYY-MM-DD-<slug>.md'")
adr_defs = {}
dec_md = pathlib.Path("docs/decisions.md")
if dec_md.is_file():
    for lineno, line in iter_non_fenced_lines(dec_md.read_text(encoding='utf-8')):
        m = re.match(r'^###\s+ADR-(\d+):', line)
        if m:
            adr_defs.setdefault(int(m.group(1)), []).append(f"{dec_md}:{lineno}")
dec_dir = pathlib.Path("docs/decisions")
for f in sorted(dec_dir.iterdir()) if dec_dir.is_dir() else []:
    if f.name == "README.md":
        continue
    m = re.fullmatch(r'adr-(\d{2,})-' + entry_slug, f.name)
    if not m:
        errors.append(f"{f}: ADR file not named 'adr-NN-<slug>.md'")
        continue
    first = next((l for _, l in iter_non_fenced_lines(f.read_text(encoding='utf-8')) if l.strip()), "")
    if not re.match(r'^#\s+ADR-' + m.group(1) + r':', first):
        errors.append(f"{f}: first line is not the heading '# ADR-{m.group(1)}: <title>'")
    adr_defs.setdefault(int(m.group(1)), []).append(str(f))
for n, places in sorted(adr_defs.items()):
    if len(places) > 1:
        errors.append(f"ADR-{n:02d} is defined more than once: {', '.join(places)}")

# docs/design/surface-grammar.md lists the reserved words, which the two lexers define. A lexer arm
# spells a word as the characters after a prefix: none, 'B' under `match rest with`, or 'c', 'B'
# under `match rest2 with`.
grammar = pathlib.Path("docs/design/surface-grammar.md")
if grammar.is_file():
    lexed, arms = set(), 0
    for lexer in ("Feijoa/Frontend/Lexer.lean", "Feijoa/Frontend/Surface/Lexer.lean"):
        prefix = ""
        for line in pathlib.Path(lexer).read_text(encoding='utf-8').splitlines():
            m = re.match(r"\s*\| '(\w)' => match (rest2?) with", line)
            if m:
                prefix = ("c" if m.group(2) == "rest2" else "") + m.group(1)
            arms += line.count("=> .kw")
            for chars in re.findall(r"\[((?:'\w'(?:, )?)*)\] => \.kw", line):
                lexed.add(prefix + "".join(re.findall(r"'(\w)'", chars)))
    section = re.search(r'(?ms)^### Reserved keywords$(.*?)^#', grammar.read_text(encoding='utf-8'))
    listed = set(re.findall(r'`(\w+)`', section.group(1))) if section else set()
    if len(lexed) != arms or not lexed:
        errors.append(f"{grammar}: read {len(lexed)} reserved words from {arms} lexer arms; update this check to the lexers' layout")
    for w in sorted(lexed - listed):
        errors.append(f"{grammar}: reserved word '{w}' of the lexers is not listed under 'Reserved keywords'")
    for w in sorted(listed - lexed):
        errors.append(f"{grammar}: '{w}' is listed under 'Reserved keywords' but no lexer reserves it")

if errors:
    print("MARKDOWN LINK / ANCHOR AUDIT FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

print(f"    OK: Audited {len(md_files)} Markdown files (0 dead links, 0 broken anchors)")
PY
PYTHONDONTWRITEBYTECODE=1 python3 -m py_compile tools/*.py scripts/*.py
echo "    OK: Python scripts syntax-checked (tools/*.py, scripts/*.py)"
# One at a time: bash reads only the first file it is given, and takes the others as arguments.
for f in scripts/*.sh tests/*.sh bazel/*.sh; do
  bash -n "$f"
done
echo "    OK: Shell scripts syntax-checked (scripts/*.sh, tests/*.sh, bazel/*.sh)"
# The library gate (scripts/verify_lib.py via scripts/verify-lib.sh) checks lib/ separately; its
# self-test runs here so the gate keeps failing for the right reasons as the front end changes (M12.1).
bash scripts/bazel.sh test --test_output=errors //:library_gate_self_test

echo "ALL VERIFICATION GATES PASSED."

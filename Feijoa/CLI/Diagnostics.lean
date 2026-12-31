import Feijoa.Frontend.Surface.PrettyCore
import Feijoa.CLI.Json.Defs
import Feijoa.Frontend.Surface.Lower.Defs
import Feijoa.Extract.Residualize.BaseDefs

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend
open Feijoa.Extract

/-!
# Structured Human & JSON CLI Diagnostics (`Feijoa/CLI/Diagnostics.lean`)

Maps structured errors from `Feijoa.Frontend` (`FrontErr`) and `Feijoa.Extract`
(`ExtractErr`) to typed `Diagnostic` records with stable exit codes:
- `0`: success
- `1`: lex / parse / import / resolution / kernel / extraction error
- `2`: CLI usage or OS file I/O error
- `3`: fuel exhaustion (`OUT_OF_FUEL`)

Provides both human-readable rendering and machine-readable `--json` output
matching `docs/design/language.md`.
-/

/-! ## 1. Name & JSON Formatting Helpers -/

def nameToString (n : Name) : String :=
  String.ofList n

def modNameToString (m : ModName) : String :=
  String.intercalate "." (m.map String.ofList)

def declKindToString : SDeclKind → String
  | .defDecl => "def"
  | .opaqueDecl => "opaque"
  | .theoremDecl => "theorem"
  | .axiomDecl => "axiom"

def fuelStageToString : FuelStage → String
  | .whnf => "whnf"
  | .conv => "conversion"
  | .check => "typecheck"

/-- Parse a fully qualified declaration entry (`"Examples.NatAdd.add"`). -/
def parseQualifiedEntry (s : String) : Option (ModName × Name) :=
  if s.isEmpty then none
  else
    let parts := s.splitOn "."
    if parts.length < 2 || parts.any String.isEmpty then none
    else
      match parts.reverse with
      | [] => none
      | decl :: revMod => some ((revMod.reverse).map String.toList, decl.toList)

/-! ## 2. Structured Diagnostic Type -/

inductive Severity where
  | error
  | warning
  | info
  deriving DecidableEq, Repr

def Severity.render : Severity → String
  | .error => "error"
  | .warning => "warning"
  | .info => "info"

inductive DiagStage where
  | cli
  | lex
  | parse
  | imports
  | elab
  | validate
  | resolve
  | kernel
  | extract
  deriving DecidableEq, Repr

def DiagStage.render : DiagStage → String
  | .cli => "cli"
  | .lex => "lex"
  | .parse => "parse"
  | .imports => "import"
  | .elab => "elab"
  | .validate => "validate"
  | .resolve => "resolve"
  | .kernel => "kernel"
  | .extract => "extract"

/-- What an error diagnostic means for the exit status (`docs/testing.md` §2): an object-level
    failure, a command-line usage error, a host I/O error, or an exhausted resource bound
    (`--fuel`, `--max-imports`, `--timeout-ms`). -/
inductive DiagKind where
  | rejected
  | usage
  | io
  | resource
  deriving DecidableEq, Repr

def DiagKind.exitCode : DiagKind → UInt32
  | .rejected => 1
  | .usage => 2
  | .io => 2
  | .resource => 3

structure Diagnostic where
  severity : Severity
  stage : DiagStage
  code : String
  moduleName : Option String := none
  span : Option Span := none
  declaration : Option String := none
  message : String
  kind : DiagKind := .rejected
  deriving Repr

/-- The exit status a command reports with `d`: `0` for a warning or information, which never
    changes the result, and the status of `d.kind` for an error. -/
def Diagnostic.exitCode (d : Diagnostic) : UInt32 :=
  match d.severity with
  | .error => d.kind.exitCode
  | .warning | .info => 0

/-- The outcome of one `feijoa check` run (issue #204); not the kernel's
    `Feijoa.Kernel.CheckOutcome`. `Main.lean` exits the `check` command through
    `CheckOutcome.exitCode`, including on a timeout, an unhandled exception or output that could
    not be flushed. Open goals under `--goals` are a rejection. -/
inductive CheckOutcome where
  | accepted
  | rejected
  | usageError
  | ioError
  | resourceLimit
  deriving DecidableEq, Repr

def CheckOutcome.exitCode : CheckOutcome → UInt32
  | .accepted => 0
  | .rejected => 1
  | .usageError => 2
  | .ioError => 2
  | .resourceLimit => 3

/-- The outcome a run ends with when it reports the diagnostic `d`. It reads only `d.kind`: a
    run that ends on a diagnostic fails, so even a warning passed here would not become an
    acceptance. `ofDiag_exitCode` relates it to `d.exitCode` for errors, the only diagnostics
    `Main.lean` ends a run on. -/
def CheckOutcome.ofDiag (d : Diagnostic) : CheckOutcome :=
  match d.kind with
  | .rejected => .rejected
  | .usage => .usageError
  | .io => .ioError
  | .resource => .resourceLimit

theorem CheckOutcome.exitCode_eq_zero_iff (o : CheckOutcome) : o.exitCode = 0 ↔ o = .accepted := by
  cases o <;> decide

theorem CheckOutcome.exitCode_eq_one_iff (o : CheckOutcome) : o.exitCode = 1 ↔ o = .rejected := by
  cases o <;> decide

theorem CheckOutcome.exitCode_eq_two_iff (o : CheckOutcome) :
    o.exitCode = 2 ↔ o = .usageError ∨ o = .ioError := by
  cases o <;> decide

theorem CheckOutcome.exitCode_eq_three_iff (o : CheckOutcome) :
    o.exitCode = 3 ↔ o = .resourceLimit := by
  cases o <;> decide

/-- A `check` run that ends on an error diagnostic exits with the status every other command
    reports for it. -/
theorem CheckOutcome.ofDiag_exitCode (d : Diagnostic) (h : d.severity = .error) :
    (CheckOutcome.ofDiag d).exitCode = d.exitCode := by
  cases d with
  | mk sev st code m sp decl msg kind =>
    cases h; cases kind <;> rfl

/-! ## 3. Error-to-Diagnostic Converters -/

def kernelErrorInfo : KernelError → String × String
  | .unknownConst c =>
      ("UNKNOWN_CONST", s!"unknown core constant #{c}")
  | .notPi =>
      ("NOT_PI", "expected a dependent function type (Pi)")
  | .notSigma =>
      ("NOT_SIGMA", "expected a dependent pair type (Sigma)")
  | .notPathP =>
      ("NOT_PATH", "expected a dependent path type (PathP)")
  | .notSum =>
      ("NOT_SUM", "expected a disjoint sum type (Sum)")
  | .notList =>
      ("NOT_LIST", "expected a list type (List)")
  | .notTrunc =>
      ("NOT_TRUNC", "expected a propositional truncation type (Trunc)")
  | .notId =>
      ("NOT_ID", "expected an identity type (Id)")
  | .badIdConstant =>
      ("BAD_ID_CONSTANT", "identity path does not satisfy constancy condition p @ i = a0 under phi")
  | .notQuot =>
      ("NOT_QUOT", "expected a set quotient type (Quot)")
  | .notPushout =>
      ("NOT_PUSHOUT", "expected a homotopy pushout type (Pushout)")
  | .notBool =>
      ("NOT_BOOL", "expected Bool")
  | .notNat =>
      ("NOT_NAT", "expected Nat")
  | .notEmpty =>
      ("NOT_EMPTY", "expected Empty")
  | .cannotInfer =>
      ("CANNOT_INFER", "cannot synthesize type for term; add an explicit annotation")
  | .typeMismatch =>
      ("TYPE_MISMATCH", "inferred type does not match expected type")
  | .termMismatch =>
      ("TERM_MISMATCH", "terms are not judgmentally equal")
  | .leftBoundaryMismatch =>
      ("PATH_BOUNDARY_MISMATCH", "left path boundary (i = 0) does not match declared endpoint")
  | .rightBoundaryMismatch =>
      ("PATH_BOUNDARY_MISMATCH", "right path boundary (i = 1) does not match declared endpoint")
  | .notInconsistent =>
      ("NOT_INCONSISTENT", "face context is not inconsistent for abort")
  | .coverNotEntailed =>
      ("COVER_NOT_ENTAILED", "split cover (phi \\/ psi) is not entailed by face context")
  | .badOverlap =>
      ("BAD_OVERLAP", "split branches do not agree on overlap (phi /\\ psi)")
  | .badCap =>
      ("BAD_CAP", "composition tube does not match cap at start endpoint")
  | .notDiscreteType =>
      ("NOT_DISCRETE_TYPE", "fhcom requires an fhcom-eligible head type (Empty, Bool, Nat, Sum, List, S1, Trunc, Id, Quot, or Pushout)")
  | .cofMismatch =>
      ("COF_MISMATCH", "cofibration formulas are not equivalent under face context")
  | .notUniverse =>
      ("NOT_UNIVERSE", "expected a predicative universe type U l")
  | .invalidUniverseLevel =>
      ("INVALID_UNIVERSE_LEVEL", "universe code level j must be strictly less than enclosing universe level l")
  | .levelMismatch =>
      ("LEVEL_MISMATCH", "universe code subterms have mismatched universe levels")
  | .notGlue =>
      ("NOT_GLUE", "expected a Glue type")
  | .badGlueBoundary =>
      ("BAD_GLUE_BOUNDARY", "glue term does not satisfy boundary condition fst e t = a under phi")
  | .glueEquivMismatch =>
      ("GLUE_EQUIV_MISMATCH", "unglue cofibration, equivalence, or base type does not match glued value")
  | .levelArityMismatch =>
      ("LEVEL_ARITY_MISMATCH", "universe level instantiation count does not match declaration level parameters")
  | .unboundLevelVar =>
      ("UNBOUND_LEVEL_VAR", "universe level variable is out of declaration level-parameter scope")

def diagnosticOfFrontErr : FrontErr → Diagnostic
  | .lexFuelExhausted sp =>
      { severity := .error, stage := .lex, code := "OUT_OF_FUEL", span := some sp,
        message := "lexer fuel exhausted", kind := .resource }
  | .unexpectedChar sp c =>
      { severity := .error, stage := .lex, code := "UNEXPECTED_CHAR", span := some sp,
        message := s!"unexpected character '{c}'" }
  | .unexpectedDash sp =>
      { severity := .error, stage := .lex, code := "UNEXPECTED_DASH", span := some sp,
        message := "expected '->' or '--' comment after '-'" }
  | .expectedFatArrow sp =>
      { severity := .error, stage := .lex, code := "EXPECTED_FAT_ARROW", span := some sp,
        message := "expected '=>' after '='" }
  | .parseFuelExhausted sp =>
      { severity := .error, stage := .parse, code := "OUT_OF_FUEL", span := some sp,
        message := "parser fuel exhausted", kind := .resource }
  | .unexpectedEof sp =>
      { severity := .error, stage := .parse, code := "UNEXPECTED_EOF", span := some sp,
        message := "unexpected end of file" }
  | .expectedToken sp =>
      { severity := .error, stage := .parse, code := "SYNTAX_ERROR", span := some sp,
        message := "unexpected token" }
  | .expectedIdent sp =>
      { severity := .error, stage := .parse, code := "EXPECTED_IDENT", span := some sp,
        message := "expected identifier" }
  | .expectedNatLit sp =>
      { severity := .error, stage := .parse, code := "EXPECTED_NAT_LIT", span := some sp,
        message := "expected natural number literal" }
  | .expectedLevel sp =>
      { severity := .error, stage := .parse, code := "EXPECTED_LEVEL", span := some sp,
        message := "expected universe level expression" }
  | .trailingTokens sp =>
      { severity := .error, stage := .parse, code := "TRAILING_TOKENS", span := some sp,
        message := "unexpected trailing tokens after module" }
  | .missingModule mod =>
      { severity := .error, stage := .imports, code := "MISSING_MODULE",
        moduleName := some (modNameToString mod),
        message := s!"imported module '{modNameToString mod}' not found" }
  | .moduleNameMismatch expected found =>
      { severity := .error, stage := .imports, code := "MODULE_NAME_MISMATCH",
        moduleName := some (modNameToString expected),
        message := s!"expected module '{modNameToString expected}', found '{modNameToString found}'" }
  | .importCycle mod =>
      { severity := .error, stage := .imports, code := "IMPORT_CYCLE",
        moduleName := some (modNameToString mod),
        message := s!"cyclic import involving module '{modNameToString mod}'" }
  | .inModule mod err =>
      let d := diagnosticOfFrontErr err
      { d with moduleName := some (d.moduleName.getD (modNameToString mod)) }
  | .loadFuelExhausted mod =>
      { severity := .error, stage := .imports, code := "OUT_OF_FUEL",
        moduleName := some (modNameToString mod),
        message := s!"module loader fuel exhausted while loading '{modNameToString mod}'",
        kind := .resource }
  | .duplicateDecl sp mod name =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString name}"
      { severity := .error, stage := .resolve, code := "DUPLICATE_DECL",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"duplicate declaration '{dStr}'" }
  | .duplicateParam sp name =>
      { severity := .error, stage := .resolve, code := "DUPLICATE_PARAM", span := some sp,
        message := s!"duplicate parameter, field or section variable '{nameToString name}'" }
  | .unclosedSection sp name? =>
      { severity := .error, stage := .parse, code := "UNCLOSED_SECTION", span := some sp,
        message := match name? with
          | some n => s!"section '{nameToString n}' is not closed by 'end {nameToString n}'"
          | none => "section is not closed by 'end'" }
  | .sectionNameMismatch sp opened? closed =>
      { severity := .error, stage := .parse, code := "SECTION_NAME_MISMATCH", span := some sp,
        message := match opened? with
          | some o => s!"'end {nameToString closed}' does not close 'section {nameToString o}'"
          | none => s!"'end {nameToString closed}' closes an unnamed section" }
  | .conflictingImportAlias sp alias =>
      { severity := .error, stage := .imports, code := "CONFLICTING_IMPORT_ALIAS", span := some sp,
        message := s!"import alias '{modNameToString alias}' already names another module" }
  | .unboundVar sp =>
      { severity := .error, stage := .resolve, code := "UNBOUND_VAR", span := some sp,
        message := "core has a variable that no binder around it binds" }
  | .duplicateLevelParam sp name =>
      { severity := .error, stage := .resolve, code := "DUPLICATE_LEVEL_PARAM", span := some sp,
        message := s!"duplicate universe level parameter '{nameToString name}'" }
  | .unknownLevelVar sp name =>
      { severity := .error, stage := .resolve, code := "UNKNOWN_LEVEL_VAR", span := some sp,
        message := s!"unknown universe level variable '{nameToString name}'" }
  | .unknownName sp name =>
      { severity := .error, stage := .resolve, code := "UNKNOWN_NAME", span := some sp,
        message := s!"unknown identifier '{nameToString name}'" }
  | .unknownQualName sp mod name =>
      { severity := .error, stage := .resolve, code := "UNKNOWN_QUAL_NAME", span := some sp,
        message := s!"unknown qualified declaration '{modNameToString mod}.{nameToString name}'" }
  | .ambiguousName sp name =>
      { severity := .error, stage := .resolve, code := "AMBIGUOUS_NAME", span := some sp,
        message := s!"ambiguous unqualified name '{nameToString name}'; qualify with its module name" }
  | .expectedType sp =>
      { severity := .error, stage := .resolve, code := "EXPECTED_TYPE", span := some sp,
        message := "expression is not a valid core type" }
  | .expectedTerm sp =>
      { severity := .error, stage := .resolve, code := "EXPECTED_TERM", span := some sp,
        message := "expression is not a valid core term" }
  | .kernelError sp mod decl kerr =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let (code, msg) := kernelErrorInfo kerr
      { severity := .error, stage := .kernel, code := code,
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := msg }
  | .kernelOutOfFuel sp mod decl stage =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .kernel, code := "OUT_OF_FUEL",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"kernel fuel exhausted during {fuelStageToString stage} of '{dStr}'",
        kind := .resource }

/-- What the metavariable `r` stands for. -/
def describeMeta (r : Surface.MetaRef) : String :=
  match r.arg? with
  | none => s!"implicit argument or placeholder (?_{r.id})"
  | some x =>
      let fn := match r.fn? with
        | some f => s!" of '{nameToString f}'"
        | none => ""
      let ty := match r.ty? with
        | some t => s!" : {Surface.prettyForReader t}"
        | none => ""
      let what := if x == ['_'] then "placeholder" else "implicit argument"
      s!"the {what} '{nameToString x}{ty}'{fn}"

def diagnosticOfSurfaceValErr : Surface.SurfaceValErr → Diagnostic
  | .stmtMismatch mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .validate, code := "SURFACE_STMT_MISMATCH",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"elaborated core type skeleton does not match the source statement for '{dStr}'" }
  | .namedHole mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .validate, code := "UNSOLVED_HOLE",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"'{dStr}' contains a named hole, which `feijoa check` does not accept even when later tactics close it or unification solves it; write `_` for such a subgoal (named holes mark open goals for `--goals` and the LSP)" }
  | .bodyMismatch mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .validate, code := "SURFACE_BODY_MISMATCH",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"elaborated core body skeleton does not match the source definition for '{dStr}'" }
  | .tacticInTransparentDef mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .validate, code := "TACTIC_IN_TRANSPARENT_DEF",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"tactic block 'by \{ ... }' is forbidden in transparent def '{dStr}'; use 'theorem' or 'opaque'" }
  | .moduleHeaderMismatch mod =>
      let mStr := modNameToString mod
      { severity := .error, stage := .validate, code := "SURFACE_MODULE_HEADER_MISMATCH",
        moduleName := some mStr,
        message := s!"elaborated core module header or imports do not match module '{mStr}'" }
  | .declCountMismatch mod =>
      let mStr := modNameToString mod
      { severity := .error, stage := .validate, code := "SURFACE_DECL_COUNT_MISMATCH",
        moduleName := some mStr,
        message := s!"elaborated core declaration count does not match module '{mStr}'" }
  | .moduleCountMismatch =>
      { severity := .error, stage := .validate, code := "SURFACE_MODULE_COUNT_MISMATCH",
        message := "elaborated core module count does not match the parsed module graph" }

def diagnosticOfSurfaceElabErr : Surface.SurfaceElabErr → Diagnostic
  | .outOfFuel mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "OUT_OF_FUEL",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"elaborator fuel exhausted while elaborating '{dStr}'", kind := .resource }
  | .unsolvedHole mod decl sp hole =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "UNSOLVED_HOLE",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"unsolved named hole '?{nameToString hole}' in '{dStr}'" }
  | .unsolvedMeta mod decl sp id =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "UNSOLVED_META",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"could not determine {describeMeta id} in '{dStr}'; supply an explicit annotation or use '@'" }
  | .unsolvedLvlMeta mod decl sp id =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let level := match id.fn? with
        | some f => s!"a universe level of '{nameToString f}'"
        | none => s!"universe level argument (?_u{id.id})"
      { severity := .error, stage := .elab, code := "UNSOLVED_LEVEL_META",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"could not determine {level} in '{dStr}'; supply an explicit '.\{...}' level instantiation" }
  | .unknownLevelVar mod decl sp name =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "UNKNOWN_LEVEL_VAR",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"unknown universe level variable '{nameToString name}' in '{dStr}'" }
  | .duplicateLevelParam mod decl sp name =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "DUPLICATE_LEVEL_PARAM",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"duplicate universe level parameter '{nameToString name}' in '{dStr}'" }
  | .levelArityMismatch mod decl sp name expected found =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "LEVEL_ARITY_MISMATCH",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"'{nameToString name}' in '{dStr}' expects {expected} universe level argument(s), got {found}" }
  | .metaScopeEscape mod decl sp id =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "META_SCOPE_ESCAPE",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"could not determine {describeMeta id} in '{dStr}': it would have to depend on a term or dimension variable that is bound after it; supply it explicitly or use '@'" }
  | .metaFaceEscape mod decl sp id =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "META_FACE_ESCAPE",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"could not determine {describeMeta id} in '{dStr}': it is constrained only under a stronger face than the one it was made under; supply it explicitly or use '@'" }
  | .tacticInTransparentDef mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "TACTIC_IN_TRANSPARENT_DEF",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"tactic block 'by \{ ... }' is forbidden in transparent def '{dStr}'; use 'theorem' or 'opaque'" }
  | .unknownName mod decl sp nm =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "UNKNOWN_NAME",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"unknown identifier '{nameToString nm}' in '{dStr}'" }
  | .unknownQualName mod decl sp qm nm =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "UNKNOWN_QUAL_NAME",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"unknown qualified declaration '{modNameToString qm}.{nameToString nm}' in '{dStr}'" }
  | .unknownImportName mod sp qm nm =>
      let mStr := modNameToString mod
      { severity := .error, stage := .imports, code := "UNKNOWN_IMPORT_NAME",
        moduleName := some mStr, span := some sp,
        message := s!"module '{modNameToString qm}' does not export declaration '{nameToString nm}' (imported by '{mStr}')" }
  | .ambiguousName mod decl sp nm =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "AMBIGUOUS_NAME",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"ambiguous unqualified name '{nameToString nm}' in '{dStr}'; qualify with its module name" }
  | .unknownDim mod decl sp i =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "UNKNOWN_DIM_VAR",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"unknown dimension variable '{nameToString i}' in '{dStr}'" }
  | .expectedPi mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_PI",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a function type (Pi) during elaboration of '{dStr}'" }
  | .expectedSigma mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_SIGMA",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a pair type (Sigma) during elaboration of '{dStr}'" }
  | .expectedPath mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_PATH",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a path type (PathP) during elaboration of '{dStr}'" }
  | .expectedSum mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_SUM",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a sum type (Sum) during elaboration of '{dStr}'" }
  | .expectedList mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_LIST",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a list type (List) during elaboration of '{dStr}'" }
  | .expectedTrunc mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_TRUNC",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a propositional truncation type (Trunc) during elaboration of '{dStr}'" }
  | .expectedId mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_ID",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected an identity type (Id) during elaboration of '{dStr}'" }
  | .expectedQuot mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_QUOT",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a set quotient type (Quot) during elaboration of '{dStr}'" }
  | .expectedPushout mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_PUSHOUT",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a homotopy pushout type (Pushout) during elaboration of '{dStr}'" }
  | .expectedStruct mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_STRUCT",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a structure type for field projection during elaboration of '{dStr}'" }
  | .unknownField mod decl sp sName field =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "UNKNOWN_FIELD",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"unknown field '.{nameToString field}' on structure '{nameToString sName}' in '{dStr}'" }
  | .ambiguousField mod decl sp sName field =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "AMBIGUOUS_FIELD",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"ambiguous inherited field '.{nameToString field}' on structure '{nameToString sName}' in '{dStr}'; qualify via an explicit parent projection" }
  | .expectedType mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "EXPECTED_TYPE",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expression is not a valid type or universe code in '{dStr}'" }
  | .expectedUniverse mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "NOT_UNIVERSE",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"expected a universe type U l during elaboration of '{dStr}'" }
  | .cannotInfer mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "CANNOT_INFER",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"cannot infer type for expression in '{dStr}'; add an explicit annotation" }
  | .badMatch mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "BAD_MATCH",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"invalid match expression or branches in '{dStr}'" }
  | .nonStructuralRec mod decl sp reason =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let fnStr := nameToString decl
      let (code, msg) :=
        match reason with
        | .notPredecessor =>
            ("NON_STRUCTURAL_RECURSION",
             s!"non-structural recursive call in '{dStr}'; recursive calls must target the immediate predecessor or tail")
        | .notAtBodyRoot =>
            ("NON_STRUCTURAL_RECURSION",
             s!"recursive 'match' in '{dStr}' must be at the root of the definition body (not nested inside an outer expression); move the 'match' to the top level (top-level 'let' bindings that do not use the scrutinee are allowed)")
        | .patternShadowsParam pat =>
            ("NAME_CAPTURE",
             s!"pattern variable '{nameToString pat}' in recursive 'match' of '{dStr}' shadows a parameter or declaration name; rename '{nameToString pat}'")
        | .implicitScrutinee scrut =>
            ("NON_STRUCTURAL_RECURSION",
             s!"unqualified recursive call in '{dStr}' cannot pass the implicit scrutinee '{nameToString scrut}'; write '@{fnStr}' with all arguments explicit")
        | .scrutineeInMotive scrut =>
            ("NON_STRUCTURAL_RECURSION",
             s!"explicit 'return' motive in recursive 'match' of '{dStr}' mentions the matched variable '{nameToString scrut}'; use the motive binder instead")
        | .outerLetUsesScrutinee scrut =>
            ("NON_STRUCTURAL_RECURSION",
             s!"a top-level 'let' above the recursive 'match' in '{dStr}' mentions the matched variable '{nameToString scrut}'; move the 'let' inside the 'match' branches or remove '{nameToString scrut}' from its definition")
        | .outerLetShadows nm =>
            ("NAME_CAPTURE",
             s!"top-level 'let' binding '{nameToString nm}' above recursive 'match' in '{dStr}' shadows a parameter or declaration name; rename '{nameToString nm}'")
        | .binderShadowedInCall nm =>
            ("NAME_CAPTURE",
             s!"recursive call in '{dStr}' is under a binder '{nameToString nm}' that shadows a parameter, pattern variable, or declaration name; rename '{nameToString nm}'")
        | .invalidParamNames =>
            ("NON_STRUCTURAL_RECURSION",
             s!"recursive definition '{dStr}' requires distinct parameter names disjoint from '{fnStr}'; rename duplicate or self-named parameters")
        | .ownNameIsImported imp =>
            let qStr := s!"{modNameToString imp}.{fnStr}"
            ("NON_STRUCTURAL_RECURSION",
             s!"'{fnStr}' in '{dStr}' names the declaration itself, and this use is not a structural self-call (recursive calls must target the immediate predecessor or tail); to use the imported '{fnStr}', write '{qStr}'")
      { severity := .error, stage := .elab, code := code,
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := msg }
  | .scrutNeedsNamedBinders mod decl sp scrut =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "SCRUTINEE_NEEDS_NAMED_BINDERS",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"a recursive branch of '{dStr}' uses '{nameToString scrut}', which there stands for the branch's constructor form; give the pattern binders distinct names (`cons h t`, not `cons _ t` or `cons h h`)" }
  | .tacticFailed mod decl sp tac goalTy? =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let goalSuffix :=
        match goalTy? with
        | some gTy => s!" (goal: {Surface.prettyForReader gTy})"
        | none => ""
      { severity := .error, stage := .elab, code := "TACTIC_FAILED",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"tactic '{nameToString tac}' failed in '{dStr}'{goalSuffix}" }
  | .instanceNotFound mod decl sp goalTy? =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let goalSuffix :=
        match goalTy? with
        | some gTy => s!" '{Surface.prettyForReader gTy}'"
        | none => ""
      { severity := .error, stage := .elab, code := "INSTANCE_NOT_FOUND",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"no hypothesis in scope, no parent projection of one and no declared instance has the instance type{goalSuffix} in '{dStr}'; add an instance binder or pass it with '\{\{e}}'" }
  | .instanceAmbiguous mod decl sp goalTy? cands =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let goalSuffix :=
        match goalTy? with
        | some gTy => s!" '{Surface.prettyForReader gTy}'"
        | none => ""
      let candStr := ", ".intercalate (cands.map Surface.prettyForReader)
      { severity := .error, stage := .elab, code := "INSTANCE_AMBIGUOUS",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"several candidates of one tier (hypotheses and their parent projections, or declared instances) fit the instance type{goalSuffix} in '{dStr}' ({candStr}); pass one with '\{\{e}}'" }
  | .ambiguousMethod mod decl sp f structs =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let sStr := ", ".intercalate (structs.map fun (m, n) => s!"{modNameToString m}.{nameToString n}")
      { severity := .error, stage := .elab, code := "METHOD_AMBIGUOUS",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"'{nameToString f}' in '{dStr}' is a field of several structures ({sStr}), so it names no one method; project it from an instance as 'e.{nameToString f}'" }
  | .instBinderNotClass mod decl sp x =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "INSTANCE_BINDER_NOT_CLASS",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"the instance binder '[{nameToString x} : ...]' of '{dStr}' must have a structure type" }
  | .misplacedInstArg mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "MISPLACED_INSTANCE_ARG",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"'\{\{e}}' is passed where the function's next binder is not an instance binder, or after '@f', which takes every argument plainly, in '{dStr}'" }
  | .instanceNotHypothesis mod decl sp goalTy? fill? =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let goalSuffix :=
        match goalTy? with
        | some gTy => s!" '{Surface.prettyForReader gTy}'"
        | none => ""
      let fillSuffix :=
        match fill? with
        | some f => s!" as '{Surface.prettyForReader f}'"
        | none => ""
      { severity := .error, stage := .elab, code := "INSTANCE_NOT_HYPOTHESIS",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"an instance argument of type{goalSuffix} in '{dStr}' is fixed by unification{fillSuffix}, which is not a hypothesis in scope or a parent projection of one; pass it with '\{\{e}}'" }
  | .instanceDeclShape mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "INSTANCE_DECL_SHAPE",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"the declared instance '{dStr}' must take only implicit and instance binders '[x : C ...]' and have a structure type" }
  | .rewriteMotiveIllTyped mod decl sp =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      { severity := .error, stage := .elab, code := "REWRITE_MOTIVE_ILL_TYPED",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"HoTT-safe 'rewrite' could not construct a well-typed cubical family in '{dStr}' (pattern not found or requires UIP/K)" }
  | .ringFailed mod decl sp reason goalTy? =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let goalSuffix :=
        match goalTy? with
        | some gTy =>
          -- About the carrier the type of the ends is the news, so the text gives it.
          let ends := match reason with
            | .notEquation => true
            | _ => false
          s!" (goal: {Surface.prettyForReader gTy (ends := ends)})"
        | none => ""
      let why :=
        match reason with
        | .notEquation => "the goal is not an equation in the carrier of the given ring"
        | .notCommRing => "its argument is not a structure 'IsCommutativeRing plus mult z o neg' or 'IsDecField plus mult z o neg inv'"
        | .lemmasNotImported => "it needs 'import Hierarchy.RingTactic', which holds the lemmas its proof applies"
        | .opsUnsupported => "each operation of the ring must be a global or a local name, or one applied to such names"
        | .notIdentity => "the two sides have different normal forms, so the equation is not an identity of the given ring or field"
        | .fieldLemmasNotImported => "on a field it needs 'import Hierarchy.FieldTactic', which holds the inverse lemmas its proof applies"
        | .hypsNeedField => "non-zero hypotheses need a structure 'IsDecField plus mult z o neg inv', and its argument is a commutative ring"
        | .badHypothesis k ty => s!"hypothesis {k} has type '{Surface.prettyForReader ty (ends := true)}', which is not 'Path A t z -> Empty' for the field's carrier 'A' and zero 'z'"
        | .compoundDenominator t => s!"the two sides have different normal forms; the inverse of the compound term '{Surface.prettyForReader t}' cancels only against that term itself, because the tactic does not clear denominators"
        | .missingNonzero t => s!"the two sides have different normal forms, and the inverse of '{Surface.prettyForReader t}' can cancel only under a hypothesis that it is non-zero ('Path A t z -> Empty', passed as 'ring F, h'), which was not passed"
      { severity := .error, stage := .elab, code := "RING_FAILED",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"tactic 'ring' failed in '{dStr}': {why}{goalSuffix}" }
  | .linarithFailed mod decl sp reason goalTy? =>
      let mStr := modNameToString mod
      let dStr := s!"{mStr}.{nameToString decl}"
      let goalSuffix :=
        match goalTy? with
        | some gTy =>
          -- About the carrier the type of the ends is the news, so the text gives it.
          let ends := match reason with
            | .notOrderGoal => true
            | _ => false
          s!" (goal: {Surface.prettyForReader gTy (ends := ends)})"
        | none => ""
      let why :=
        match reason with
        | .notOrderGoal => "the goal is not 'lt t s', 'le t s' or 't = s' in the carrier of the given ordered field, nor 'Empty'"
        | .notOrderedField => "its argument is not a structure 'IsOrderedField plus mult z o neg inv le lt'"
        | .lemmasNotImported => "it needs 'import Hierarchy.LinarithTactic' and 'import Hierarchy.RingTactic', which hold the lemmas its proof applies"
        | .opsUnsupported => "each operation of the field must be a global or a local name, or one applied to such names"
        | .badHypothesis k ty => s!"term {k} has type '{Surface.prettyForReader ty (ends := true)}', which is not 'lt a b', 'le a b' or 'Path A a b' in the field's carrier"
        | .noCertificate false => "the goal does not follow from the hypotheses by linear arithmetic"
        | .noCertificate true => "the goal does not follow from the hypotheses by linear arithmetic; only the non-strict 'le t s' does"
        | .proofFailed => "a certificate was found but its proof did not elaborate (a defect of the tactic; please report it)"
      { severity := .error, stage := .elab, code := "LINARITH_FAILED",
        moduleName := some mStr, span := some sp, declaration := some dStr,
        message := s!"tactic 'linarith' failed in '{dStr}': {why}{goalSuffix}" }

def diagnosticOfSurfaceCertErr : Surface.SurfaceCertErr → Diagnostic
  | .valErr e => diagnosticOfSurfaceValErr e
  | .coreErr e => diagnosticOfFrontErr e

def diagnosticOfSurfaceFrontErr : Surface.SurfaceFrontErr → Diagnostic
  | .parseOrGraph e => diagnosticOfFrontErr e
  | .elabErr e => diagnosticOfSurfaceElabErr e
  | .certErr e => diagnosticOfSurfaceCertErr e
  | .falseEq err eq =>
      let d := diagnosticOfFrontErr err
      let (found, expected) := Surface.prettyPairForReader eq.found eq.expected
      let message := match eq.subject, eq.isType with
        | .pathEnd n, _ => s!"this path is '{found}' at its end {n}, where '{expected}' is expected"
        | .omitted x fn?, _ =>
            let of_ := match fn? with
              | some f => s!" of '{nameToString f}'"
              | none => ""
            let is_ := match eq.arg? with
              | some a => s!" is '{Surface.prettyForReader a}' here, and"
              | none => ""
            let what := if x == ['_'] then "placeholder" else "implicit argument"
            s!"the {what} '{nameToString x}'{of_}{is_} has type '{found}', where '{expected}' is expected"
        | .binder x, _ => s!"the variable '{nameToString x}' has type '{found}', where '{expected}' is expected"
        | .expr, true => s!"this has type '{found}', where '{expected}' is expected"
        | .expr, false => s!"this is '{found}', where '{expected}' is expected"
      { d with span := some eq.span, message }

def lookupDeclLabel (decls : List CheckedDecl) (id : DeclId) : String :=
  match decls.find? (fun d => d.declId == id) with
  | some cd => s!"{modNameToString cd.mod}.{nameToString cd.source.name}"
  | none => s!"#{id}"

def renderChain (decls : List CheckedDecl) (chain : List DeclId) : String :=
  String.intercalate " -> " (chain.map (lookupDeclLabel decls))

def diagnosticOfExtractErr (report : CheckCharReport) (entryLabel : String) :
    ExtractErr → Diagnostic
  | .unknownEntry c =>
      { severity := .error, stage := .extract, code := "UNKNOWN_ENTRY",
        declaration := some entryLabel,
        message := s!"unknown declaration id #{c} for entry '{entryLabel}'" }
  | .dependsOnAxiom chain offending =>
      { severity := .error, stage := .extract, code := "DEPENDS_ON_AXIOM",
        declaration := some entryLabel,
        message := s!"cannot extract '{entryLabel}': depends on axiom '{lookupDeclLabel report.decls offending}' via {renderChain report.decls chain}" }
  | .dependsOnOpaque chain offending =>
      { severity := .error, stage := .extract, code := "DEPENDS_ON_OPAQUE",
        declaration := some entryLabel,
        message := s!"cannot extract '{entryLabel}': depends on opaque declaration '{lookupDeclLabel report.decls offending}' via {renderChain report.decls chain}" }
  | .liveCubicalOp chain =>
      { severity := .error, stage := .extract, code := "LIVE_CUBICAL_OP",
        declaration := some entryLabel,
        message :=
          -- Only the type-level rejection in `eraseCoreShape` raises an empty chain.
          if chain.isEmpty then
            s!"cannot extract '{entryLabel}': live unreduced cubical type: a type it must erase is not an F2 type"
          else
            s!"cannot extract '{entryLabel}': live unreduced cubical operation via {renderChain report.decls chain}" }
  | .unsupportedEmptyType =>
      { severity := .error, stage := .extract, code := "UNSUPPORTED_EMPTY_TYPE",
        declaration := some entryLabel,
        message := s!"cannot extract '{entryLabel}': it takes a value from an element of Empty, and the file or one that it imports has an axiom, which could give Empty an element" }
  | .erasedExportType =>
      { severity := .error, stage := .extract, code := "ERASED_EXPORT_TYPE",
        declaration := some entryLabel,
        message := s!"cannot extract '{entryLabel}': export type erases completely (computationally irrelevant)" }
  | .nonDataExportType =>
      { severity := .error, stage := .extract, code := "NON_DATA_EXPORT_TYPE",
        declaration := some entryLabel,
        message := s!"cannot extract '{entryLabel}': export type must be a curried observable DataTy signature" }
  | .fuelExhausted chain =>
      { severity := .error, stage := .extract, code := "OUT_OF_FUEL",
        declaration := some entryLabel,
        message := s!"extraction fuel exhausted via {renderChain report.decls chain}",
        kind := .resource }
  | .gaveUp chain =>
      { severity := .error, stage := .extract, code := "EXTRACT_GAVE_UP",
        declaration := some entryLabel,
        message := s!"cannot extract '{entryLabel}': {Extract.Search.maxMissed} attempts failed and could not be remembered (terms that were too large, or that had already failed inside their own attempt), via {renderChain report.decls chain}",
        kind := .resource }
  | .cannotInfer =>
      { severity := .error, stage := .extract, code := "EXTRACT_CANNOT_INFER",
        declaration := some entryLabel,
        message := s!"internal extraction error: cannot infer subterm type in '{entryLabel}'" }
  | .expectedPi =>
      { severity := .error, stage := .extract, code := "EXTRACT_EXPECTED_PI",
        declaration := some entryLabel,
        message := s!"internal extraction error: expected Pi type in '{entryLabel}'" }
  | .expectedSigma =>
      { severity := .error, stage := .extract, code := "EXTRACT_EXPECTED_SIGMA",
        declaration := some entryLabel,
        message := s!"internal extraction error: expected Sigma type in '{entryLabel}'" }
  | .expectedSum =>
      { severity := .error, stage := .extract, code := "EXTRACT_EXPECTED_SUM",
        declaration := some entryLabel,
        message := s!"internal extraction error: expected Sum type in '{entryLabel}'" }
  | .expectedList =>
      { severity := .error, stage := .extract, code := "EXTRACT_EXPECTED_LIST",
        declaration := some entryLabel,
        message := s!"internal extraction error: expected List type in '{entryLabel}'" }
  | .irTypeMismatch =>
      { severity := .error, stage := .extract, code := "EXTRACT_IR_TYPE_MISMATCH",
        declaration := some entryLabel,
        message := s!"internal extraction error: CoreIR type mismatch in '{entryLabel}'" }

/-! ## 4. Rendering Diagnostics & Check Reports (Human & JSON) -/

def Diagnostic.renderHuman (d : Diagnostic) : String :=
  let loc :=
    match d.moduleName, d.span with
    | some m, some sp => s!"{m}:{sp.line}:{sp.col}: "
    | some m, none => s!"{m}: "
    | none, some sp => s!"{sp.line}:{sp.col}: "
    | none, none => ""
  let declPart :=
    match d.declaration with
    | some nm => s!" [{nm}]"
    | none => ""
  s!"{loc}{d.severity.render}[{d.stage.render}/{d.code}]{declPart}: {d.message}"

/-- JSON diagnostic. `extra` is appended verbatim after the last field; it is empty or starts
    with `,` (`--stats`, #125). -/
def Diagnostic.renderJson (d : Diagnostic) (extra : String := "") : String :=
  let modField :=
    match d.moduleName with
    | some m => jsonStr m
    | none => "null"
  let spanField :=
    match d.span with
    | some sp => s!"\{\"line\":{sp.line},\"col\":{sp.col}}"
    | none => "null"
  let declField :=
    match d.declaration with
    | some nm => jsonStr nm
    | none => "null"
  "{" ++
    s!"\"status\":\"error\"," ++
    s!"\"severity\":{jsonStr d.severity.render}," ++
    s!"\"stage\":{jsonStr d.stage.render}," ++
    s!"\"code\":{jsonStr d.code}," ++
    s!"\"module\":{modField}," ++
    s!"\"span\":{spanField}," ++
    s!"\"declaration\":{declField}," ++
    s!"\"message\":{jsonStr d.message}" ++
    extra ++
  "}"

/-- Human success report. -/
def renderCheckReportHuman (report : CheckCharReport) : String :=
  let header :=
    s!"ok: checked {report.modules.length} module(s), {report.decls.length} declaration(s)"
  let lines := report.decls.map fun cd =>
    let qname := s!"{modNameToString cd.mod}.{nameToString cd.source.name}"
    let kind := declKindToString cd.source.kind
    let assumps :=
      if cd.assumptions.isEmpty then "[]"
      else "[" ++ String.intercalate ", " (cd.assumptions.map (lookupDeclLabel report.decls)) ++ "]"
    s!"  {kind} {qname} (assumptions: {assumps})"
  String.intercalate "\n" (header :: lines)

/-- JSON success report. `extra` is appended verbatim after the last field; it is empty or starts
    with `,` (`--stats`, #125). -/
def renderCheckReportJson (report : CheckCharReport)
    (sources : List (String × String) := []) (extra : String := "") : String :=
  let modsJson := "[" ++ String.intercalate "," (report.modules.map (fun m => jsonStr (modNameToString m.name))) ++ "]"
  let sourcePairs := report.modules.filterMap fun m =>
    let mp := modNameToString m.name
    (sources.find? (fun p => p.1 == mp)).map fun p => s!"{jsonStr mp}:{jsonStr p.2}"
  let sourcesJson := "{" ++ String.intercalate "," sourcePairs ++ "}"
  let declsJson := "[" ++ String.intercalate "," (report.decls.map fun cd =>
    let qname := s!"{modNameToString cd.mod}.{nameToString cd.source.name}"
    let kind := declKindToString cd.source.kind
    let assumpsJson := "[" ++ String.intercalate "," (cd.assumptions.map (fun a => jsonStr (lookupDeclLabel report.decls a))) ++ "]"
    "{" ++
      s!"\"name\":{jsonStr qname}," ++
      s!"\"kind\":{jsonStr kind}," ++
      s!"\"declId\":{cd.declId}," ++
      s!"\"assumptions\":{assumpsJson}" ++
    "}") ++ "]"
  "{" ++
    "\"status\":\"ok\"," ++
    s!"\"modules\":{modsJson}," ++
    s!"\"sources\":{sourcesJson}," ++
    s!"\"declarations\":{declsJson}" ++
    extra ++
  "}"

/-- Render open `--goals` entries in human-readable format with full `(Ψ, Φ, Γ)` context. -/
def renderGoalsHuman (goals : List Surface.DisplayGoal) : String :=
  let blocks := goals.map fun g =>
    let qname := s!"{modNameToString g.mod}.{nameToString g.decl}"
    let label := match g.holeName with | some h => s!"?{nameToString h}" | none => "?_"
    let hdr := s!"{modNameToString g.mod}:{g.span.line}:{g.span.col}: goal {label} [{qname}]"
    let dimsLine :=
      if g.dims.isEmpty then []
      else [s!"  dims: {String.intercalate ", " (g.dims.map nameToString)}"]
    let facesLine :=
      if g.faces.isEmpty then []
      else [s!"  faces: {String.intercalate ", " (g.faces.map Surface.ppSCof)}"]
    let localLines := g.locals.map fun (x, ty) => s!"  {nameToString x} : {Surface.prettyForReader ty}"
    let goalLine := [s!"  |- {Surface.prettyForReader g.target}"]
    String.intercalate "\n" ([hdr] ++ dimsLine ++ facesLine ++ localLines ++ goalLine)
  String.intercalate "\n\n" blocks

/-- Render open `--goals` entries in RFC 8259 JSON format (`status: "goals"`, `code: "UNSOLVED_HOLE"`). -/
def renderGoalsJson (goals : List Surface.DisplayGoal) : String :=
  let goalsJson := "[" ++ String.intercalate "," (goals.map fun g =>
    let mStr := modNameToString g.mod
    let dStr := s!"{mStr}.{nameToString g.decl}"
    let holeField := match g.holeName with | some h => jsonStr (nameToString h) | none => "null"
    let dimsJson := "[" ++ String.intercalate "," (g.dims.map (fun d => jsonStr (nameToString d))) ++ "]"
    let facesJson := "[" ++ String.intercalate "," (g.faces.map (fun f => jsonStr (Surface.ppSCof f))) ++ "]"
    let localsJson := "[" ++ String.intercalate "," (g.locals.map fun (x, ty) =>
      s!"\{\"name\":{jsonStr (nameToString x)},\"type\":{jsonStr (Surface.prettyForReader ty)}}") ++ "]"
    "{" ++
      s!"\"module\":{jsonStr mStr}," ++
      s!"\"declaration\":{jsonStr dStr}," ++
      s!"\"span\":\{\"line\":{g.span.line},\"col\":{g.span.col}}," ++
      s!"\"hole\":{holeField}," ++
      s!"\"dims\":{dimsJson}," ++
      s!"\"faces\":{facesJson}," ++
      s!"\"locals\":{localsJson}," ++
      s!"\"target\":{jsonStr (Surface.prettyForReader g.target)}" ++
    "}") ++ "]"
  "{" ++
    "\"status\":\"goals\"," ++
    "\"code\":\"UNSOLVED_HOLE\"," ++
    s!"\"goals\":{goalsJson}" ++
  "}"

end Feijoa.CLI

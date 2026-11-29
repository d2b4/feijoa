import Feijoa.Frontend.V2.Struct

/-!
# `V2` Sections (`section` / `universe` / `variable` / `include` / `end`) (`Feijoa.Frontend.V2.Section`, `M10.3s`)

Pure, total pre-elaboration expansion of `V2` sections into ordinary `V2Decl`s (`Validate.lean`
and the verified `V1` kernel remain completely unchanged):

1. Every declaration inside a section receives the active section `variable`s whose names occur
   free in its signature or are explicitly named by `include`, transitively closed under the
   variables their types mention, in the exact order declared.
2. Every declaration receives the active section `universe` parameters occurring in its signature,
   in the types of its selected section variables, or explicitly named by `include`, in the exact
   order declared.
3. A declaration's body/proof is NEVER inspected when selecting section variables or universes,
   so a proof can never change a statement (`expandSectionDecl_body_irrelevant`).
4. Specification theorems (`selectSectionVars_sublist`, `selectSectionVars_direct_mem`,
   `selectSectionVars_dep_mem`, `expandSectionDecl_spec`, `expandSectionDecl_body_irrelevant`)
   are proved strictly within `[propext, Quot.sound]` and pinned in `Feijoa/Audit.lean`.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-! ## 1. Surface Module Items & Module-Aware Dot Rewriting -/

/-- Top-level or section-scoped surface item prior to section and structure expansion. -/
inductive V2Item where
  | decl (d : V2Decl)
  | structDecl (sd : V2StructDecl)
  | universeDir (span : Span) (names : List Name)
  | variableDir (span : Span) (params : List V2Param)
  | includeDir (span : Span) (names : List Name)
  | sectionBlock (span : Span) (name? : Option Name) (items : List V2Item)

/-- Apply `rewriteKnownModExpr` (and alias expansion on parent module names) to all expressions
    inside a `V2StructDecl`. -/
def rewriteKnownModStructDecl (modAliases : List (ModName × ModName)) (sd : V2StructDecl) : V2StructDecl :=
  { sd with
    params := sd.params.map fun p => { p with ty := rewriteKnownModExpr modAliases p.ty }
    retTy := rewriteKnownModExpr modAliases sd.retTy
    parents := sd.parents.map fun p =>
      { p with
        parentMod? := p.parentMod?.map (fun pm => (lookupModAlias modAliases pm).getD pm)
        ty := rewriteKnownModExpr modAliases p.ty }
    fields := sd.fields.map fun f => { f with ty := rewriteKnownModExpr modAliases f.ty } }

mutual
  /-- Apply module-aware dot & alias disambiguation (`M.decl`, `Alias.decl` vs `e.field`) across
      `V2Item`s prior to section expansion so `.field` receivers (e.g. `m.id_l`) are recognized as
      free variables. -/
  def rewriteKnownModItem (modAliases : List (ModName × ModName)) : V2Item → V2Item
    | .decl d => .decl (rewriteKnownModDecl modAliases d)
    | .structDecl sd => .structDecl (rewriteKnownModStructDecl modAliases sd)
    | .universeDir sp ns => .universeDir sp ns
    | .variableDir sp ps =>
        .variableDir sp (ps.map fun p => { p with ty := rewriteKnownModExpr modAliases p.ty })
    | .includeDir sp ns => .includeDir sp ns
    | .sectionBlock sp nm? items => .sectionBlock sp nm? (rewriteKnownModItems modAliases items)

  def rewriteKnownModItems (modAliases : List (ModName × ModName)) : List V2Item → List V2Item
    | [] => []
    | it :: rest => rewriteKnownModItem modAliases it :: rewriteKnownModItems modAliases rest
end

/-! ## 2. Signature Free-Variable and Free-Level Predicates -/

/-- Check whether universe level variable `u` occurs in a surface level `SLvl`. -/
def slvlMentionsLvl (u : Name) : SLvl → Bool
  | .nat _ => false
  | .var x => nameEq u x
  | .succ l => slvlMentionsLvl u l
  | .lmax a b => slvlMentionsLvl u a || slvlMentionsLvl u b

private def slvlsOptMentionsLvl (u : Name) : Option (List SLvl) → Bool
  | none => false
  | some ls => ls.any (slvlMentionsLvl u)

private def v2LeafMentionsLvl (u : Name) : V2Leaf → Bool
  | .u l | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => slvlMentionsLvl u l
  | .cU l j => slvlMentionsLvl u l || slvlMentionsLvl u j
  | _ => false

mutual
  /-- Check whether universe level variable `u` occurs anywhere in a `V2Expr`. -/
  def v2ExprMentionsLvl (u : Name) : V2Expr → Bool
    | .leaf l => v2LeafMentionsLvl u l
    | .var _ ls? | .qvar _ _ ls? | .noImpVar _ ls? | .noImpQVar _ _ ls? =>
        slvlsOptMentionsLvl u ls?
    | .hole _ | .byTactics _ => false
    | .unOp _ a | .plam _ a | .proj a _ => v2ExprMentionsLvl u a
    | .binOp _ a b | .arrow a b | .prod a b | .app a b | .eqPath a b
    | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b
    | .quot a _ _ b | .cQuot a _ _ b
    | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b =>
        v2ExprMentionsLvl u a || v2ExprMentionsLvl u b
    | .lam _ a? b => v2OptMentionsLvl u a? || v2ExprMentionsLvl u b
    | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .path a b c
    | .quotEq a b c _ | .glue _ a b c | .cGlue _ a b c | .unglue _ a b c
    | .coeQuot _ a _ _ b _ _ c
    | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c =>
        v2ExprMentionsLvl u a || v2ExprMentionsLvl u b || v2ExprMentionsLvl u c
    | .coeId _ a b c _ _ d | .quotTrunc a b c d _ _ =>
        v2ExprMentionsLvl u a || v2ExprMentionsLvl u b || v2ExprMentionsLvl u c || v2ExprMentionsLvl u d
    | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
        v2ExprMentionsLvl u a || v2ExprMentionsLvl u b || v2ExprMentionsLvl u c ||
        v2ExprMentionsLvl u d || v2ExprMentionsLvl u e
    | .glueP f? g? c _ =>
        v2OptMentionsLvl u f? || v2OptMentionsLvl u g? || v2ExprMentionsLvl u c
    | .coePushout _ a b c f g _ _ e =>
        v2ExprMentionsLvl u a || v2ExprMentionsLvl u b || v2ExprMentionsLvl u c ||
        v2ExprMentionsLvl u f || v2ExprMentionsLvl u g || v2ExprMentionsLvl u e
    | .emptyRec m? t => v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u t
    | .boolRec m? t u0 u1 =>
        v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u t || v2ExprMentionsLvl u u0 || v2ExprMentionsLvl u u1
    | .natRec m? z _ _ s t =>
        v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u z || v2ExprMentionsLvl u s || v2ExprMentionsLvl u t
    | .sumRec m? _ a _ b t =>
        v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u a || v2ExprMentionsLvl u b || v2ExprMentionsLvl u t
    | .listRec m? z _ _ _ c xs =>
        v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u z || v2ExprMentionsLvl u c || v2ExprMentionsLvl u xs
    | .s1Rec m? b _ l sc =>
        v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u b || v2ExprMentionsLvl u l || v2ExprMentionsLvl u sc
    | .suspRec m? nT sT _ _ m sc =>
        v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u nT || v2ExprMentionsLvl u sT ||
        v2ExprMentionsLvl u m || v2ExprMentionsLvl u sc
    | .truncRec m? _ f sq sc =>
        v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u f || v2ExprMentionsLvl u sq || v2ExprMentionsLvl u sc
    | .idRec _ _ C A a0 dT e =>
        v2ExprMentionsLvl u C || v2ExprMentionsLvl u A || v2ExprMentionsLvl u a0 ||
        v2ExprMentionsLvl u dT || v2ExprMentionsLvl u e
    | .quotRec m? _ f eq tr sc =>
        v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u f || v2ExprMentionsLvl u eq ||
        v2ExprMentionsLvl u tr || v2ExprMentionsLvl u sc
    | .pushoutRec m? _ fl _ fr _ _ fg sc =>
        v2MotiveMentionsLvl u m? || v2ExprMentionsLvl u fl || v2ExprMentionsLvl u fr ||
        v2ExprMentionsLvl u fg || v2ExprMentionsLvl u sc
    | .letIn _ ty? e body =>
        v2OptMentionsLvl u ty? || v2ExprMentionsLvl u e || v2ExprMentionsLvl u body
    | .matchExpr sc m? brs =>
        v2ExprMentionsLvl u sc || v2MotiveMentionsLvl u m? || v2BranchesMentionsLvl u brs

  def v2OptMentionsLvl (u : Name) : Option V2Expr → Bool
    | none => false
    | some e => v2ExprMentionsLvl u e

  def v2MotiveMentionsLvl (u : Name) : Option (Name × V2Expr) → Bool
    | none => false
    | some (_, C) => v2ExprMentionsLvl u C

  def v2BranchesMentionsLvl (u : Name) : List (V2Pat × V2Expr) → Bool
    | [] => false
    | (_, b) :: rest => v2ExprMentionsLvl u b || v2BranchesMentionsLvl u rest
end

/-- Check whether term variable `v` occurs free in a declaration signature `(params, retTy)`
    (respecting binding of earlier parameters in later parameter types and `retTy`). -/
def v2SigMentionsVar (v : Name) : List V2Param → V2Expr → Bool
  | [], retTy => v2VarFree v retTy
  | p :: ps, retTy =>
      v2VarFree v p.ty || ((nameEq p.name wildcardName || !nameEq v p.name) && v2SigMentionsVar v ps retTy)

/-- Check whether universe level variable `u` occurs in a declaration signature `(params, retTy)`. -/
def v2SigMentionsLvl (u : Name) (ps : List V2Param) (retTy : V2Expr) : Bool :=
  ps.any (fun p => v2ExprMentionsLvl u p.ty) || v2ExprMentionsLvl u retTy

/-- Check whether term variable `v` occurs free in a sequence of dependent structure fields. -/
def v2StructFieldsMentionsVar (v : Name) : List (Name × V2Expr) → Bool
  | [] => false
  | (fn, fty) :: rest =>
      v2VarFree v fty || (!nameEq v fn && v2StructFieldsMentionsVar v rest)

/-- Check whether term variable `v` occurs free in a `structure` signature (params, retTy, parents, fields). -/
def v2StructSigMentionsVar (v : Name) (sd : V2StructDecl) : Bool :=
  let fieldList := sd.parents.map (fun p => (p.fieldName, p.ty)) ++ sd.fields.map (fun f => (f.name, f.ty))
  let rec goParams : List V2Param → Bool
    | [] => v2VarFree v sd.retTy || v2StructFieldsMentionsVar v fieldList
    | p :: ps =>
        v2VarFree v p.ty || ((nameEq p.name wildcardName || !nameEq v p.name) && goParams ps)
  goParams sd.params

/-- Check whether universe level variable `u` occurs in a `structure` signature. -/
def v2StructSigMentionsLvl (u : Name) (sd : V2StructDecl) : Bool :=
  sd.params.any (fun p => v2ExprMentionsLvl u p.ty) ||
  v2ExprMentionsLvl u sd.retTy ||
  sd.parents.any (fun p => v2ExprMentionsLvl u p.ty) ||
  sd.fields.any (fun f => v2ExprMentionsLvl u f.ty)

/-! ## 3. Active Section Context & Transitive Variable/Universe Selection -/

/-- Active section scope accumulated from enclosing `section` blocks (`univs` and `vars` in exact
    declaration order, earliest first). -/
structure SectionCtx where
  univs : List Name := []
  vars : List V2Param := []
  includes : List Name := []
  deriving Repr

private def selectSectionVarsRev (isDirect : Name → Bool) :
    List V2Param → List V2Param → List V2Param
  | [], acc => acc
  | p :: rest, acc =>
      if isDirect p.name || acc.any (fun q => v2VarFree p.name q.ty) then
        selectSectionVarsRev isDirect rest (p :: acc)
      else
        selectSectionVarsRev isDirect rest acc

/-- Select the subsequence of section variables `vars` (in exact declaration order) that are
    directly needed (`isDirect`) or transitively referenced free in the type of any later
    selected variable. -/
def selectSectionVars (vars : List V2Param) (isDirect : Name → Bool) : List V2Param :=
  selectSectionVarsRev isDirect vars.reverse []

/-- Select the subsequence of section universe parameters `univs` (in exact declaration order)
    satisfying `isDirect`. -/
def selectSectionUnivs (univs : List Name) (isDirect : Name → Bool) : List Name :=
  univs.filter isDirect

/-- Direct term-variable predicate for a `V2Decl`: depends ONLY on `d.params`, `d.retTy`, and
    `ctx.includes` — NEVER on `d.body`. -/
def declDirectVar (ctx : SectionCtx) (d : V2Decl) (v : Name) : Bool :=
  v2SigMentionsVar v d.params d.retTy || ctx.includes.any (nameEq v)

/-- Direct universe-level predicate for a `V2Decl`: depends ONLY on `d.params`, `d.retTy`,
    `selVars`, and `ctx.includes` — NEVER on `d.body`. -/
def declDirectUniv (ctx : SectionCtx) (selVars : List V2Param) (d : V2Decl) (u : Name) : Bool :=
  v2SigMentionsLvl u d.params d.retTy ||
  selVars.any (fun p => v2ExprMentionsLvl u p.ty) ||
  ctx.includes.any (nameEq u)

/-- Pure expansion of one `V2Decl` under active `SectionCtx`: prepends the transitively closed
    section universes and section variables before `d`'s own level parameters and parameters,
    rejecting any name collision with `d`'s own parameters or level parameters. -/
def expandSectionDecl (ctx : SectionCtx) (d : V2Decl) : Except FrontErr V2Decl :=
  let selVars := selectSectionVars ctx.vars (declDirectVar ctx d)
  let selUnivs := selectSectionUnivs ctx.univs (declDirectUniv ctx selVars d)
  let ownParamNames := d.params.map (·.name)
  match selVars.find? (fun p => ownParamNames.any (nameEq p.name)) with
  | some p => .error (.duplicateDecl d.span [] p.name)
  | none =>
      match selUnivs.find? (fun u => d.levelParams.any (nameEq u)) with
      | some u => .error (.duplicateLevelParam d.span u)
      | none =>
          .ok { d with
            levelParams := selUnivs ++ d.levelParams
            params := selVars ++ d.params }

/-- Direct term-variable predicate for a `V2StructDecl`. -/
def structDirectVar (ctx : SectionCtx) (sd : V2StructDecl) (v : Name) : Bool :=
  v2StructSigMentionsVar v sd || ctx.includes.any (nameEq v)

/-- Direct universe-level predicate for a `V2StructDecl`. -/
def structDirectUniv (ctx : SectionCtx) (selVars : List V2Param) (sd : V2StructDecl) (u : Name) : Bool :=
  v2StructSigMentionsLvl u sd ||
  selVars.any (fun p => v2ExprMentionsLvl u p.ty) ||
  ctx.includes.any (nameEq u)

/-- Pure expansion of one `V2StructDecl` under active `SectionCtx` prior to `expandStructDecl`. -/
def expandSectionStructDecl (ctx : SectionCtx) (sd : V2StructDecl) : Except FrontErr V2StructDecl :=
  let selVars := selectSectionVars ctx.vars (structDirectVar ctx sd)
  let selUnivs := selectSectionUnivs ctx.univs (structDirectUniv ctx selVars sd)
  let ownNames := sd.params.map (·.name) ++ sd.parents.map (·.fieldName) ++ sd.fields.map (·.name)
  match selVars.find? (fun p => ownNames.any (nameEq p.name)) with
  | some p => .error (.duplicateDecl sd.span [] p.name)
  | none =>
      match selUnivs.find? (fun u => sd.levelParams.any (nameEq u)) with
      | some u => .error (.duplicateLevelParam sd.span u)
      | none =>
          .ok { sd with
            levelParams := selUnivs ++ sd.levelParams
            params := selVars ++ sd.params }

private def addSectionUnivs (sp : Span) : List Name → List Name → Except FrontErr (List Name)
  | acc, [] => .ok acc
  | acc, u :: us =>
      if nameEq u wildcardName then .error (.expectedIdent sp)
      else if acc.any (nameEq u) then .error (.duplicateLevelParam sp u)
      else addSectionUnivs sp (acc ++ [u]) us

private def addSectionVars (sp : Span) : List V2Param → List V2Param → Except FrontErr (List V2Param)
  | acc, [] => .ok acc
  | acc, p :: ps =>
      if nameEq p.name wildcardName then .error (.expectedIdent sp)
      else if acc.any (fun q => nameEq q.name p.name) then .error (.duplicateDecl sp [] p.name)
      else addSectionVars sp (acc ++ [p]) ps

private def addSectionIncludes (sp : Span) (ctx : SectionCtx) :
    List Name → List Name → Except FrontErr (List Name)
  | acc, [] => .ok acc
  | acc, nm :: nms =>
      let known := ctx.vars.any (fun p => nameEq p.name nm) || ctx.univs.any (nameEq nm)
      if !known then .error (.unknownName sp nm)
      else if acc.any (nameEq nm) then addSectionIncludes sp ctx acc nms
      else addSectionIncludes sp ctx (acc ++ [nm]) nms

mutual
  /-- Expand one `V2Item` under active `SectionCtx`, returning updated `SectionCtx` and emitted `V2Decl`s. -/
  def expandSectionItem (ctx : SectionCtx) : V2Item → Except FrontErr (SectionCtx × List V2Decl)
    | .decl d => do
        let d' ← expandSectionDecl ctx d
        .ok (ctx, [d'])
    | .structDecl sd => do
        let sd' ← expandSectionStructDecl ctx sd
        .ok (ctx, expandStructDecl sd')
    | .universeDir sp ns => do
        let univs' ← addSectionUnivs sp ctx.univs ns
        .ok ({ ctx with univs := univs' }, [])
    | .variableDir sp ps => do
        let vars' ← addSectionVars sp ctx.vars ps
        .ok ({ ctx with vars := vars' }, [])
    | .includeDir sp ns => do
        let incs' ← addSectionIncludes sp ctx ctx.includes ns
        .ok ({ ctx with includes := incs' }, [])
    | .sectionBlock _ _ subItems => do
        -- Inner section directives stay scoped to `subItems` and never leak past `end`.
        let ds ← expandSectionItemsAux ctx subItems
        .ok (ctx, ds)

  /-- Expand a sequence of `V2Item`s under active `SectionCtx`. -/
  def expandSectionItemsAux (ctx : SectionCtx) : List V2Item → Except FrontErr (List V2Decl)
    | [] => .ok []
    | it :: rest => do
        let (ctx', ds) ← expandSectionItem ctx it
        let more ← expandSectionItemsAux ctx' rest
        .ok (ds ++ more)
end

/-- Top-level pure pre-elaboration expansion of all sections and structures into ordinary `V2Decl`s. -/
def expandSectionItems (items : List V2Item) : Except FrontErr (List V2Decl) :=
  expandSectionItemsAux {} items

/-! ## 4. Constructive Specification Theorems (strictly `[propext, Quot.sound]`) -/

private theorem selectSectionVarsRev_sublist (isDirect : Name → Bool) :
    ∀ (rev acc suf : List V2Param),
      acc.Sublist suf →
      (selectSectionVarsRev isDirect rev acc).Sublist (rev.reverse ++ suf)
  | [], _, _, h => by simpa [selectSectionVarsRev] using h
  | p :: rest, acc, suf, h => by
      simp only [selectSectionVarsRev, List.reverse_cons, List.append_assoc, List.singleton_append]
      cases hCond : (isDirect p.name || acc.any (fun q => v2VarFree p.name q.ty)) with
      | true =>
          simp only [↓reduceIte]
          exact selectSectionVarsRev_sublist isDirect rest (p :: acc) (p :: suf) (.cons_cons p h)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact selectSectionVarsRev_sublist isDirect rest acc (p :: suf) (.cons p h)

/-- Specification 1: `selectSectionVars` preserves exact declaration order and never invents
    variables (it is always a `List.Sublist` of `vars`). -/
theorem selectSectionVars_sublist (vars : List V2Param) (isDirect : Name → Bool) :
    (selectSectionVars vars isDirect).Sublist vars := by
  have h := selectSectionVarsRev_sublist isDirect vars.reverse [] [] .slnil
  simpa [selectSectionVars] using h

private theorem selectSectionVarsRev_mem_of_acc (isDirect : Name → Bool) :
    ∀ (rev acc : List V2Param) {x : V2Param},
      x ∈ acc → x ∈ selectSectionVarsRev isDirect rev acc
  | [], _, _, hx => hx
  | p :: rest, acc, x, hx => by
      simp only [selectSectionVarsRev]
      cases hCond : (isDirect p.name || acc.any (fun q => v2VarFree p.name q.ty)) with
      | true =>
          simp only [↓reduceIte]
          exact selectSectionVarsRev_mem_of_acc isDirect rest (p :: acc) (List.mem_cons_of_mem p hx)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact selectSectionVarsRev_mem_of_acc isDirect rest acc hx

private theorem selectSectionVarsRev_mem_append (isDirect : Name → Bool) :
    ∀ (l1 l2 acc : List V2Param),
      selectSectionVarsRev isDirect (l1 ++ l2) acc =
      selectSectionVarsRev isDirect l2 (selectSectionVarsRev isDirect l1 acc)
  | [], _, _ => rfl
  | p :: rest, l2, acc => by
      simp only [List.cons_append, selectSectionVarsRev]
      cases hCond : (isDirect p.name || acc.any (fun q => v2VarFree p.name q.ty)) with
      | true =>
          simp only [↓reduceIte]
          exact selectSectionVarsRev_mem_append isDirect rest l2 (p :: acc)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact selectSectionVarsRev_mem_append isDirect rest l2 acc

private theorem selectSectionVarsRev_mem_imp (isDirect : Name → Bool) :
    ∀ (rev acc : List V2Param) {x : V2Param},
      x ∈ selectSectionVarsRev isDirect rev acc → x ∈ rev ∨ x ∈ acc
  | [], _, _, hx => Or.inr hx
  | p :: rest, acc, x, hx => by
      simp only [selectSectionVarsRev] at hx
      cases hCond : (isDirect p.name || acc.any (fun q => v2VarFree p.name q.ty)) with
      | true =>
          rw [hCond] at hx; simp only [↓reduceIte] at hx
          cases selectSectionVarsRev_mem_imp isDirect rest (p :: acc) hx with
          | inl hr => exact Or.inl (List.mem_cons_of_mem p hr)
          | inr ha =>
              cases List.mem_cons.mp ha with
              | inl heq => subst heq; exact Or.inl (List.mem_cons_self ..)
              | inr htail => exact Or.inr htail
      | false =>
          rw [hCond] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
          cases selectSectionVarsRev_mem_imp isDirect rest acc hx with
          | inl hr => exact Or.inl (List.mem_cons_of_mem p hr)
          | inr ha => exact Or.inr ha

private theorem selectSectionVarsRev_direct_mem (isDirect : Name → Bool) :
    ∀ (rev acc : List V2Param) {p : V2Param},
      p ∈ rev → isDirect p.name = true → p ∈ selectSectionVarsRev isDirect rev acc
  | [], _, _, hp, _ => nomatch hp
  | x :: rest, acc, p, hp, hd => by
      simp only [selectSectionVarsRev]
      cases List.mem_cons.mp hp with
      | inl heq =>
          subst heq
          rw [hd, Bool.true_or]
          simp only [↓reduceIte]
          exact selectSectionVarsRev_mem_of_acc isDirect rest (p :: acc) (List.mem_cons_self ..)
      | inr htail =>
          cases hCond : (isDirect x.name || acc.any (fun q => v2VarFree x.name q.ty)) with
          | true =>
              simp only [↓reduceIte]
              exact selectSectionVarsRev_direct_mem isDirect rest (x :: acc) htail hd
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact selectSectionVarsRev_direct_mem isDirect rest acc htail hd

/-- Specification 2a: every section variable directly mentioned (or explicitly `include`d) is selected. -/
theorem selectSectionVars_direct_mem {vars : List V2Param} {isDirect : Name → Bool} {p : V2Param}
    (hp : p ∈ vars) (hd : isDirect p.name = true) :
    p ∈ selectSectionVars vars isDirect :=
  selectSectionVarsRev_direct_mem isDirect vars.reverse [] (List.mem_reverse.mpr hp) hd

private theorem list_any_true_of_mem {α : Type} {f : α → Bool} {x : α} :
    ∀ {xs : List α}, x ∈ xs → f x = true → xs.any f = true
  | [], h, _ => nomatch h
  | y :: ys, h, hf => by
      simp only [List.any_cons, Bool.or_eq_true]
      cases List.mem_cons.mp h with
      | inl heq => subst heq; exact Or.inl hf
      | inr htail => exact Or.inr (list_any_true_of_mem htail hf)

/-- Specification 2b (transitive closure): whenever section variable `p` is declared before `q`
    in a duplicate-free telescope `vars`, `q` is selected, and `p` occurs free in `q.ty`, then
    `p` is also selected. -/
theorem selectSectionVars_dep_mem {vars xs ys zs : List V2Param} {isDirect : Name → Bool}
    {p q : V2Param}
    (hsplit : vars = xs ++ p :: ys ++ q :: zs)
    (hnodup : vars.Nodup)
    (hq : q ∈ selectSectionVars vars isDirect)
    (hfree : v2VarFree p.name q.ty = true) :
    p ∈ selectSectionVars vars isDirect := by
  have hrev : vars.reverse = (zs.reverse ++ [q]) ++ (ys.reverse ++ (p :: xs.reverse)) := by
    rw [hsplit]
    simp only [List.reverse_append, List.reverse_cons, List.cons_append, List.append_assoc, List.nil_append]
  unfold selectSectionVars at hq ⊢
  rw [hrev, selectSectionVarsRev_mem_append] at hq ⊢
  let acc1 := selectSectionVarsRev isDirect (zs.reverse ++ [q]) []
  have hqNotTail : q ∉ ys.reverse ++ (p :: xs.reverse) := by
    intro hmem
    have hnd : ((xs ++ p :: ys) ++ (q :: zs)).Nodup := by
      simpa [hsplit, List.append_assoc] using hnodup
    rw [List.nodup_append] at hnd
    have hqLeft : q ∈ xs ++ p :: ys := by
      rcases List.mem_append.mp hmem with hy | hpx
      · exact List.mem_append_right xs (List.mem_cons_of_mem p (List.mem_reverse.mp hy))
      · rcases List.mem_cons.mp hpx with rfl | hx
        · exact List.mem_append_right xs (List.mem_cons_self ..)
        · exact List.mem_append_left (p :: ys) (List.mem_reverse.mp hx)
    exact hnd.2.2 q hqLeft q (List.mem_cons_self ..) rfl
  have hqAcc1 : q ∈ acc1 := by
    cases selectSectionVarsRev_mem_imp isDirect (ys.reverse ++ (p :: xs.reverse)) acc1 hq with
    | inl hIn => exact False.elim (hqNotTail hIn)
    | inr hIn => exact hIn
  rw [selectSectionVarsRev_mem_append]
  let acc2 := selectSectionVarsRev isDirect ys.reverse acc1
  have hqAcc2 : q ∈ acc2 := selectSectionVarsRev_mem_of_acc isDirect ys.reverse acc1 hqAcc1
  have hany : acc2.any (fun r => v2VarFree p.name r.ty) = true :=
    list_any_true_of_mem hqAcc2 hfree
  change p ∈ selectSectionVarsRev isDirect (p :: xs.reverse) acc2
  simp only [selectSectionVarsRev, hany, Bool.or_true, ↓reduceIte]
  exact selectSectionVarsRev_mem_of_acc isDirect xs.reverse (p :: acc2) (List.mem_cons_self ..)

/-- Specification 3: every expanded declaration's telescope is the exact selected section variables
    followed by the declaration's own parameters, and its level parameters are the exact selected
    section universes followed by its own level parameters, with `kind`, `name`, `retTy`, `body`,
    and `structMeta?` unchanged. -/
theorem expandSectionDecl_spec {ctx : SectionCtx} {d d' : V2Decl}
    (h : expandSectionDecl ctx d = .ok d') :
    let selVars := selectSectionVars ctx.vars (declDirectVar ctx d)
    let selUnivs := selectSectionUnivs ctx.univs (declDirectUniv ctx selVars d)
    d'.kind = d.kind ∧
    d'.name = d.name ∧
    d'.levelParams = selUnivs ++ d.levelParams ∧
    d'.params = selVars ++ d.params ∧
    d'.retTy = d.retTy ∧
    d'.body = d.body ∧
    d'.structMeta? = d.structMeta? := by
  unfold expandSectionDecl at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with heq
      subst heq
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Specification 4 (proof irrelevance for statements): changing a declaration's body/proof
    `b1` to `b2` can NEVER change whether section expansion succeeds or any part of the
    expanded declaration's statement (`kind`, `name`, `levelParams`, `params`, `retTy`). -/
theorem expandSectionDecl_body_irrelevant (ctx : SectionCtx) (d : V2Decl)
    (b1 b2 : Option V2Expr) :
    ∀ {d1 : V2Decl},
      expandSectionDecl ctx { d with body := b1 } = .ok d1 →
      ∃ d2, expandSectionDecl ctx { d with body := b2 } = .ok d2 ∧
        d2.kind = d1.kind ∧
        d2.name = d1.name ∧
        d2.levelParams = d1.levelParams ∧
        d2.params = d1.params ∧
        d2.retTy = d1.retTy ∧
        d2.body = b2 := by
  intro d1 h1
  have hdv : declDirectVar ctx { d with body := b2 } = declDirectVar ctx { d with body := b1 } := rfl
  have hdu : ∀ sv, declDirectUniv ctx sv { d with body := b2 } = declDirectUniv ctx sv { d with body := b1 } := fun _ => rfl
  unfold expandSectionDecl at h1 ⊢
  dsimp only at h1 ⊢
  rw [hdv, hdu]
  cases hF1 : (selectSectionVars ctx.vars (declDirectVar ctx { d with body := b1 })).find?
      (fun p => (d.params.map (·.name)).any (nameEq p.name)) with
  | some p => rw [hF1] at h1; cases h1
  | none =>
      rw [hF1] at h1; dsimp only at h1 ⊢
      cases hF2 : (selectSectionUnivs ctx.univs
          (declDirectUniv ctx (selectSectionVars ctx.vars (declDirectVar ctx { d with body := b1 }))
            { d with body := b1 })).find?
          (fun u => d.levelParams.any (nameEq u)) with
      | some u => rw [hF2] at h1; cases h1
      | none =>
          rw [hF2] at h1; dsimp only at h1 ⊢
          injection h1 with heq1
          subst heq1
          exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Feijoa.Frontend.V2

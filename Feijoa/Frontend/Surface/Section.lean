import Feijoa.Frontend.Surface.Struct

/-!
# Surface Sections (`section` / `universe` / `variable` / `include` / `end`) (`Feijoa.Frontend.Surface.Section`, `M10.3s`)

Pure, total pre-elaboration expansion of surface sections into ordinary `SurfaceDecl`s (`Validate.lean`
and the verified core kernel remain completely unchanged):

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

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

/-! ## 1. Surface Module Items & Module-Aware Dot Rewriting -/

/-- Top-level or section-scoped surface item prior to section and structure expansion. -/
inductive SurfaceItem where
  | decl (d : SurfaceDecl)
  | structDecl (sd : SurfaceStructDecl)
  | universeDir (span : Span) (names : List Name)
  | variableDir (span : Span) (params : List SurfaceParam)
  | includeDir (span : Span) (names : List Name)
  | sectionBlock (span : Span) (name? : Option Name) (items : List SurfaceItem)

/-- Apply `rewriteKnownModExpr` (and alias expansion on parent module names) to all expressions
    inside a `SurfaceStructDecl`. -/
def rewriteKnownModStructDecl (modAliases : List (ModName × ModName)) (sd : SurfaceStructDecl) : SurfaceStructDecl :=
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
      `SurfaceItem`s prior to section expansion so `.field` receivers (e.g. `m.id_l`) are recognized as
      free variables. -/
  def rewriteKnownModItem (modAliases : List (ModName × ModName)) : SurfaceItem → SurfaceItem
    | .decl d => .decl (rewriteKnownModDecl modAliases d)
    | .structDecl sd => .structDecl (rewriteKnownModStructDecl modAliases sd)
    | .universeDir sp ns => .universeDir sp ns
    | .variableDir sp ps =>
        .variableDir sp (ps.map fun p => { p with ty := rewriteKnownModExpr modAliases p.ty })
    | .includeDir sp ns => .includeDir sp ns
    | .sectionBlock sp nm? items => .sectionBlock sp nm? (rewriteKnownModItems modAliases items)

  def rewriteKnownModItems (modAliases : List (ModName × ModName)) : List SurfaceItem → List SurfaceItem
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

private def surfaceLeafMentionsLvl (u : Name) : SurfaceLeaf → Bool
  | .u l | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => slvlMentionsLvl u l
  | .cU l j => slvlMentionsLvl u l || slvlMentionsLvl u j
  | _ => false

abbrev surfaceLvlMentionsSpec (u : Name) : SurfaceAnySpec Unit :=
  { onLeaf := fun _ l => surfaceLeafMentionsLvl u l
    onVar := fun _ _ _ ls? => slvlsOptMentionsLvl u ls?
    onQVar := fun _ _ _ _ ls? => slvlsOptMentionsLvl u ls? }

/-- Check whether universe level variable `u` occurs anywhere in a `SurfaceExpr` (#148). -/
def surfaceExprMentionsLvl (u : Name) (e : SurfaceExpr) : Bool :=
  SurfaceExpr.anyScoped (surfaceLvlMentionsSpec u) e ()

/-- Check whether term variable `v` occurs free in a declaration signature `(params, retTy)`
    (respecting binding of earlier parameters in later parameter types and `retTy`). -/
def surfaceSigMentionsVar (v : Name) : List SurfaceParam → SurfaceExpr → Bool
  | [], retTy => surfaceVarFree v retTy
  | p :: ps, retTy =>
      surfaceVarFree v p.ty || ((nameEq p.name wildcardName || !nameEq v p.name) && surfaceSigMentionsVar v ps retTy)

/-- Check whether universe level variable `u` occurs in a declaration signature `(params, retTy)`. -/
def surfaceSigMentionsLvl (u : Name) (ps : List SurfaceParam) (retTy : SurfaceExpr) : Bool :=
  ps.any (fun p => surfaceExprMentionsLvl u p.ty) || surfaceExprMentionsLvl u retTy

/-- Check whether term variable `v` occurs free in a sequence of dependent structure fields. -/
def surfaceStructFieldsMentionsVar (v : Name) : List (Name × SurfaceExpr) → Bool
  | [] => false
  | (fn, fty) :: rest =>
      surfaceVarFree v fty || (!nameEq v fn && surfaceStructFieldsMentionsVar v rest)

/-- Check whether term variable `v` occurs free in a `structure` signature (params, retTy, parents, fields). -/
def surfaceStructSigMentionsVar (v : Name) (sd : SurfaceStructDecl) : Bool :=
  let fieldList := sd.parents.map (fun p => (p.fieldName, p.ty)) ++ sd.fields.map (fun f => (f.name, f.ty))
  let rec goParams : List SurfaceParam → Bool
    | [] => surfaceVarFree v sd.retTy || surfaceStructFieldsMentionsVar v fieldList
    | p :: ps =>
        surfaceVarFree v p.ty || ((nameEq p.name wildcardName || !nameEq v p.name) && goParams ps)
  goParams sd.params

/-- Check whether universe level variable `u` occurs in a `structure` signature. -/
def surfaceStructSigMentionsLvl (u : Name) (sd : SurfaceStructDecl) : Bool :=
  sd.params.any (fun p => surfaceExprMentionsLvl u p.ty) ||
  surfaceExprMentionsLvl u sd.retTy ||
  sd.parents.any (fun p => surfaceExprMentionsLvl u p.ty) ||
  sd.fields.any (fun f => surfaceExprMentionsLvl u f.ty)

/-! ## 3. Active Section Context & Transitive Variable/Universe Selection -/

/-- Active section scope accumulated from enclosing `section` blocks (`univs` and `vars` in exact
    declaration order, earliest first). -/
structure SectionCtx where
  univs : List Name := []
  vars : List SurfaceParam := []
  includes : List Name := []

private def selectSectionVarsRev (isDirect : Name → Bool) :
    List SurfaceParam → List SurfaceParam → List SurfaceParam
  | [], acc => acc
  | p :: rest, acc =>
      if isDirect p.name || acc.any (fun q => surfaceVarFree p.name q.ty) then
        selectSectionVarsRev isDirect rest (p :: acc)
      else
        selectSectionVarsRev isDirect rest acc

/-- Select the subsequence of section variables `vars` (in exact declaration order) that are
    directly needed (`isDirect`) or transitively referenced free in the type of any later
    selected variable. -/
def selectSectionVars (vars : List SurfaceParam) (isDirect : Name → Bool) : List SurfaceParam :=
  selectSectionVarsRev isDirect vars.reverse []

/-- Select the subsequence of section universe parameters `univs` (in exact declaration order)
    satisfying `isDirect`. -/
def selectSectionUnivs (univs : List Name) (isDirect : Name → Bool) : List Name :=
  univs.filter isDirect

/-- Direct term-variable predicate for a `SurfaceDecl`: depends ONLY on `d.params`, `d.retTy`, and
    `ctx.includes` — NEVER on `d.body`. -/
def declDirectVar (ctx : SectionCtx) (d : SurfaceDecl) (v : Name) : Bool :=
  surfaceSigMentionsVar v d.params d.retTy || ctx.includes.any (nameEq v)

/-- Direct universe-level predicate for a `SurfaceDecl`: depends ONLY on `d.params`, `d.retTy`,
    `selVars`, and `ctx.includes` — NEVER on `d.body`. -/
def declDirectUniv (ctx : SectionCtx) (selVars : List SurfaceParam) (d : SurfaceDecl) (u : Name) : Bool :=
  surfaceSigMentionsLvl u d.params d.retTy ||
  selVars.any (fun p => surfaceExprMentionsLvl u p.ty) ||
  ctx.includes.any (nameEq u)

/-- Pure expansion of one `SurfaceDecl` under active `SectionCtx`: prepends the transitively closed
    section universes and section variables before `d`'s own level parameters and parameters,
    rejecting any name collision with `d`'s own parameters or level parameters. -/
def expandSectionDecl (ctx : SectionCtx) (d : SurfaceDecl) : Except FrontErr SurfaceDecl :=
  let selVars := selectSectionVars ctx.vars (declDirectVar ctx d)
  let selUnivs := selectSectionUnivs ctx.univs (declDirectUniv ctx selVars d)
  let ownParamNames := d.params.map (·.name)
  match selVars.find? (fun p => ownParamNames.any (nameEq p.name)) with
  | some p => .error (.duplicateParam d.span p.name)
  | none =>
      match selUnivs.find? (fun u => d.levelParams.any (nameEq u)) with
      | some u => .error (.duplicateLevelParam d.span u)
      | none =>
          .ok { d with
            levelParams := selUnivs ++ d.levelParams
            params := selVars ++ d.params }

/-- Direct term-variable predicate for a `SurfaceStructDecl`. -/
def structDirectVar (ctx : SectionCtx) (sd : SurfaceStructDecl) (v : Name) : Bool :=
  surfaceStructSigMentionsVar v sd || ctx.includes.any (nameEq v)

/-- Direct universe-level predicate for a `SurfaceStructDecl`. -/
def structDirectUniv (ctx : SectionCtx) (selVars : List SurfaceParam) (sd : SurfaceStructDecl) (u : Name) : Bool :=
  surfaceStructSigMentionsLvl u sd ||
  selVars.any (fun p => surfaceExprMentionsLvl u p.ty) ||
  ctx.includes.any (nameEq u)

/-- Pure expansion of one `SurfaceStructDecl` under active `SectionCtx` prior to `expandStructDecl`. -/
def expandSectionStructDecl (ctx : SectionCtx) (sd : SurfaceStructDecl) : Except FrontErr SurfaceStructDecl :=
  let selVars := selectSectionVars ctx.vars (structDirectVar ctx sd)
  let selUnivs := selectSectionUnivs ctx.univs (structDirectUniv ctx selVars sd)
  let ownNames := sd.params.map (·.name) ++ sd.parents.map (·.fieldName) ++ sd.fields.map (·.name)
  match selVars.find? (fun p => ownNames.any (nameEq p.name)) with
  | some p => .error (.duplicateParam sd.span p.name)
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

private def addSectionVars (sp : Span) : List SurfaceParam → List SurfaceParam → Except FrontErr (List SurfaceParam)
  | acc, [] => .ok acc
  | acc, p :: ps =>
      if nameEq p.name wildcardName then .error (.expectedIdent sp)
      else if acc.any (fun q => nameEq q.name p.name) then .error (.duplicateParam sp p.name)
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
  /-- Expand one `SurfaceItem` under active `SectionCtx`, returning updated `SectionCtx` and emitted `SurfaceDecl`s. -/
  def expandSectionItem (ctx : SectionCtx) : SurfaceItem → Except FrontErr (SectionCtx × List SurfaceDecl)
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

  /-- Expand a sequence of `SurfaceItem`s under active `SectionCtx`. -/
  def expandSectionItemsAux (ctx : SectionCtx) : List SurfaceItem → Except FrontErr (List SurfaceDecl)
    | [] => .ok []
    | it :: rest => do
        let (ctx', ds) ← expandSectionItem ctx it
        let more ← expandSectionItemsAux ctx' rest
        .ok (ds ++ more)
end

/-- Top-level pure pre-elaboration expansion of all sections and structures into ordinary `SurfaceDecl`s. -/
def expandSectionItems (items : List SurfaceItem) : Except FrontErr (List SurfaceDecl) :=
  expandSectionItemsAux {} items

/-! ## 4. Constructive Specification Theorems (strictly `[propext, Quot.sound]`) -/

private theorem selectSectionVarsRev_sublist (isDirect : Name → Bool) :
    ∀ (rev acc suf : List SurfaceParam),
      acc.Sublist suf →
      (selectSectionVarsRev isDirect rev acc).Sublist (rev.reverse ++ suf)
  | [], _, _, h => by simpa [selectSectionVarsRev] using h
  | p :: rest, acc, suf, h => by
      simp only [selectSectionVarsRev, List.reverse_cons, List.append_assoc, List.singleton_append]
      cases hCond : (isDirect p.name || acc.any (fun q => surfaceVarFree p.name q.ty)) with
      | true =>
          simp only [↓reduceIte]
          exact selectSectionVarsRev_sublist isDirect rest (p :: acc) (p :: suf) (.cons_cons p h)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact selectSectionVarsRev_sublist isDirect rest acc (p :: suf) (.cons p h)

/-- Specification 1: `selectSectionVars` preserves exact declaration order and never invents
    variables (it is always a `List.Sublist` of `vars`). -/
theorem selectSectionVars_sublist (vars : List SurfaceParam) (isDirect : Name → Bool) :
    (selectSectionVars vars isDirect).Sublist vars := by
  have h := selectSectionVarsRev_sublist isDirect vars.reverse [] [] .slnil
  simpa [selectSectionVars] using h

private theorem selectSectionVarsRev_mem_of_acc (isDirect : Name → Bool) :
    ∀ (rev acc : List SurfaceParam) {x : SurfaceParam},
      x ∈ acc → x ∈ selectSectionVarsRev isDirect rev acc
  | [], _, _, hx => hx
  | p :: rest, acc, x, hx => by
      simp only [selectSectionVarsRev]
      cases hCond : (isDirect p.name || acc.any (fun q => surfaceVarFree p.name q.ty)) with
      | true =>
          simp only [↓reduceIte]
          exact selectSectionVarsRev_mem_of_acc isDirect rest (p :: acc) (List.mem_cons_of_mem p hx)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact selectSectionVarsRev_mem_of_acc isDirect rest acc hx

private theorem selectSectionVarsRev_mem_append (isDirect : Name → Bool) :
    ∀ (l1 l2 acc : List SurfaceParam),
      selectSectionVarsRev isDirect (l1 ++ l2) acc =
      selectSectionVarsRev isDirect l2 (selectSectionVarsRev isDirect l1 acc)
  | [], _, _ => rfl
  | p :: rest, l2, acc => by
      simp only [List.cons_append, selectSectionVarsRev]
      cases hCond : (isDirect p.name || acc.any (fun q => surfaceVarFree p.name q.ty)) with
      | true =>
          simp only [↓reduceIte]
          exact selectSectionVarsRev_mem_append isDirect rest l2 (p :: acc)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact selectSectionVarsRev_mem_append isDirect rest l2 acc

private theorem selectSectionVarsRev_mem_imp (isDirect : Name → Bool) :
    ∀ (rev acc : List SurfaceParam) {x : SurfaceParam},
      x ∈ selectSectionVarsRev isDirect rev acc → x ∈ rev ∨ x ∈ acc
  | [], _, _, hx => Or.inr hx
  | p :: rest, acc, x, hx => by
      simp only [selectSectionVarsRev] at hx
      cases hCond : (isDirect p.name || acc.any (fun q => surfaceVarFree p.name q.ty)) with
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
    ∀ (rev acc : List SurfaceParam) {p : SurfaceParam},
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
          cases hCond : (isDirect x.name || acc.any (fun q => surfaceVarFree x.name q.ty)) with
          | true =>
              simp only [↓reduceIte]
              exact selectSectionVarsRev_direct_mem isDirect rest (x :: acc) htail hd
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact selectSectionVarsRev_direct_mem isDirect rest acc htail hd

/-- Specification 2a: every section variable directly mentioned (or explicitly `include`d) is selected. -/
theorem selectSectionVars_direct_mem {vars : List SurfaceParam} {isDirect : Name → Bool} {p : SurfaceParam}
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
theorem selectSectionVars_dep_mem {vars xs ys zs : List SurfaceParam} {isDirect : Name → Bool}
    {p q : SurfaceParam}
    (hsplit : vars = xs ++ p :: ys ++ q :: zs)
    (hnodup : vars.Nodup)
    (hq : q ∈ selectSectionVars vars isDirect)
    (hfree : surfaceVarFree p.name q.ty = true) :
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
  have hany : acc2.any (fun r => surfaceVarFree p.name r.ty) = true :=
    list_any_true_of_mem hqAcc2 hfree
  change p ∈ selectSectionVarsRev isDirect (p :: xs.reverse) acc2
  simp only [selectSectionVarsRev, hany, Bool.or_true, ↓reduceIte]
  exact selectSectionVarsRev_mem_of_acc isDirect xs.reverse (p :: acc2) (List.mem_cons_self ..)

/-- Specification 3: every expanded declaration's telescope is the exact selected section variables
    followed by the declaration's own parameters, and its level parameters are the exact selected
    section universes followed by its own level parameters, with `kind`, `name`, `retTy`, `body`,
    and `structMeta?` unchanged. -/
theorem expandSectionDecl_spec {ctx : SectionCtx} {d d' : SurfaceDecl}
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
theorem expandSectionDecl_body_irrelevant (ctx : SectionCtx) (d : SurfaceDecl)
    (b1 b2 : Option SurfaceExpr) :
    ∀ {d1 : SurfaceDecl},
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

end Feijoa.Frontend.Surface

import Feijoa.Frontend.Resolve.Graph

/-!
# `V2` Ergonomic Surface AST (`Feijoa.Frontend.V2.AST`)

Factored `V2` surface abstract syntax tree (ADR-15, PoC 7 refinement):
- Groups nullary `V1` leaves into `V2Leaf`, unary pass-throughs into
  `V2UnOp`, and binary pass-throughs into `V2BinOp`, cutting validator and
  elaboration-IR boilerplate by `~2.5×` while preserving 100% of `F1`–`F5c` syntax.
- Adds ergonomic `V2` forms: parameter telescopes (`(x : A)`, `{A : U 0}`),
  non-dependent `A -> B` / `A * B`, `Path A a0 a1` / `a = b`, `@f` explicit
  override, optional lambda domain annotations, optional eliminator motives,
  `let x (: A)? := e in body`, `match scrut (return (x. C))? with ... end`,
  `by { ... }` batch tactic blocks, anonymous `_`, and named holes `?h`.

All definitions stay strictly on `Name := List Char` (zero `String`, zero `partial`).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-- Parameter binder visibility (`(x : A)` vs. `{x : A}`). -/
inductive BinderMode where
  | explicit
  | implicit
  deriving DecidableEq, Repr

/-- Nullary `V1` leaf types, universe codes, and term constructors. -/
inductive V2Leaf where
  | empty | unit | bool | nat | s1
  | u (l : SLvl)
  | cEmpty (l : SLvl) | cUnit (l : SLvl) | cBool (l : SLvl) | cNat (l : SLvl) | cS1 (l : SLvl)
  | cU (l j : SLvl)
  | tt | true | false | zero | nil | base | north | south | abort
  | natLit (k : Nat)
  | loop (r : SDim)
  deriving DecidableEq, Repr

/-- Unary pass-through `V1` type/term constructors. -/
inductive V2UnOp where
  | el | lift | list | cList | susp | cSusp | trunc | cTrunc | inTrunc | quotIn
  | inlP | inrP
  | succ | inl | inr | fst | snd
  | papp (r : SDim)
  | merid (r : SDim)
  | idIn (φ : SCof)
  deriving DecidableEq, Repr

/-- Binary pass-through `V1` type/term constructors. -/
inductive V2BinOp where
  | sum | cSum | cons | pair | ann
  | squash (r : SDim)
  deriving DecidableEq, Repr

/-- Surface `match` branch pattern across all `F1`–`F5` inductive/HIT types. -/
inductive V2Pat where
  | pTrue | pFalse
  | pZero | pSucc (k : Name)
  | pInl (a : Name) | pInr (b : Name)
  | pNil | pCons (h t : Name)
  | pBase | pLoop (i : Name)
  | pNorth | pSouth | pMerid (a i : Name)
  | pInTrunc (a : Name) | pSquash
  deriving DecidableEq, Repr

mutual
  /-- Surface batch tactic inside `by { ... }` (valid only in `theorem`/`opaque` bodies). -/
  inductive V2Tactic where
    | intro (names : List Name)
    | introDim (i : Name)
    | exact (e : V2Expr)
    | refine (e : V2Expr)
    | apply (e : V2Expr)
    | rfl
    | sym
    | trans (mid : V2Expr)
    | ap (fn : V2Expr)
    | splitGoal
    | cases (x : Name)
    | induction (x : Name)
    | rewrite (rev : Bool) (p : V2Expr)

  /-- Factored `V2` surface expression (`~33` constructors vs. `66` unfactored). -/
  inductive V2Expr where
    | leaf (k : V2Leaf)
    | unOp (op : V2UnOp) (a : V2Expr)
    | binOp (op : V2BinOp) (a b : V2Expr)
    -- Variables & `@f` implicit-suppression override (optional explicit `.{l1, ...}` levels)
    | var (name : Name) (lvls? : Option (List SLvl) := none)
    | qvar (mod : ModName) (name : Name) (lvls? : Option (List SLvl) := none)
    | noImpVar (name : Name) (lvls? : Option (List SLvl) := none)
    | noImpQVar (mod : ModName) (name : Name) (lvls? : Option (List SLvl) := none)
    -- Dependent & non-dependent type/path formers
    | pi (mode : BinderMode) (x : Name) (A B : V2Expr)
    | sigma (x : Name) (A B : V2Expr)
    | pathP (i : Name) (A a0 a1 : V2Expr)
    | cPi (x : Name) (a b : V2Expr)
    | cSigma (x : Name) (a b : V2Expr)
    | cPathP (i : Name) (a a0 a1 : V2Expr)
    | id (A a0 a1 : V2Expr)
    | cId (a a0 a1 : V2Expr)
    | quot (A : V2Expr) (x y : Name) (R : V2Expr)
    | cQuot (a : V2Expr) (x y : Name) (r : V2Expr)
    | quotEq (a0 a1 rel : V2Expr) (r : SDim)
    | quotTrunc (x y p q : V2Expr) (r s : SDim)
    | pushout (A B C f g : V2Expr)
    | cPushout (a b c f g : V2Expr)
    | glueP (f? g? : Option V2Expr) (c : V2Expr) (r : SDim)
    | arrow (A B : V2Expr)
    | prod (A B : V2Expr)
    | path (A a0 a1 : V2Expr)
    | eqPath (a0 a1 : V2Expr)
    -- Functions, applications, paths
    | lam (x : Name) (A? : Option V2Expr) (body : V2Expr)
    | app (f u : V2Expr)
    | plam (i : Name) (body : V2Expr)
    -- Cubical operations & Glue
    | split (φ : SCof) (t : V2Expr) (ψ : SCof) (u : V2Expr)
    | glue (φ : SCof) (T e B : V2Expr)
    | cGlue (φ : SCof) (t e b : V2Expr)
    | glueTm (φ : SCof) (T e t B a : V2Expr)
    | unglue (φ : SCof) (e B g : V2Expr)
    | com (i : Name) (A : V2Expr) (r r' : SDim) (φ : SCof) (j : Name) (t b : V2Expr)
    | fhcom (A : V2Expr) (r r' : SDim) (φ : SCof) (j : Name) (t b : V2Expr)
    | coe (i : Name) (A : V2Expr) (r r' : SDim) (b : V2Expr)
    | coeSusp (i : Name) (A : V2Expr) (r r' : SDim) (b : V2Expr)
    | coeTrunc (i : Name) (A : V2Expr) (r r' : SDim) (b : V2Expr)
    | coeId (i : Name) (A a0 a1 : V2Expr) (r r' : SDim) (b : V2Expr)
    | coeQuot (i : Name) (A : V2Expr) (x y : Name) (R : V2Expr) (r r' : SDim) (b : V2Expr)
    | coePushout (i : Name) (A B C f g : V2Expr) (r r' : SDim) (b : V2Expr)
    | hcom (A : V2Expr) (r r' : SDim) (φ : SCof) (j : Name) (t b : V2Expr)
    -- Core eliminators (motive optional in V2)
    | emptyRec (motive? : Option (Name × V2Expr)) (t : V2Expr)
    | boolRec (motive? : Option (Name × V2Expr)) (t u0 u1 : V2Expr)
    | natRec (motive? : Option (Name × V2Expr)) (z : V2Expr) (k r : Name) (s t : V2Expr)
    | sumRec (motive? : Option (Name × V2Expr)) (a : Name) (u : V2Expr) (b : Name) (v t : V2Expr)
    | listRec (motive? : Option (Name × V2Expr)) (z : V2Expr) (h t r : Name) (c xs : V2Expr)
    | s1Rec (motive? : Option (Name × V2Expr)) (b : V2Expr) (i : Name) (l sc : V2Expr)
    | suspRec (motive? : Option (Name × V2Expr)) (nT sT : V2Expr) (a i : Name) (m sc : V2Expr)
    | truncRec (motive? : Option (Name × V2Expr)) (a : Name) (f sq sc : V2Expr)
    | idRec (y p : Name) (C A a0 d e : V2Expr)
    | quotRec (motive? : Option (Name × V2Expr)) (a : Name) (f eq tr sc : V2Expr)
    | pushoutRec (motive? : Option (Name × V2Expr)) (a : Name) (fl : V2Expr) (b : Name) (fr : V2Expr)
        (c i : Name) (fg sc : V2Expr)
    -- Ergonomic V2 term forms
    | proj (e : V2Expr) (field : Name) -- `.field` projection on a structure expression (`M10.3`)
    | letIn (x : Name) (ty? : Option V2Expr) (e body : V2Expr)
    | matchExpr (scrut : V2Expr) (motive? : Option (Name × V2Expr)) (branches : List (V2Pat × V2Expr))
    | byTactics (tacs : List V2Tactic)
    | hole (name? : Option Name) -- `none` = `_` wildcard; `some h` = `?h` (rejected in batch check)
end

/-- Metadata for one `extends` parent of a `structure` declaration (`M10.3`). -/
structure V2StructParentMeta where
  fieldName : Name
  parentMod? : Option ModName := none
  parentName : Name
  deriving DecidableEq, Repr

/-- Deterministic structure metadata attached to the type-former declaration `def S` (`M10.3`). -/
structure V2StructMeta where
  paramCount : Nat := 0
  parents : List V2StructParentMeta
  ownFields : List Name
  deriving DecidableEq, Repr

/-- One parameter in a declaration telescope `(x : A)` or `{x : A}`. -/
structure V2Param where
  mode : BinderMode
  name : Name
  ty : V2Expr

/-- Top-level `V2` declaration. -/
structure V2Decl where
  span : Span
  kind : SDeclKind
  name : Name
  levelParams : List Name := []
  params : List V2Param
  retTy : V2Expr
  body : Option V2Expr
  structMeta? : Option V2StructMeta := none

/-- Unqualified-name visibility filter on a `V2` `import` clause (`Phase 11.4`). -/
inductive V2ImportFilter where
  /-- Plain `import Mod`: exposes all declarations of `Mod` unqualified. -/
  | all
  /-- Selective `import Mod (a, b)`: exposes only the listed names unqualified. -/
  | only (names : List Name)
  /-- Excluding `import Mod hiding (a, b)`: exposes all declarations of `Mod` except the listed names. -/
  | hiding (names : List Name)
  /-- Qualified-only `import qualified Mod`: exposes no names unqualified (only `Mod.x` / `Alias.x`). -/
  | qualified
  deriving DecidableEq, Repr

/-- Whether an import filter exposes `x` for unqualified reference. -/
def V2ImportFilter.allows (x : Name) : V2ImportFilter → Bool
  | .all => true
  | .only xs => xs.any (nameEq · x)
  | .hiding xs => !(xs.any (nameEq · x))
  | .qualified => false

/-- One parsed `V2` import declaration (`import [qualified] Mod [as Alias] [(a, b) | hiding (a, b)]`). -/
structure V2ImportSpec where
  span : Span
  mod : ModName
  alias? : Option ModName := none
  filter : V2ImportFilter := .all
  deriving DecidableEq, Repr

/-- Whether any import clause in `specs` exposes declaration `x` from module `m` unqualified. -/
def allowsImportName (specs : List V2ImportSpec) (m : ModName) (x : Name) : Bool :=
  specs.any fun s => modNameEq s.mod m && s.filter.allows x

/-- Parsed `V2` module. -/
structure V2Module where
  name : ModName
  imports : List (Span × ModName)
  importSpecs : List V2ImportSpec := []
  decls : List V2Decl

/-- Effective import specs for a `V2Module`: uses `importSpecs` when populated by the parser,
    falling back to open `.all` imports derived from `imports` for legacy/test literals. -/
def V2Module.effectiveImportSpecs (m : V2Module) : List V2ImportSpec :=
  if m.importSpecs.isEmpty then
    m.imports.map fun (sp, mod) => { span := sp, mod := mod, alias? := none, filter := .all }
  else
    m.importSpecs

/-- Declaration binder-mode, universe-level-arity, and optional structure metadata collected deterministically from parsed `V2` modules. -/
structure V2MetaEntry where
  mod : ModName
  name : Name
  modes : List BinderMode
  levelArity : Nat := 0
  structMeta? : Option V2StructMeta := none
  deriving DecidableEq, Repr

abbrev V2MetaEnv := List V2MetaEntry

def extractRetModes : V2Expr → List BinderMode
  | .pi m _ _ B => m :: extractRetModes B
  | .arrow _ B => .explicit :: extractRetModes B
  | _ => []

def declModes (d : V2Decl) : List BinderMode :=
  d.params.map (·.mode) ++ extractRetModes d.retTy

/-- Outcome of resolving an unqualified global name `x` in `V2MetaEnv` under `(curMod, specs)`. -/
inductive MetaUnqualRes where
  | inCurMod (entry : V2MetaEntry)
  | uniqueImport (entry : V2MetaEntry)
  | ambiguous
  | none
  deriving DecidableEq, Repr

private def findVisibleImportAux (specs : List V2ImportSpec) (x : Name) :
    Option V2MetaEntry → List V2MetaEntry → MetaUnqualRes
  | found?, [] =>
      match found? with
      | some e => .uniqueImport e
      | none => .none
  | found?, e :: rest =>
      if nameEq e.name x && allowsImportName specs e.mod x then
        match found? with
        | none => findVisibleImportAux specs x (some e) rest
        | some e0 =>
            if modNameEq e.mod e0.mod then findVisibleImportAux specs x (some e0) rest
            else .ambiguous
      else
        findVisibleImportAux specs x found? rest

/-- Resolve an unqualified global name `x` against `env` under `(curMod, specs)`:
    current-module declarations shadow imports; otherwise an imported declaration is visible
    iff exposed by `specs` from a unique imported module. -/
def resolveMetaUnqual (env : V2MetaEnv) (curMod : ModName) (specs : List V2ImportSpec)
    (x : Name) : MetaUnqualRes :=
  match env.find? (fun e => nameEq e.name x && modNameEq e.mod curMod) with
  | some e => .inCurMod e
  | none => findVisibleImportAux specs x none env

def lookupMetaModes (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (x : Name) : List BinderMode :=
  match env.find? (fun e => nameEq e.name x && modNameEq e.mod curMod) with
  | some e => e.modes
  | none =>
      match env.find? (fun e => nameEq e.name x && memMod e.mod impMods) with
      | some e => e.modes
      | none => []

def lookupMetaModesSpecs (env : V2MetaEnv) (curMod : ModName) (specs : List V2ImportSpec)
    (x : Name) : List BinderMode :=
  match resolveMetaUnqual env curMod specs x with
  | .inCurMod e | .uniqueImport e => e.modes
  | .ambiguous | .none => []

def lookupQualMetaModes (env : V2MetaEnv) (mod : ModName) (x : Name) : List BinderMode :=
  match env.find? (fun e => nameEq e.name x && modNameEq e.mod mod) with
  | some e => e.modes
  | none => []

def lookupMetaLvlArity (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (x : Name) : Nat :=
  match env.find? (fun e => nameEq e.name x && modNameEq e.mod curMod) with
  | some e => e.levelArity
  | none =>
      match env.find? (fun e => nameEq e.name x && memMod e.mod impMods) with
      | some e => e.levelArity
      | none => 0

def lookupMetaLvlAritySpecs (env : V2MetaEnv) (curMod : ModName) (specs : List V2ImportSpec)
    (x : Name) : Nat :=
  match resolveMetaUnqual env curMod specs x with
  | .inCurMod e | .uniqueImport e => e.levelArity
  | .ambiguous | .none => 0

def lookupQualMetaLvlArity (env : V2MetaEnv) (mod : ModName) (x : Name) : Nat :=
  match env.find? (fun e => nameEq e.name x && modNameEq e.mod mod) with
  | some e => e.levelArity
  | none => 0

/-! ### Import-Control Specification Theorems (`Phase 11.4`, `[propext]`) -/

private theorem find?_some_of_mem {α : Type} {p : α → Bool} {l : List α} {a : α}
    (hMem : a ∈ l) (hp : p a = true) : ∃ b, l.find? p = some b := by
  induction l with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.find?]
      cases hhd : p hd with
      | true => exact ⟨hd, rfl⟩
      | false =>
          cases hMem with
          | head => rw [hp] at hhd; cases hhd
          | tail _ htl => exact ih htl

private theorem find?_none_of_mem {α : Type} {p : α → Bool} {l : List α}
    (h : l.find? p = none) {a : α} (hMem : a ∈ l) : p a = false := by
  induction l with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.find?] at h
      cases hhd : p hd with
      | true => rw [hhd] at h; cases h
      | false =>
          rw [hhd] at h
          cases hMem with
          | head => exact hhd
          | tail _ htl => exact ih h htl

private theorem findVisibleImportAux_unique {specs : List V2ImportSpec} {x : Name}
    {found? : Option V2MetaEntry} {rest : List V2MetaEntry} {res : V2MetaEntry}
    (hInv : ∀ e0, found? = some e0 → e0.name = x ∧ allowsImportName specs e0.mod x = true)
    (h : findVisibleImportAux specs x found? rest = .uniqueImport res) :
    (res.name = x ∧ allowsImportName specs res.mod x = true) ∧
    (∀ e0, found? = some e0 → res = e0) ∧
    (∀ e ∈ rest, e.name = x → allowsImportName specs e.mod x = true → e.mod = res.mod) := by
  induction rest generalizing found? with
  | nil =>
      cases found? with
      | none => simp [findVisibleImportAux] at h
      | some e0 =>
          simp only [findVisibleImportAux, MetaUnqualRes.uniqueImport.injEq] at h
          rcases h with rfl
          exact ⟨hInv e0 rfl, (fun _ hEq => by cases hEq; rfl), (fun _ hm => nomatch hm)⟩
  | cons hd tl ih =>
      simp only [findVisibleImportAux] at h
      cases hMatch : (nameEq hd.name x && allowsImportName specs hd.mod x) with
      | false =>
          rw [hMatch] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hRes, hF, hTl⟩ := ih hInv h
          refine ⟨hRes, hF, fun e hm hnm hAl => ?_⟩
          cases hm with
          | head =>
              rw [nameEq_true_iff.mpr hnm, hAl] at hMatch
              cases hMatch
          | tail _ htl => exact hTl e htl hnm hAl
      | true =>
          rw [hMatch] at h; simp only [↓reduceIte] at h
          simp only [Bool.and_eq_true] at hMatch
          have hHdNm := nameEq_true_iff.mp hMatch.1
          have hHdAl := hMatch.2
          cases found? with
          | none =>
              have hInv' : ∀ e0, some hd = some e0 → e0.name = x ∧ allowsImportName specs e0.mod x = true := by
                intro e0 hEq; injection hEq with hEq; subst hEq; exact ⟨hHdNm, hHdAl⟩
              obtain ⟨hRes, hF, hTl⟩ := ih hInv' h
              have hResEq : res = hd := hF hd rfl
              refine ⟨hRes, (fun _ hEq => nomatch hEq), fun e hm hnm hAl => ?_⟩
              cases hm with
              | head => exact hResEq.symm ▸ rfl
              | tail _ htl => exact hTl e htl hnm hAl
          | some e0 =>
              dsimp only at h
              cases hMod : modNameEq hd.mod e0.mod with
              | false => rw [hMod] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  rw [hMod] at h; simp only [↓reduceIte] at h
                  obtain ⟨hRes, hF, hTl⟩ := ih hInv h
                  have hResEq : res = e0 := hF e0 rfl
                  refine ⟨hRes, hF, fun e hm hnm hAl => ?_⟩
                  cases hm with
                  | head => rw [hResEq]; exact modNameEq_true_iff.mp hMod
                  | tail _ htl => exact hTl e htl hnm hAl

/-- Current-module declarations always shadow imports under `resolveMetaUnqual`, regardless of
    import filters. -/
theorem resolveMetaUnqual_curMod_wins {env : V2MetaEnv} {curMod : ModName}
    {specs : List V2ImportSpec} {x : Name} {e : V2MetaEntry}
    (hMem : e ∈ env) (hMod : e.mod = curMod) (hNm : e.name = x) :
    ∃ e', resolveMetaUnqual env curMod specs x = .inCurMod e' := by
  unfold resolveMetaUnqual
  have hp : (fun e : V2MetaEntry => nameEq e.name x && modNameEq e.mod curMod) e = true := by
    simp only [Bool.and_eq_true, nameEq_true_iff, modNameEq_true_iff]
    exact ⟨hNm, hMod⟩
  obtain ⟨b, hb⟩ := find?_some_of_mem (p := fun e : V2MetaEntry => nameEq e.name x && modNameEq e.mod curMod) hMem hp
  exact ⟨b, by rw [hb]⟩

/-- Every `.uniqueImport e` result from `resolveMetaUnqual` is guaranteed to:
    (1) not be shadowed by any `curMod` declaration,
    (2) be explicitly exposed by `specs`, and
    (3) be unique across all modules exposing `x` under `specs`. -/
theorem resolveMetaUnqual_uniqueImport_sound {env : V2MetaEnv} {curMod : ModName}
    {specs : List V2ImportSpec} {x : Name} {e : V2MetaEntry}
    (h : resolveMetaUnqual env curMod specs x = .uniqueImport e) :
    e.name = x ∧
    allowsImportName specs e.mod x = true ∧
    (∀ e' ∈ env, e'.name = x → e'.mod ≠ curMod) ∧
    (∀ e' ∈ env, e'.name = x → allowsImportName specs e'.mod x = true → e'.mod = e.mod) := by
  unfold resolveMetaUnqual at h
  cases hFind : env.find? (fun e => nameEq e.name x && modNameEq e.mod curMod) with
  | some _ => rw [hFind] at h; cases h
  | none =>
      rw [hFind] at h
      obtain ⟨⟨hNm, hAl⟩, _, hUniq⟩ := findVisibleImportAux_unique (fun _ hEq => by cases hEq) h
      refine ⟨hNm, hAl, ?_, hUniq⟩
      intro e' hMem hNm' hModEq
      have hF := find?_none_of_mem hFind hMem
      simp only [Bool.and_eq_false_iff] at hF
      rcases hF with h1 | h2
      · rw [nameEq_true_iff.mpr hNm'] at h1; cases h1
      · rw [modNameEq_true_iff.mpr hModEq] at h2; cases h2

/-- A module imported exclusively as `qualified` (or hiding / omitting `x`, i.e.
    `allowsImportName specs m x = false`) can never satisfy `resolveMetaUnqual` as `.uniqueImport`. -/
theorem resolveMetaUnqual_blocked_never_unique {env : V2MetaEnv} {curMod m : ModName}
    {specs : List V2ImportSpec} {x : Name} {e : V2MetaEntry}
    (hBlocked : allowsImportName specs m x = false)
    (h : resolveMetaUnqual env curMod specs x = .uniqueImport e) :
    e.mod ≠ m := by
  intro hEq
  have hAl := (resolveMetaUnqual_uniqueImport_sound h).2.1
  rw [hEq, hBlocked] at hAl
  cases hAl

/-- A `qualified`-only import list never exposes any unqualified name from any module. -/
theorem allowsImportName_all_qualified {specs : List V2ImportSpec} {m : ModName} {x : Name}
    (hQual : ∀ s ∈ specs, s.filter = .qualified) :
    allowsImportName specs m x = false := by
  unfold allowsImportName
  induction specs with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff]
      have hs : s.filter = .qualified := hQual s List.mem_cons_self
      exact ⟨by simp [hs, V2ImportFilter.allows], ih (fun s' hm => hQual s' (List.mem_cons_of_mem s hm))⟩

/-- Check if a `V2Expr` uses a top-level `by { ... }` tactic block. -/
def V2Expr.isByTactics : V2Expr → Bool
  | .byTactics _ => true
  | _ => false

mutual
  /-- Check whether a `V2Tactic` contains any named hole `?h`. -/
  def V2Tactic.hasNamedHole : V2Tactic → Bool
    | .intro _ | .introDim _ | .rfl | .sym | .splitGoal | .cases _ | .induction _ => false
    | .exact e | .refine e | .apply e | .trans e | .ap e | .rewrite _ e => e.hasNamedHole

  /-- Check whether a tactic list contains a named hole `?h` in any tactic, `refine` included.
      Batch `feijoa check` accepts no `?h` (`docs/design/language.md`); `refine` turns unsolved
      `_` wildcards into subgoals. Before issue #155, a non-final `refine e` was skipped, so a
      `?h` there escaped this check: closed by later tactics, solved by unification, or, under a
      cached `V1` hint, never closed at all. -/
  def V2Tactics.hasNamedHole : List V2Tactic → Bool
    | [] => false
    | t :: ts => t.hasNamedHole || V2Tactics.hasNamedHole ts

  /-- Check whether any `match` branch body contains a named hole `?h`. -/
  def V2Branches.hasNamedHole : List (V2Pat × V2Expr) → Bool
    | [] => false
    | (_, e) :: bs => e.hasNamedHole || V2Branches.hasNamedHole bs

  /-- Check whether a `V2Expr` (including nested `by { ... }` tactics, motives,
      `let` annotations, and `match` branches) contains any named hole `?h`. -/
  def V2Expr.hasNamedHole : V2Expr → Bool
    | .leaf _ | .var _ _ | .qvar _ _ _ | .noImpVar _ _ | .noImpQVar _ _ _ => false
    | .hole (some _) => true
    | .hole none => false
    | .unOp _ a | .plam _ a | .proj a _ => a.hasNamedHole
    | .binOp _ a b | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b
    | .arrow a b | .prod a b | .eqPath a b | .app a b
    | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b =>
        a.hasNamedHole || b.hasNamedHole
    | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .path a b c
    | .glue _ a b c | .cGlue _ a b c | .unglue _ a b c
    | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c
    | .quotEq a b c _ | .coeQuot _ a _ _ b _ _ c =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole
    | .quot a _ _ b | .cQuot a _ _ b => a.hasNamedHole || b.hasNamedHole
    | .coeId _ a b c _ _ d | .quotTrunc a b c d _ _ =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole || d.hasNamedHole
    | .glueTm _ a b c d e | .idRec _ _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole || d.hasNamedHole || e.hasNamedHole
    | .glueP f? g? c _ =>
        (match f? with | none => false | some f => f.hasNamedHole) ||
        (match g? with | none => false | some g => g.hasNamedHole) ||
        c.hasNamedHole
    | .coePushout _ a b c f g _ _ d =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole ||
        f.hasNamedHole || g.hasNamedHole || d.hasNamedHole
    | .lam _ a? b => (match a? with | none => false | some a => a.hasNamedHole) || b.hasNamedHole
    | .emptyRec m? t =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) || t.hasNamedHole
    | .boolRec m? t u0 u1 =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        t.hasNamedHole || u0.hasNamedHole || u1.hasNamedHole
    | .natRec m? z _ _ s t =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        z.hasNamedHole || s.hasNamedHole || t.hasNamedHole
    | .sumRec m? _ u _ v t =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        u.hasNamedHole || v.hasNamedHole || t.hasNamedHole
    | .listRec m? z _ _ _ c xs =>
        (match m? with | none => false | some (_, m) => m.hasNamedHole) ||
        z.hasNamedHole || c.hasNamedHole || xs.hasNamedHole
    | .s1Rec m? b _ l sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        b.hasNamedHole || l.hasNamedHole || sc.hasNamedHole
    | .suspRec m? nT sT _ _ m sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        nT.hasNamedHole || sT.hasNamedHole || m.hasNamedHole || sc.hasNamedHole
    | .truncRec m? _ f sq sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        f.hasNamedHole || sq.hasNamedHole || sc.hasNamedHole
    | .quotRec m? _ f eq tr sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        f.hasNamedHole || eq.hasNamedHole || tr.hasNamedHole || sc.hasNamedHole
    | .pushoutRec m? _ fl _ fr _ _ fg sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        fl.hasNamedHole || fr.hasNamedHole || fg.hasNamedHole || sc.hasNamedHole
    | .letIn _ ty? e body =>
        (match ty? with | none => false | some ty => ty.hasNamedHole) ||
        e.hasNamedHole || body.hasNamedHole
    | .matchExpr scrut m? branches =>
        scrut.hasNamedHole ||
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        V2Branches.hasNamedHole branches
    | .byTactics tacs => V2Tactics.hasNamedHole tacs
end

/-- Check whether any parameter type, return type, or body of a `V2Decl` contains a named hole `?h`. -/
def V2Decl.hasNamedHole (d : V2Decl) : Bool :=
  d.params.any (fun p => p.ty.hasNamedHole) ||
  d.retTy.hasNamedHole ||
  (match d.body with | none => false | some b => b.hasNamedHole)

def v2PatBinds (v : Name) : V2Pat → Bool
  | .pSucc k | .pInl k | .pInr k | .pMerid k _ | .pInTrunc k => nameEq v k
  | .pCons h t => nameEq v h || nameEq v t
  | _ => false

mutual
  /-- Check whether term variable `v` occurs free in a `V2Expr` (shared by `Validate` and `Elab`). -/
  def v2VarFree (v : Name) : V2Expr → Bool
    | .var x _ | .noImpVar x _ => nameEq v x
    | .leaf _ | .qvar _ _ _ | .noImpQVar _ _ _ | .hole _ | .byTactics _ => false
    | .unOp _ a | .plam _ a | .proj a _ => v2VarFree v a
    | .binOp _ a b | .arrow a b | .prod a b | .app a b | .eqPath a b
    | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b =>
        v2VarFree v a || v2VarFree v b
    | .pi _ x a b | .sigma x a b | .cPi x a b | .cSigma x a b =>
        v2VarFree v a || (!nameEq v x && v2VarFree v b)
    | .quot a x y r | .cQuot a x y r =>
        v2VarFree v a || (!nameEq v x && !nameEq v y && v2VarFree v r)
    | .lam x A? b => v2OptVarFree v A? || ((nameEq x wildcardName || !nameEq v x) && v2VarFree v b)
    | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .path a b c
    | .quotEq a b c _
    | .glue _ a b c | .cGlue _ a b c
    | .unglue _ a b c | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c =>
        v2VarFree v a || v2VarFree v b || v2VarFree v c
    | .coeId _ a b c _ _ d | .quotTrunc a b c d _ _ =>
        v2VarFree v a || v2VarFree v b || v2VarFree v c || v2VarFree v d
    | .coeQuot _ A x y R _ _ b =>
        v2VarFree v A || (!nameEq v x && !nameEq v y && v2VarFree v R) || v2VarFree v b
    | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
        v2VarFree v a || v2VarFree v b || v2VarFree v c || v2VarFree v d || v2VarFree v e
    | .glueP f? g? c _ =>
        v2OptVarFree v f? || v2OptVarFree v g? || v2VarFree v c
    | .coePushout _ a b c f g _ _ d =>
        v2VarFree v a || v2VarFree v b || v2VarFree v c ||
        v2VarFree v f || v2VarFree v g || v2VarFree v d
    | .emptyRec m? t => v2MotiveVarFree v m? || v2VarFree v t
    | .boolRec m? t u0 u1 => v2MotiveVarFree v m? || v2VarFree v t || v2VarFree v u0 || v2VarFree v u1
    | .natRec m? z k r s t =>
        v2MotiveVarFree v m? || v2VarFree v z || (!nameEq v k && !nameEq v r && v2VarFree v s) || v2VarFree v t
    | .sumRec m? a u b w t =>
        v2MotiveVarFree v m? || (!nameEq v a && v2VarFree v u) || (!nameEq v b && v2VarFree v w) || v2VarFree v t
    | .listRec m? z h t r c xs =>
        v2MotiveVarFree v m? || v2VarFree v z ||
        (!nameEq v h && !nameEq v t && !nameEq v r && v2VarFree v c) || v2VarFree v xs
    | .s1Rec m? b _ l sc => v2MotiveVarFree v m? || v2VarFree v b || v2VarFree v l || v2VarFree v sc
    | .suspRec m? nT sT a _ m sc =>
        v2MotiveVarFree v m? || v2VarFree v nT || v2VarFree v sT ||
        (!nameEq v a && v2VarFree v m) || v2VarFree v sc
    | .truncRec m? a f sq sc =>
        v2MotiveVarFree v m? || (!nameEq v a && v2VarFree v f) || v2VarFree v sq || v2VarFree v sc
    | .idRec y p C A a0 dT e =>
        (!nameEq v y && !nameEq v p && v2VarFree v C) ||
        v2VarFree v A || v2VarFree v a0 || v2VarFree v dT || v2VarFree v e
    | .quotRec m? a f eq tr sc =>
        v2MotiveVarFree v m? || (!nameEq v a && v2VarFree v f) ||
        v2VarFree v eq || v2VarFree v tr || v2VarFree v sc
    | .pushoutRec m? a fl b fr c _ fg sc =>
        v2MotiveVarFree v m? || (!nameEq v a && v2VarFree v fl) ||
        (!nameEq v b && v2VarFree v fr) || (!nameEq v c && v2VarFree v fg) || v2VarFree v sc
    | .letIn x ty? e body => v2OptVarFree v ty? || v2VarFree v e || (!nameEq v x && v2VarFree v body)
    | .matchExpr sc m? brs => v2VarFree v sc || v2MotiveVarFree v m? || v2BranchesVarFree v brs

  def v2OptVarFree (v : Name) : Option V2Expr → Bool
    | none => false
    | some e => v2VarFree v e

  def v2MotiveVarFree (v : Name) : Option (Name × V2Expr) → Bool
    | none => false
    | some (x, C) => !nameEq v x && v2VarFree v C

  def v2BranchesVarFree (v : Name) : List (V2Pat × V2Expr) → Bool
    | [] => false
    | (p, b) :: rest => (!v2PatBinds v p && v2VarFree v b) || v2BranchesVarFree v rest
end

/-- Check whether dimension variable names `x` (`V2`) and `x'` (`V1`) refer to the same binder
    under innermost-first `forall`-binder pairs `ren`, respecting `lookupLocal`'s wildcard rule. -/
def dimNameAlphaEq : List (Name × Name) → Name → Name → Bool
  | [], x, x' => nameEq x x'
  | (b, b') :: rest, x, x' =>
      let hit2 := !nameEq x wildcardName && nameEq x b
      let hit1 := !nameEq x' wildcardName && nameEq x' b'
      if hit2 && hit1 then true
      else if hit2 || hit1 then false
      else dimNameAlphaEq rest x x'

/-- α-equivalence of surface dimensions under `forall`-binder pairs `ren`. -/
def sdimAlphaEq (ren : List (Name × Name)) : SDim → SDim → Bool
  | .zero, .zero => true
  | .one, .one => true
  | .var x, .var x' => dimNameAlphaEq ren x x'
  | _, _ => false

/-- α-equivalence of surface cofibrations up to capture-avoiding `forall`-binder renaming
    (shared by `Validate` and `ElabIR`, Issues #20 & #29(3b)). -/
def scofAlphaEq (ren : List (Name × Name)) : SCof → SCof → Bool
  | .eq r s, .eq r' s' => sdimAlphaEq ren r r' && sdimAlphaEq ren s s'
  | .or a b, .or a' b' => scofAlphaEq ren a a' && scofAlphaEq ren b b'
  | .and a b, .and a' b' => scofAlphaEq ren a a' && scofAlphaEq ren b b'
  | .all i a, .all i' a' => scofAlphaEq ((i, i') :: ren) a a'
  | _, _ => false

/-! ### Total Structural Equality & Span-Insensitive Comparison (Issue #137) -/

-- Curried 1-level outer-dispatch structural equality on `V2Tactic` and `V2Expr`
-- (compiles via structural `brecOn` with zero `partial` and zero `WellFounded.fix`).
mutual
  def V2Tactic.beq : V2Tactic → V2Tactic → Bool
    | .intro xs1 => fun | .intro xs2 => xs1 == xs2 | _ => false
    | .introDim i1 => fun | .introDim i2 => nameEq i1 i2 | _ => false
    | .exact e1 => fun | .exact e2 => V2Expr.beq e1 e2 | _ => false
    | .refine e1 => fun | .refine e2 => V2Expr.beq e1 e2 | _ => false
    | .apply e1 => fun | .apply e2 => V2Expr.beq e1 e2 | _ => false
    | .rfl => fun | .rfl => true | _ => false
    | .sym => fun | .sym => true | _ => false
    | .trans m1 => fun | .trans m2 => V2Expr.beq m1 m2 | _ => false
    | .ap f1 => fun | .ap f2 => V2Expr.beq f1 f2 | _ => false
    | .splitGoal => fun | .splitGoal => true | _ => false
    | .cases x1 => fun | .cases x2 => nameEq x1 x2 | _ => false
    | .induction x1 => fun | .induction x2 => nameEq x1 x2 | _ => false
    | .rewrite r1 p1 => fun | .rewrite r2 p2 => r1 == r2 && V2Expr.beq p1 p2 | _ => false

  def V2Tactics.beq : List V2Tactic → List V2Tactic → Bool
    | [] => fun | [] => true | _ => false
    | t1 :: ts1 => fun | t2 :: ts2 => V2Tactic.beq t1 t2 && V2Tactics.beq ts1 ts2 | _ => false

  def V2Branches.beq : List (V2Pat × V2Expr) → List (V2Pat × V2Expr) → Bool
    | [] => fun | [] => true | _ => false
    | (p1, b1) :: br1 => fun
        | (p2, b2) :: br2 => p1 == p2 && V2Expr.beq b1 b2 && V2Branches.beq br1 br2
        | _ => false

  def V2Expr.beq : V2Expr → V2Expr → Bool
    | .leaf k1 => fun | .leaf k2 => k1 == k2 | _ => false
    | .unOp op1 a1 => fun | .unOp op2 a2 => op1 == op2 && V2Expr.beq a1 a2 | _ => false
    | .binOp op1 a1 b1 => fun
        | .binOp op2 a2 b2 => op1 == op2 && V2Expr.beq a1 a2 && V2Expr.beq b1 b2
        | _ => false
    | .var x1 l1 => fun | .var x2 l2 => nameEq x1 x2 && l1 == l2 | _ => false
    | .qvar m1 x1 l1 => fun
        | .qvar m2 x2 l2 => modNameEq m1 m2 && nameEq x1 x2 && l1 == l2
        | _ => false
    | .noImpVar x1 l1 => fun | .noImpVar x2 l2 => nameEq x1 x2 && l1 == l2 | _ => false
    | .noImpQVar m1 x1 l1 => fun
        | .noImpQVar m2 x2 l2 => modNameEq m1 m2 && nameEq x1 x2 && l1 == l2
        | _ => false
    | .pi m1 x1 a1 b1 => fun
        | .pi m2 x2 a2 b2 => m1 == m2 && nameEq x1 x2 && V2Expr.beq a1 a2 && V2Expr.beq b1 b2
        | _ => false
    | .sigma x1 a1 b1 => fun
        | .sigma x2 a2 b2 => nameEq x1 x2 && V2Expr.beq a1 a2 && V2Expr.beq b1 b2
        | _ => false
    | .pathP i1 a1 b1 c1 => fun
        | .pathP i2 a2 b2 c2 =>
            nameEq i1 i2 && V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2
        | _ => false
    | .cPi x1 a1 b1 => fun
        | .cPi x2 a2 b2 => nameEq x1 x2 && V2Expr.beq a1 a2 && V2Expr.beq b1 b2
        | _ => false
    | .cSigma x1 a1 b1 => fun
        | .cSigma x2 a2 b2 => nameEq x1 x2 && V2Expr.beq a1 a2 && V2Expr.beq b1 b2
        | _ => false
    | .cPathP i1 a1 b1 c1 => fun
        | .cPathP i2 a2 b2 c2 =>
            nameEq i1 i2 && V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2
        | _ => false
    | .id a1 b1 c1 => fun
        | .id a2 b2 c2 => V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2
        | _ => false
    | .cId a1 b1 c1 => fun
        | .cId a2 b2 c2 => V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2
        | _ => false
    | .quot a1 x1 y1 r1 => fun
        | .quot a2 x2 y2 r2 =>
            V2Expr.beq a1 a2 && nameEq x1 x2 && nameEq y1 y2 && V2Expr.beq r1 r2
        | _ => false
    | .cQuot a1 x1 y1 r1 => fun
        | .cQuot a2 x2 y2 r2 =>
            V2Expr.beq a1 a2 && nameEq x1 x2 && nameEq y1 y2 && V2Expr.beq r1 r2
        | _ => false
    | .quotEq a1 b1 c1 r1 => fun
        | .quotEq a2 b2 c2 r2 =>
            V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2 && r1 == r2
        | _ => false
    | .quotTrunc a1 b1 c1 d1 r1 s1 => fun
        | .quotTrunc a2 b2 c2 d2 r2 s2 =>
            V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2 &&
            V2Expr.beq d1 d2 && r1 == r2 && s1 == s2
        | _ => false
    | .pushout a1 b1 c1 f1 g1 => fun
        | .pushout a2 b2 c2 f2 g2 =>
            V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2 &&
            V2Expr.beq f1 f2 && V2Expr.beq g1 g2
        | _ => false
    | .cPushout a1 b1 c1 f1 g1 => fun
        | .cPushout a2 b2 c2 f2 g2 =>
            V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2 &&
            V2Expr.beq f1 f2 && V2Expr.beq g1 g2
        | _ => false
    | .glueP f1 g1 c1 r1 => fun
        | .glueP f2 g2 c2 r2 =>
            (match f1, f2 with | none, none => true | some x, some y => V2Expr.beq x y | _, _ => false) &&
            (match g1, g2 with | none, none => true | some x, some y => V2Expr.beq x y | _, _ => false) &&
            V2Expr.beq c1 c2 && r1 == r2
        | _ => false
    | .arrow a1 b1 => fun | .arrow a2 b2 => V2Expr.beq a1 a2 && V2Expr.beq b1 b2 | _ => false
    | .prod a1 b1 => fun | .prod a2 b2 => V2Expr.beq a1 a2 && V2Expr.beq b1 b2 | _ => false
    | .path a1 b1 c1 => fun
        | .path a2 b2 c2 => V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2
        | _ => false
    | .eqPath a1 b1 => fun | .eqPath a2 b2 => V2Expr.beq a1 a2 && V2Expr.beq b1 b2 | _ => false
    | .lam x1 a1 b1 => fun
        | .lam x2 a2 b2 =>
            nameEq x1 x2 &&
            (match a1, a2 with | none, none => true | some x, some y => V2Expr.beq x y | _, _ => false) &&
            V2Expr.beq b1 b2
        | _ => false
    | .app f1 u1 => fun | .app f2 u2 => V2Expr.beq f1 f2 && V2Expr.beq u1 u2 | _ => false
    | .plam i1 b1 => fun | .plam i2 b2 => nameEq i1 i2 && V2Expr.beq b1 b2 | _ => false
    | .split φ1 t1 ψ1 u1 => fun
        | .split φ2 t2 ψ2 u2 => φ1 == φ2 && V2Expr.beq t1 t2 && ψ1 == ψ2 && V2Expr.beq u1 u2
        | _ => false
    | .glue φ1 t1 e1 b1 => fun
        | .glue φ2 t2 e2' b2 =>
            φ1 == φ2 && V2Expr.beq t1 t2 && V2Expr.beq e1 e2' && V2Expr.beq b1 b2
        | _ => false
    | .cGlue φ1 t1 e1 b1 => fun
        | .cGlue φ2 t2 e2' b2 =>
            φ1 == φ2 && V2Expr.beq t1 t2 && V2Expr.beq e1 e2' && V2Expr.beq b1 b2
        | _ => false
    | .glueTm φ1 t1 e1 u1 b1 a1 => fun
        | .glueTm φ2 t2 e2' u2 b2 a2 =>
            φ1 == φ2 && V2Expr.beq t1 t2 && V2Expr.beq e1 e2' &&
            V2Expr.beq u1 u2 && V2Expr.beq b1 b2 && V2Expr.beq a1 a2
        | _ => false
    | .unglue φ1 e1 b1 g1 => fun
        | .unglue φ2 e2' b2 g2 =>
            φ1 == φ2 && V2Expr.beq e1 e2' && V2Expr.beq b1 b2 && V2Expr.beq g1 g2
        | _ => false
    | .com i1 a1 r1 r1' φ1 j1 t1 b1 => fun
        | .com i2 a2 r2 r2' φ2 j2 t2 b2 =>
            nameEq i1 i2 && V2Expr.beq a1 a2 && r1 == r2 && r1' == r2' &&
            φ1 == φ2 && nameEq j1 j2 && V2Expr.beq t1 t2 && V2Expr.beq b1 b2
        | _ => false
    | .fhcom a1 r1 r1' φ1 j1 t1 b1 => fun
        | .fhcom a2 r2 r2' φ2 j2 t2 b2 =>
            V2Expr.beq a1 a2 && r1 == r2 && r1' == r2' && φ1 == φ2 &&
            nameEq j1 j2 && V2Expr.beq t1 t2 && V2Expr.beq b1 b2
        | _ => false
    | .coe i1 a1 r1 r1' b1 => fun
        | .coe i2 a2 r2 r2' b2 =>
            nameEq i1 i2 && V2Expr.beq a1 a2 && r1 == r2 && r1' == r2' && V2Expr.beq b1 b2
        | _ => false
    | .coeSusp i1 a1 r1 r1' b1 => fun
        | .coeSusp i2 a2 r2 r2' b2 =>
            nameEq i1 i2 && V2Expr.beq a1 a2 && r1 == r2 && r1' == r2' && V2Expr.beq b1 b2
        | _ => false
    | .coeTrunc i1 a1 r1 r1' b1 => fun
        | .coeTrunc i2 a2 r2 r2' b2 =>
            nameEq i1 i2 && V2Expr.beq a1 a2 && r1 == r2 && r1' == r2' && V2Expr.beq b1 b2
        | _ => false
    | .coeId i1 a1 b1 c1 r1 r1' d1 => fun
        | .coeId i2 a2 b2 c2 r2 r2' d2 =>
            nameEq i1 i2 && V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2 &&
            r1 == r2 && r1' == r2' && V2Expr.beq d1 d2
        | _ => false
    | .coeQuot i1 a1 x1 y1 r1 s1 s1' b1 => fun
        | .coeQuot i2 a2 x2 y2 r2 s2 s2' b2 =>
            nameEq i1 i2 && V2Expr.beq a1 a2 && nameEq x1 x2 && nameEq y1 y2 &&
            V2Expr.beq r1 r2 && s1 == s2 && s1' == s2' && V2Expr.beq b1 b2
        | _ => false
    | .coePushout i1 a1 b1 c1 f1 g1 r1 r1' d1 => fun
        | .coePushout i2 a2 b2 c2 f2 g2 r2 r2' d2 =>
            nameEq i1 i2 && V2Expr.beq a1 a2 && V2Expr.beq b1 b2 && V2Expr.beq c1 c2 &&
            V2Expr.beq f1 f2 && V2Expr.beq g1 g2 && r1 == r2 && r1' == r2' && V2Expr.beq d1 d2
        | _ => false
    | .hcom a1 r1 r1' φ1 j1 t1 b1 => fun
        | .hcom a2 r2 r2' φ2 j2 t2 b2 =>
            V2Expr.beq a1 a2 && r1 == r2 && r1' == r2' && φ1 == φ2 &&
            nameEq j1 j2 && V2Expr.beq t1 t2 && V2Expr.beq b1 b2
        | _ => false
    | .emptyRec m1 t1 => fun
        | .emptyRec m2 t2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) && V2Expr.beq t1 t2
        | _ => false
    | .boolRec m1 t1 u1 v1 => fun
        | .boolRec m2 t2 u2 v2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) &&
            V2Expr.beq t1 t2 && V2Expr.beq u1 u2 && V2Expr.beq v1 v2
        | _ => false
    | .natRec m1 z1 k1 r1 s1 t1 => fun
        | .natRec m2 z2 k2 r2 s2 t2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) &&
            V2Expr.beq z1 z2 && nameEq k1 k2 && nameEq r1 r2 &&
            V2Expr.beq s1 s2 && V2Expr.beq t1 t2
        | _ => false
    | .sumRec m1 a1 u1 b1 v1 t1 => fun
        | .sumRec m2 a2 u2 b2 v2 t2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) &&
            nameEq a1 a2 && V2Expr.beq u1 u2 && nameEq b1 b2 &&
            V2Expr.beq v1 v2 && V2Expr.beq t1 t2
        | _ => false
    | .listRec m1 z1 h1 t1 r1 c1 xs1 => fun
        | .listRec m2 z2 h2 t2 r2 c2 xs2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) &&
            V2Expr.beq z1 z2 && nameEq h1 h2 && nameEq t1 t2 && nameEq r1 r2 &&
            V2Expr.beq c1 c2 && V2Expr.beq xs1 xs2
        | _ => false
    | .s1Rec m1 b1 i1 l1 sc1 => fun
        | .s1Rec m2 b2 i2 l2 sc2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) &&
            V2Expr.beq b1 b2 && nameEq i1 i2 && V2Expr.beq l1 l2 && V2Expr.beq sc1 sc2
        | _ => false
    | .suspRec m1 n1 s1 a1 i1 m1' sc1 => fun
        | .suspRec m2 n2 s2 a2 i2 m2' sc2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) &&
            V2Expr.beq n1 n2 && V2Expr.beq s1 s2 && nameEq a1 a2 && nameEq i1 i2 &&
            V2Expr.beq m1' m2' && V2Expr.beq sc1 sc2
        | _ => false
    | .truncRec m1 a1 f1 sq1 sc1 => fun
        | .truncRec m2 a2 f2 sq2 sc2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) &&
            nameEq a1 a2 && V2Expr.beq f1 f2 && V2Expr.beq sq1 sq2 && V2Expr.beq sc1 sc2
        | _ => false
    | .idRec y1 p1 c1 a1 a01 d1 e1 => fun
        | .idRec y2 p2 c2 a2 a02 d2 e2' =>
            nameEq y1 y2 && nameEq p1 p2 && V2Expr.beq c1 c2 && V2Expr.beq a1 a2 &&
            V2Expr.beq a01 a02 && V2Expr.beq d1 d2 && V2Expr.beq e1 e2'
        | _ => false
    | .quotRec m1 a1 f1 eq1 tr1 sc1 => fun
        | .quotRec m2 a2 f2 eq2 tr2 sc2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) &&
            nameEq a1 a2 && V2Expr.beq f1 f2 && V2Expr.beq eq1 eq2 &&
            V2Expr.beq tr1 tr2 && V2Expr.beq sc1 sc2
        | _ => false
    | .pushoutRec m1 a1 fl1 b1 fr1 c1 i1 fg1 sc1 => fun
        | .pushoutRec m2 a2 fl2 b2 fr2 c2 i2 fg2 sc2 =>
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) &&
            nameEq a1 a2 && V2Expr.beq fl1 fl2 && nameEq b1 b2 && V2Expr.beq fr1 fr2 &&
            nameEq c1 c2 && nameEq i1 i2 && V2Expr.beq fg1 fg2 && V2Expr.beq sc1 sc2
        | _ => false
    | .proj a1 f1 => fun | .proj a2 f2 => V2Expr.beq a1 a2 && nameEq f1 f2 | _ => false
    | .letIn x1 ty1 e1 b1 => fun
        | .letIn x2 ty2 e2' b2 =>
            nameEq x1 x2 &&
            (match ty1, ty2 with | none, none => true | some x, some y => V2Expr.beq x y | _, _ => false) &&
            V2Expr.beq e1 e2' && V2Expr.beq b1 b2
        | _ => false
    | .matchExpr sc1 m1 br1 => fun
        | .matchExpr sc2 m2 br2 =>
            V2Expr.beq sc1 sc2 &&
            (match m1, m2 with
             | none, none => true
             | some (x1, c1), some (x2, c2) => nameEq x1 x2 && V2Expr.beq c1 c2
             | _, _ => false) && V2Branches.beq br1 br2
        | _ => false
    | .byTactics ts1 => fun | .byTactics ts2 => V2Tactics.beq ts1 ts2 | _ => false
    | .hole h1 => fun | .hole h2 => h1 == h2 | _ => false
end

instance : BEq V2Tactic := ⟨V2Tactic.beq⟩
instance : BEq V2Expr := ⟨V2Expr.beq⟩

def V2Param.beq (p1 p2 : V2Param) : Bool :=
  p1.mode == p2.mode && nameEq p1.name p2.name && V2Expr.beq p1.ty p2.ty

def V2Params.beq : List V2Param → List V2Param → Bool
  | [], [] => true
  | p1 :: ps1, p2 :: ps2 => V2Param.beq p1 p2 && V2Params.beq ps1 ps2
  | _, _ => false

/-- Canonical span-erased copy of a `V2Decl`. -/
def V2Decl.eraseSpan (d : V2Decl) : V2Decl :=
  { d with span := ⟨0, 0⟩ }

/-- Total span-insensitive structural equality on `V2Decl` (used by LSP declaration-prefix reuse). -/
def V2Decl.beqNoSpan (d1 d2 : V2Decl) : Bool :=
  d1.kind == d2.kind &&
  nameEq d1.name d2.name &&
  d1.levelParams == d2.levelParams &&
  V2Params.beq d1.params d2.params &&
  V2Expr.beq d1.retTy d2.retTy &&
  (match d1.body, d2.body with
   | none, none => true
   | some b1, some b2 => V2Expr.beq b1 b2
   | _, _ => false) &&
  d1.structMeta? == d2.structMeta?

/-- Canonical span-erased copy of a `V2ImportSpec`. -/
def V2ImportSpec.eraseSpan (s : V2ImportSpec) : V2ImportSpec :=
  { s with span := ⟨0, 0⟩ }

/-- Span-insensitive structural equality on `V2ImportSpec`. -/
def V2ImportSpec.beqNoSpan (s1 s2 : V2ImportSpec) : Bool :=
  modNameEq s1.mod s2.mod && s1.alias? == s2.alias? && s1.filter == s2.filter

/-- Span-insensitive structural equality on `List V2ImportSpec`. -/
def V2ImportSpecs.beqNoSpan : List V2ImportSpec → List V2ImportSpec → Bool
  | [], [] => true
  | s1 :: ss1, s2 :: ss2 => V2ImportSpec.beqNoSpan s1 s2 && V2ImportSpecs.beqNoSpan ss1 ss2
  | _, _ => false

end Feijoa.Frontend.V2

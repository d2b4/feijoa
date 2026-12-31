import Feijoa.Frontend.Surface.Validate.Check

/-!
# Comparing declarations and modules with core (`Feijoa.Frontend.Surface.Validate.Decls`)

`checkSurfaceModsMatches` compares the author's modules with their core, one declaration at a time, and
`SurfaceModsMatch` says what it means for them to agree. A statement, and the body of a transparent
`def`, must agree by the rules of `Validate/Numbered.lean`. The body of an `opaque def` or a `theorem` is
only required to be there: the kernel checks it, and nothing that uses the declaration can see it.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax Feijoa.Kernel Feijoa.Frontend

/-- The declaration's type: a `Pi` over its parameters. -/
def SurfaceDecl.fullTy (d : SurfaceDecl) : SurfaceExpr :=
  d.params.foldr (fun p B => .pi p.mode p.name p.ty B) d.retTy

/-- What the declaration `d` can see. The import specs go in without their spans, so that an edit that
    only moves an import changes no result (`checkSurfaceDeclMatches_congr`); a name's meaning does not
    depend on them (`resolveVisibleUnqual_eraseSpan`). -/
def SurfaceDecl.globals (d : SurfaceDecl) (env : SurfaceMetaEnv) (curMod : ModName)
    (impSpecs : List SurfaceImportSpec) : Numbered.Globals :=
  ⟨d.name, d.levelParams, curMod, impSpecs.map SurfaceImportSpec.eraseSpan, env⟩

/-- Why a declaration or a module does not agree with its core. -/
inductive SurfaceValErr where
  | stmtMismatch (mod : ModName) (decl : Name) (span : Span)
  | bodyMismatch (mod : ModName) (decl : Name) (span : Span)
  | tacticInTransparentDef (mod : ModName) (decl : Name) (span : Span)
  /-- The declaration contains a named hole `?h` (`SurfaceDecl.hasNamedHole`), which batch checking
      never accepts (issue #155). -/
  | namedHole (mod : ModName) (decl : Name) (span : Span)
  | moduleHeaderMismatch (mod : ModName)
  | declCountMismatch (mod : ModName)
  | moduleCountMismatch
  deriving DecidableEq, Repr

/-! ## What agreement means -/

def SurfaceDeclMatches (env : SurfaceMetaEnv) (curMod : ModName) (impSpecs : List SurfaceImportSpec)
    (d2 : SurfaceDecl) (d1 : CoreDecl) : Prop :=
  let G := d2.globals env curMod impSpecs
  d2.kind = d1.kind ∧ d2.name = d1.name ∧ d2.levelParams = d1.levelParams ∧
  d2.hasNamedHole = false ∧
  Numbered.Matches G {} d2.fullTy d1.ty ∧
  match d2.kind with
  | .axiomDecl => d2.body = none ∧ d1.body = none
  | .defDecl =>
      ∃ b2 b1, d2.body = some b2 ∧ d1.body = some b1 ∧
        b2.isByTactics = false ∧ Numbered.Body G { c := {}, left := d2.params } b2 b1
  | .opaqueDecl | .theoremDecl =>
      ∃ _b2 _b1, d2.body = some _b2 ∧ d1.body = some _b1

inductive SurfaceDeclsMatch (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    SurfaceMetaEnv → List SurfaceDecl → List CoreDecl → SurfaceMetaEnv → Prop where
  | nil {env} : SurfaceDeclsMatch curMod impSpecs env [] [] env
  | cons {env env' d2 d1 ds2 ds1} :
      SurfaceDeclMatches env curMod impSpecs d2 d1 →
      SurfaceDeclsMatch curMod impSpecs
        ({ mod := curMod, name := d2.name, modes := declModes d2,
           levelArity := d2.levelParams.length,
           structMeta? := d2.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs), isInstance := d2.isInstance } :: env)
        ds2 ds1 env' →
      SurfaceDeclsMatch curMod impSpecs env (d2 :: ds2) (d1 :: ds1) env'

def SurfaceModMatches (env : SurfaceMetaEnv) (m2 : SurfaceModule) (m1 : CoreModule) (env' : SurfaceMetaEnv) : Prop :=
  m2.name = m1.name ∧ m2.imports = m1.imports ∧
  SurfaceDeclsMatch m2.name m2.effectiveImportSpecs env m2.decls m1.decls env'

inductive SurfaceModsMatch : SurfaceMetaEnv → List SurfaceModule → List CoreModule → SurfaceMetaEnv → Prop where
  | nil {env} : SurfaceModsMatch env [] [] env
  | cons {env env1 env2 m2 m1 ms2 ms1} :
      SurfaceModMatches env m2 m1 env1 →
      SurfaceModsMatch env1 ms2 ms1 env2 →
      SurfaceModsMatch env (m2 :: ms2) (m1 :: ms1) env2

/-! ## The check -/

def checkSurfaceDeclMatches (env : SurfaceMetaEnv) (curMod : ModName) (impSpecs : List SurfaceImportSpec)
    (d2 : SurfaceDecl) (d1 : CoreDecl) : Except SurfaceValErr Unit :=
  let G := d2.globals env curMod impSpecs
  if !(d2.kind == d1.kind && nameEq d2.name d1.name && decide (d2.levelParams = d1.levelParams) &&
      Numbered.check G {} d2.fullTy d1.ty) then
    .error (.stmtMismatch curMod d2.name d2.span)
  else if d2.hasNamedHole then
    .error (.namedHole curMod d2.name d2.span)
  else
    match d2.kind, d2.body, d1.body with
    | .axiomDecl, none, none => .ok ()
    | .defDecl, some b2, some b1 =>
        if b2.isByTactics then .error (.tacticInTransparentDef curMod d2.name d2.span)
        else if Numbered.checkBody G { c := {}, left := d2.params } b2 b1 then .ok ()
        else .error (.bodyMismatch curMod d2.name d2.span)
    | .opaqueDecl, some _, some _ | .theoremDecl, some _, some _ => .ok ()
    | _, _, _ => .error (.bodyMismatch curMod d2.name d2.span)

def checkSurfaceDeclsMatches (curMod : ModName) (impSpecs : List SurfaceImportSpec) :
    SurfaceMetaEnv → List SurfaceDecl → List CoreDecl → Except SurfaceValErr SurfaceMetaEnv
  | env, [], [] => .ok env
  | env, d2 :: ds2, d1 :: ds1 => do
      checkSurfaceDeclMatches env curMod impSpecs d2 d1
      checkSurfaceDeclsMatches curMod impSpecs
        ({ mod := curMod, name := d2.name, modes := declModes d2,
           levelArity := d2.levelParams.length,
           structMeta? := d2.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs), isInstance := d2.isInstance } :: env) ds2 ds1
  | _, _, _ => .error (.declCountMismatch curMod)

def checkSurfaceModMatches (env : SurfaceMetaEnv) (m2 : SurfaceModule) (m1 : CoreModule) :
    Except SurfaceValErr SurfaceMetaEnv :=
  if !(modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) then
    .error (.moduleHeaderMismatch m2.name)
  else
    checkSurfaceDeclsMatches m2.name m2.effectiveImportSpecs env m2.decls m1.decls

def checkSurfaceModsMatches :
    SurfaceMetaEnv → List SurfaceModule → List CoreModule → Except SurfaceValErr SurfaceMetaEnv
  | env, [], [] => .ok env
  | env, m2 :: ms2, m1 :: ms1 => do
      let env1 ← checkSurfaceModMatches env m2 m1
      checkSurfaceModsMatches env1 ms2 ms1
  | _, _, _ => .error .moduleCountMismatch

/-! ## The check is sound -/

theorem checkSurfaceDeclMatches_sound {env curMod impSpecs d2 d1}
    (h : checkSurfaceDeclMatches env curMod impSpecs d2 d1 = .ok ()) :
    SurfaceDeclMatches env curMod impSpecs d2 d1 := by
  unfold checkSurfaceDeclMatches at h; dsimp only at h
  split at h
  · cases h
  rename_i hHdr
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdr
  obtain ⟨⟨⟨hk, hn⟩, hl⟩, hty⟩ := hHdr
  split at h
  · cases h
  rename_i hHole
  refine ⟨hk, nameEq_true_iff.mp hn, hl, Bool.not_eq_true _ ▸ hHole, Numbered.check_iff.mp hty, ?_⟩
  split at h
  · rename_i h1 h2 h3; rw [h1]; exact ⟨h2, h3⟩
  · rename_i b2 b1 h1 h2 h3
    rw [h1]
    split at h
    · cases h
    rename_i ht
    split at h
    · rename_i hb; exact ⟨b2, b1, h2, h3, Bool.not_eq_true _ ▸ ht, Numbered.checkBody_iff.mp hb⟩
    · cases h
  · rename_i h1 h2 h3; rw [h1]; exact ⟨_, _, h2, h3⟩
  · rename_i h1 h2 h3; rw [h1]; exact ⟨_, _, h2, h3⟩
  · cases h

theorem checkSurfaceDeclsMatches_sound {curMod impSpecs} :
    ∀ {env env' ds2 ds1}, checkSurfaceDeclsMatches curMod impSpecs env ds2 ds1 = .ok env' →
      SurfaceDeclsMatch curMod impSpecs env ds2 ds1 env'
  | _, _, [], [], h => by simp only [checkSurfaceDeclsMatches, Except.ok.injEq] at h; subst h; exact .nil
  | _, _, d2 :: ds2, d1 :: ds1, h => by
      simp only [checkSurfaceDeclsMatches] at h
      obtain ⟨u, hu, hrest⟩ := except_bind_ok h; cases u
      exact .cons (checkSurfaceDeclMatches_sound hu) (checkSurfaceDeclsMatches_sound hrest)
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp only [checkSurfaceDeclsMatches] at h; cases h

theorem checkSurfaceModMatches_sound {env env' m2 m1}
    (h : checkSurfaceModMatches env m2 m1 = .ok env') : SurfaceModMatches env m2 m1 env' := by
  unfold checkSurfaceModMatches at h
  cases hHdr : (modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) with
  | false => rw [hHdr] at h; cases h
  | true =>
      rw [hHdr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdr
      exact ⟨modNameEq_true_iff.mp hHdr.1, hHdr.2, checkSurfaceDeclsMatches_sound h⟩

theorem checkSurfaceModsMatches_sound :
    ∀ {env env' ms2 ms1}, checkSurfaceModsMatches env ms2 ms1 = .ok env' →
      SurfaceModsMatch env ms2 ms1 env'
  | _, _, [], [], h => by simp only [checkSurfaceModsMatches, Except.ok.injEq] at h; subst h; exact .nil
  | _, _, m2 :: ms2, m1 :: ms1, h => by
      simp only [checkSurfaceModsMatches] at h
      obtain ⟨env1, h1, h2⟩ := except_bind_ok h
      exact .cons (checkSurfaceModMatches_sound h1) (checkSurfaceModsMatches_sound h2)
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp only [checkSurfaceModsMatches] at h; cases h

/-! ## The check is complete

A module that agrees with its core is never refused. No bound on the depth of the comparison is left that
could refuse it. -/

theorem checkSurfaceDeclMatches_complete {env curMod impSpecs d2 d1}
    (h : SurfaceDeclMatches env curMod impSpecs d2 d1) :
    checkSurfaceDeclMatches env curMod impSpecs d2 d1 = .ok () := by
  obtain ⟨hk, hn, hl, hh, hty, hb⟩ := h
  unfold checkSurfaceDeclMatches; dsimp only
  have hd : decide (d2.levelParams = d1.levelParams) = true := decide_eq_true hl
  have hkb : (d2.kind == d1.kind) = true := beq_iff_eq.mpr hk
  rw [hkb, nameEq_true_iff.mpr hn, hd, Numbered.check_iff.mpr hty, hh]
  cases h2 : d2.kind <;> rw [h2] at hb
  case axiomDecl => rw [hb.1, hb.2]; rfl
  case defDecl =>
    obtain ⟨b2, b1, e2, e1, ht, hB⟩ := hb
    rw [e2, e1]; dsimp only; rw [ht, Numbered.checkBody_iff.mpr hB]; rfl
  all_goals obtain ⟨b2, b1, e2, e1⟩ := hb; rw [e2, e1]; rfl

theorem checkSurfaceDeclsMatches_complete {curMod impSpecs env ds2 ds1 env'}
    (h : SurfaceDeclsMatch curMod impSpecs env ds2 ds1 env') :
    checkSurfaceDeclsMatches curMod impSpecs env ds2 ds1 = .ok env' := by
  induction h with
  | nil => rfl
  | cons hd _ ih => rw [checkSurfaceDeclsMatches, checkSurfaceDeclMatches_complete hd]; exact ih

theorem checkSurfaceModMatches_complete {env env' m2 m1} (h : SurfaceModMatches env m2 m1 env') :
    checkSurfaceModMatches env m2 m1 = .ok env' := by
  unfold checkSurfaceModMatches
  rw [modNameEq_true_iff.mpr h.1, decide_eq_true h.2.1]
  exact checkSurfaceDeclsMatches_complete h.2.2

theorem checkSurfaceModsMatches_complete {env env' ms2 ms1} (h : SurfaceModsMatch env ms2 ms1 env') :
    checkSurfaceModsMatches env ms2 ms1 = .ok env' := by
  induction h with
  | nil => rfl
  | cons hm _ ih => rw [checkSurfaceModsMatches, checkSurfaceModMatches_complete hm]; exact ih

end Feijoa.Frontend.Surface

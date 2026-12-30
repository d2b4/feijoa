import Feijoa.Frontend.Core

/-!
# Global Symbol Table & Lexical Scope Resolution (`Feijoa.Frontend.Resolve.Graph`)

Resolves names in core modules, within `[propext, Quot.sound]`: `memMod` (membership of module
names) and the global symbol table with `resolveGlobal` and `resolveQualGlobal`, which let local
names shadow globals and refuse an unqualified name that several imported modules declare.

`Feijoa.Frontend.Resolve.Elab` builds on this to elaborate core expressions, and
`Feijoa.Frontend.Resolve.Check` to check whole modules. Files are parsed and the import graph is
loaded by the surface front end (`Feijoa.Frontend.Surface.Parser`, `loadSurfaceModuleGraph_sound`).
-/

namespace Feijoa.Frontend

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel

/-! ## 1. Constructive List & Membership Helpers -/

/-- Decidable module-name membership (`Bool`, strictly `[propext]`). -/
def memMod (m : ModName) : List ModName → Bool
  | [] => false
  | x :: xs => if modNameEq m x then true else memMod m xs

theorem memMod_true_iff {m : ModName} : ∀ {xs : List ModName}, memMod m xs = true ↔ m ∈ xs
  | [] => by simp [memMod]
  | x :: xs => by
      simp only [memMod, List.mem_cons]
      cases h : modNameEq m x with
      | true =>
          have heq := modNameEq_true_iff.mp h
          subst heq
          simp
      | false =>
          have hne : m ≠ x := fun heq => by
            rw [heq, (modNameEq_true_iff (a := x) (b := x)).mpr rfl] at h
            cases h
          simp [hne, memMod_true_iff]

theorem memMod_false_iff {m : ModName} {xs : List ModName} :
    memMod m xs = false ↔ m ∉ xs := by
  constructor
  · intro hf hmem
    have ht := memMod_true_iff.mpr hmem
    rw [hf] at ht
    cases ht
  · intro hnot
    cases h : memMod m xs with
    | false => rfl
    | true => exact False.elim (hnot (memMod_true_iff.mp h))

/-! ## 2. Global Symbol Table & Lexical Scope Resolution -/

/-- Entry in the resolved global symbol table mapping `(mod, name)` to core `DeclId`. -/
structure SymEntry where
  mod : ModName
  name : Name
  declId : DeclId
  kind : SDeclKind
  deriving DecidableEq, Repr

/-- Wildcard binder name `_` (binds a de Bruijn slot without being referenceable). -/
def wildcardName : Name := ['_']

/-- Check whether `(mod, name)` is already declared in `syms`. -/
def hasDecl (syms : List SymEntry) (mod : ModName) (name : Name) : Bool :=
  match syms with
  | [] => false
  | e :: rest =>
      if modNameEq e.mod mod && nameEq e.name name then true else hasDecl rest mod name

theorem hasDecl_false_iff {mod : ModName} {name : Name} :
    ∀ {syms : List SymEntry}, hasDecl syms mod name = false ↔
      ∀ e ∈ syms, e.mod = mod → e.name ≠ name
  | [] => by simp [hasDecl]
  | e :: rest => by
      simp only [hasDecl, List.mem_cons]
      cases hm : modNameEq e.mod mod with
      | false =>
          have hne : e.mod ≠ mod := fun heq => by
            rw [heq, (modNameEq_true_iff (a := mod) (b := mod)).mpr rfl] at hm
            cases hm
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hr e' he' hmod
            cases he' with
            | inl heq => subst heq; exact False.elim (hne hmod)
            | inr htail => exact hasDecl_false_iff.mp hr e' htail hmod
          · intro hall
            exact hasDecl_false_iff.mpr (fun e' he' hmod => hall e' (Or.inr he') hmod)
      | true =>
          have heqMod := modNameEq_true_iff.mp hm
          cases hn : nameEq e.name name with
          | true =>
              have heqNm := nameEq_true_iff.mp hn
              simp only [Bool.and_self, ↓reduceIte, Bool.true_eq_false, false_iff]
              intro hall
              exact hall e (Or.inl rfl) heqMod heqNm
          | false =>
              have hneNm : e.name ≠ name := fun heq => by
                rw [heq, (nameEq_true_iff (a := name) (b := name)).mpr rfl] at hn
                cases hn
              simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              constructor
              · intro hr e' he' hmod
                cases he' with
                | inl heq => subst heq; exact hneNm
                | inr htail => exact hasDecl_false_iff.mp hr e' htail hmod
              · intro hall
                exact hasDecl_false_iff.mpr (fun e' he' hmod => hall e' (Or.inr he') hmod)

/-- Local de Bruijn binder lookup (head = index `0`; wildcard `_` never matches). -/
def lookupLocal : (ctx : List Name) → Name → Option (Fin ctx.length)
  | [], _ => none
  | y :: rest, x =>
      if nameEq x wildcardName then
        none
      else if nameEq x y then
        some ⟨0, Nat.zero_lt_succ _⟩
      else
        (lookupLocal rest x).map Fin.succ

/-- Declarative resolution of an unqualified global reference `x` inside `curMod`
    importing `impMods`: either locally declared in `curMod`, or uniquely exported
    by an imported module. -/
def ResolvesGlobal (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (x : Name) (c : DeclId) : Prop :=
  (∃ e ∈ syms, e.mod = curMod ∧ e.name = x ∧ e.declId = c) ∨
  ((∀ e ∈ syms, e.mod = curMod → e.name ≠ x) ∧
   (∃ e ∈ syms, e.mod ∈ impMods ∧ e.name = x ∧ e.declId = c) ∧
   (∀ e1 ∈ syms, ∀ e2 ∈ syms, e1.mod ∈ impMods → e2.mod ∈ impMods →
      e1.name = x → e2.name = x → e1 = e2))

/-- Declarative resolution of a module-qualified global reference `mod.x`. -/
def ResolvesQualGlobal (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (mod : ModName) (x : Name) (c : DeclId) : Prop :=
  (mod = curMod ∨ mod ∈ impMods) ∧
  (∃ e ∈ syms, e.mod = mod ∧ e.name = x ∧ e.declId = c) ∧
  (∀ e1 ∈ syms, ∀ e2 ∈ syms, e1.mod = mod → e2.mod = mod →
    e1.name = x → e2.name = x → e1 = e2)

private theorem filter_eq_nil_iff {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.filter p = [] ↔ ∀ x ∈ xs, p x = false
  | [] => by simp
  | x :: xs => by
      simp only [List.filter, List.mem_cons]
      cases hp : p x with
      | true =>
          simp only [reduceCtorEq, false_iff]
          intro hall
          have := hall x (Or.inl rfl)
          rw [hp] at this
          cases this
      | false =>
          simp only [filter_eq_nil_iff]
          constructor
          · intro h y hy
            cases hy with
            | inl heq => subst heq; exact hp
            | inr htail => exact h y htail
          · intro hall y hy
            exact hall y (Or.inr hy)

private theorem filter_eq_singleton_iff {α : Type} {p : α → Bool} {e : α} {xs : List α}
    (h : xs.filter p = [e]) :
    (e ∈ xs ∧ p e = true) ∧ (∀ x ∈ xs, p x = true → x = e) := by
  have heMem : e ∈ xs.filter p := by rw [h]; exact List.mem_cons_self ..
  have ⟨heIn, hpe⟩ := List.mem_filter.mp heMem
  refine ⟨⟨heIn, hpe⟩, ?_⟩
  intro x hx hpx
  have hxMem : x ∈ xs.filter p := List.mem_filter.mpr ⟨hx, hpx⟩
  rw [h] at hxMem
  exact List.mem_singleton.mp hxMem

/-- Resolve an unqualified global name in `curMod` (local definitions shadow imports;
    multiple distinct imported declarations with the same name produce `.ambiguousName`). -/
def resolveGlobal (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (sp : Span) (x : Name) : Except FrontErr DeclId :=
  match syms.filter (fun e => nameEq e.name x && modNameEq e.mod curMod) with
  | e :: _ => .ok e.declId
  | [] =>
      match syms.filter (fun e => nameEq e.name x && memMod e.mod impMods) with
      | [] => .error (.unknownName sp x)
      | [e] => .ok e.declId
      | _ :: _ :: _ => .error (.ambiguousName sp x)

theorem resolveGlobal_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {sp : Span} {x : Name} {c : DeclId}
    (h : resolveGlobal syms curMod impMods sp x = .ok c) :
    ResolvesGlobal syms curMod impMods x c := by
  unfold resolveGlobal at h
  cases hloc : syms.filter (fun e => nameEq e.name x && modNameEq e.mod curMod) with
  | cons e rest =>
      rw [hloc] at h
      injection h with hc; subst hc
      have hmem : e ∈ syms.filter (fun e => nameEq e.name x && modNameEq e.mod curMod) := by
        rw [hloc]; exact List.mem_cons_self ..
      obtain ⟨heIn, hpred⟩ := List.mem_filter.mp hmem
      obtain ⟨hn, hm⟩ := Bool.and_eq_true_iff.mp hpred
      exact Or.inl ⟨e, heIn, modNameEq_true_iff.mp hm, nameEq_true_iff.mp hn, rfl⟩
  | nil =>
      rw [hloc] at h
      have hnoLoc : ∀ e ∈ syms, e.mod = curMod → e.name ≠ x := by
        intro e he hmod hnm
        have hf := (filter_eq_nil_iff.mp hloc) e he
        rw [hmod, hnm,
          (nameEq_true_iff (a := x) (b := x)).mpr rfl,
          (modNameEq_true_iff (a := curMod) (b := curMod)).mpr rfl] at hf
        cases hf
      cases himp : syms.filter (fun e => nameEq e.name x && memMod e.mod impMods) with
      | nil => rw [himp] at h; cases h
      | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [himp] at h; cases h
          | nil =>
              rw [himp] at h
              injection h with hc; subst hc
              obtain ⟨⟨heIn, hpe⟩, huniq⟩ := filter_eq_singleton_iff himp
              obtain ⟨hn, hm⟩ := Bool.and_eq_true_iff.mp hpe
              refine Or.inr ⟨hnoLoc, ⟨e, heIn, memMod_true_iff.mp hm, nameEq_true_iff.mp hn, rfl⟩, ?_⟩
              intro e1 he1 e2 he2 hm1 hm2 hn1 hn2
              have hp1 : (nameEq e1.name x && memMod e1.mod impMods) = true :=
                Bool.and_eq_true_iff.mpr ⟨nameEq_true_iff.mpr hn1, memMod_true_iff.mpr hm1⟩
              have hp2 : (nameEq e2.name x && memMod e2.mod impMods) = true :=
                Bool.and_eq_true_iff.mpr ⟨nameEq_true_iff.mpr hn2, memMod_true_iff.mpr hm2⟩
              rw [huniq e1 he1 hp1, huniq e2 he2 hp2]

theorem ResolvesGlobal.mem_syms {syms : List SymEntry} {curMod : ModName}
    {impMods : List ModName} {x : Name} {c : DeclId}
    (h : ResolvesGlobal syms curMod impMods x c) :
    ∃ e ∈ syms, e.declId = c := by
  cases h with
  | inl h1 => obtain ⟨e, he, _, _, hc⟩ := h1; exact ⟨e, he, hc⟩
  | inr h2 => obtain ⟨_, ⟨e, he, _, _, hc⟩, _⟩ := h2; exact ⟨e, he, hc⟩

/-- Resolve a qualified global reference `mod.x` (requires `mod = curMod` or `mod ∈ impMods`). -/
def resolveQualGlobal (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (sp : Span) (mod : ModName) (x : Name) : Except FrontErr DeclId :=
  if modNameEq mod curMod || memMod mod impMods then
    match syms.filter (fun e => nameEq e.name x && modNameEq e.mod mod) with
    | [] => .error (.unknownQualName sp mod x)
    | [e] => .ok e.declId
    | _ :: _ :: _ => .error (.ambiguousName sp x)
  else
    .error (.unknownQualName sp mod x)

theorem resolveQualGlobal_sound {syms : List SymEntry} {curMod : ModName}
    {impMods : List ModName} {sp : Span} {mod : ModName} {x : Name} {c : DeclId}
    (h : resolveQualGlobal syms curMod impMods sp mod x = .ok c) :
    ResolvesQualGlobal syms curMod impMods mod x c := by
  unfold resolveQualGlobal at h
  cases hvis : (modNameEq mod curMod || memMod mod impMods) with
  | false =>
      rw [hvis] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | true =>
      rw [hvis] at h
      simp only [↓reduceIte] at h
      have hModOk : mod = curMod ∨ mod ∈ impMods := by
        cases Bool.or_eq_true_iff.mp hvis with
        | inl h1 => exact Or.inl (modNameEq_true_iff.mp h1)
        | inr h2 => exact Or.inr (memMod_true_iff.mp h2)
      cases hf : syms.filter (fun e => nameEq e.name x && modNameEq e.mod mod) with
      | nil => rw [hf] at h; cases h
      | cons e rest =>
          cases rest with
          | cons e2 rest2 => rw [hf] at h; cases h
          | nil =>
              rw [hf] at h
              injection h with hc; subst hc
              obtain ⟨⟨heIn, hpe⟩, huniq⟩ := filter_eq_singleton_iff hf
              obtain ⟨hn, hm⟩ := Bool.and_eq_true_iff.mp hpe
              refine ⟨hModOk, ⟨e, heIn, modNameEq_true_iff.mp hm, nameEq_true_iff.mp hn, rfl⟩, ?_⟩
              intro e1 he1 e2 he2 hm1 hm2 hn1 hn2
              have hp1 : (nameEq e1.name x && modNameEq e1.mod mod) = true :=
                Bool.and_eq_true_iff.mpr ⟨nameEq_true_iff.mpr hn1, modNameEq_true_iff.mpr hm1⟩
              have hp2 : (nameEq e2.name x && modNameEq e2.mod mod) = true :=
                Bool.and_eq_true_iff.mpr ⟨nameEq_true_iff.mpr hn2, modNameEq_true_iff.mpr hm2⟩
              rw [huniq e1 he1 hp1, huniq e2 he2 hp2]

theorem ResolvesQualGlobal.mem_syms {syms : List SymEntry} {curMod : ModName}
    {impMods : List ModName} {mod : ModName} {x : Name} {c : DeclId}
    (h : ResolvesQualGlobal syms curMod impMods mod x c) :
    ∃ e ∈ syms, e.declId = c := by
  obtain ⟨_, ⟨e, he, _, _, hc⟩, _⟩ := h
  exact ⟨e, he, hc⟩


end Feijoa.Frontend

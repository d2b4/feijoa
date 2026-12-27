module

public import Feijoa.Rules.Stability.CMap

@[expose] public section

/-!
# Joining modules that were checked separately (`Feijoa.Rules.Link`)

Each module is checked over its own view of its imports. In that view the imports' declarations
have other numbers than in the joined library, and the proofs of theorems and the bodies of opaque
definitions are hidden. `SigWf.linkAll` shows that the joined library is well-formed if every
module is well-formed over its view, and every view agrees with the library (`LinksFrom`).

This is about the typing rules only. `Feijoa.Frontend.Resolve.Link.Module` covers name lookup, the
kernel and the list of axioms, and `Feijoa.Frontend.Resolve.Link.Matcher` covers the matcher, which
compares core with the source. `feijoa check` does not rely on any of them yet: it still checks a
module's imports (docs/design/object-files.md).
-/

namespace Feijoa.Syntax

/-- Renumber the constants that a declaration's body mentions. -/
def DeclKind.cmap (f : DeclId → DeclId) : DeclKind → DeclKind
  | .defDecl b => .defDecl (b.cmap f)
  | .opaqueDecl b => .opaqueDecl (b.cmap f)
  | .axiomDecl => .axiomDecl

/-- Renumber the constants that a declaration mentions. -/
def Decl.cmap (f : DeclId → DeclId) (d : Decl) : Decl :=
  { ty := d.ty.cmap f, kind := d.kind.cmap f, levelParams := d.levelParams }

/-- What an importing module sees of a declaration. A theorem or an opaque definition is a bare
    statement there, as an axiom is: neither unfolds. -/
def Decl.iface (d : Decl) : Decl :=
  match d.kind with
  | .opaqueDecl _ => { d with kind := .axiomDecl }
  | _ => d

theorem Sig.snoc_inj {S T : Sig} {d e : Decl} (h : S.snoc d = T.snoc e) : S = T ∧ d = e := by
  cases S; cases T
  simp only [Sig.snoc, Sig.mk.injEq] at h ⊢
  have h' := congrArg Array.toList h
  simp only [Array.toList_push] at h'
  have := List.append_inj' h' rfl
  exact ⟨Array.toList_inj.mp this.1, by simpa using this.2⟩

end Feijoa.Syntax

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ## Views of the imports -/

/-- A view still agrees with the library after the same declaration is added to both. -/
theorem SigMaps.snoc {f : DeclId → DeclId} {S T : Sig} (h : SigMaps f S T) (hl : f S.len = T.len)
    (d : Decl) : SigMaps f (S.snoc d) (T.snoc (d.cmap f)) := by
  intro c e hc
  by_cases hn : c = S.len
  · subst hn
    rw [Sig.lookup_snoc_eq] at hc
    cases hc
    exact ⟨d.cmap f, by rw [hl]; exact Sig.lookup_snoc_eq T _, rfl, rfl,
      fun b hb => by simp [Decl.cmap, hb, DeclKind.cmap]⟩
  · rw [Sig.lookup_snoc_of_ne hn] at hc
    obtain ⟨d', h1, h2⟩ := h _ _ hc
    exact ⟨d', Sig.lookup_snoc_of_some h1, h2⟩

/-- A view still agrees with the library after the bodies of its opaque declarations are hidden,
    and after declarations are left off its end. A view that leaves out others gives the rest new
    numbers, so it needs another `f`. -/
theorem SigMaps.hide {f : DeclId → DeclId} {S S' T : Sig} (h : SigMaps f S T)
    (hS : ∀ c d', S'.lookup c = some d' → ∃ d, S.lookup c = some d ∧ d' = d.iface) :
    SigMaps f S' T := by
  intro c d' hc
  obtain ⟨⟨A, k, u⟩, hd, rfl⟩ := hS c d' hc
  obtain ⟨e, h1, h2, h3, h4⟩ := h c _ hd
  refine ⟨e, h1, ?_⟩
  cases k <;> simp_all [Decl.iface]

/-! ## Adding one module to a library -/

theorem SigWf.of_snoc {S : Sig} {d : Decl} (h : SigWf (S.snoc d)) : SigWf S := by
  generalize hU : S.snoc d = U at h
  cases h <;> first
    | (simp [Sig.snoc, Sig.nil] at hU; done)
    | (obtain ⟨rfl, rfl⟩ := Sig.snoc_inj hU; assumption)

theorem SigWf.of_appendList {S : Sig} {ds : List Decl} (h : SigWf (S.appendList ds)) : SigWf S := by
  induction ds generalizing S with
  | nil => exact h
  | cons d ds ih => exact (ih h).of_snoc

/-- A declaration that is well-formed over a view `S` is well-formed, renumbered, over a library `T`
    that agrees with the view. -/
theorem SigWf.link {f : DeclId → DeclId} {S T : Sig} {d : Decl} (h : SigWf (S.snoc d)) (hT : SigWf T)
    (hF : SigMaps f S T) : SigWf (T.snoc (d.cmap f)) := by
  generalize hU : S.snoc d = U at h
  cases h with
  | nil => simp [Sig.snoc, Sig.nil] at hU
  | defDecl _ a b c e =>
      obtain ⟨rfl, rfl⟩ := Sig.snoc_inj hU
      exact .defDecl hT (by rw [Ty.lvlScoped_cmap]; exact a) (by rw [Tm.lvlScoped_cmap]; exact b)
        (c.cmap hF) (e.cmap hF)
  | opaqueDecl _ a b c e =>
      obtain ⟨rfl, rfl⟩ := Sig.snoc_inj hU
      exact .opaqueDecl hT (by rw [Ty.lvlScoped_cmap]; exact a) (by rw [Tm.lvlScoped_cmap]; exact b)
        (c.cmap hF) (e.cmap hF)
  | axiomDecl _ a c =>
      obtain ⟨rfl, rfl⟩ := Sig.snoc_inj hU
      exact .axiomDecl hT (by rw [Ty.lvlScoped_cmap]; exact a) (c.cmap hF)

/-- The declarations of a module, well-formed over its view `S`, are well-formed over the library
    `T` if `f` gives them the next free numbers of `T`. -/
theorem SigWf.linkModule {f : DeclId → DeclId} (ds : List Decl) {S T : Sig}
    (h : SigWf (S.appendList ds)) (hT : SigWf T) (hF : SigMaps f S T)
    (hl : ∀ i, i < ds.length → f (S.len + i) = T.len + i) :
    SigWf (T.appendList (ds.map (Decl.cmap f))) := by
  induction ds generalizing S T with
  | nil => exact hT
  | cons d ds ih =>
      have h0 : f S.len = T.len := hl 0 (Nat.succ_pos _)
      refine ih h (SigWf.link (SigWf.of_appendList (S := S.snoc d) h) hT hF) (hF.snoc h0 d) fun i hi => ?_
      have := hl (i + 1) (Nat.succ_lt_succ hi)
      rw [Sig.len_snoc, Sig.len_snoc, Nat.add_right_comm, Nat.add_right_comm T.len]
      exact this

/-! ## Joining any number of modules -/

/-- A module that was checked on its own: the view of its imports that the check used, its own
    declarations, and the number in the library of each number that the check used. -/
structure SeparateModule where
  view : Sig
  decls : List Decl
  place : DeclId → DeclId

/-- Add the modules `ms` to the library `T` in order. -/
def linkAll (T : Sig) : List SeparateModule → Sig
  | [] => T
  | m :: ms => linkAll (T.appendList (m.decls.map (Decl.cmap m.place))) ms

/-- Each module of `ms` is well-formed over its view, its view agrees with the library before it,
    and its declarations get the next free numbers. -/
def LinksFrom (T : Sig) : List SeparateModule → Prop
  | [] => True
  | m :: ms =>
      SigWf (m.view.appendList m.decls) ∧ SigMaps m.place m.view T ∧
      (∀ i, i < m.decls.length → m.place (m.view.len + i) = T.len + i) ∧
      LinksFrom (T.appendList (m.decls.map (Decl.cmap m.place))) ms

/-- Modules that were checked separately join into one well-formed library. -/
theorem SigWf.linkAll {T : Sig} (ms : List SeparateModule) (hT : SigWf T) (h : LinksFrom T ms) :
    SigWf (Rules.linkAll T ms) := by
  induction ms generalizing T with
  | nil => exact hT
  | cons m ms ih =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ih (SigWf.linkModule m.decls h1 hT h2 h3) h4

end Feijoa.Rules

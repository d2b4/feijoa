import Feijoa.Rules.Link

/-!
# Joining separately checked modules: an instance

`SigWf.linkAll` would say nothing if its hypothesis `LinksFrom` could never hold. Here it holds for
four modules, two of which see one import each, under another number than the library's. One of the
two sees a theorem whose proof is hidden. The last example is a view that does not agree with the
library.
-/

namespace FeijoaTests.Link

open Feijoa.Syntax Feijoa.Rules

/-- `theorem a : Unit := tt` -/
def declA : Decl := ⟨.unit, .opaqueDecl .tt, 0⟩
/-- `axiom b : Unit` -/
def declB : Decl := ⟨.unit, .axiomDecl, 0⟩
/-- `def x : Unit := c`, where `c` is declaration 0 of the module's view. -/
def declX : Decl := ⟨.unit, .defDecl (.const 0 []), 0⟩

def modA : SeparateModule := ⟨.nil, [declA], id⟩
def modB : SeparateModule := ⟨.nil, [declB], (· + 1)⟩
/-- Sees only `b`, as number 0. In the library `b` is number 1, and this module's `x` is 2. -/
def modC : SeparateModule := ⟨Sig.nil.snoc declB, [declX], (· + 1)⟩
/-- Sees only `a`, as number 0 and with its proof hidden. In the library this module's `x` is 3. -/
def modD : SeparateModule := ⟨Sig.nil.snoc declA.iface, [declX], fun c => if c = 0 then 0 else 3⟩

#guard linkAll .nil [modA, modB, modC, modD] =
  ⟨#[declA, declB, ⟨.unit, .defDecl (.const 1 []), 0⟩, ⟨.unit, .defDecl (.const 0 []), 0⟩]⟩

theorem sigMaps_nil (f : DeclId → DeclId) (T : Sig) : SigMaps f .nil T := by
  intro c d hc
  simp [Sig.lookup, Sig.nil] at hc

/-- A view with one declaration agrees with a library that holds it at `f 0`. -/
theorem sigMaps_single {f : DeclId → DeclId} {T : Sig} {d e : Decl} (he : T.lookup (f 0) = some e)
    (hty : e.ty = d.ty.cmap f) (hu : e.levelParams = d.levelParams)
    (hb : ∀ b, d.kind = .defDecl b → e.kind = .defDecl (b.cmap f)) :
    SigMaps f (Sig.nil.snoc d) T := by
  intro c d' hc
  match c, hc with
  | 0, hc =>
      obtain rfl : d = d' := by simpa [Sig.lookup, Sig.snoc, Sig.nil] using hc
      exact ⟨e, he, hty, hu, hb⟩
  | c + 1, hc => simp [Sig.lookup, Sig.snoc, Sig.nil] at hc

theorem wf_declX {d : Decl} (h : SigWf (Sig.nil.snoc d)) (hty : d.ty = .unit)
    (hu : d.levelParams = 0) : SigWf ((Sig.nil.snoc d).snoc declX) := by
  have hc : HasType (Sig.nil.snoc d) ([] : FaceCtx 0) (.nil : Ctx 0 0) (.const 0 [])
      ((d.ty.lsubst []).closedShift) :=
    .const .nil (by simp [Sig.lookup, Sig.snoc, Sig.nil]) (by simp [hu])
  rw [hty] at hc
  exact .defDecl h rfl rfl (.unit .nil) hc

/-- The number of the one declaration of a module. -/
theorem place_single {P : Nat → Prop} (h : P 0) : ∀ i, i < 1 → P i := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  exact h

theorem links : LinksFrom .nil [modA, modB, modC, modD] :=
  ⟨.opaqueDecl .nil rfl rfl (.unit .nil) (.tt .nil), sigMaps_nil _ _, place_single rfl,
   .axiomDecl .nil rfl (.unit .nil), sigMaps_nil _ _, place_single rfl,
   wf_declX (.axiomDecl .nil rfl (.unit .nil)) rfl rfl,
   sigMaps_single (e := declB) rfl rfl rfl (fun _ h => nomatch h), place_single rfl,
   wf_declX (.axiomDecl .nil rfl (.unit .nil)) rfl rfl,
   sigMaps_single (e := declA) rfl rfl rfl (fun _ h => nomatch h), place_single rfl, trivial⟩

example : SigWf (linkAll .nil [modA, modB, modC, modD]) := .linkAll _ .nil links

/-- A view that gives an import another type than the library does not agree with it. -/
example : ¬ SigMaps id (Sig.nil.snoc ⟨.bool, .axiomDecl, 0⟩) (Sig.nil.snoc declB) := by
  intro h
  obtain ⟨d, hd, hty, _⟩ := h 0 _ rfl
  obtain rfl : declB = d := by simpa [Sig.lookup, Sig.snoc, Sig.nil] using hd
  cases hty

end FeijoaTests.Link

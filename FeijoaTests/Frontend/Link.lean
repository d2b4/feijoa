import Feijoa.Frontend.Resolve.Link.Module

/-!
# Joining separately checked modules: an instance for the checker

`Joins.report_sound` would say nothing if `Joins` could never hold. Here it holds for three
modules. `C` imports the other two and is checked over a view that numbers their declarations the
other way round and hides the proof of `A.a`.
-/

namespace Feijoa.Frontend.Tests.Link

open Feijoa.Syntax Feijoa.Rules Feijoa.Frontend

private def decl (k : SDeclKind) (x : String) (body : Option Surface.ETm) : CoreDecl :=
  { span := ⟨0, 0⟩, kind := k, name := x.toList, ty := .leaf .unit, body := body }

/-- `theorem a : Unit := tt` -/
def modA : CoreModule := ⟨[['A']], [], [decl .theoremDecl "a" (some (.leaf .tt))]⟩
/-- `axiom b : Unit` -/
def modB : CoreModule := ⟨[['B']], [], [decl .axiomDecl "b" none]⟩
/-- `def c : Unit := b` and `theorem d : Unit := a` -/
def modC : CoreModule :=
  ⟨[['C']], [(⟨0, 0⟩, [['B']]), (⟨0, 0⟩, [['A']])],
   [decl .defDecl "c" (some (.leaf (.gvar none ['b'] []))), decl .theoremDecl "d" (some (.leaf (.gvar none ['a'] [])))]⟩

def mods : List CoreModule := [modA, modB, modC]

/-- What `C` sees: `b` is declaration 0, and `a`, a bare statement that rests on no axiom, is 1. -/
def viewC : CheckState where
  revDecls := []
  syms := [⟨[['A']], ['a'], 1, .theoremDecl⟩, ⟨[['B']], ['b'], 0, .axiomDecl⟩]
  sig := (Sig.nil.snoc ⟨.unit, .axiomDecl, 0⟩).snoc ⟨.unit, .axiomDecl, 0⟩
  ledger := [(1, []), (0, [0])]

/-- Swaps the numbers of `a` and `b`. -/
def swap : DeclId → DeclId
  | 0 => 1
  | 1 => 0
  | c => c

/-- What the checker recorded for the declarations of `m`, checked over `view`. -/
def accepted (m : CoreModule) (view : CheckState) : List CheckedDecl :=
  match checkModDecls 64 m.name (m.imports.map Prod.snd) view m.decls with
  | .ok st => (st.revDecls.take m.decls.length).reverse
  | .error _ => []

def libA : CheckState := linkDecls id initCheckState (accepted modA initCheckState)
def libB : CheckState := linkDecls (· + 1) libA (accepted modB initCheckState)
def libC : CheckState := linkDecls swap libB (accepted modC viewC)

-- In the joined library `c` refers to `b` as 1 and `d` to `a` as 0, and `c` rests on the axiom 1.
#guard libC.sig = ⟨#[⟨.unit, .opaqueDecl .tt, 0⟩, ⟨.unit, .axiomDecl, 0⟩,
  ⟨.unit, .defDecl (.const 1 []), 0⟩, ⟨.unit, .opaqueDecl (.const 0 []), 0⟩]⟩
#guard libC.ledger = [(3, []), (2, [1]), (1, [1]), (0, [])]
-- A check of all three modules in one run gives the same library.
#guard (checkCoreModules mods 64).toOption = some (reportOfCheckState mods libC)

theorem viewOk_init : ViewOk initCheckState := ⟨.nil, fun _ h => nomatch h⟩

theorem agrees_init {f : DeclId → DeclId} {curMod : ModName} {lib : CheckState}
    (hne : ∀ e ∈ lib.syms, e.mod ≠ curMod) (hf : ∀ i, f (0 + i) = lib.sig.len + i) :
    Agrees f curMod [] initCheckState lib where
  sig := fun c d hc => by simp [initCheckState, Sig.lookup, Sig.nil] at hc
  syms := fun e' =>
    ⟨fun ⟨he, hv⟩ => absurd (hv.resolve_right List.not_mem_nil) (hne e' he),
     fun ⟨_, he, _⟩ => nomatch he⟩
  ledger := fun _ hc => absurd hc (Nat.not_lt_zero _)
  next := hf

theorem viewOk_C : ViewOk viewC where
  sigWf := .axiomDecl (.axiomDecl .nil rfl (.unit .nil)) rfl (.unit .nil)
  symsLt := by decide

theorem agrees_C : Agrees swap modC.name (modC.imports.map Prod.snd) viewC libB where
  sig := by
    intro c d hc
    match c, hc with
    | 0, hc => cases hc; exact ⟨_, rfl, rfl, rfl, fun _ h => nomatch h⟩
    | 1, hc => cases hc; exact ⟨_, rfl, rfl, rfl, fun _ h => nomatch h⟩
    | c + 2, hc => simp [viewC, Sig.lookup, Sig.snoc, Sig.nil] at hc
  syms := by
    intro e'
    have h1 : libB.syms = viewC.syms.reverse.map (SymEntry.cmap swap) := rfl
    have hall : ∀ e ∈ viewC.syms, Visible modC.name (modC.imports.map Prod.snd) e.mod := by
      unfold Visible; decide
    rw [h1]
    constructor
    · rintro ⟨he, _⟩
      obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp he
      have hmem := List.mem_reverse.mp hmem
      exact ⟨e, hmem, hall e hmem, rfl⟩
    · rintro ⟨e, he, hv, rfl⟩
      exact ⟨List.mem_map_of_mem (List.mem_reverse.mpr he), hv⟩
  ledger := by
    intro c hc a
    match c, hc with
    | 0, _ => change a ∈ [1] ↔ ∃ b ∈ [0], swap b = a; simp [swap, eq_comm]
    | 1, _ => change a ∈ [] ↔ ∃ b ∈ [], swap b = a; simp
    | c + 2, hc => exact absurd hc (by simp [viewC, Sig.len, Sig.snoc, Sig.nil])
  next := by
    intro i
    change swap (2 + i) = 2 + i
    rw [Nat.add_comm]; rfl

theorem joins : Joins 64 mods initCheckState mods libC :=
  .cons (by simp [mods]) viewOk_init rfl rfl
    (agrees_init (fun _ h => nomatch h) fun _ => rfl) <|
  .cons (by simp [mods]) viewOk_init rfl rfl
    (agrees_init (by decide) fun i => Nat.add_right_comm 0 i 1) <|
  .cons (by simp [mods]) viewOk_C rfl rfl agrees_C .nil

example : SigWf (reportOfCheckState mods libC).sig := joins.report_sound.2.2.1

/-! ## A type that names an import -/

/-- `def T : U 0 := cUnit` -/
def modT : CoreModule :=
  ⟨[['T']], [],
   [{ span := ⟨0, 0⟩, kind := .defDecl, name := ['T'], ty := .leaf (.u .zero),
      body := some (.leaf (.cUnit .zero)) }]⟩
/-- `axiom v : T`, whose type is declaration 0 for its own check and 1 in the library. -/
def modV : CoreModule :=
  ⟨[['V']], [(⟨0, 0⟩, [['T']])],
   [{ span := ⟨0, 0⟩, kind := .axiomDecl, name := ['v'], ty := .unOp .el (.leaf (.gvar none ['T'] [])),
      body := none }]⟩

def viewV : CheckState := linkDecls id initCheckState (accepted modT initCheckState)
def libV : CheckState :=
  linkDecls (· + 1) (linkDecls (· + 1) libA (accepted modT initCheckState)) (accepted modV viewV)

#guard (viewV.sig.len, libV.sig.len) = (1, 3)
#guard (libV.sig.lookup 2).map (·.ty) = some (.el (.const 1 []))
#guard (checkCoreModules [modA, modT, modV] 64).toOption =
  some (reportOfCheckState [modA, modT, modV] libV)

/-! ## Views that do not agree with the library -/

/-- A view with a name for a declaration that it does not have is not a good view. -/
example : ¬ ViewOk { viewC with syms := [⟨[['A']], ['a'], 2, .theoremDecl⟩], tables := ⟨_, rfl⟩ } := fun h =>
  absurd (h.symsLt _ (List.mem_singleton_self _)) (by decide)

/-- `C`'s view with another type for `b`. -/
example : ¬ Agrees swap modC.name (modC.imports.map Prod.snd)
    { viewC with sig := (Sig.nil.snoc ⟨.bool, .axiomDecl, 0⟩).snoc ⟨.unit, .axiomDecl, 0⟩ } libB := by
  intro h
  obtain ⟨d, hd, hty, _⟩ := h.sig 0 _ rfl
  cases hd
  cases hty

/-- `C`'s view if it did not record that `b` rests on an axiom, itself. -/
example : ¬ Agrees swap modC.name (modC.imports.map Prod.snd)
    { viewC with ledger := [(1, []), (0, [])], tables := ⟨_, rfl⟩ } libB := by
  intro h
  obtain ⟨_, hb, _⟩ := (h.ledger 0 (by decide) 1).mp (by decide)
  cases hb

/-- `C`'s view if it lacked the name `A.a`. -/
example : ¬ Agrees swap modC.name (modC.imports.map Prod.snd)
    { viewC with syms := [⟨[['B']], ['b'], 0, .axiomDecl⟩], tables := ⟨_, rfl⟩ } libB := by
  intro h
  obtain ⟨e, he, _, heq⟩ := (h.syms ⟨[['A']], ['a'], 0, .theoremDecl⟩).mp
    ⟨by decide, by unfold Visible; decide⟩
  cases List.mem_singleton.mp he
  cases heq

/-- `C`'s view if it had a name in `A` that the library lacks. -/
example : ¬ Agrees swap modC.name (modC.imports.map Prod.snd)
    { viewC with syms := ⟨[['A']], ['z'], 1, .theoremDecl⟩ :: viewC.syms, tables := ⟨_, rfl⟩ } libB := by
  intro h
  exact absurd ((h.syms ⟨[['A']], ['z'], 0, .theoremDecl⟩).mpr
    ⟨_, List.mem_cons_self .., by unfold Visible; decide, rfl⟩).1 (by decide)

end Feijoa.Frontend.Tests.Link

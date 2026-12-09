import Feijoa.Cost.Span
import Feijoa.Frontend.V2.AST

/-!
# Step counts proved on shared `V2/AST.lean` helpers (`Feijoa.Cost.V2AST`, issue #124)

Shared `V2` name-membership, import-visibility, spine-peeling, monomorphic universe-level, and
structural-recursion helpers (`memName`, `V2ImportFilter.allows`, `allowsImportName`,
`collectV2App`, `sLvlEq`, `sLvlListEq`, `sLvlListLenEq`, `sLvlVarsEq`, `recLvlsMatch`,
`matchRecArgs`, `findEntryModName`, `findUniqueImportBy`, and `resolveVisibleUnqual`) run their
single `@[specialize]` `MonadTick` sources in `Id`. Run in `Cost`, the same sources count every
list step, spine peel, and structural comparison:

- `collectV2AppM_val`, `collectV2AppM_cost`: peeling a `V2Expr` application spine of depth `d`
  returns `collectV2App e` in **exactly** `v2AppDepth e + 1` ticks;
- `recLvlsMatchM_val`, `recLvlsMatchM_cost`, `matchRecArgsM_val`, `matchRecArgsM_cost`: structural
  self-call level and argument checks agree with production and run in linear ticks with zero
  `Decidable.decide`;
- `memNameM_{val,cost}`, `V2ImportFilter.allowsM_{val,cost}`, `allowsImportNameM_{val,cost}`,
  `findEntryModNameM_{val,cost}`, `resolveVisibleUnqualM_{val,cost}`: name and import-visibility
  resolvers agree with production and run in explicit linear step bounds.

This module belongs to the `FeijoaCost` library (`Feijoa/Audit.lean` imports it; `feijoa` does not).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

macro "cost_omega" : tactic =>
  `(tactic| (
      try dsimp only
      try simp only [Cost.pure_cost]
      try simp only [Bool.not_true]
      try simp only [Bool.not_false]
      try simp only [Bool.false_and]
      try simp only [Bool.true_and]
      try simp only [Bool.false_or]
      try simp only [Bool.true_or]
      try simp only [Bool.false_eq_true]
      try simp only [↓reduceIte]
      try dsimp only
      try simp only [Cost.pure_cost]
      omega))

/-! ## 1. Spine-depth, level, and import-visibility step measures -/

/-- Left-nested application depth of a `V2Expr`. -/
def v2AppDepth : V2Expr → Nat
  | .app f _ => v2AppDepth f + 1
  | _ => 0

/-- Structural comparison step bound for a single `SLvl`. -/
def sLvlStepBound : SLvl → Nat
  | .nat _ => 1
  | .var x => x.length + 2
  | .succ l => sLvlStepBound l + 1
  | .lmax a b => sLvlStepBound a + sLvlStepBound b + 1

/-- Step bound for `modNameEqM` on a module path `m`. -/
def modNameStepBound (m : ModName) : Nat :=
  m.foldr (fun n acc => n.length + 2 + acc) 1

/-- Listed-identifier count of a `V2ImportFilter`. -/
def V2ImportFilter.filterLen : V2ImportFilter → Nat
  | .only xs | .hiding xs => xs.length
  | .all | .qualified => 0

/-- Uniform step bound for `allowsImportNameM specs mod x` (independent of `mod`). -/
def importSpecsStepBound : List V2ImportSpec → Name → Nat
  | [], _ => 1
  | s :: rest, x =>
      1 + modNameStepBound s.mod + (s.filter.filterLen * (x.length + 2) + 2) +
        importSpecsStepBound rest x

/-- Linear step bound for `findUniqueImportByM` across `entries`. -/
def findUniqueImportBound {α : Type} (entryMod : α → ModName) (allowBound : Nat) (x : Name) :
    List α → Nat
  | [] => 1
  | e :: rest =>
      x.length + 2 + allowBound + modNameStepBound (entryMod e) +
        findUniqueImportBound entryMod allowBound x rest

/-- Linear step bound for `resolveVisibleUnqualM` across `entries`. -/
def resolveVisibleStepBound {α : Type} (entryMod : α → ModName) (entries : List α)
    (curMod : ModName) (specs : List V2ImportSpec) (x : Name) : Nat :=
  1 + (entries.length * (x.length + modNameStepBound curMod + 2) + 1) +
    findUniqueImportBound entryMod (importSpecsStepBound specs x) x entries

/-- Maximum binder-mode list length in `env`. -/
def metaMaxModesLen : V2MetaEnv → Nat
  | [] => 0
  | e :: rest => max e.modes.length (metaMaxModesLen rest)

/-- Linear step bound for `recLvlsMatchM`. -/
def recLvlsMatchBound (selfLvlParams : List Name) : Nat :=
  selfLvlParams.foldr (fun p acc => p.length + 2 + acc) 1 + 1

/-- Linear step bound for `matchRecArgsM` (independent of the `v2Args` expressions). -/
def matchRecArgsBound (scrutName recVar : Name) : List Name → Nat
  | [] => 1
  | p :: ps =>
      scrutName.length + max recVar.length p.length + 5 + matchRecArgsBound scrutName recVar ps

/-! ## 2. Name, import-visibility, and environment lookup bounds -/

theorem memNameM_val (x : Name) : ∀ (xs : List Name),
    (memNameM (m := Cost) x xs).val = memName x xs
  | [] => rfl
  | y :: ys => by
      simp [memNameM, memName_cons, nameEqM_val]
      cases nameEq x y with
      | true => rfl
      | false => exact memNameM_val x ys

theorem memNameM_cost (x : Name) : ∀ (xs : List Name),
    (memNameM (m := Cost) x xs).cost ≤ xs.length * (x.length + 2) + 1
  | [] => by simp [memNameM]
  | y :: ys => by
      have hN := (nameEqM_cost x y).1
      have ih := memNameM_cost x ys
      simp only [memNameM, Cost.bind_cost, Cost.tick_cost, List.length_cons, Nat.add_one_mul]
      cases (nameEqM (m := Cost) x y).val <;> cost_omega

theorem V2ImportFilter.allowsM_val (x : Name) : ∀ (f : V2ImportFilter),
    (f.allowsM (m := Cost) x).val = f.allows x
  | .all => rfl
  | .qualified => rfl
  | .only xs => memNameM_val x xs
  | .hiding xs => by
      have h1 : (V2ImportFilter.hiding xs).allows x =
          (match memName x xs with | true => false | false => true) := rfl
      rw [h1]
      simp only [V2ImportFilter.allowsM, Cost.bind_val, memNameM_val x xs]
      cases memName x xs <;> rfl

theorem V2ImportFilter.allowsM_cost (x : Name) : ∀ (f : V2ImportFilter),
    (f.allowsM (m := Cost) x).cost ≤ f.filterLen * (x.length + 2) + 2
  | .all => by simp [V2ImportFilter.allowsM, V2ImportFilter.filterLen]
  | .qualified => by simp [V2ImportFilter.allowsM, V2ImportFilter.filterLen]
  | .only xs => by
      have h := memNameM_cost x xs
      simp only [V2ImportFilter.allowsM, V2ImportFilter.filterLen, Cost.bind_cost, Cost.tick_cost]
      omega
  | .hiding xs => by
      have h := memNameM_cost x xs
      simp only [V2ImportFilter.allowsM, V2ImportFilter.filterLen, Cost.bind_cost, Cost.tick_cost]
      cases (memNameM (m := Cost) x xs).val <;> cost_omega

private theorem importSpecsStepBound_pos : ∀ (specs : List V2ImportSpec) (x : Name),
    1 ≤ importSpecsStepBound specs x
  | [], _ => Nat.le_refl 1
  | _ :: rest, x => by
      have ih := importSpecsStepBound_pos rest x
      simp only [importSpecsStepBound]
      omega

theorem allowsImportNameM_val : ∀ (specs : List V2ImportSpec) (mod : ModName) (x : Name),
    (allowsImportNameM (m := Cost) specs mod x).val = allowsImportName specs mod x
  | [], _, _ => rfl
  | s :: rest, mod, x => by
      have hMod := modNameEqM_val s.mod mod
      have hF := V2ImportFilter.allowsM_val x s.filter
      have ih := allowsImportNameM_val rest mod x
      simp only [allowsImportNameM, allowsImportName_cons, Cost.bind_val, hMod]
      cases modNameEq s.mod mod with
      | false => dsimp only; simpa using ih
      | true =>
          dsimp only
          simp only [Cost.bind_val, hF]
          cases s.filter.allows x with
          | true => rfl
          | false => dsimp only; simpa using ih

theorem allowsImportNameM_cost : ∀ (specs : List V2ImportSpec) (mod : ModName) (x : Name),
    (allowsImportNameM (m := Cost) specs mod x).cost ≤ importSpecsStepBound specs x
  | [], _, _ => by simp [allowsImportNameM, importSpecsStepBound]
  | s :: rest, mod, x => by
      have hMod : (modNameEqM (m := Cost) s.mod mod).cost ≤ modNameStepBound s.mod := by
        have h := (modNameEqM_cost s.mod mod).1
        unfold modNameStepBound
        omega
      have hF := V2ImportFilter.allowsM_cost x s.filter
      have ih := allowsImportNameM_cost rest mod x
      have hPos := importSpecsStepBound_pos rest x
      simp only [allowsImportNameM, importSpecsStepBound, Cost.bind_cost, Cost.tick_cost]
      cases (modNameEqM (m := Cost) s.mod mod).val with
      | false => cost_omega
      | true =>
          dsimp only
          simp only [Cost.bind_cost]
          cases (s.filter.allowsM (m := Cost) x).val <;> cost_omega

theorem findEntryModNameM_val {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (mod : ModName) (x : Name) : ∀ (entries : List α),
    (findEntryModNameM (m := Cost) entryMod entryName mod x entries).val =
      findEntryModName entryMod entryName mod x entries
  | [] => rfl
  | e :: rest => by
      have hN := nameEqM_val (entryName e) x
      have hM := modNameEqM_val (entryMod e) mod
      have ih := findEntryModNameM_val entryMod entryName mod x rest
      rw [findEntryModName_eq_find?, List.find?_cons]
      simp only [findEntryModNameM, Cost.bind_val, hN]
      cases nameEq (entryName e) x with
      | false =>
          dsimp only
          rw [← findEntryModName_eq_find?]
          exact ih
      | true =>
          dsimp only
          simp only [Cost.bind_val, hM]
          cases modNameEq (entryMod e) mod with
          | true => rfl
          | false =>
              dsimp only
              rw [← findEntryModName_eq_find?]
              exact ih

theorem findEntryModNameM_cost {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (mod : ModName) (x : Name) : ∀ (entries : List α),
    (findEntryModNameM (m := Cost) entryMod entryName mod x entries).cost ≤
      entries.length * (x.length + modNameStepBound mod + 2) + 1
  | [] => by simp [findEntryModNameM]
  | e :: rest => by
      have hN := (nameEqM_cost (entryName e) x).1
      have hM : (modNameEqM (m := Cost) (entryMod e) mod).cost ≤ modNameStepBound mod := by
        have h := (modNameEqM_cost (entryMod e) mod).1
        unfold modNameStepBound
        omega
      have ih := findEntryModNameM_cost entryMod entryName mod x rest
      simp only [findEntryModNameM, List.length_cons, Nat.add_one_mul, Cost.bind_cost, Cost.tick_cost]
      cases (nameEqM (m := Cost) (entryName e) x).val with
      | false => cost_omega
      | true =>
          dsimp only
          simp only [Cost.bind_cost]
          cases (modNameEqM (m := Cost) (entryMod e) mod).val <;> cost_omega

private theorem findUniqueImportBound_pos {α : Type} (entryMod : α → ModName)
    (allowBound : Nat) (x : Name) : ∀ (entries : List α),
    1 ≤ findUniqueImportBound entryMod allowBound x entries
  | [] => Nat.le_refl 1
  | _ :: rest => by
      have ih := findUniqueImportBound_pos entryMod allowBound x rest
      simp only [findUniqueImportBound]
      omega

theorem findUniqueImportByM_val {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (allowM : ModName → Name → Cost Bool) (allow : ModName → Name → Bool)
    (hAllow : ∀ m n, (allowM m n).val = allow m n) (x : Name) :
    ∀ (found? : Option α) (entries : List α),
      (findUniqueImportByM (m := Cost) entryMod entryName allowM x found? entries).val =
        Id.run (findUniqueImportByM entryMod entryName (fun m n => pure (allow m n)) x found? entries)
  | found?, [] => rfl
  | found?, e :: rest => by
      have ih := fun f? => findUniqueImportByM_val entryMod entryName allowM allow hAllow x f? rest
      have h1 : Id.run (findUniqueImportByM entryMod entryName (fun m n => pure (allow m n)) x found? (e :: rest)) =
          (match nameEq (entryName e) x with
           | true =>
               match allow (entryMod e) x with
               | true =>
                   match found? with
                   | none => Id.run (findUniqueImportByM entryMod entryName (fun m n => pure (allow m n)) x (some e) rest)
                   | some e0 =>
                       match modNameEq (entryMod e) (entryMod e0) with
                       | true => Id.run (findUniqueImportByM entryMod entryName (fun m n => pure (allow m n)) x (some e0) rest)
                       | false => LookupOutcome.ambiguous
               | false => Id.run (findUniqueImportByM entryMod entryName (fun m n => pure (allow m n)) x found? rest)
           | false => Id.run (findUniqueImportByM entryMod entryName (fun m n => pure (allow m n)) x found? rest)) := rfl
      rw [h1]
      simp only [findUniqueImportByM, Cost.bind_val, nameEqM_val]
      cases nameEq (entryName e) x with
      | false => dsimp only; exact ih found?
      | true =>
          dsimp only
          simp only [Cost.bind_val, hAllow]
          cases allow (entryMod e) x with
          | false => dsimp only; exact ih found?
          | true =>
              dsimp only
              cases found? with
              | none => dsimp only; exact ih (some e)
              | some e0 =>
                  dsimp only
                  simp only [Cost.bind_val, modNameEqM_val]
                  cases modNameEq (entryMod e) (entryMod e0) with
                  | true => dsimp only; exact ih (some e0)
                  | false => rfl

theorem findUniqueImportByM_cost {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (allowM : ModName → Name → Cost Bool) (allowBound : Nat) {x : Name}
    (hAllow : ∀ m, (allowM m x).cost ≤ allowBound) :
    ∀ (found? : Option α) (entries : List α),
      (findUniqueImportByM (m := Cost) entryMod entryName allowM x found? entries).cost ≤
        findUniqueImportBound entryMod allowBound x entries
  | _, [] => by simp [findUniqueImportByM, findUniqueImportBound]
  | found?, e :: rest => by
      have hN := (nameEqM_cost (entryName e) x).1
      have hA := hAllow (entryMod e)
      have ih := fun f? => findUniqueImportByM_cost entryMod entryName allowM allowBound hAllow f? rest
      have hPos := findUniqueImportBound_pos entryMod allowBound x rest
      simp only [findUniqueImportByM, findUniqueImportBound, Cost.bind_cost, Cost.tick_cost]
      cases (nameEqM (m := Cost) (entryName e) x).val with
      | false => have := ih found?; cost_omega
      | true =>
          dsimp only
          simp only [Cost.bind_cost]
          cases (allowM (entryMod e) x).val with
          | false => have := ih found?; cost_omega
          | true =>
              dsimp only
              cases found? with
              | none => have := ih (some e); cost_omega
              | some e0 =>
                  dsimp only
                  have hM : (modNameEqM (m := Cost) (entryMod e) (entryMod e0)).cost ≤
                      modNameStepBound (entryMod e) := by
                    have h := (modNameEqM_cost (entryMod e) (entryMod e0)).1
                    unfold modNameStepBound
                    omega
                  simp only [Cost.bind_cost]
                  cases (modNameEqM (m := Cost) (entryMod e) (entryMod e0)).val with
                  | true => have := ih (some e0); cost_omega
                  | false => cost_omega

theorem resolveVisibleUnqualM_val {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (entries : List α) (curMod : ModName) (specs : List V2ImportSpec) (x : Name) :
    (resolveVisibleUnqualM (m := Cost) entryMod entryName entries curMod specs x).val =
      resolveVisibleUnqual entryMod entryName entries curMod specs x := by
  have h1 : resolveVisibleUnqual entryMod entryName entries curMod specs x =
      (match findEntryModName entryMod entryName curMod x entries with
       | some e => LookupOutcome.localHit e
       | none => Id.run (findUniqueImportByM entryMod entryName
           (fun m n => pure (allowsImportName specs m n)) x none entries)) := rfl
  rw [h1]
  simp only [resolveVisibleUnqualM, resolveUnqualByM, Cost.bind_val,
    findEntryModNameM_val entryMod entryName curMod x entries]
  cases findEntryModName entryMod entryName curMod x entries with
  | some _ => rfl
  | none =>
      dsimp only
      exact findUniqueImportByM_val entryMod entryName
        (allowsImportNameM specs) (allowsImportName specs)
        (fun m n => allowsImportNameM_val specs m n) x none entries

theorem resolveVisibleUnqualM_cost {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (entries : List α) (curMod : ModName) (specs : List V2ImportSpec) (x : Name) :
    (resolveVisibleUnqualM (m := Cost) entryMod entryName entries curMod specs x).cost ≤
      resolveVisibleStepBound entryMod entries curMod specs x := by
  have hF := findEntryModNameM_cost entryMod entryName curMod x entries
  have hU := findUniqueImportByM_cost (x := x) entryMod entryName
    (allowsImportNameM specs) (importSpecsStepBound specs x)
    (fun m => allowsImportNameM_cost specs m x) none entries
  simp only [resolveVisibleUnqualM, resolveUnqualByM, resolveVisibleStepBound,
    Cost.bind_cost, Cost.tick_cost]
  cases (findEntryModNameM (m := Cost) entryMod entryName curMod x entries).val <;> cost_omega

/-! ## 3. Exact `collectV2AppM` spine-peeling count -/

private theorem collectV2AppAuxM_val : ∀ (e : V2Expr) (acc : List V2Expr),
    (collectV2AppAuxM (m := Cost) e acc).val = collectV2AppAux e acc
  | .app f u, acc => collectV2AppAuxM_val f (u :: acc)
  | e, acc => by
      cases e with
      | app f u => exact collectV2AppAuxM_val f (u :: acc)
      | _ => rfl

private theorem collectV2AppAuxM_cost : ∀ (e : V2Expr) (acc : List V2Expr),
    (collectV2AppAuxM (m := Cost) e acc).cost = v2AppDepth e + 1
  | .app f u, acc => by
      change 1 + (collectV2AppAuxM (m := Cost) f (u :: acc)).cost = v2AppDepth f + 1 + 1
      rw [collectV2AppAuxM_cost f (u :: acc)]
      omega
  | e, acc => by
      cases e with
      | app f u =>
          change 1 + (collectV2AppAuxM (m := Cost) f (u :: acc)).cost = v2AppDepth f + 1 + 1
          rw [collectV2AppAuxM_cost f (u :: acc)]
          omega
      | _ => rfl

theorem collectV2AppM_val (e : V2Expr) :
    (collectV2AppM (m := Cost) e).val = collectV2App e :=
  collectV2AppAuxM_val e []

theorem collectV2AppM_cost (e : V2Expr) :
    (collectV2AppM (m := Cost) e).cost = v2AppDepth e + 1 :=
  collectV2AppAuxM_cost e []

/-! ## 4. Monomorphic universe-level and structural self-call helpers -/

theorem sLvlEqM_val : ∀ (a b : SLvl),
    (sLvlEqM (m := Cost) a b).val = sLvlEq a b
  | .nat _, .nat _ => rfl
  | .nat _, .var _ | .nat _, .succ _ | .nat _, .lmax _ _ => rfl
  | .var x, .var y => nameEqM_val x y
  | .var _, .nat _ | .var _, .succ _ | .var _, .lmax _ _ => rfl
  | .succ l1, .succ l2 => sLvlEqM_val l1 l2
  | .succ _, .nat _ | .succ _, .var _ | .succ _, .lmax _ _ => rfl
  | .lmax a1 b1, .lmax a2 b2 => by
      have h1 : sLvlEq (.lmax a1 b1) (.lmax a2 b2) =
          (match sLvlEq a1 a2 with | true => sLvlEq b1 b2 | false => false) := rfl
      rw [h1]
      simp only [sLvlEqM, Cost.bind_val, sLvlEqM_val a1 a2]
      cases sLvlEq a1 a2 with
      | true => dsimp only; exact sLvlEqM_val b1 b2
      | false => rfl
  | .lmax _ _, .nat _ | .lmax _ _, .var _ | .lmax _ _, .succ _ => rfl

theorem sLvlEqM_cost : ∀ (a b : SLvl),
    (sLvlEqM (m := Cost) a b).cost ≤ sLvlStepBound a
  | .nat _, .nat _ | .nat _, .var _ | .nat _, .succ _ | .nat _, .lmax _ _ => by
      simp [sLvlEqM, sLvlStepBound]
  | .var x, .var y => by
      have hN := (nameEqM_cost x y).1
      simp only [sLvlEqM, sLvlStepBound, Cost.bind_cost, Cost.tick_cost]
      omega
  | .var _, .nat _ | .var _, .succ _ | .var _, .lmax _ _ => by
      simp [sLvlEqM, sLvlStepBound]
  | .succ l1, .succ l2 => by
      have ih := sLvlEqM_cost l1 l2
      simp only [sLvlEqM, sLvlStepBound, Cost.bind_cost, Cost.tick_cost]
      omega
  | .succ _, .nat _ | .succ _, .var _ | .succ _, .lmax _ _ => by
      simp [sLvlEqM, sLvlStepBound]
  | .lmax a1 b1, .lmax a2 b2 => by
      have ih1 := sLvlEqM_cost a1 a2
      have ih2 := sLvlEqM_cost b1 b2
      simp only [sLvlEqM, sLvlStepBound, Cost.bind_cost, Cost.tick_cost]
      cases (sLvlEqM (m := Cost) a1 a2).val <;> cost_omega
  | .lmax _ _, .nat _ | .lmax _ _, .var _ | .lmax _ _, .succ _ => by
      simp [sLvlEqM, sLvlStepBound]

theorem sLvlListEqM_val : ∀ (as bs : List SLvl),
    (sLvlListEqM (m := Cost) as bs).val = sLvlListEq as bs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      have h1 : sLvlListEq (a :: as) (b :: bs) =
          (match sLvlEq a b with | true => sLvlListEq as bs | false => false) := rfl
      rw [h1]
      simp only [sLvlListEqM, Cost.bind_val, sLvlEqM_val a b]
      cases sLvlEq a b with
      | true => dsimp only; exact sLvlListEqM_val as bs
      | false => rfl

private theorem sLvlListFold_pos (as : List SLvl) :
    1 ≤ as.foldr (fun l acc => sLvlStepBound l + 1 + acc) 1 := by
  induction as with
  | nil => simp
  | cons _ _ ih => simp only [List.foldr_cons]; omega

theorem sLvlListEqM_cost : ∀ (as bs : List SLvl),
    (sLvlListEqM (m := Cost) as bs).cost ≤ as.foldr (fun l acc => sLvlStepBound l + 1 + acc) 1
  | [], [] | [], _ :: _ => by simp [sLvlListEqM]
  | _ :: as, [] => by
      have hPos := sLvlListFold_pos as
      simp only [sLvlListEqM, List.foldr_cons, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
      omega
  | a :: as, b :: bs => by
      have hE := sLvlEqM_cost a b
      have ih := sLvlListEqM_cost as bs
      have hPos := sLvlListFold_pos as
      simp only [sLvlListEqM, List.foldr_cons, Cost.bind_cost, Cost.tick_cost]
      cases (sLvlEqM (m := Cost) a b).val <;> cost_omega

theorem sLvlListLenEqM_val : ∀ (ls : List SLvl) (k : Nat),
    (sLvlListLenEqM (m := Cost) ls k).val = sLvlListLenEq ls k
  | [], 0 | [], _ + 1 | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => sLvlListLenEqM_val rest k

theorem sLvlListLenEqM_cost : ∀ (ls : List SLvl) (k : Nat),
    (sLvlListLenEqM (m := Cost) ls k).cost ≤ ls.length + 1
  | [], 0 | [], _ + 1 | _ :: _, 0 => by simp [sLvlListLenEqM]
  | _ :: rest, k + 1 => by
      have ih := sLvlListLenEqM_cost rest k
      simp only [sLvlListLenEqM, List.length_cons, Cost.bind_cost, Cost.tick_cost]
      omega

private theorem sLvlVarsFold_pos (ps : List Name) :
    1 ≤ ps.foldr (fun p acc => p.length + 2 + acc) 1 := by
  induction ps with
  | nil => simp
  | cons _ _ ih => simp only [List.foldr_cons]; omega

private theorem sLvlVarsEqM_val : ∀ (ls : List SLvl) (ps : List Name),
    (sLvlVarsEqM (m := Cost) ls ps).val = sLvlVarsEq ls ps
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | .nat _ :: _, _ :: _ | .succ _ :: _, _ :: _ | .lmax _ _ :: _, _ :: _ => rfl
  | .var x :: ls, p :: ps => by
      have h1 : sLvlVarsEq (.var x :: ls) (p :: ps) =
          (match nameEq x p with | true => sLvlVarsEq ls ps | false => false) := rfl
      rw [h1]
      simp only [sLvlVarsEqM, Cost.bind_val, nameEqM_val x p]
      cases nameEq x p with
      | true => dsimp only; exact sLvlVarsEqM_val ls ps
      | false => rfl

private theorem sLvlVarsEqM_cost : ∀ (ls : List SLvl) (ps : List Name),
    (sLvlVarsEqM (m := Cost) ls ps).cost ≤ ps.foldr (fun p acc => p.length + 2 + acc) 1
  | [], [] | _ :: _, [] => by simp [sLvlVarsEqM]
  | [], _ :: ps => by
      have hPos := sLvlVarsFold_pos ps
      simp only [sLvlVarsEqM, List.foldr_cons, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
      omega
  | .nat _ :: _, _ :: ps | .succ _ :: _, _ :: ps | .lmax _ _ :: _, _ :: ps => by
      have hPos := sLvlVarsFold_pos ps
      simp only [sLvlVarsEqM, List.foldr_cons, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
      omega
  | .var x :: ls, p :: ps => by
      have hN := (nameEqM_cost x p).1
      have ih := sLvlVarsEqM_cost ls ps
      have hPos := sLvlVarsFold_pos ps
      simp only [sLvlVarsEqM, List.foldr_cons, Cost.bind_cost, Cost.tick_cost]
      cases (nameEqM (m := Cost) x p).val <;> cost_omega

theorem recLvlsMatchM_val (selfLvlParams : List Name) (v2Lvls? : Option (List SLvl)) :
    (recLvlsMatchM (m := Cost) selfLvlParams v2Lvls?).val = recLvlsMatch selfLvlParams v2Lvls? := by
  cases v2Lvls? with
  | none => rfl
  | some ls => exact sLvlVarsEqM_val ls selfLvlParams

theorem recLvlsMatchM_cost (selfLvlParams : List Name) (v2Lvls? : Option (List SLvl)) :
    (recLvlsMatchM (m := Cost) selfLvlParams v2Lvls?).cost ≤ recLvlsMatchBound selfLvlParams := by
  have hPos := sLvlVarsFold_pos selfLvlParams
  cases v2Lvls? with
  | none =>
      simp only [recLvlsMatchM, recLvlsMatchBound, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
      omega
  | some ls =>
      have hV := sLvlVarsEqM_cost ls selfLvlParams
      simp only [recLvlsMatchM, recLvlsMatchBound, Cost.bind_cost, Cost.tick_cost]
      omega

private theorem matchRecArgsBound_pos (scrutName recVar : Name) : ∀ (ps : List Name),
    1 ≤ matchRecArgsBound scrutName recVar ps
  | [] => Nat.le_refl 1
  | _ :: ps => by
      have ih := matchRecArgsBound_pos scrutName recVar ps
      simp only [matchRecArgsBound]
      omega

theorem matchRecArgsM_val (scrutName recVar : Name) :
    ∀ (ps : List Name) (as : List V2Expr),
      (matchRecArgsM (m := Cost) scrutName recVar ps as).val = matchRecArgs scrutName recVar ps as
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl
  | p :: ps, e :: as => by
      cases e with
      | var a lvls? =>
          cases lvls? with
          | some _ => rfl
          | none =>
              have ih := matchRecArgsM_val scrutName recVar ps as
              have h1 : matchRecArgs scrutName recVar (p :: ps) (.var a none :: as) =
                  (match nameEq a wildcardName with
                   | true => false
                   | false =>
                       match nameEq p scrutName with
                       | true =>
                           match nameEq a recVar with
                           | true => matchRecArgs scrutName recVar ps as
                           | false => false
                       | false =>
                           match nameEq a p with
                           | true => matchRecArgs scrutName recVar ps as
                           | false => false) := rfl
              rw [h1]
              simp only [matchRecArgsM, Cost.bind_val, nameEqM_val a wildcardName]
              cases nameEq a wildcardName with
              | true => rfl
              | false =>
                  dsimp only
                  simp only [Cost.bind_val, nameEqM_val p scrutName]
                  cases nameEq p scrutName with
                  | true =>
                      dsimp only
                      simp only [Cost.bind_val, nameEqM_val a recVar]
                      cases nameEq a recVar with
                      | true => dsimp only; exact ih
                      | false => rfl
                  | false =>
                      dsimp only
                      simp only [Cost.bind_val, nameEqM_val a p]
                      cases nameEq a p with
                      | true => dsimp only; exact ih
                      | false => rfl
      | _ => rfl

theorem matchRecArgsM_cost (scrutName recVar : Name) :
    ∀ (ps : List Name) (as : List V2Expr),
      (matchRecArgsM (m := Cost) scrutName recVar ps as).cost ≤
        matchRecArgsBound scrutName recVar ps
  | [], [] | [], _ :: _ => by simp [matchRecArgsM, matchRecArgsBound]
  | _ :: ps, [] => by
      have hPos := matchRecArgsBound_pos scrutName recVar ps
      simp only [matchRecArgsM, matchRecArgsBound, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
      omega
  | p :: ps, e :: as => by
      have hPos := matchRecArgsBound_pos scrutName recVar ps
      cases e with
      | var a lvls? =>
          cases lvls? with
          | some _ =>
              simp only [matchRecArgsM, matchRecArgsBound, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
              omega
          | none =>
              have hW : (nameEqM (m := Cost) a wildcardName).cost ≤ 2 := by
                have h := (nameEqM_cost a wildcardName).1
                have hwl : wildcardName.length = 1 := rfl
                omega
              have hS := (nameEqM_cost p scrutName).1
              have hR := (nameEqM_cost a recVar).1
              have hP := (nameEqM_cost a p).1
              have ih := matchRecArgsM_cost scrutName recVar ps as
              simp only [matchRecArgsM, matchRecArgsBound, Cost.bind_cost, Cost.tick_cost]
              cases (nameEqM (m := Cost) a wildcardName).val with
              | true => cost_omega
              | false =>
                  dsimp only
                  simp only [Cost.bind_cost]
                  cases (nameEqM (m := Cost) p scrutName).val with
                  | true =>
                      dsimp only
                      simp only [Cost.bind_cost]
                      cases (nameEqM (m := Cost) a recVar).val <;> cost_omega
                  | false =>
                      dsimp only
                      simp only [Cost.bind_cost]
                      cases (nameEqM (m := Cost) a p).val <;> cost_omega
      | _ =>
          simp only [matchRecArgsM, matchRecArgsBound, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost]
          omega

/-! ## 5. `V2MetaEnv` entry mode-length bounds -/

private theorem mem_modes_le {entry : V2MetaEntry} :
    ∀ {env : V2MetaEnv}, entry ∈ env → entry.modes.length ≤ metaMaxModesLen env
  | _ :: _, .head _ => by simp only [metaMaxModesLen]; omega
  | _ :: _, .tail _ h => by
      have ih := mem_modes_le h
      simp only [metaMaxModesLen]
      omega

private theorem findEntryModNameM_mem (mod : ModName) (x : Name) (outer : V2MetaEnv)
    {entry : V2MetaEntry} :
    ∀ (entries : V2MetaEnv),
      (∀ e ∈ entries, e ∈ outer) →
      (findEntryModNameM (m := Cost) (·.mod) (·.name) mod x entries).val = some entry →
      entry ∈ outer
  | [], _, h => nomatch h
  | e :: rest, hSub, h => by
      simp only [findEntryModNameM, Cost.bind_val] at h
      have hSub' : ∀ e' ∈ rest, e' ∈ outer := fun e' hm => hSub e' (List.mem_cons_of_mem e hm)
      cases hn : (nameEqM (m := Cost) e.name x).val <;> rw [hn] at h <;> dsimp only at h
      · exact findEntryModNameM_mem mod x outer rest hSub' h
      · simp only [Cost.bind_val] at h
        cases hm : (modNameEqM (m := Cost) e.mod mod).val <;> rw [hm] at h <;> dsimp only at h
        · exact findEntryModNameM_mem mod x outer rest hSub' h
        · cases h
          exact hSub entry List.mem_cons_self

theorem findEntryModName_modes_le (mod : ModName) (x : Name) (env : V2MetaEnv)
    {entry : V2MetaEntry}
    (h : findEntryModName (·.mod) (·.name) mod x env = some entry) :
    entry.modes.length ≤ metaMaxModesLen env := by
  rw [← findEntryModNameM_val (·.mod) (·.name) mod x env] at h
  exact mem_modes_le (findEntryModNameM_mem mod x env env (fun _ hm => hm) h)

private theorem findUniqueImportByM_mem (specs : List V2ImportSpec) (x : Name)
    (outer : V2MetaEnv) {entry : V2MetaEntry} :
    ∀ (entries : V2MetaEnv) (found? : Option V2MetaEntry),
      (∀ e0, found? = some e0 → e0 ∈ outer) →
      (∀ e ∈ entries, e ∈ outer) →
      (findUniqueImportByM (m := Cost) (·.mod) (·.name) (allowsImportNameM specs) x found? entries).val.hit? =
        some entry →
      entry ∈ outer
  | [], none, _, _, h => nomatch h
  | [], some _, hF, _, h => by
      cases h
      exact hF entry rfl
  | e :: rest, found?, hF, hSub, h => by
      simp only [findUniqueImportByM, Cost.bind_val] at h
      have hSub' : ∀ e' ∈ rest, e' ∈ outer := fun e' hm => hSub e' (List.mem_cons_of_mem e hm)
      cases hn : (nameEqM (m := Cost) e.name x).val <;> rw [hn] at h <;> dsimp only at h
      · exact findUniqueImportByM_mem specs x outer rest found? hF hSub' h
      · simp only [Cost.bind_val] at h
        cases ha : (allowsImportNameM (m := Cost) specs e.mod x).val <;> rw [ha] at h <;> dsimp only at h
        · exact findUniqueImportByM_mem specs x outer rest found? hF hSub' h
        · cases hf : found? <;> rw [hf] at h <;> dsimp only at h
          · exact findUniqueImportByM_mem specs x outer rest (some e)
              (fun _ hEq => by cases hEq; exact hSub e List.mem_cons_self) hSub' h
          · rename_i e0
            simp only [Cost.bind_val] at h
            cases hm : (modNameEqM (m := Cost) e.mod e0.mod).val <;> rw [hm] at h <;> dsimp only at h
            · cases h
            · exact findUniqueImportByM_mem specs x outer rest (some e0)
                (fun e1 hEq => hF e1 (hf.trans hEq)) hSub' h

theorem resolveVisibleUnqual_modes_le (env : V2MetaEnv) (curMod : ModName)
    (specs : List V2ImportSpec) (x : Name) {entry : V2MetaEntry}
    (h : (resolveVisibleUnqual (·.mod) (·.name) env curMod specs x).hit? = some entry) :
    entry.modes.length ≤ metaMaxModesLen env := by
  rw [← resolveVisibleUnqualM_val (·.mod) (·.name) env curMod specs x] at h
  simp only [resolveVisibleUnqualM, resolveUnqualByM, Cost.bind_val] at h
  cases hF : (findEntryModNameM (m := Cost) (·.mod) (·.name) curMod x env).val <;>
    rw [hF] at h <;> dsimp only at h
  · exact mem_modes_le (findUniqueImportByM_mem specs x env env none
      (fun _ hN => nomatch hN) (fun _ hm => hm) h)
  · cases h
    exact mem_modes_le (findEntryModNameM_mem curMod x env env (fun _ hm => hm) hF)

end Feijoa.Frontend.V2

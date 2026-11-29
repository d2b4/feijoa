import Feijoa.Frontend.V2.AST

/-!
# Named Structures (`structure` / `extends` / `.field`) (`Feijoa.Frontend.V2.Struct`, `M10.3`)

Pure, total specification for `V2` named structures over right-nested dependent `Σ` types:
1. `expandStructDecl`: deterministically expands a parsed `V2StructDecl` into ordinary `V2Decl`s:
   - `def S.{ls} params : retTy := <nested Σ>` (folded named type head, carrying `structMeta?`)
   - `def S_mk.{ls} {params} (f1 : A1) ... (fk : Ak) : @S.{ls} params := (f1, (f2, ... fk))`
   - `def S_<f_i>.{ls} {params} (self : @S.{ls} params) : A_i[proj_j self / f_j] := proj_i self`
     for every `extends` parent field and own field.
2. `resolveStructField`: deterministic inheritance-chain lookup shared by both `Elab.lean` and
   `Validate.lean` (rejecting unknown, ambiguous diamond, and unimported parent fields).
3. Specification theorems (`pickFreshSelfName_fresh`, `expandStructDecl_names`,
   `expandStructDecl_head`, `expandStructDecl_proj_modes`) proved strictly within `[propext]`.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-- One own field `name : ty` inside a `structure ... where ... end` declaration. -/
structure V2StructField where
  span : Span
  name : Name
  ty : V2Expr
  deriving Repr

/-- One `extends` parent `[fieldName :] Parent args...` on a `structure` declaration. -/
structure V2StructParent where
  span : Span
  fieldName : Name
  parentMod? : Option ModName := none
  parentName : Name
  ty : V2Expr
  deriving Repr

/-- Parsed `structure` declaration prior to deterministic expansion into `V2Decl`s. -/
structure V2StructDecl where
  span : Span
  name : Name
  levelParams : List Name := []
  params : List V2Param
  retTy : V2Expr
  parents : List V2StructParent := []
  fields : List V2StructField
  deriving Repr

/-- Canonical constructor declaration name `S_mk`. -/
def structMkName (sName : Name) : Name :=
  sName ++ ['_', 'm', 'k']

/-- Canonical projection declaration name `S_<field>`. -/
def structProjName (sName field : Name) : Name :=
  sName ++ ['_'] ++ field

/-- Default parent field name `to<Parent>`. -/
def defaultParentFieldName (parentName : Name) : Name :=
  ['t', 'o'] ++ parentName

/-! ## 1. Capture-Free Fresh `self` Binder Selection -/

private def digitCharStruct (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

private theorem digitCharStruct_inj {a b : Nat} (ha : a < 10) (hb : b < 10)
    (h : digitCharStruct a = digitCharStruct b) : a = b := by
  have : ∀ x y : Fin 10, digitCharStruct x.val = digitCharStruct y.val → x = y := by decide
  exact congrArg Fin.val (this ⟨a, ha⟩ ⟨b, hb⟩ h)

private def natDigitsRev (n : Nat) : List Char :=
  if h : n = 0 then []
  else digitCharStruct (n % 10) :: natDigitsRev (n / 10)
termination_by n
decreasing_by omega

private theorem natDigitsRev_inj : ∀ a b : Nat, natDigitsRev a = natDigitsRev b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b heq
      unfold natDigitsRev at heq
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · omega
      · simp only [ha, hb, ↓reduceDIte] at heq; cases heq
      · simp only [ha, hb, ↓reduceDIte] at heq; cases heq
      · simp only [ha, hb, ↓reduceDIte, List.cons.injEq] at heq
        have hmod := digitCharStruct_inj (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) heq.1
        have hdiv := ih (a / 10) (by omega) (b / 10) heq.2
        omega

private def natToCharsStruct (n : Nat) : List Char :=
  match n with
  | 0 => ['0']
  | k + 1 => (natDigitsRev (k + 1)).reverse

private theorem natToCharsStruct_inj {a b : Nat} (h : natToCharsStruct a = natToCharsStruct b) : a = b := by
  cases a with
  | zero =>
      cases b with
      | zero => rfl
      | succ k =>
          simp only [natToCharsStruct] at h
          have hrev : natDigitsRev (k + 1) = ['0'] := by
            have := congrArg List.reverse h
            simpa using this.symm
          unfold natDigitsRev at hrev
          simp only [Nat.add_one_ne_zero, ↓reduceDIte, List.cons.injEq] at hrev
          have hq : (k + 1) / 10 = 0 := by
            cases hdiv : (k + 1) / 10 with
            | zero => rfl
            | succ m =>
                rw [hdiv] at hrev
                have hne := hrev.2
                unfold natDigitsRev at hne
                simp only [Nat.add_one_ne_zero, ↓reduceDIte] at hne
                cases hne
          have hr : (k + 1) % 10 = 0 :=
            digitCharStruct_inj (Nat.mod_lt _ (by omega)) (by omega) hrev.1
          omega
  | succ k =>
      cases b with
      | zero =>
          simp only [natToCharsStruct] at h
          have hrev : natDigitsRev (k + 1) = ['0'] := by
            have := congrArg List.reverse h
            simpa using this
          unfold natDigitsRev at hrev
          simp only [Nat.add_one_ne_zero, ↓reduceDIte, List.cons.injEq] at hrev
          have hq : (k + 1) / 10 = 0 := by
            cases hdiv : (k + 1) / 10 with
            | zero => rfl
            | succ m =>
                rw [hdiv] at hrev
                have hne := hrev.2
                unfold natDigitsRev at hne
                simp only [Nat.add_one_ne_zero, ↓reduceDIte] at hne
                cases hne
          have hr : (k + 1) % 10 = 0 :=
            digitCharStruct_inj (Nat.mod_lt _ (by omega)) (by omega) hrev.1
          omega
      | succ m =>
          simp only [natToCharsStruct] at h
          have hrev : natDigitsRev (k + 1) = natDigitsRev (m + 1) := by
            have := congrArg List.reverse h
            simpa using this
          exact natDigitsRev_inj (k + 1) (m + 1) hrev

/-- Candidate `self` binder names: `"self"`, `"_s0"`, `"_s1"`, ... -/
def selfCandName (k : Nat) : Name :=
  match k with
  | 0 => ['s', 'e', 'l', 'f']
  | n + 1 => ['_', 's'] ++ natToCharsStruct n

theorem selfCandName_inj {a b : Nat} (h : selfCandName a = selfCandName b) : a = b := by
  cases a with
  | zero =>
      cases b with
      | zero => rfl
      | succ n => simp [selfCandName] at h
  | succ m =>
      cases b with
      | zero => simp [selfCandName] at h
      | succ n =>
          simp only [selfCandName, List.cons_append, List.nil_append, List.cons.injEq] at h
          exact congrArg Nat.succ (natToCharsStruct_inj h.2.2)

theorem selfCandName_ne_wildcard (k : Nat) : selfCandName k ≠ wildcardName := by
  cases k <;> simp [selfCandName, wildcardName]

private def nameInList (x : Name) : List Name → Bool
  | [] => false
  | y :: ys => nameEq x y || nameInList x ys

private theorem nameInList_true_iff {x : Name} :
    ∀ {xs : List Name}, nameInList x xs = true ↔ x ∈ xs
  | [] => by simp [nameInList]
  | y :: ys => by
      simp only [nameInList, Bool.or_eq_true, nameEq_true_iff, nameInList_true_iff, List.mem_cons]

private def pickSelfLoop (avoid : List Name) : Nat → Nat → Name
  | 0, k => selfCandName k
  | fuel + 1, k =>
      let cand := selfCandName k
      if nameInList cand avoid then pickSelfLoop avoid fuel (k + 1)
      else cand

/-- Pick a fresh `self` binder name guaranteed not to appear in `avoid` (and never `_`). -/
def pickFreshSelfName (avoid : List Name) : Name :=
  pickSelfLoop avoid (avoid.length + 1) 0

private theorem pickSelfLoop_not_mem (avoid : List Name) :
    ∀ (fuel k : Nat),
      (avoid.filter (fun x => (List.range fuel).any (fun j => nameEq x (selfCandName (k + j))))).length < fuel →
      pickSelfLoop avoid fuel k ∉ avoid := by
  intro fuel
  induction fuel with
  | zero => intro _ h; omega
  | succ fuel ih =>
      intro k hlt
      simp only [pickSelfLoop]
      cases hmem : nameInList (selfCandName k) avoid with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro hin
          have := nameInList_true_iff.mpr hin
          rw [this] at hmem; cases hmem
      | true =>
          simp only [↓reduceIte]
          apply ih (k + 1)
          have hin : selfCandName k ∈ avoid := nameInList_true_iff.mp hmem
          have hsub :
              ∀ (xs : List Name),
                (xs.filter (fun x => (List.range fuel).any (fun j => nameEq x (selfCandName (k + 1 + j))))).length +
                (if selfCandName k ∈ xs then 1 else 0) ≤
                (xs.filter (fun x => (List.range (fuel + 1)).any (fun j => nameEq x (selfCandName (k + j))))).length := by
            intro xs
            induction xs with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.filter_cons, List.mem_cons]
                have hrange : ∀ z,
                    (List.range (fuel + 1)).any (fun j => nameEq z (selfCandName (k + j))) =
                    (nameEq z (selfCandName k) || (List.range fuel).any (fun j => nameEq z (selfCandName (k + 1 + j)))) := by
                  intro z
                  rw [List.range_succ_eq_map, List.any_cons, List.any_map]
                  simp only [Nat.add_zero, Function.comp_def]
                  congr 1
                  congr 1
                  funext j
                  have : k + (j + 1) = k + 1 + j := by omega
                  rw [this]
                rw [hrange y]
                by_cases hy : y = selfCandName k
                · subst hy
                  have hnot : (List.range fuel).any (fun j => nameEq (selfCandName k) (selfCandName (k + 1 + j))) = false := by
                    rw [List.any_eq_false]
                    intro j _
                    simp only [Bool.not_eq_true]
                    cases hEq : nameEq (selfCandName k) (selfCandName (k + 1 + j)) with
                    | false => rfl
                    | true =>
                        have := selfCandName_inj (nameEq_true_iff.mp hEq)
                        omega
                  have heqT : nameEq (selfCandName k) (selfCandName k) = true := nameEq_true_iff.mpr rfl
                  rw [hnot, heqT]
                  simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.length_cons, true_or]
                  have hmono :
                      (ys.filter (fun x => (List.range fuel).any (fun j => nameEq x (selfCandName (k + 1 + j))))).length ≤
                      (ys.filter (fun x => (List.range (fuel + 1)).any (fun j => nameEq x (selfCandName (k + j))))).length := by
                    by_cases hys : selfCandName k ∈ ys <;> simp only [hys, ↓reduceIte] at ihy <;> omega
                  omega
                · have heqF : nameEq y (selfCandName k) = false := by
                    cases hEq : nameEq y (selfCandName k) with
                    | false => rfl
                    | true => exact absurd (nameEq_true_iff.mp hEq) hy
                  rw [heqF, Bool.false_or]
                  have hmemEq : (selfCandName k = y ∨ selfCandName k ∈ ys) ↔ selfCandName k ∈ ys := by
                    constructor
                    · intro h; cases h with | inl h' => exact absurd h'.symm hy | inr h' => exact h'
                    · exact Or.inr
                  simp only [hmemEq]
                  cases htail : (List.range fuel).any (fun j => nameEq y (selfCandName (k + 1 + j))) <;>
                    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
          have h1 := hsub avoid
          simp only [hin, ↓reduceIte] at h1
          omega

/-- `pickFreshSelfName avoid` never collides with any name in `avoid` (strictly `[propext]`). -/
theorem pickFreshSelfName_fresh (avoid : List Name) :
    pickFreshSelfName avoid ∉ avoid := by
  unfold pickFreshSelfName
  apply pickSelfLoop_not_mem
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem pickFreshSelfName_ne_wildcard (avoid : List Name) :
    pickFreshSelfName avoid ≠ wildcardName := by
  unfold pickFreshSelfName
  have aux : ∀ fuel k, pickSelfLoop avoid fuel k ≠ wildcardName := by
    intro fuel
    induction fuel with
    | zero => intro k; exact selfCandName_ne_wildcard k
    | succ fuel ih =>
        intro k
        simp only [pickSelfLoop]
        split
        · exact ih (k + 1)
        · exact selfCandName_ne_wildcard k
  exact aux _ _

/-! ## 2. Collecting All Names and Capture-Free Field Substitution -/

private def v2PatNames : V2Pat → List Name
  | .pSucc k | .pInl k | .pInr k | .pMerid k _ | .pInTrunc k => [k]
  | .pCons h t => [h, t]
  | _ => []

mutual
  /-- Collect every term identifier occurring (free or bound) in a `V2Expr`. -/
  def v2ExprAllNames : V2Expr → List Name
    | .var x _ | .noImpVar x _ => [x]
    | .leaf _ | .qvar _ _ _ | .noImpQVar _ _ _ | .hole _ | .byTactics _ => []
    | .unOp _ a | .plam _ a | .proj a _ => v2ExprAllNames a
    | .binOp _ a b | .arrow a b | .prod a b | .app a b | .eqPath a b
    | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b =>
        v2ExprAllNames a ++ v2ExprAllNames b
    | .pi _ x a b | .sigma x a b | .cPi x a b | .cSigma x a b =>
        x :: (v2ExprAllNames a ++ v2ExprAllNames b)
    | .quot a x y r | .cQuot a x y r =>
        x :: y :: (v2ExprAllNames a ++ v2ExprAllNames r)
    | .lam x a? b => x :: (v2OptAllNames a? ++ v2ExprAllNames b)
    | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .path a b c
    | .quotEq a b c _ | .glue _ a b c | .cGlue _ a b c | .unglue _ a b c
    | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c =>
        v2ExprAllNames a ++ v2ExprAllNames b ++ v2ExprAllNames c
    | .coeId _ a b c _ _ d | .quotTrunc a b c d _ _ =>
        v2ExprAllNames a ++ v2ExprAllNames b ++ v2ExprAllNames c ++ v2ExprAllNames d
    | .coeQuot _ A x y R _ _ b =>
        x :: y :: (v2ExprAllNames A ++ v2ExprAllNames R ++ v2ExprAllNames b)
    | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
        v2ExprAllNames a ++ v2ExprAllNames b ++ v2ExprAllNames c ++ v2ExprAllNames d ++ v2ExprAllNames e
    | .glueP f? g? c _ =>
        v2OptAllNames f? ++ v2OptAllNames g? ++ v2ExprAllNames c
    | .coePushout _ A B C f g _ _ b =>
        v2ExprAllNames A ++ v2ExprAllNames B ++ v2ExprAllNames C ++
        v2ExprAllNames f ++ v2ExprAllNames g ++ v2ExprAllNames b
    | .emptyRec m? t => v2MotiveAllNames m? ++ v2ExprAllNames t
    | .boolRec m? t u0 u1 => v2MotiveAllNames m? ++ v2ExprAllNames t ++ v2ExprAllNames u0 ++ v2ExprAllNames u1
    | .natRec m? z k r s t =>
        k :: r :: (v2MotiveAllNames m? ++ v2ExprAllNames z ++ v2ExprAllNames s ++ v2ExprAllNames t)
    | .sumRec m? a u b w t =>
        a :: b :: (v2MotiveAllNames m? ++ v2ExprAllNames u ++ v2ExprAllNames w ++ v2ExprAllNames t)
    | .listRec m? z h t r c xs =>
        h :: t :: r :: (v2MotiveAllNames m? ++ v2ExprAllNames z ++ v2ExprAllNames c ++ v2ExprAllNames xs)
    | .s1Rec m? b _ l sc => v2MotiveAllNames m? ++ v2ExprAllNames b ++ v2ExprAllNames l ++ v2ExprAllNames sc
    | .suspRec m? nT sT a _ m sc =>
        a :: (v2MotiveAllNames m? ++ v2ExprAllNames nT ++ v2ExprAllNames sT ++ v2ExprAllNames m ++ v2ExprAllNames sc)
    | .truncRec m? a f sq sc =>
        a :: (v2MotiveAllNames m? ++ v2ExprAllNames f ++ v2ExprAllNames sq ++ v2ExprAllNames sc)
    | .idRec y p C A a0 dT e =>
        y :: p :: (v2ExprAllNames C ++ v2ExprAllNames A ++ v2ExprAllNames a0 ++ v2ExprAllNames dT ++ v2ExprAllNames e)
    | .quotRec m? a f eq tr sc =>
        a :: (v2MotiveAllNames m? ++ v2ExprAllNames f ++ v2ExprAllNames eq ++ v2ExprAllNames tr ++ v2ExprAllNames sc)
    | .pushoutRec m? a fl b fr c _ fg sc =>
        a :: b :: c :: (v2MotiveAllNames m? ++ v2ExprAllNames fl ++ v2ExprAllNames fr ++ v2ExprAllNames fg ++ v2ExprAllNames sc)
    | .letIn x ty? e body => x :: (v2OptAllNames ty? ++ v2ExprAllNames e ++ v2ExprAllNames body)
    | .matchExpr sc m? brs => v2ExprAllNames sc ++ v2MotiveAllNames m? ++ v2BranchesAllNames brs

  def v2OptAllNames : Option V2Expr → List Name
    | none => []
    | some e => v2ExprAllNames e

  def v2MotiveAllNames : Option (Name × V2Expr) → List Name
    | none => []
    | some (x, C) => x :: v2ExprAllNames C

  def v2BranchesAllNames : List (V2Pat × V2Expr) → List Name
    | [] => []
    | (p, b) :: rest => v2PatNames p ++ v2ExprAllNames b ++ v2BranchesAllNames rest
end

private def dropName (x : Name) (env : List (Name × V2Expr)) : List (Name × V2Expr) :=
  if nameEq x wildcardName then env
  else env.filter (fun p => !nameEq p.1 x)

private def dropNames (xs : List Name) (env : List (Name × V2Expr)) : List (Name × V2Expr) :=
  xs.foldl (fun acc x => dropName x acc) env

private def lookupSubst (x : Name) : List (Name × V2Expr) → Option V2Expr
  | [] => none
  | (k, v) :: rest => if nameEq x k then some v else lookupSubst x rest

mutual
  /-- Capture-free substitution of earlier structure field names by `fst`/`snd` projections on a
      fresh `self` variable (stopping under any binder that shadows a field name). -/
  def v2SubstFields (env : List (Name × V2Expr)) : V2Expr → V2Expr
    | .var x none =>
        match lookupSubst x env with
        | some rep => rep
        | none => .var x none
    | .var x (some ls) => .var x (some ls)
    | .leaf l => .leaf l
    | .qvar (hd :: rest) last none =>
        match lookupSubst hd env with
        | some rep => (rest ++ [last]).foldl .proj rep
        | none => .qvar (hd :: rest) last none
    | .qvar m x ls => .qvar m x ls
    | .noImpVar x ls => .noImpVar x ls
    | .noImpQVar m x ls => .noImpQVar m x ls
    | .hole h => .hole h
    | .byTactics ts => .byTactics ts
    | .unOp op a => .unOp op (v2SubstFields env a)
    | .binOp op a b => .binOp op (v2SubstFields env a) (v2SubstFields env b)
    | .proj a f => .proj (v2SubstFields env a) f
    | .plam i b => .plam i (v2SubstFields env b)
    | .arrow a b => .arrow (v2SubstFields env a) (v2SubstFields env b)
    | .prod a b => .prod (v2SubstFields env a) (v2SubstFields env b)
    | .app a b => .app (v2SubstFields env a) (v2SubstFields env b)
    | .eqPath a b => .eqPath (v2SubstFields env a) (v2SubstFields env b)
    | .pi m x a b => .pi m x (v2SubstFields env a) (v2SubstFields (dropName x env) b)
    | .sigma x a b => .sigma x (v2SubstFields env a) (v2SubstFields (dropName x env) b)
    | .cPi x a b => .cPi x (v2SubstFields env a) (v2SubstFields (dropName x env) b)
    | .cSigma x a b => .cSigma x (v2SubstFields env a) (v2SubstFields (dropName x env) b)
    | .quot a x y r => .quot (v2SubstFields env a) x y (v2SubstFields (dropName y (dropName x env)) r)
    | .cQuot a x y r => .cQuot (v2SubstFields env a) x y (v2SubstFields (dropName y (dropName x env)) r)
    | .lam x a? b => .lam x (v2OptSubstFields env a?) (v2SubstFields (dropName x env) b)
    | .pathP i a b c => .pathP i (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
    | .cPathP i a b c => .cPathP i (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
    | .id a b c => .id (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
    | .cId a b c => .cId (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
    | .path a b c => .path (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
    | .quotEq a b c r => .quotEq (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c) r
    | .quotTrunc a b c d r s =>
        .quotTrunc (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c) (v2SubstFields env d) r s
    | .pushout a b c f g =>
        .pushout (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
          (v2SubstFields env f) (v2SubstFields env g)
    | .cPushout a b c f g =>
        .cPushout (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
          (v2SubstFields env f) (v2SubstFields env g)
    | .glueP f? g? c r =>
        .glueP (v2OptSubstFields env f?) (v2OptSubstFields env g?) (v2SubstFields env c) r
    | .split φ a ψ b => .split φ (v2SubstFields env a) ψ (v2SubstFields env b)
    | .glue φ a b c => .glue φ (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
    | .cGlue φ a b c => .cGlue φ (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
    | .glueTm φ a b c d e =>
        .glueTm φ (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
          (v2SubstFields env d) (v2SubstFields env e)
    | .unglue φ a b c => .unglue φ (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c)
    | .coe i a r r' b => .coe i (v2SubstFields env a) r r' (v2SubstFields env b)
    | .coeSusp i a r r' b => .coeSusp i (v2SubstFields env a) r r' (v2SubstFields env b)
    | .coeTrunc i a r r' b => .coeTrunc i (v2SubstFields env a) r r' (v2SubstFields env b)
    | .coeId i a b c r r' d =>
        .coeId i (v2SubstFields env a) (v2SubstFields env b) (v2SubstFields env c) r r' (v2SubstFields env d)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (v2SubstFields env A) x y (v2SubstFields (dropName y (dropName x env)) R) r r' (v2SubstFields env b)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (v2SubstFields env A) (v2SubstFields env B) (v2SubstFields env C)
          (v2SubstFields env f) (v2SubstFields env g) r r' (v2SubstFields env b)
    | .com i a r r' φ j t b => .com i (v2SubstFields env a) r r' φ j (v2SubstFields env t) (v2SubstFields env b)
    | .fhcom a r r' φ j t b => .fhcom (v2SubstFields env a) r r' φ j (v2SubstFields env t) (v2SubstFields env b)
    | .hcom a r r' φ j t b => .hcom (v2SubstFields env a) r r' φ j (v2SubstFields env t) (v2SubstFields env b)
    | .emptyRec m? t => .emptyRec (v2MotiveSubstFields env m?) (v2SubstFields env t)
    | .boolRec m? t u0 u1 =>
        .boolRec (v2MotiveSubstFields env m?) (v2SubstFields env t) (v2SubstFields env u0) (v2SubstFields env u1)
    | .natRec m? z k r s t =>
        .natRec (v2MotiveSubstFields env m?) (v2SubstFields env z) k r
          (v2SubstFields (dropName r (dropName k env)) s) (v2SubstFields env t)
    | .sumRec m? a u b w t =>
        .sumRec (v2MotiveSubstFields env m?) a (v2SubstFields (dropName a env) u)
          b (v2SubstFields (dropName b env) w) (v2SubstFields env t)
    | .listRec m? z h t r c xs =>
        .listRec (v2MotiveSubstFields env m?) (v2SubstFields env z) h t r
          (v2SubstFields (dropName r (dropName t (dropName h env))) c) (v2SubstFields env xs)
    | .s1Rec m? b i l sc =>
        .s1Rec (v2MotiveSubstFields env m?) (v2SubstFields env b) i (v2SubstFields env l) (v2SubstFields env sc)
    | .suspRec m? nT sT a i m sc =>
        .suspRec (v2MotiveSubstFields env m?) (v2SubstFields env nT) (v2SubstFields env sT)
          a i (v2SubstFields (dropName a env) m) (v2SubstFields env sc)
    | .truncRec m? a f sq sc =>
        .truncRec (v2MotiveSubstFields env m?) a (v2SubstFields (dropName a env) f)
          (v2SubstFields env sq) (v2SubstFields env sc)
    | .idRec y p C A a0 dT e =>
        .idRec y p (v2SubstFields (dropName p (dropName y env)) C)
          (v2SubstFields env A) (v2SubstFields env a0) (v2SubstFields env dT) (v2SubstFields env e)
    | .quotRec m? a f eq tr sc =>
        .quotRec (v2MotiveSubstFields env m?) a (v2SubstFields (dropName a env) f)
          (v2SubstFields env eq) (v2SubstFields env tr) (v2SubstFields env sc)
    | .pushoutRec m? a fl b fr c i fg sc =>
        .pushoutRec (v2MotiveSubstFields env m?) a (v2SubstFields (dropName a env) fl)
          b (v2SubstFields (dropName b env) fr) c i (v2SubstFields (dropName c env) fg)
          (v2SubstFields env sc)
    | .letIn x ty? e body =>
        .letIn x (v2OptSubstFields env ty?) (v2SubstFields env e) (v2SubstFields (dropName x env) body)
    | .matchExpr sc m? brs =>
        .matchExpr (v2SubstFields env sc) (v2MotiveSubstFields env m?) (v2BranchesSubstFields env brs)

  def v2OptSubstFields (env : List (Name × V2Expr)) : Option V2Expr → Option V2Expr
    | none => none
    | some e => some (v2SubstFields env e)

  def v2MotiveSubstFields (env : List (Name × V2Expr)) : Option (Name × V2Expr) → Option (Name × V2Expr)
    | none => none
    | some (x, C) => some (x, v2SubstFields (dropName x env) C)

  def v2BranchesSubstFields (env : List (Name × V2Expr)) : List (V2Pat × V2Expr) → List (V2Pat × V2Expr)
    | [] => []
    | (p, b) :: rest => (p, v2SubstFields (dropNames (v2PatNames p) env) b) :: v2BranchesSubstFields env rest
end

/-! ## 3. Deterministic `structure` Expansion into `V2Decl`s -/

private def appSpineV2 (fn : V2Expr) : List V2Expr → V2Expr
  | [] => fn
  | a :: rest => appSpineV2 (.app fn a) rest

/-- Build the right-nested `Σ` type for structure fields (`[]` → `Unit`, `[(_, A)]` → `A`,
    `(f, A) :: rest` → `Sigma (f : A) * ...`). -/
def structSigmaBody : List (Span × Name × V2Expr) → V2Expr
  | [] => .leaf .unit
  | [(_, _, ty)] => ty
  | (_, nm, ty) :: rest => .sigma nm ty (structSigmaBody rest)

/-- Build the right-nested pair tuple for `S_mk` (`[]` → `tt`, `[(_, f, _)]` → `f`,
    `(f :: rest)` → `(f, ...)`). -/
def structPairBody : List (Span × Name × V2Expr) → V2Expr
  | [] => .leaf .tt
  | [(_, nm, _)] => .var nm none
  | (_, nm, _) :: rest => .binOp .pair (.var nm none) (structPairBody rest)

/-- Projection expression extracting field `idx` out of `total` right-nested `Σ` fields from `base`. -/
def structProjExpr : Nat → Nat → V2Expr → V2Expr
  | 0, 1, base => base
  | 0, _ + 2, base => .unOp .fst base
  | idx + 1, total + 1, base => structProjExpr idx total (.unOp .snd base)
  | _, 0, base => base

/-- All names occurring anywhere in a `V2StructDecl` (avoided when choosing the `self` binder). -/
def structDeclAvoidNames (sd : V2StructDecl) : List Name :=
  sd.name ::
  sd.params.map (·.name) ++
  (sd.params.map (fun p => v2ExprAllNames p.ty)).flatten ++
  v2ExprAllNames sd.retTy ++
  sd.parents.map (·.fieldName) ++
  (sd.parents.map (fun p => v2ExprAllNames p.ty)).flatten ++
  sd.fields.map (·.name) ++
  (sd.fields.map (fun f => v2ExprAllNames f.ty)).flatten

private def buildProjDecls (sd : V2StructDecl) (impParams : List V2Param)
    (selfName : Name) (structApp : V2Expr) (total : Nat) :
    Nat → List (Name × V2Expr) → List (Span × Name × V2Expr) → List V2Decl
  | _, _, [] => []
  | idx, substEnv, (fsp, fn, fty) :: rest =>
      let projBody := structProjExpr idx total (.var selfName none)
      let retTy := v2SubstFields substEnv fty
      let decl : V2Decl :=
        { span := fsp
          kind := .defDecl
          name := structProjName sd.name fn
          levelParams := sd.levelParams
          params := impParams ++ [{ mode := .explicit, name := selfName, ty := structApp }]
          retTy := retTy
          body := some projBody }
      decl :: buildProjDecls sd impParams selfName structApp total (idx + 1) ((fn, projBody) :: substEnv) rest

/-- Deterministic expansion of a `structure` declaration into ordinary `V2Decl`s:
    `[S, S_mk, S_<p1>, ..., S_<fk>]`. -/
def expandStructDecl (sd : V2StructDecl) : List V2Decl :=
  let allFields : List (Span × Name × V2Expr) :=
    sd.parents.map (fun p => (p.span, p.fieldName, p.ty)) ++
    sd.fields.map (fun f => (f.span, f.name, f.ty))
  let sMeta : V2StructMeta :=
    { paramCount := sd.params.length
      parents := sd.parents.map (fun p => ⟨p.fieldName, p.parentMod?, p.parentName⟩)
      ownFields := sd.fields.map (·.name) }
  let lvlInst? : Option (List SLvl) :=
    if sd.levelParams.isEmpty then none else some (sd.levelParams.map SLvl.var)
  let structApp : V2Expr :=
    appSpineV2 (.noImpVar sd.name lvlInst?) (sd.params.map fun p => .var p.name none)
  let impParams : List V2Param := sd.params.map fun p => { p with mode := .implicit }
  let selfName := pickFreshSelfName (structDeclAvoidNames sd)
  let typeDecl : V2Decl :=
    { span := sd.span
      kind := .defDecl
      name := sd.name
      levelParams := sd.levelParams
      params := sd.params
      retTy := sd.retTy
      body := some (structSigmaBody allFields)
      structMeta? := some sMeta }
  let mkDecl : V2Decl :=
    { span := sd.span
      kind := .defDecl
      name := structMkName sd.name
      levelParams := sd.levelParams
      params := impParams ++ allFields.map (fun (_, fn, fty) => { mode := .explicit, name := fn, ty := fty })
      retTy := structApp
      body := some (structPairBody allFields) }
  let projDecls := buildProjDecls sd impParams selfName structApp allFields.length 0 [] allFields
  typeDecl :: mkDecl :: projDecls

private theorem buildProjDecls_names (sd : V2StructDecl) (impParams : List V2Param)
    (selfName : Name) (structApp : V2Expr) (total : Nat) :
    ∀ (idx : Nat) (substEnv : List (Name × V2Expr)) (fs : List (Span × Name × V2Expr)),
      (buildProjDecls sd impParams selfName structApp total idx substEnv fs).map (·.name) =
      fs.map (fun (_, fn, _) => structProjName sd.name fn)
  | _, _, [] => rfl
  | idx, substEnv, (fsp, fn, fty) :: rest => by
      simp only [buildProjDecls, List.map_cons, buildProjDecls_names sd impParams selfName structApp total (idx + 1)]

private theorem buildProjDecls_modes (sd : V2StructDecl) (impParams : List V2Param)
    (selfName : Name) (structApp : V2Expr) (total : Nat) :
    ∀ (idx : Nat) (substEnv : List (Name × V2Expr)) (fs : List (Span × Name × V2Expr)) (d : V2Decl),
      d ∈ buildProjDecls sd impParams selfName structApp total idx substEnv fs →
      d.params.map (·.mode) = impParams.map (·.mode) ++ [.explicit]
  | _, _, [], _, h => by cases h
  | idx, substEnv, (_, _, _) :: rest, d, h => by
      simp only [buildProjDecls, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; simp [List.map_append]
      | inr htail => exact buildProjDecls_modes sd impParams selfName structApp total (idx + 1) _ rest d htail

/-- Specification 1: `expandStructDecl sd` emits exactly `[S, S_mk, S_<p1>, ..., S_<fk>]` in order. -/
theorem expandStructDecl_names (sd : V2StructDecl) :
    (expandStructDecl sd).map (·.name) =
      sd.name :: structMkName sd.name ::
        (sd.parents.map (fun p => structProjName sd.name p.fieldName) ++
         sd.fields.map (fun f => structProjName sd.name f.name)) := by
  unfold expandStructDecl
  simp only [List.map_cons, buildProjDecls_names, List.map_append, List.map_map]
  rfl

/-- Specification 2: the head declaration of `expandStructDecl sd` preserves the exact structure
    header (`name`, `levelParams`, `params`, `retTy`) and attaches `structMeta?`. -/
theorem expandStructDecl_head (sd : V2StructDecl) :
    ∃ d rest, expandStructDecl sd = d :: rest ∧
      d.kind = .defDecl ∧
      d.name = sd.name ∧
      d.levelParams = sd.levelParams ∧
      d.params = sd.params ∧
      d.retTy = sd.retTy ∧
      d.structMeta? = some
        { paramCount := sd.params.length
          parents := sd.parents.map (fun p => ⟨p.fieldName, p.parentMod?, p.parentName⟩)
          ownFields := sd.fields.map (·.name) } := by
  unfold expandStructDecl
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Specification 3: every generated projection declaration takes all structure parameters
    implicitly followed by a single explicit `self` parameter. -/
theorem expandStructDecl_proj_modes (sd : V2StructDecl) :
    ∀ d ∈ (expandStructDecl sd).drop 2,
      d.params.map (·.mode) = sd.params.map (fun _ => BinderMode.implicit) ++ [.explicit] := by
  intro d hd
  unfold expandStructDecl at hd
  simp only [List.drop_succ_cons, List.drop_zero] at hd
  have hm := buildProjDecls_modes sd (sd.params.map fun p => { p with mode := .implicit })
    (pickFreshSelfName (structDeclAvoidNames sd)) _ _ 0 [] _ d hd
  simpa [List.map_map, Function.comp_def] using hm

/-! ## 4. Shared Deterministic Inheritance & `.field` Resolution (`Elab` + `Validate`) -/

/-- Resolve `V2StructParentMeta.parentMod?` against `env` using module visibility `(curMod, impMods)`
    so downstream modules know the exact defining module of every parent structure. -/
def resolveStructParentMod (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (p : V2StructParentMeta) : V2StructParentMeta :=
  match p.parentMod? with
  | some _ => p
  | none =>
      match env.find? (fun e => modNameEq e.mod curMod && nameEq e.name p.parentName && e.structMeta?.isSome) with
      | some e => { p with parentMod? := some e.mod }
      | none =>
          match env.find? (fun e => memMod e.mod impMods && nameEq e.name p.parentName && e.structMeta?.isSome) with
          | some e => { p with parentMod? := some e.mod }
          | none => p

def resolveStructMetaParents (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (sm : V2StructMeta) : V2StructMeta :=
  { sm with parents := sm.parents.map (resolveStructParentMod env curMod impMods) }

/-- Look up the `V2StructMeta` of structure `(sMod, sName)` in `env`. -/
def lookupStructMeta (env : V2MetaEnv) (sMod : ModName) (sName : Name) : Option V2StructMeta :=
  (env.find? (fun e => modNameEq e.mod sMod && nameEq e.name sName && e.structMeta?.isSome)).bind (·.structMeta?)

/-- Result of resolving `.field` on structure `(sMod, sName)` under visibility `(curMod, impMods)`. -/
inductive StructFieldRes where
  | ok (chain : List (ModName × Name))
  | notFound
  | ambiguous (paths : List (List (ModName × Name)))
  | notImported (mod : ModName)
  deriving DecidableEq, Repr

private def hasDirectStructField (sm : V2StructMeta) (field : Name) : Bool :=
  sm.parents.any (fun p => nameEq p.fieldName field) ||
  sm.ownFields.any (fun f => nameEq f field)

/-- Fuel-bounded search for all projection chains from `(sMod, sName)` to `field`. -/
def findStructFieldPaths (env : V2MetaEnv) :
    Nat → ModName → Name → Name → List (List (ModName × Name))
  | 0, _, _, _ => []
  | fuel + 1, sMod, sName, field =>
      match lookupStructMeta env sMod sName with
      | none => []
      | some sm =>
          if hasDirectStructField sm field then
            [[(sMod, structProjName sName field)]]
          else
            let rec goParents : List V2StructParentMeta → List (List (ModName × Name))
              | [] => []
              | p :: ps =>
                  let here :=
                    match p.parentMod? with
                    | some pMod =>
                        let sub := findStructFieldPaths env fuel pMod p.parentName field
                        let step := (sMod, structProjName sName p.fieldName)
                        sub.map (fun path => step :: path)
                    | none => []
                  here ++ goParents ps
            goParents sm.parents

private def firstUnimportedMod (curMod : ModName) (impMods : List ModName) :
    List (ModName × Name) → Option ModName
  | [] => none
  | (m, _) :: rest =>
      if modNameEq m curMod || memMod m impMods then firstUnimportedMod curMod impMods rest
      else some m

/-- Deterministic `.field` inheritance resolution shared by `Elab.lean` and `Validate.lean`. -/
def resolveStructField (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (sMod : ModName) (sName : Name) (field : Name) : StructFieldRes :=
  match findStructFieldPaths env (env.length + 1) sMod sName field with
  | [] => .notFound
  | [chain] =>
      match firstUnimportedMod curMod impMods chain with
      | some m => .notImported m
      | none => .ok chain
  | p1 :: p2 :: rest => .ambiguous (p1 :: p2 :: rest)

/-- Given a projection declaration `(pMod, pDeclName)`, find the unique structure `(pMod, sName)`
    in `env` that declares a direct field `f` with `structProjName sName f = pDeclName`. -/
def findStructOfProj (env : V2MetaEnv) (pMod : ModName) (pDeclName : Name) :
    Option (ModName × Name) :=
  let rec go : V2MetaEnv → Option (ModName × Name)
    | [] => none
    | e :: rest =>
        if modNameEq e.mod pMod then
          match e.structMeta? with
          | some sm =>
              let directNames := sm.parents.map (·.fieldName) ++ sm.ownFields
              if directNames.any (fun f => nameEq (structProjName e.name f) pDeclName) then
                some (e.mod, e.name)
              else go rest
          | none => go rest
        else go rest
  go env

/-! ## 5. Module-Aware Dot Disambiguation (`M.decl` vs `e.field`) -/

private def findKnownModPrefix (knownMods : List ModName) (segs : List Name) :
    Option (ModName × Name × List Name) :=
  -- Try longest prefix `p` with `1 ≤ p.length < segs.length` matching `knownMods`.
  let rec go : Nat → Option (ModName × Name × List Name)
    | 0 => none
    | n + 1 =>
        let len := n + 1
        let pref := segs.take len
        if memMod pref knownMods then
          match segs.drop len with
          | decl :: projs => some (pref, decl, projs)
          | [] => go n
        else go n
  if segs.length ≤ 1 then none else go (segs.length - 1)

private def foldProj (base : V2Expr) : List Name → V2Expr
  | [] => base
  | f :: fs => foldProj (.proj base f) fs

mutual
  /-- Disambiguate dotted identifier chains `.qvar mod last lvls?` using the current module and its
      imports `knownMods`: a chain whose prefix is in `knownMods` stays `.qvar` (with any trailing
      segments as `.proj`), while a level-free chain with no known module prefix becomes `.proj`
      on `.var hd none`. -/
  def rewriteKnownModExpr (knownMods : List ModName) : V2Expr → V2Expr
    | .qvar mod last lvls? =>
        let segs := mod ++ [last]
        match findKnownModPrefix knownMods segs with
        | some (pref, decl, []) => .qvar pref decl lvls?
        | some (pref, decl, projs) =>
            match lvls? with
            | none => foldProj (.qvar pref decl none) projs
            | some _ => .qvar mod last lvls?
        | none =>
            match lvls?, segs with
            | none, hd :: fs => foldProj (.var hd none) fs
            | _, _ => .qvar mod last lvls?
    | .leaf l => .leaf l
    | .var x ls => .var x ls
    | .noImpVar x ls => .noImpVar x ls
    | .noImpQVar m x ls => .noImpQVar m x ls
    | .hole h => .hole h
    | .unOp op a => .unOp op (rewriteKnownModExpr knownMods a)
    | .binOp op a b => .binOp op (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
    | .proj a f => .proj (rewriteKnownModExpr knownMods a) f
    | .plam i b => .plam i (rewriteKnownModExpr knownMods b)
    | .arrow a b => .arrow (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
    | .prod a b => .prod (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
    | .app a b => .app (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
    | .eqPath a b => .eqPath (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
    | .pi m x a b => .pi m x (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
    | .sigma x a b => .sigma x (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
    | .cPi x a b => .cPi x (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
    | .cSigma x a b => .cSigma x (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
    | .quot a x y r => .quot (rewriteKnownModExpr knownMods a) x y (rewriteKnownModExpr knownMods r)
    | .cQuot a x y r => .cQuot (rewriteKnownModExpr knownMods a) x y (rewriteKnownModExpr knownMods r)
    | .lam x a? b => .lam x (rewriteKnownModOpt knownMods a?) (rewriteKnownModExpr knownMods b)
    | .pathP i a b c =>
        .pathP i (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b) (rewriteKnownModExpr knownMods c)
    | .cPathP i a b c =>
        .cPathP i (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b) (rewriteKnownModExpr knownMods c)
    | .id a b c =>
        .id (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b) (rewriteKnownModExpr knownMods c)
    | .cId a b c =>
        .cId (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b) (rewriteKnownModExpr knownMods c)
    | .path a b c =>
        .path (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b) (rewriteKnownModExpr knownMods c)
    | .quotEq a b c r =>
        .quotEq (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b) (rewriteKnownModExpr knownMods c) r
    | .quotTrunc a b c d r s =>
        .quotTrunc (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
          (rewriteKnownModExpr knownMods c) (rewriteKnownModExpr knownMods d) r s
    | .pushout a b c f g =>
        .pushout (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
          (rewriteKnownModExpr knownMods c) (rewriteKnownModExpr knownMods f) (rewriteKnownModExpr knownMods g)
    | .cPushout a b c f g =>
        .cPushout (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
          (rewriteKnownModExpr knownMods c) (rewriteKnownModExpr knownMods f) (rewriteKnownModExpr knownMods g)
    | .glueP f? g? c r =>
        .glueP (rewriteKnownModOpt knownMods f?) (rewriteKnownModOpt knownMods g?)
          (rewriteKnownModExpr knownMods c) r
    | .split φ a ψ b => .split φ (rewriteKnownModExpr knownMods a) ψ (rewriteKnownModExpr knownMods b)
    | .glue φ a b c =>
        .glue φ (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b) (rewriteKnownModExpr knownMods c)
    | .cGlue φ a b c =>
        .cGlue φ (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b) (rewriteKnownModExpr knownMods c)
    | .glueTm φ a b c d e =>
        .glueTm φ (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
          (rewriteKnownModExpr knownMods c) (rewriteKnownModExpr knownMods d) (rewriteKnownModExpr knownMods e)
    | .unglue φ a b c =>
        .unglue φ (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b) (rewriteKnownModExpr knownMods c)
    | .coe i a r r' b => .coe i (rewriteKnownModExpr knownMods a) r r' (rewriteKnownModExpr knownMods b)
    | .coeSusp i a r r' b => .coeSusp i (rewriteKnownModExpr knownMods a) r r' (rewriteKnownModExpr knownMods b)
    | .coeTrunc i a r r' b => .coeTrunc i (rewriteKnownModExpr knownMods a) r r' (rewriteKnownModExpr knownMods b)
    | .coeId i a b c r r' d =>
        .coeId i (rewriteKnownModExpr knownMods a) (rewriteKnownModExpr knownMods b)
          (rewriteKnownModExpr knownMods c) r r' (rewriteKnownModExpr knownMods d)
    | .coeQuot i A x y R r r' b =>
        .coeQuot i (rewriteKnownModExpr knownMods A) x y (rewriteKnownModExpr knownMods R) r r' (rewriteKnownModExpr knownMods b)
    | .coePushout i A B C f g r r' b =>
        .coePushout i (rewriteKnownModExpr knownMods A) (rewriteKnownModExpr knownMods B)
          (rewriteKnownModExpr knownMods C) (rewriteKnownModExpr knownMods f)
          (rewriteKnownModExpr knownMods g) r r' (rewriteKnownModExpr knownMods b)
    | .com i a r r' φ j t b =>
        .com i (rewriteKnownModExpr knownMods a) r r' φ j (rewriteKnownModExpr knownMods t) (rewriteKnownModExpr knownMods b)
    | .fhcom a r r' φ j t b =>
        .fhcom (rewriteKnownModExpr knownMods a) r r' φ j (rewriteKnownModExpr knownMods t) (rewriteKnownModExpr knownMods b)
    | .hcom a r r' φ j t b =>
        .hcom (rewriteKnownModExpr knownMods a) r r' φ j (rewriteKnownModExpr knownMods t) (rewriteKnownModExpr knownMods b)
    | .emptyRec m? t => .emptyRec (rewriteKnownModMotive knownMods m?) (rewriteKnownModExpr knownMods t)
    | .boolRec m? t u0 u1 =>
        .boolRec (rewriteKnownModMotive knownMods m?) (rewriteKnownModExpr knownMods t)
          (rewriteKnownModExpr knownMods u0) (rewriteKnownModExpr knownMods u1)
    | .natRec m? z k r s t =>
        .natRec (rewriteKnownModMotive knownMods m?) (rewriteKnownModExpr knownMods z) k r
          (rewriteKnownModExpr knownMods s) (rewriteKnownModExpr knownMods t)
    | .sumRec m? a u b w t =>
        .sumRec (rewriteKnownModMotive knownMods m?) a (rewriteKnownModExpr knownMods u)
          b (rewriteKnownModExpr knownMods w) (rewriteKnownModExpr knownMods t)
    | .listRec m? z h t r c xs =>
        .listRec (rewriteKnownModMotive knownMods m?) (rewriteKnownModExpr knownMods z) h t r
          (rewriteKnownModExpr knownMods c) (rewriteKnownModExpr knownMods xs)
    | .s1Rec m? b i l sc =>
        .s1Rec (rewriteKnownModMotive knownMods m?) (rewriteKnownModExpr knownMods b) i
          (rewriteKnownModExpr knownMods l) (rewriteKnownModExpr knownMods sc)
    | .suspRec m? nT sT a i m sc =>
        .suspRec (rewriteKnownModMotive knownMods m?) (rewriteKnownModExpr knownMods nT)
          (rewriteKnownModExpr knownMods sT) a i (rewriteKnownModExpr knownMods m) (rewriteKnownModExpr knownMods sc)
    | .truncRec m? a f sq sc =>
        .truncRec (rewriteKnownModMotive knownMods m?) a (rewriteKnownModExpr knownMods f)
          (rewriteKnownModExpr knownMods sq) (rewriteKnownModExpr knownMods sc)
    | .idRec y p C A a0 dT e =>
        .idRec y p (rewriteKnownModExpr knownMods C) (rewriteKnownModExpr knownMods A)
          (rewriteKnownModExpr knownMods a0) (rewriteKnownModExpr knownMods dT) (rewriteKnownModExpr knownMods e)
    | .quotRec m? a f eq tr sc =>
        .quotRec (rewriteKnownModMotive knownMods m?) a (rewriteKnownModExpr knownMods f)
          (rewriteKnownModExpr knownMods eq) (rewriteKnownModExpr knownMods tr) (rewriteKnownModExpr knownMods sc)
    | .pushoutRec m? a fl b fr c i fg sc =>
        .pushoutRec (rewriteKnownModMotive knownMods m?) a (rewriteKnownModExpr knownMods fl)
          b (rewriteKnownModExpr knownMods fr) c i (rewriteKnownModExpr knownMods fg)
          (rewriteKnownModExpr knownMods sc)
    | .letIn x ty? e body =>
        .letIn x (rewriteKnownModOpt knownMods ty?) (rewriteKnownModExpr knownMods e) (rewriteKnownModExpr knownMods body)
    | .matchExpr sc m? brs =>
        .matchExpr (rewriteKnownModExpr knownMods sc) (rewriteKnownModMotive knownMods m?)
          (rewriteKnownModBranches knownMods brs)
    | .byTactics tacs => .byTactics (rewriteKnownModTactics knownMods tacs)

  def rewriteKnownModOpt (knownMods : List ModName) : Option V2Expr → Option V2Expr
    | none => none
    | some e => some (rewriteKnownModExpr knownMods e)

  def rewriteKnownModMotive (knownMods : List ModName) : Option (Name × V2Expr) → Option (Name × V2Expr)
    | none => none
    | some (x, C) => some (x, rewriteKnownModExpr knownMods C)

  def rewriteKnownModBranches (knownMods : List ModName) : List (V2Pat × V2Expr) → List (V2Pat × V2Expr)
    | [] => []
    | (p, b) :: rest => (p, rewriteKnownModExpr knownMods b) :: rewriteKnownModBranches knownMods rest

  def rewriteKnownModTactic (knownMods : List ModName) : V2Tactic → V2Tactic
    | .exact e => .exact (rewriteKnownModExpr knownMods e)
    | .refine e => .refine (rewriteKnownModExpr knownMods e)
    | .apply e => .apply (rewriteKnownModExpr knownMods e)
    | .trans e => .trans (rewriteKnownModExpr knownMods e)
    | .ap e => .ap (rewriteKnownModExpr knownMods e)
    | .rewrite rev e => .rewrite rev (rewriteKnownModExpr knownMods e)
    | t => t

  def rewriteKnownModTactics (knownMods : List ModName) : List V2Tactic → List V2Tactic
    | [] => []
    | t :: ts => rewriteKnownModTactic knownMods t :: rewriteKnownModTactics knownMods ts
end

def rewriteKnownModDecl (knownMods : List ModName) (d : V2Decl) : V2Decl :=
  { d with
    params := d.params.map fun p => { p with ty := rewriteKnownModExpr knownMods p.ty }
    retTy := rewriteKnownModExpr knownMods d.retTy
    body := d.body.map (rewriteKnownModExpr knownMods) }

def rewriteKnownModDecls (knownMods : List ModName) (ds : List V2Decl) : List V2Decl :=
  ds.map (rewriteKnownModDecl knownMods)

end Feijoa.Frontend.V2

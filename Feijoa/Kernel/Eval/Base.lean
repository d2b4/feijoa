import Feijoa.Syntax.FastSubst.Reducts
import Feijoa.Syntax.TermEq
import Feijoa.Syntax.LvlSubst.Defs
import Feijoa.Kernel.Outcome
import Feijoa.Kernel.Cof.Defs

/-!
# Fuel-Bounded Weak-Head Reduction & Subject Reduction (`Feijoa.Kernel.Eval`)

Implements for Fragment `F3`:
1. Dimension strengthening `tyDown0` (`dshift_tyDown0`) used to lower constant
   `Sum` families in `com` to `fhcom`.
2. Total, zero-fuel neutral type synthesis `synthNeutralTy` (used to reduce
   open `PathP` endpoints `p @ r ↦ a0/a1` whenever `Φ ⊢ r = 0` or `Φ ⊢ r = 1`).
3. Mutual fuel-bounded face-aware weak-head normalizers `whnfTy` and `whnfTm`
   covering `F1` β/δ/ι, `F2` `split`/`com`/`fhcom`, and `F3` Tarski `El`
   decoding, `Glue` face reduction, `com` in `Glue` and `U l`, `cGlue`/`glueTm`
   face reduction, `unglue` face & β reduction, and `lift` commutation.
4. Mutual subject reduction `whnfTy_sound` and `whnfTm_sound`, strictly within
   `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

/-! ## 0. Dimension Strengthening (`tyDown0`) & Dimension Helpers -/

/-- Insert a fresh dimension at index `k` (`i ↦ i` below `k`, `i ↦ i + 1` from `k`). -/
def shiftAt {d : Nat} : (k : Nat) → DSub (d + k + 1) (d + k)
  | 0 => DSub.shift
  | k + 1 => DSub.lift (shiftAt k)

/-- Lower a dimension past index `k` (the inverse of `shiftAt k`), by index arithmetic
    rather than `Fin.cases` (issue #125): `none` exactly on `var k`. -/
def dimDownAt {d : Nat} (k : Nat) : Dim (d + k + 1) → Option (Dim (d + k))
  | .zero => some .zero
  | .one => some .one
  | .var i =>
      if h : i.val < k then some (.var ⟨i.val, by omega⟩)
      else if h' : i.val = k then none
      else some (.var ⟨i.val - 1, by omega⟩)

theorem shiftAt_apply {d : Nat} :
    ∀ (k : Nat) (i : Fin (d + k)),
      shiftAt k i = if _h : i.val < k then .var ⟨i.val, by omega⟩ else .var ⟨i.val + 1, by omega⟩
  | 0, i => by simp only [shiftAt, DSub.shift, Nat.not_lt_zero, ↓reduceDIte]; rfl
  | k + 1, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [shiftAt, DSub.lift, Fin.cases_zero, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
        rfl
      · simp only [shiftAt, DSub.lift, Fin.cases_succ, shiftAt_apply k j, Fin.val_succ]
        by_cases h : j.val < k
        · have h' : j.val + 1 < k + 1 := by omega
          simp only [h, h', ↓reduceDIte, Dim.subst, DSub.shift, Fin.succ]
        · have h' : ¬ (j.val + 1 < k + 1) := by omega
          simp only [h, h', ↓reduceDIte, Dim.subst, DSub.shift, Fin.succ]

private theorem dimDownAt_sound {d : Nat} :
    ∀ (k : Nat) (r : Dim (d + k + 1)) (r' : Dim (d + k)),
      dimDownAt k r = some r' → r'.subst (shiftAt k) = r
  | _, .zero, _, h => by cases h; rfl
  | _, .one, _, h => by cases h; rfl
  | k, .var i, r', h => by
      simp only [dimDownAt] at h
      by_cases hlt : i.val < k
      · rw [dite_eq_left_of_eq_true (eq_true hlt), Option.some.injEq] at h
        subst h
        simp only [Dim.subst, shiftAt_apply, hlt, ↓reduceDIte]
      · by_cases heq : i.val = k
        · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_left_of_eq_true (eq_true heq)] at h
          cases h
        · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false heq), Option.some.injEq] at h
          subst h
          have h' : ¬ (i.val - 1 < k) := by omega
          simp only [Dim.subst, shiftAt_apply, h', ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega

/-- Completeness of `dimDownAt k`: it lowers every shifted dimension. With `dimDownAt_sound`
    this gives `dimDownAt_eq_some_iff`. -/
theorem dimDownAt_shiftAt {d : Nat} (k : Nat) :
    ∀ (r : Dim (d + k)), dimDownAt k (r.subst (shiftAt k)) = some r
  | .zero => rfl
  | .one => rfl
  | .var i => by
      simp only [Dim.subst, shiftAt_apply]
      by_cases hlt : i.val < k
      · simp only [hlt, ↓reduceDIte, dimDownAt]
      · have h1 : ¬ (i.val + 1 < k) := by omega
        have h2 : ¬ (i.val + 1 = k) := by omega
        simp only [hlt, ↓reduceDIte, dimDownAt, h1, h2]
        congr 2

/-- `dimDownAt k` inverts `shiftAt k` exactly: it returns `some r'` iff `r` is `r'` shifted. -/
theorem dimDownAt_eq_some_iff {d : Nat} (k : Nat) (r : Dim (d + k + 1)) (r' : Dim (d + k)) :
    dimDownAt k r = some r' ↔ r'.subst (shiftAt k) = r :=
  ⟨dimDownAt_sound k r r', fun h => h ▸ dimDownAt_shiftAt k r'⟩


/-- Lower a type past dimension `0` when it does not mention it: substitute `0` for dimension `0`
    and keep the result only if shifting it back gives the type again. The kernel uses it to
    lower a constant `Sum`/`List` family in `com` to `fhcom`; `dshift_tyDown0` (`Eval/Sound.lean`)
    is all the proofs need. It replaces the earlier structural `tyDownAt`, whose index arithmetic
    forced well-founded recursion (issue #327). It substitutes once and compares with the
    structural equality `Ty.beqFast` (`Ty.beqFast_eq`), as #355 asked. The `Whnf` ratchet is `0`
    with this or with the derived `DecidableEq Ty`: it sees `Decidable.decide` and `==`, not
    `if a = b`. -/
def tyDown0 {d n : Nat} (A : Ty (d + 1) n) : Option (Ty d n) :=
  let A0 := A.dsubst1Fast .zero
  if A0.dshiftFast.beqFast A then some A0 else none

/-! ## 1. Parameterized Neutral Type Synthesis (Decodes `El`/`Glue` via `wTy`) -/

/-- Only invoke `wTy` on reducible `F3` type heads (`El`/`Glue`), keeping zero-cost
    fast-path synthesis on already-canonical `Π`/`Σ`/`PathP` types. -/
def decodeIfF3Ty {d n : Nat} (wTy : Ty d n → CheckOutcome (Ty d n)) :
    Ty d n → CheckOutcome (Ty d n)
  | .el a => wTy (.el a)
  | .glue φ T e B => wTy (.glue φ T e B)
  | A => .ok A

/-- Structural neutral type synthesis parameterized by a monomorphic type weak-head
    normalizer `wTy`, decoding `El`/`Glue` heads on demand so open `PathP` endpoints
    (`p @ 0`, `p @ 1`) reduce even through universe-encoded types like `El (hfiber ...)`. -/
def synthNeutralTyWith {d n : Nat}
    (wTy : Ty d n → CheckOutcome (Ty d n))
    (S : Sig) (Γ : Ctx d n) :
    Tm d n → CheckOutcome (Option (Ty d n))
  | .var x => .ok (some (Γ.lookupFast x))
  | .const c ls =>
      .ok ((S.lookup c).bind fun decl =>
        if ls.length = decl.levelParams then some (decl.ty.lsubst ls).closedShiftFast else none)
  | .emptyRec C t => .ok (some (C.tsubst1Fast t))
  | .boolRec C t _ _ => .ok (some (C.tsubst1Fast t))
  | .natRec C _ _ t => .ok (some (C.tsubst1Fast t))
  | .sumRec C _ _ t => .ok (some (C.tsubst1Fast t))
  | .listRec C _ _ xs => .ok (some (C.tsubst1Fast xs))
  | .s1Rec C _ _ x => .ok (some (C.tsubst1Fast x))
  | .truncRec C _ _ x => .ok (some (C.tsubst1Fast x))
  | .idRec _ _ C _ e =>
      (synthNeutralTyWith wTy S Γ e).bind fun
        | none => .ok none
        | some Te =>
            (decodeIfF3Ty wTy Te).bind fun
              | .id _ _ a1 => .ok (some (C.tsubst2Fast a1 e))
              | _ => .ok none
  | .quotRec C _ _ _ x => .ok (some (C.tsubst1Fast x))
  | .pushoutRec M _ _ _ x => .ok (some (M.tsubst1Fast x))
  | .coeHit A _ r' _ =>
      match A with
      | .unOp .trunc A' => .ok (some (.trunc (A'.dsubst1Fast r')))
      | .id A' a0 a1 => .ok (some (.id (A'.dsubst1Fast r') (a0.dsubst1Fast r') (a1.dsubst1Fast r')))
      | .quot A' R => .ok (some (.quot (A'.dsubst1Fast r') (R.dsubst1Fast r')))
      | .pushout A' B C f g =>
          .ok (some (.pushout (A'.dsubst1Fast r') (B.dsubst1Fast r') (C.dsubst1Fast r')
            (f.dsubst1Fast r') (g.dsubst1Fast r')))
      | .leaf _ | .unOp .list _ | .sum _ _ | .binder _ _ _ | .pathP _ _ _ | .el _ | .glue _ _ _ _ =>
          .ok none
  | .app f u =>
      (synthNeutralTyWith wTy S Γ f).bind fun
        | none => .ok none
        | some Tf =>
            (decodeIfF3Ty wTy Tf).bind fun
              | .pi _ B => .ok (some (B.tsubst1Fast u))
              | _ => .ok none
  | .fst p =>
      (synthNeutralTyWith wTy S Γ p).bind fun
        | none => .ok none
        | some Tp =>
            (decodeIfF3Ty wTy Tp).bind fun
              | .sigma A _ => .ok (some A)
              | _ => .ok none
  | .snd p =>
      (synthNeutralTyWith wTy S Γ p).bind fun
        | none => .ok none
        | some Tp =>
            (decodeIfF3Ty wTy Tp).bind fun
              | .sigma _ B => .ok (some (B.tsubst1Fast (.fst p)))
              | _ => .ok none
  | .papp p r =>
      (synthNeutralTyWith wTy S Γ p).bind fun
        | none => .ok none
        | some Tp =>
            (decodeIfF3Ty wTy Tp).bind fun
              | .pathP A _ _ => .ok (some (A.dsubst1Fast r))
              | _ => .ok none
  | .com A _ r' _ _ _ => .ok (some (A.dsubst1Fast r'))
  | .fhcom A _ _ _ _ _ => .ok (some A)
  | .ann _ A => .ok (some A)
  | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cU l _ | .cS1 l => .ok (some (.u l))
  | .glueTm φ U e B _ _ => .ok (some (.glue φ U e B))
  | .unglue _ _ B _ => .ok (some B)
  | .tt | .true | .false | .zero | .natLit _ | .succ _ | .inl _ | .inr _
  | .lam _ _ | .pair _ _ | .plam _ | .abort | .split _ _ _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _ | .lift _
  | .nil | .cons _ _ | .cList _ | .base | .loop _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _
  | .idIn _ _ | .cId _ _ _
  | .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _ | .cQuot _ _
  | .inlP _ | .inrP _ | .glueP _ _ _ _ | .cPushout _ _ _ _ _ => .ok none

/-- A literal as the constructor it stands for (`M10.0n`): `natLit 0` is `zero` and
    `natLit (k + 1)` is `succ (natLit k)` (rules `natLit_zero`, `natLit_succ`); any other term is
    returned unchanged. Kan composition at `Nat` matches on this form of its cap and tube. -/
def natCanon {d n : Nat} : Tm d n → Tm d n
  | .natLit 0 => .zero
  | .natLit (k + 1) => .succ (.natLit k)
  | t => t

/-- Whether a term is a literal (`M10.0n`): the guard of the conversion hook, and of `fhcom` at
    `Nat` returning a literal cap whole when no face holds. -/
def isNatLit {d n : Nat} : Tm d n → Bool
  | .natLit _ => true
  | _ => false

/-- Whether a literal occurs in `t` along an application spine (`M10.0n`): as the term itself,
    under `succ` or an annotation, as an argument of an application, or as the base case or
    scrutinee of a `natRec`. The guard of the conversion hook: syntactic and fuel-free, so it
    chooses which path computes an answer and never changes one. -/
def hasLitArg {d n : Nat} : Tm d n → Bool
  | .natLit _ => true
  | .succ t => hasLitArg t
  | .ann t _ => hasLitArg t
  | .app f a => hasLitArg f || hasLitArg a
  | .natRec _ z _ m => hasLitArg z || hasLitArg m
  | _ => false

/-! ## 1b. Sides of a composition, face by face -/

/-- The types whose constructors composition commutes with: `Bool`, `Nat`, `Sum` and `List`. -/
inductive DataKind where
  | bool | nat | sum | list

/-- Whether a term is a constructor of `Bool`, `Nat`, `Sum` or `List`, or a literal. -/
def isDataIntro {d n : Nat} : Tm d n → Bool
  | .true | .false | .zero | .natLit _ | .succ _ | .inl _ | .inr _ | .nil | .cons _ _ => true
  | _ => false

/-- Whether two terms are the same literal. -/
def sameNatLit {d n : Nat} (t1 t2 : Tm d n) : Bool :=
  match t1 with
  | .natLit j => match t2 with
    | .natLit k => Nat.beq j k
    | _ => false
  | _ => false

/-- One constructor form for a term that is `t1` on the face `φ1` and `t2` on the face `φ2`, when
    both have the same constructor: the arguments are joined by `split`. Equal literals stay
    whole. The proof that this is right is `joinData_sound`. -/
def joinData {d n : Nat} (φ1 : Cof d) (t1 : Tm d n) (φ2 : Cof d) (t2 : Tm d n) :
    DataKind → Option (Tm d n)
  | .bool =>
      match t1 with
      | .true => match t2 with
        | .true => some .true
        | _ => none
      | .false => match t2 with
        | .false => some .false
        | _ => none
      | _ => none
  | .nat =>
      if sameNatLit t1 t2 then some t1
      else match natCanon t1 with
      | .zero => match natCanon t2 with
        | .zero => some .zero
        | _ => none
      | .succ a => match natCanon t2 with
        | .succ b => some (.succ (.split φ1 a φ2 b))
        | _ => none
      | _ => none
  | .sum =>
      match t1 with
      | .inl a => match t2 with
        | .inl b => some (.inl (.split φ1 a φ2 b))
        | _ => none
      | .inr a => match t2 with
        | .inr b => some (.inr (.split φ1 a φ2 b))
        | _ => none
      | _ => none
  | .list =>
      match t1 with
      | .nil => match t2 with
        | .nil => some .nil
        | _ => none
      | .cons h1 l1 => match t2 with
        | .cons h2 l2 => some (.cons (.split φ1 h1 φ2 h2) (.split φ1 l1 φ2 l2))
        | _ => none
      | _ => none

/-! ### The ways to evaluate and to compare -/

/-- How evaluation and conversion compare the annotations of `unglue` and `glueTm`, whether conversion
    reads the level of a function that is applied from its body, and on which faces the side of a composition is
    tried. `checkDecl` checks a declaration with the first way, and as long as that fails with the next one
    (issues #544, #588 and #517; `docs/design/kernel.md`, "When `unglue` computes on `glue`"). -/
inductive GlueWay where
  /-- They must be written the same way. -/
  | asWritten
  /-- They must agree after evaluation. -/
  | evaluated
  /-- They must agree after evaluation, and `inferCodeLvl` also reads levels from bodies
      (`inferBodyLvl`). -/
  | bodyLevels
  /-- The same as `bodyLevels`, and the side of a composition is also tried on a face that may help, where the
      other ways ask for a face that is known to (`faceUnsticks`), and on each disjunct under a `∀`
      (`cofCases`). -/
  | everyFace

/-- Whether `g` tries the side of a composition on every face that may help. -/
def GlueWay.triesAll : GlueWay → Bool
  | .everyFace => true
  | _ => false

/-- How the literal evaluator computes additions, products, powers, truncated subtractions and
    divisions of numbers. `checkDecl` uses closed forms. The other ways are kept to state that nothing
    is lost: whatever a comparison accepts with a way, it accepts with each later one and the same fuel
    (`Feijoa.Kernel.convTm_le`; `docs/design/numerals.md` §6.2). -/
inductive LitWay where
  /-- By their definitions, one step at a time. -/
  | unrolled
  /-- By the closed forms of `Feijoa.Kernel.NoLoops`, as until 2027-01: a call whose arguments need a recursion
      with no closed form is unrolled. -/
  | noLoops
  /-- By the closed forms of `Feijoa.Kernel.Eval.LitBase`. -/
  | closed

/-- The place of a way in this order. -/
def LitWay.rank : LitWay → Nat
  | .unrolled => 0
  | .noLoops => 1
  | .closed => 2

/-- Which evaluator finds head normal forms (`headTm`, `headTy`). `checkDecl` uses the one that shares.
    The other is kept as its specification, and to state that both give the same answers
    (`Feijoa.Kernel.checkDeclHead_ev`; ADR-36). -/
inductive HeadWay where
  /-- `Kernel.whnfTm`, which copies the argument of a function to each place that uses it. -/
  | terms
  /-- `Kernel.Shared.whnfTm`, which computes each argument once. -/
  | shared

/-- The three choices above. They are an instance argument, so that the functions and theorems that only
    pass them on need not name them. -/
class GlueCmp where
  glue : GlueWay
  lit : LitWay
  head : HeadWay

/-- Whether `Ψ` can unstick a term that is stuck on `Φ`: along the term's spine, `Ψ` picks a branch
    of a `split`, puts a path at an endpoint, or makes a composition return its cap or side, and
    `Φ` does not. What `Φ` already decides is followed instead of counted: the side of a nested
    composition is not in normal form, so a decided `split` can occur there. Counting it tried the
    faces again at every level of nesting, in exponential time. The answer only decides whether
    `whnfFacesWith` tries a face, so a wrong `false` leaves a composition stuck and a wrong `true`
    costs time.

    The caps and sides of nested compositions are not in normal form, so the walk can end at a redex, such as
    a projection from a pair, where it cannot tell. It then answers `all` (issue #517): `raw` says that `t` need not be in normal form
    and `all` holds, and `elim` that an eliminator is applied to `t`. Both start as `false`. -/
def faceUnsticks {d n : Nat} (all raw elim : Bool) (Φ Ψ : FaceCtx d) : Tm d n → Bool
  | .split φ t ψ u =>
      if entailsDec d Φ φ then faceUnsticks all all elim Φ Ψ t
      else if entailsDec d Φ ψ then faceUnsticks all all elim Φ Ψ u
      else entailsDec d Ψ φ || entailsDec d Ψ ψ
  | .papp p r =>
      newlyHolds Φ Ψ (.ceq r .zero) || newlyHolds Φ Ψ (.ceq r .one) || faceUnsticks all raw true Φ Ψ p
  | .fhcom _ r r' φ u b | .com _ r r' φ u b =>
      newlyHolds Φ Ψ (.ceq r r') || newlyHolds Φ Ψ φ || faceUnsticks all all elim Φ Ψ b ||
        (!(all && entailsDec d (φ :: Φ) .cbot) && faceUnsticks all all elim Φ.dshiftFast Ψ.dshiftFast u)
  | .app f _ => faceUnsticks all raw true Φ Ψ f
  | .fst p | .snd p => faceUnsticks all raw true Φ Ψ p
  | .emptyRec _ t | .boolRec _ t _ _ | .natRec _ _ _ t | .sumRec _ _ _ t | .listRec _ _ _ t
  | .s1Rec _ _ _ t | .truncRec _ _ _ t | .idRec _ _ _ _ t
  | .quotRec _ _ _ _ t | .pushoutRec _ _ _ _ t => faceUnsticks all raw true Φ Ψ t
  | .unglue φ _ _ g => newlyHolds Φ Ψ φ || faceUnsticks all raw true Φ Ψ g
  | .var _ => false
  | _ => raw && elim
where
  /-- `φ` holds on `Ψ` and not on `Φ`. -/
  newlyHolds (Φ Ψ : FaceCtx d) (φ : Cof d) : Bool := entailsDec d Ψ φ && !entailsDec d Φ φ

/-- The constructor form of `u` on `φ`, found on each disjunct of `φ` and joined by `joinData`;
    `none` if some disjunct gives no constructor. `u'` is the stuck normal form of `u` on `Φ₀`, the
    whole face before it was taken apart. Disjuncts that cannot hold are skipped: a boundary such
    as `i = 0 \/ j = 0` has one after `i` is set to `1`. `all` is for `faceUnsticks`. -/
def whnfFacesWith {d n : Nat} (w : FaceCtx d → Tm d n → CheckOutcome (Tm d n))
    (all : Bool) (k : DataKind) (Φ₀ Φ : FaceCtx d) (u u' : Tm d n) : Cof d → CheckOutcome (Option (Tm d n))
  | .cor φ1 φ2 =>
      if entailsDec d (φ1 :: Φ) .cbot then whnfFacesWith w all k Φ₀ Φ u u' φ2
      else if entailsDec d (φ2 :: Φ) .cbot then whnfFacesWith w all k Φ₀ Φ u u' φ1
      else (whnfFacesWith w all k Φ₀ Φ u u' φ1).bind fun
        | none => .ok none
        | some u1 => (whnfFacesWith w all k Φ₀ Φ u u' φ2).bind fun
            | none => .ok none
            | some u2 => .ok (joinData φ1 u1 φ2 u2 k)
  | φ =>
      if faceUnsticks all false false Φ₀ (φ :: Φ) u' then
        (w (φ :: Φ) u).bind fun v => .ok (if isDataIntro v then some v else none)
      else .ok none

/-- `f` on each disjunct of `φ`. -/
def mapCases {d k : Nat} (f : Cof d → Cof k) : Cof d → Cof k
  | .cor φ1 φ2 => .cor (mapCases f φ1) (mapCases f φ2)
  | φ => f φ

/-- `φ` with every disjunction under a `∀` in front of it, so that its disjuncts can be tried one by one:
    `∀ i. (φ ∨ ψ)` is `(∀ i. φ) ∨ (∀ i. ψ)`. -/
def cofCases {d : Nat} : Cof d → Cof d
  | .cor φ1 φ2 => .cor (cofCases φ1) (cofCases φ2)
  | .call φ => mapCases .call (cofCases φ)
  | φ => φ

/-- Weak-head normalize the side `u` of a composition at a data type on its face `φ`, with `w` the
    normalizer. If that gives no constructor and `φ` is a disjunction, look at `u` face by face. A
    side such as `split [i = 0 -> 1 | i = 1 -> 1]` is stuck on `i = 0 \/ i = 1`, where neither
    disjunct holds, and computes on each (issue #494). Conversion needs no such step, since it
    splits the disjunctions of its face context itself. -/
def whnfSideWith [cmp : GlueCmp] {d n : Nat} (w : FaceCtx d → Tm d n → CheckOutcome (Tm d n))
    (k : DataKind) (Φ : FaceCtx d) (u : Tm d n) (φ : Cof d) : CheckOutcome (Tm d n) :=
  (w (φ :: Φ) u).bind fun u' =>
    match if cmp.glue.triesAll then cofCases φ else φ with
    | .cor φ1 φ2 =>
        if isDataIntro u' then .ok u'
        else (whnfFacesWith w cmp.glue.triesAll k (.cor φ1 φ2 :: Φ) Φ u u' (.cor φ1 φ2)).bind fun v => .ok (v.getD u')
    | _ => .ok u'

/-- The tube `u` of a composition on `φ`, or `abort` if `φ` cannot hold under `Φ`, as in every
    `coe`. The `Glue` rule copies its tube twice into the tube of the composition in the base, so
    without this a tube that no face can reach doubles in size with each nested `Glue`, and a
    winding number takes time and memory exponential in the number of loops (issue #493). -/
def liveTube {d n : Nat} (Φ : FaceCtx d) (φ : Cof d) (u : Tm (d + 1) n) : Tm (d + 1) n :=
  if entailsDec d (φ :: Φ) .cbot then .abort else u

/-! ## 1c. Comparing the annotations of `unglue` and `glueTm` -/

/-- Compare the annotations of `unglue` and `glueTm` as they are written. -/
@[reducible] def GlueCmp.asWritten : GlueCmp := ⟨.asWritten, .closed, .shared⟩

/-- Compare the annotations of `unglue` and `glueTm` after evaluation. -/
@[reducible] def GlueCmp.evaluated : GlueCmp := ⟨.evaluated, .closed, .shared⟩

/-- The same, and read the level of a function that is applied from its body. -/
@[reducible] def GlueCmp.bodyLevels : GlueCmp := ⟨.bodyLevels, .closed, .shared⟩

/-- The same, and try the side of a composition on every face that may help. -/
@[reducible] def GlueCmp.everyFace : GlueCmp := ⟨.everyFace, .closed, .shared⟩

/-- `c₁` and `c₂` compare annotations in the same way. Neither evaluator depends on anything else. -/
class GlueCmp.SameGlue (c₁ c₂ : GlueCmp) : Prop where
  glue : c₁.glue = c₂.glue

/-- `c₂` finds at least the head normal forms that `c₁` finds, with the same fuel: they compare
    annotations in the same way, and `c₂` shares if `c₁` does. -/
class GlueCmp.HeadLe (c₁ c₂ : GlueCmp) : Prop extends GlueCmp.SameGlue c₁ c₂ where
  head : c₁.head = .shared → c₂.head = .shared

/-- `c₂` accepts at least what `c₁` accepts, with the same fuel: it finds the same head normal forms,
    and its way of computing numbers is the same or a later one. An instance argument for the same reason as `GlueCmp`. -/
class GlueCmp.Le (c₁ c₂ : GlueCmp) : Prop extends GlueCmp.HeadLe c₁ c₂ where
  lit : c₁.lit.rank ≤ c₂.lit.rank

instance GlueCmp.Le.closed (g : GlueWay) (w : HeadWay) :
    GlueCmp.Le ⟨g, .unrolled, w⟩ ⟨g, .closed, w⟩ :=
  { glue := rfl, head := id, lit := Nat.zero_le _ }

instance GlueCmp.Le.noLoops (g : GlueWay) (w : HeadWay) :
    GlueCmp.Le ⟨g, .noLoops, w⟩ ⟨g, .closed, w⟩ :=
  { glue := rfl, head := id, lit := Nat.le_succ 1 }

instance GlueCmp.Le.shared (g : GlueWay) (l : LitWay) :
    GlueCmp.Le ⟨g, l, .terms⟩ ⟨g, l, .shared⟩ :=
  { glue := rfl, head := fun _ => rfl, lit := Nat.le_refl _ }

instance GlueCmp.Le.refl (c : GlueCmp) : GlueCmp.Le c c := { glue := rfl, head := id, lit := Nat.le_refl _ }

/-- Normalize a type and the types inside it, with `wTy` and `wTm` the weak-head normalizers. The
    parts that are terms, such as the ends of a path type, are only normalized at the head. -/
def normTyWith
    (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n))
    (wTm : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)) :
    Nat → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)
  | 0, _, _, _, _, _ => .outOfFuel .whnf
  | fuel + 1, _, _, Φ, Γ, A =>
      (wTy Φ Γ A).bind fun
        | .unOp op A1 => (normTyWith wTy wTm fuel Φ Γ A1).bind fun A1' => .ok (.unOp op A1')
        | .sum A1 B1 =>
            (normTyWith wTy wTm fuel Φ Γ A1).bind fun A1' =>
              (normTyWith wTy wTm fuel Φ Γ B1).bind fun B1' => .ok (.sum A1' B1')
        | .binder op A1 B1 =>
            (normTyWith wTy wTm fuel Φ Γ A1).bind fun A1' =>
              (normTyWith wTy wTm fuel Φ (.snoc Γ A1) B1).bind fun B1' => .ok (.binder op A1' B1')
        | .pathP A1 a0 a1 =>
            (normTyWith wTy wTm fuel Φ.dshiftFast Γ.dshiftFast A1).bind fun A1' =>
              (wTm Φ Γ a0).bind fun a0' => (wTm Φ Γ a1).bind fun a1' => .ok (.pathP A1' a0' a1')
        | .id A1 a0 a1 =>
            (normTyWith wTy wTm fuel Φ Γ A1).bind fun A1' =>
              (wTm Φ Γ a0).bind fun a0' => (wTm Φ Γ a1).bind fun a1' => .ok (.id A1' a0' a1')
        | .glue φ T e B =>
            (normTyWith wTy wTm fuel (φ :: Φ) Γ T).bind fun T' =>
              (wTm (φ :: Φ) Γ e).bind fun e' =>
                (normTyWith wTy wTm fuel Φ Γ B).bind fun B' => .ok (.glue φ T' e' B')
        | .quot A1 R =>
            (normTyWith wTy wTm fuel Φ Γ A1).bind fun A1' =>
              (normTyWith wTy wTm fuel Φ (.snoc (.snoc Γ A1) A1.tshiftFast) R).bind fun R' =>
                .ok (.quot A1' R')
        | .pushout A1 B1 C1 f g =>
            (normTyWith wTy wTm fuel Φ Γ A1).bind fun A1' =>
              (normTyWith wTy wTm fuel Φ Γ B1).bind fun B1' =>
                (normTyWith wTy wTm fuel Φ Γ C1).bind fun C1' =>
                  (wTm Φ Γ f).bind fun f' => (wTm Φ Γ g).bind fun g' =>
                    .ok (.pushout A1' B1' C1' f' g')
        | .leaf k => .ok (.leaf k)
        | .el a => .ok (.el a)

/-- Whether `e` and `e'` have the same weak-head normal form on each disjunct of the face `φ` that
    can hold, with `w` the normalizer. On a face that cannot hold, any two terms are equal. -/
def sameOnFace {d n : Nat} (w : FaceCtx d → Tm d n → CheckOutcome (Tm d n)) (Φ : FaceCtx d)
    (e e' : Tm d n) : Cof d → CheckOutcome Bool
  | .cor φ1 φ2 =>
      (sameOnFace w Φ e e' φ1).bind fun ok => if ok then sameOnFace w Φ e e' φ2 else .ok false
  | φ =>
      if entailsDec d (φ :: Φ) .cbot then .ok true
      else (w (φ :: Φ) e).bind fun v => (w (φ :: Φ) e').bind fun v' => .ok (v.beqFast v')

/-- Whether the faces `φ` and `φ'` are equal, and `e` and `e'` agree on them. -/
def sameEquivWith {d n : Nat} (w : FaceCtx d → Tm d n → CheckOutcome (Tm d n)) (Φ : FaceCtx d)
    (φ : Cof d) (e : Tm d n) (φ' : Cof d) (e' : Tm d n) : CheckOutcome Bool :=
  if cofEqDec d Φ φ φ' then if e = e' then .ok true else sameOnFace w Φ e e' φ else .ok false

/-- Whether an `unglue` with the annotations `φ`, `e`, `B` may compute on a `glueTm` with the
    annotations `φ'`, `e'`, `B'`: whether they agree after evaluation (issue #544). The types of the
    two terms do not settle it, because the rules do not say that equal `Glue` types have equal
    parts. A wrong `false` only leaves the `unglue` stuck. -/
def sameGlueWith
    (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n))
    (wTm : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)) (fuel : Nat)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (φ : Cof d) (e : Tm d n) (B : Ty d n) (φ' : Cof d) (e' : Tm d n) (B' : Ty d n) :
    CheckOutcome Bool :=
  if φ = φ' ∧ e = e' ∧ B = B' then .ok true
  else
    (sameEquivWith (fun Φ' t => wTm Φ' Γ t) Φ φ e φ' e').bind fun ok =>
      if ok then
        if B = B' then .ok true
        else
          (normTyWith wTy wTm fuel Φ Γ B).bind fun N =>
            (normTyWith wTy wTm fuel Φ Γ B').bind fun N' => .ok (N.beqFast N')
      else .ok false

/-- Go on with `yes` if the annotations agree in the way that `cmp` asks for, and with `no` if not. -/
def ifSameGlue [cmp : GlueCmp] {α : Type}
    (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n))
    (wTm : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)) (fuel : Nat)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (φ : Cof d) (e : Tm d n) (B : Ty d n) (φ' : Cof d) (e' : Tm d n) (B' : Ty d n)
    (yes no : Unit → CheckOutcome α) : CheckOutcome α :=
  match cmp.glue with
  | .asWritten => if φ = φ' ∧ e = e' ∧ B = B' then yes () else no ()
  | .evaluated | .bodyLevels | .everyFace =>
      (sameGlueWith wTy wTm fuel Φ Γ φ e B φ' e' B').bind fun ok => if ok then yes () else no ()

/-! ## 2. The Rules, and the Mutual Fuel-Bounded Weak-Head Normalizers (`whnfTy`, `whnfTm`) -/

variable [cmp : GlueCmp]

/-- One step of the normalizer for types: `whnfTy` with one more unit of fuel, given what evaluates
    types (`wTy`) and terms (`wTm`) with the rest. It decodes `El` on canonical universe codes
    (`cEmpty`..`cGlue`, `lift`) and reduces `Glue φ T e B` to `T` when `Φ ⊢ φ`. -/
@[inline] def stepTy
    (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n))
    (wTm : Bool → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n))
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) : CheckOutcome (Ty d n) :=
    match A with
    | .el a =>
        (wTm true Φ Γ a).bind fun a' =>
          match a' with
          | .cEmpty _ => .ok .empty
          | .cUnit _ => .ok .unit
          | .cBool _ => .ok .bool
          | .cNat _ => .ok .nat
          | .cU _ j => .ok (.u j)
          | .cSum x y => .ok (.sum (.el x) (.el y))
          | .cPi x y => .ok (.pi (.el x) (.el y))
          | .cSigma x y => .ok (.sigma (.el x) (.el y))
          | .cPathP x x0 x1 => .ok (.pathP (.el x) x0 x1)
          | .cGlue φ t e b => wTy Φ Γ (.glue φ (.el t) e (.el b))
          | .cList x => .ok (.list (.el x))
          | .cS1 _ => .ok .s1
          | .cTrunc x => .ok (.trunc (.el x))
          | .cId x x0 x1 => .ok (.id (.el x) x0 x1)
          | .cQuot x y => .ok (.quot (.el x) (.el y))
          | .cPushout a b c f g => .ok (.pushout (.el a) (.el b) (.el c) f g)
          | .lift x => wTy Φ Γ (.el x)
          | _ => .ok (.el a')
    | .glue φ T e B =>
        if entailsDec d Φ φ then
          wTy Φ Γ T
        else
          .ok (.glue φ T e B)
    | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _
    | .pathP _ _ _ | .u _ | .list _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _
    | .pushout _ _ _ _ _ => .ok A

/-- How the eliminator `t` goes on when its scrutinee has the weak-head normal form `x'`. The
    scrutinee that `t` itself holds is not looked at. `stepTm` uses this, and a second evaluator that
    computes scrutinees in its own way can too (ADR-36).

    It passes `fun A => wTy Φ Γ A` on, not `wTy Φ Γ`: compiled code that is given `wTy` computes the
    second one first, also where it is not used (`//:cbv_probe_test`). -/
@[inline] def elimTm
    (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n))
    (wTm : Bool → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n))
    (unfoldConst : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t x' : Tm d n) :
    CheckOutcome (Tm d n) :=
  match t with
  | .fst _ =>
      match x' with
      | .pair a _ => wTm unfoldConst Φ Γ a
      | _ => .ok (.fst x')
  | .snd _ =>
      match x' with
      | .pair _ b => wTm unfoldConst Φ Γ b
      | _ => .ok (.snd x')
  | .papp _ r =>
      match x' with
      | .plam body => wTm unfoldConst Φ Γ (body.dsubst1Fast r)
      | _ =>
          if entailsDec d Φ (.ceq r .zero) then
            (synthNeutralTyWith (fun A => wTy Φ Γ A) S Γ x').bind fun
              | some Tp =>
                  (decodeIfF3Ty (fun A => wTy Φ Γ A) Tp).bind fun
                    | .pathP _ a0 _ => wTm unfoldConst Φ Γ a0
                    | _ => .ok (.papp x' r)
              | none => .ok (.papp x' r)
          else if entailsDec d Φ (.ceq r .one) then
            (synthNeutralTyWith (fun A => wTy Φ Γ A) S Γ x').bind fun
              | some Tp =>
                  (decodeIfF3Ty (fun A => wTy Φ Γ A) Tp).bind fun
                    | .pathP _ _ a1 => wTm unfoldConst Φ Γ a1
                    | _ => .ok (.papp x' r)
              | none => .ok (.papp x' r)
          else .ok (.papp x' r)
  | .boolRec C _ u0 u1 =>
      match x' with
      | .true => wTm unfoldConst Φ Γ u0
      | .false => wTm unfoldConst Φ Γ u1
      | _ => .ok (.boolRec C x' u0 u1)
  | .natRec C z step _ =>
      -- A literal scrutinee is read as the constructor it stands for (`natCanon`).
      match natCanon x' with
      | .zero => wTm unfoldConst Φ Γ z
      | .succ k => wTm unfoldConst Φ Γ (step.tsubst2Fast k (.natRec C z step k))
      | _ => .ok (.natRec C z step x')
  | .sumRec C u v _ =>
      match x' with
      | .inl a => wTm unfoldConst Φ Γ (u.tsubst1Fast a)
      | .inr b => wTm unfoldConst Φ Γ (v.tsubst1Fast b)
      | _ => .ok (.sumRec C u v x')
  | .listRec C z c _ =>
      match x' with
      | .nil => wTm unfoldConst Φ Γ z
      | .cons hd tl => wTm unfoldConst Φ Γ (c.tsubst3Fast hd tl (.listRec C z c tl))
      | _ => .ok (.listRec C z c x')
  | .truncRec C f sq _ =>
      match x' with
      | .inTrunc a => wTm unfoldConst Φ Γ (f.tsubst1Fast a)
      | .squash x0 y0 r =>
          wTm unfoldConst Φ Γ (truncRecSquashReduct C f sq x0 y0 r)
      | .fhcom (.trunc A0) r r' φ u a =>
          wTm unfoldConst Φ Γ (truncRecFhcomReductFast A0 C f sq r r' φ u a)
      | _ => .ok (.truncRec C f sq x')
  | .quotRec C f eq tr _ =>
      match x' with
      | .quotIn a => wTm unfoldConst Φ Γ (f.tsubst1Fast a)
      | .quotEq a0 a1 rel r =>
          wTm unfoldConst Φ Γ (quotRecEqReduct eq a0 a1 rel r)
      | .quotTrunc x0 y0 p q r s =>
          wTm unfoldConst Φ Γ (quotRecTruncReductFast C f eq tr x0 y0 p q r s)
      | .fhcom (.quot A0 R0) r r' φ u a =>
          wTm unfoldConst Φ Γ (quotRecFhcomReductFast A0 R0 C f eq tr r r' φ u a)
      | _ => .ok (.quotRec C f eq tr x')
  | .pushoutRec M fl fr fg _ =>
      match x' with
      | .inlP a => wTm unfoldConst Φ Γ (fl.tsubst1Fast a)
      | .inrP b => wTm unfoldConst Φ Γ (fr.tsubst1Fast b)
      | .glueP _ _ c r => wTm unfoldConst Φ Γ ((fg.dsubst1Fast r).tsubst1Fast c)
      | .fhcom (.pushout A0 B0 C0 f0 g0) r r' φ u a =>
          wTm unfoldConst Φ Γ (pushoutRecFhcomReductFast A0 B0 C0 f0 g0 M fl fr fg r r' φ u a)
      | _ => .ok (.pushoutRec M fl fr fg x')
  | t => .ok t

/-- One step of the normalizer for terms: `whnfTm` with one more unit of fuel, given what evaluates
    types (`wTy`) and terms (`wTm`) with the rest, which is `fuel`. When `unfoldConst = true`,
    transparent `defDecl` constants unfold; eliminator heads always reduce with `unfoldConst = true`.
    It is a function of its own so that a second evaluator can apply the same rules (ADR-36). -/
@[inline] def stepTm (fuel : Nat)
    (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n))
    (wTm : Bool → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n))
    (unfoldConst : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    CheckOutcome (Tm d n) :=
  match t with
  | .const c ls =>
      if unfoldConst then
        match S.lookup c with
        | some ⟨_, .defDecl body, u⟩ =>
            if ls.length = u then wTm true Φ Γ (body.lsubst ls).closedShiftFast
            else .ok (.const c ls)
        | _ => .ok (.const c ls)
      else .ok (.const c ls)
  | .ann e _ => wTm unfoldConst Φ Γ e
  | .app f u =>
      let sp := peelApps f [u]
      (wTm true Φ Γ sp.1).bind fun head' =>
        match betaSpineStep head' #[] rfl sp.2 with
        | some (reduced, rem) => wTm unfoldConst Φ Γ (mkApps reduced rem)
        | none => .ok (mkApps head' sp.2)
  | .fst p => (wTm true Φ Γ p).bind (elimTm wTy wTm unfoldConst S Φ Γ (.fst p))
  | .snd p => (wTm true Φ Γ p).bind (elimTm wTy wTm unfoldConst S Φ Γ (.snd p))
  | .papp p r => (wTm true Φ Γ p).bind (elimTm wTy wTm unfoldConst S Φ Γ (.papp p r))
  | .emptyRec C s =>
      (wTm true Φ Γ s).bind fun s' =>
        .ok (.emptyRec C s')
  | .boolRec C s u0 u1 => (wTm true Φ Γ s).bind (elimTm wTy wTm unfoldConst S Φ Γ (.boolRec C s u0 u1))
  | .natRec C z step s => (wTm true Φ Γ s).bind (elimTm wTy wTm unfoldConst S Φ Γ (.natRec C z step s))
  | .sumRec C u v s => (wTm true Φ Γ s).bind (elimTm wTy wTm unfoldConst S Φ Γ (.sumRec C u v s))
  | .listRec C z c xs => (wTm true Φ Γ xs).bind (elimTm wTy wTm unfoldConst S Φ Γ (.listRec C z c xs))
  | .loop r =>
      if entailsDec d Φ (.ceq r .zero) then .ok .base
      else if entailsDec d Φ (.ceq r .one) then .ok .base
      else .ok (.loop r)
  | .s1Rec C b l x =>
      (wTm true Φ Γ x).bind fun x' =>
        match x' with
        | .base => wTm unfoldConst Φ Γ b
        | .loop r => wTm unfoldConst Φ Γ (l.dsubst1Fast r)
        | .fhcom .s1 r r' φ u a => wTm unfoldConst Φ Γ (s1RecFhcomReductFast C b l r r' φ u a)
        | _ => .ok (.s1Rec C b l x')
  | .squash x y r =>
      if entailsDec d Φ (.ceq r .zero) then wTm unfoldConst Φ Γ x
      else if entailsDec d Φ (.ceq r .one) then wTm unfoldConst Φ Γ y
      else .ok (.squash x y r)
  | .truncRec C f sq x => (wTm true Φ Γ x).bind (elimTm wTy wTm unfoldConst S Φ Γ (.truncRec C f sq x))
  | .coeTrunc A r r' b =>
      if entailsDec d Φ (.ceq r r') then
        wTm unfoldConst Φ Γ b
      else
        (wTm true Φ Γ b).bind fun b' =>
          match b' with
          | .inTrunc a => .ok (.inTrunc (Tm.coe A r r' a))
          | .squash x y s =>
              wTm unfoldConst Φ Γ (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s)
          | .fhcom (.trunc _) s s' ψ v c =>
              wTm unfoldConst Φ Γ (coeTruncFhcomReductFast A r r' s s' ψ v c)
          | _ => .ok (.coeTrunc A r r' b')
  | .idRec A a0 C dTerm e =>
      (wTm true Φ Γ e).bind fun e' =>
        match e' with
        | .idIn φ p =>
            if entailsDec d Φ φ then
              wTm unfoldConst Φ Γ dTerm
            else
              wTm unfoldConst Φ Γ (idRecIdInReductFast A a0 C dTerm φ p)
        | .fhcom (.id _ _ a1) r r' φ u a =>
            wTm unfoldConst Φ Γ (idRecFhcomReductFast A a0 a1 C dTerm r r' φ u a)
        | _ => .ok (.idRec A a0 C dTerm e')
  | .coeId A a0 a1 r r' b =>
      if entailsDec d Φ (.ceq r r') then
        wTm unfoldConst Φ Γ b
      else
        (wTm true Φ Γ b).bind fun b' =>
          match b' with
          | .idIn φ p =>
              wTm unfoldConst Φ Γ (coeIdIdInReductFast A a0 a1 r r' φ p)
          | .fhcom (.id _ _ _) s s' ψ v c =>
              wTm unfoldConst Φ Γ (coeIdFhcomReductFast A a0 a1 r r' s s' ψ v c)
          | _ => .ok (.coeId A a0 a1 r r' b')
  | .quotEq a0 a1 rel r =>
      if entailsDec d Φ (.ceq r .zero) then .ok (.quotIn a0)
      else if entailsDec d Φ (.ceq r .one) then .ok (.quotIn a1)
      else .ok (.quotEq a0 a1 rel r)
  | .quotTrunc x y p q r s =>
      if entailsDec d Φ (.ceq r .zero) then wTm unfoldConst Φ Γ (.papp p s)
      else if entailsDec d Φ (.ceq r .one) then wTm unfoldConst Φ Γ (.papp q s)
      else if entailsDec d Φ (.ceq s .zero) then wTm unfoldConst Φ Γ x
      else if entailsDec d Φ (.ceq s .one) then wTm unfoldConst Φ Γ y
      else .ok (.quotTrunc x y p q r s)
  | .quotRec C f eq tr x => (wTm true Φ Γ x).bind (elimTm wTy wTm unfoldConst S Φ Γ (.quotRec C f eq tr x))
  | .coeQuot A R r r' b =>
      if entailsDec d Φ (.ceq r r') then
        wTm unfoldConst Φ Γ b
      else
        (wTm true Φ Γ b).bind fun b' =>
          match b' with
          | .quotIn a => .ok (.quotIn (Tm.coe A r r' a))
          | .quotEq a0 a1 rel s =>
              wTm unfoldConst Φ Γ (coeQuotEqReductFast A R r r' a0 a1 rel s)
          | .quotTrunc x y p q s1 s2 =>
              wTm unfoldConst Φ Γ (coeQuotTruncReductFast A R r r' x y p q s1 s2)
          | .fhcom (.quot _ _) s s' ψ v c =>
              wTm unfoldConst Φ Γ (coeQuotFhcomReductFast A R r r' s s' ψ v c)
          | _ => .ok (.coeQuot A R r r' b')
  | .glueP f g c r =>
      if entailsDec d Φ (.ceq r .zero) then .ok (.inlP (.app f c))
      else if entailsDec d Φ (.ceq r .one) then .ok (.inrP (.app g c))
      else .ok (.glueP f g c r)
  | .pushoutRec M fl fr fg x => (wTm true Φ Γ x).bind (elimTm wTy wTm unfoldConst S Φ Γ (.pushoutRec M fl fr fg x))
  | .coePushout A B C f g r r' b =>
      if entailsDec d Φ (.ceq r r') then
        wTm unfoldConst Φ Γ b
      else
        (wTm true Φ Γ b).bind fun b' =>
          match b' with
          | .inlP a => .ok (.inlP (Tm.coe A r r' a))
          | .inrP b0 => .ok (.inrP (Tm.coe B r r' b0))
          | .glueP _ _ c s =>
              wTm unfoldConst Φ Γ (coePushoutGlueReductFast A B C f g r r' c s)
          | .fhcom (.pushout _ _ _ _ _) s s' ψ v c =>
              wTm unfoldConst Φ Γ (coePushoutFhcomReductFast A B C f g r r' s s' ψ v c)
          | _ => .ok (.coePushout A B C f g r r' b')
  | .coeHit A r r' b => .ok (.coeHit A r r' b)
  | .split φ u ψ v =>
      if entailsDec d Φ φ then
        wTm unfoldConst Φ Γ u
      else if entailsDec d Φ ψ then
        wTm unfoldConst Φ Γ v
      else
        .ok (.split φ u ψ v)
  | .com A r r' φ u b =>
      if entailsDec d Φ (.ceq r r') then
        wTm unfoldConst Φ Γ b
      else if entailsDec d Φ φ then
        wTm unfoldConst Φ Γ (u.dsubst1Fast r')
      else
        (wTy Φ.dshiftFast Γ.dshiftFast A).bind fun A' =>
          match A' with
          | .unit => .ok .tt
          | .empty => wTm unfoldConst Φ Γ (.fhcom .empty r r' φ u b)
          | .bool => wTm unfoldConst Φ Γ (.fhcom .bool r r' φ u b)
          | .nat => wTm unfoldConst Φ Γ (.fhcom .nat r r' φ u b)
          | .s1 => wTm unfoldConst Φ Γ (.fhcom .s1 r r' φ u b)
          | .trunc A0 => wTm unfoldConst Φ Γ (comTruncReductFast A0 r r' φ u b)
          | .id A0 a0 a1 => wTm unfoldConst Φ Γ (comIdReductFast A0 a0 a1 r r' φ u b)
          | .quot A0 R0 => wTm unfoldConst Φ Γ (comQuotReductFast A0 R0 r r' φ u b)
          | .pushout A0 B0 C0 f0 g0 =>
              wTm unfoldConst Φ Γ (comPushoutReductFast A0 B0 C0 f0 g0 r r' φ u b)
          | .pi Dom Cod => wTm unfoldConst Φ Γ (comPiReductFast Dom Cod r r' φ u b)
          | .sigma Dom Cod => wTm unfoldConst Φ Γ (comSigmaReductFast Dom Cod r r' φ u b)
          | .pathP Body a0 a1 => wTm unfoldConst Φ Γ (comPathPReductFast Body a0 a1 r r' φ u b)
          | .sum A0 B0 =>
              -- Evaluating this `fhcom` would find the same stuck cap or side again and return it as it is.
              let fallback : Unit → CheckOutcome (Tm d _) := fun _ =>
                match tyDown0 (.sum A0 B0) with
                | some (.sum A1 B1) =>
                    .ok (.fhcom (.sum A1 B1) r r' φ u b)
                | _ => .ok (.com (.sum A0 B0) r r' φ u b)
              (wTm true Φ Γ b).bind fun b' =>
                match b' with
                | .inl b0 =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      wTm unfoldConst Φ Γ (.inl (.com A0 r r' φ .abort b0))
                    else
                      (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .sum Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .inl u0 => wTm unfoldConst Φ Γ (.inl (.com A0 r r' φ u0 b0))
                        | _ => fallback ()
                | .inr b0 =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      wTm unfoldConst Φ Γ (.inr (.com B0 r r' φ .abort b0))
                    else
                      (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .sum Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .inr u0 => wTm unfoldConst Φ Γ (.inr (.com B0 r r' φ u0 b0))
                        | _ => fallback ()
                | _ => fallback ()
          | .list A0 =>
              let fallback : Unit → CheckOutcome (Tm d _) := fun _ =>
                match tyDown0 (.list A0) with
                | some (.list A1) =>
                    .ok (.fhcom (.list A1) r r' φ u b)
                | _ => .ok (.com (.list A0) r r' φ u b)
              (wTm true Φ Γ b).bind fun b' =>
                match b' with
                | .nil =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      .ok .nil
                    else
                      (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .list Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .nil => .ok .nil
                        | _ => fallback ()
                | .cons bh bt =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      wTm unfoldConst Φ Γ (.cons (.com A0 r r' φ .abort bh) (.com (.list A0) r r' φ .abort bt))
                    else
                      (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .list Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .cons uh ut =>
                            wTm unfoldConst Φ Γ (.cons (.com A0 r r' φ uh bh) (.com (.list A0) r r' φ ut bt))
                        | _ => fallback ()
                | _ => fallback ()
          | .u _ => wTm unfoldConst Φ Γ (comUReductFast r r' φ u b)
          | .glue α T0 f0 B0 =>
              wTm unfoldConst Φ Γ (comGlueReductFast α T0 f0 B0 r r' φ (liveTube Φ φ u) b)
          | .el a => .ok (.com (.el a) r r' φ u b)
  | .fhcom A r r' φ u b =>
      if entailsDec d Φ (.ceq r r') then
        wTm unfoldConst Φ Γ b
      else if entailsDec d Φ φ then
        wTm unfoldConst Φ Γ (u.dsubst1Fast r')
      else
        match A with
        | .bool =>
            (wTm true Φ Γ b).bind fun b' =>
              match b' with
              | .true =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    .ok .true
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .bool Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                      match u' with
                      | .true => .ok .true
                      | _ => .ok (.fhcom .bool r r' φ u b)
              | .false =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    .ok .false
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .bool Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                      match u' with
                      | .false => .ok .false
                      | _ => .ok (.fhcom .bool r r' φ u b)
              | _ => .ok (.fhcom .bool r r' φ u b)
        | .nat =>
            (wTm true Φ Γ b).bind fun b' =>
              -- With no face holding, composition at `Nat` is its cap: a literal cap is returned
              -- whole rather than peeled one `succ` per step (`fhcom_nat_natLit_bot`).
              if isNatLit b' && entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then .ok b'
              else
              match natCanon b' with
              | .zero =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    .ok .zero
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .nat Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                      match natCanon u' with
                      | .zero => .ok .zero
                      | _ => .ok (.fhcom .nat r r' φ u b)
              | .succ b0 =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    wTm unfoldConst Φ Γ (.succ (.fhcom .nat r r' φ .abort b0))
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .nat Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                      match natCanon u' with
                      | .succ u0 => wTm unfoldConst Φ Γ (.succ (.fhcom .nat r r' φ u0 b0))
                      | _ => .ok (.fhcom .nat r r' φ u b)
              | _ => .ok (.fhcom .nat r r' φ u b)
        | .sum A0 B0 =>
            (wTm true Φ Γ b).bind fun b' =>
              match b' with
              | .inl b0 =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    wTm unfoldConst Φ Γ (.inl (.com A0.dshiftFast r r' φ .abort b0))
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .sum Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                      match u' with
                      | .inl u0 => wTm unfoldConst Φ Γ (.inl (.com A0.dshiftFast r r' φ u0 b0))
                      | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
              | .inr b0 =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    wTm unfoldConst Φ Γ (.inr (.com B0.dshiftFast r r' φ .abort b0))
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .sum Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                      match u' with
                      | .inr u0 => wTm unfoldConst Φ Γ (.inr (.com B0.dshiftFast r r' φ u0 b0))
                      | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
              | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
        | .list A0 =>
            (wTm true Φ Γ b).bind fun b' =>
              match b' with
              | .nil =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    .ok .nil
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .list Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                      match u' with
                      | .nil => .ok .nil
                      | _ => .ok (.fhcom (.list A0) r r' φ u b)
              | .cons bh bt =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    wTm unfoldConst Φ Γ (.cons (.com A0.dshiftFast r r' φ .abort bh) (.fhcom (.list A0) r r' φ .abort bt))
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .list Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                      match u' with
                      | .cons uh ut =>
                          wTm unfoldConst Φ Γ (.cons (.com A0.dshiftFast r r' φ uh bh) (.fhcom (.list A0) r r' φ ut bt))
                      | _ => .ok (.fhcom (.list A0) r r' φ u b)
              | _ => .ok (.fhcom (.list A0) r r' φ u b)
        | _ => .ok (.fhcom A r r' φ u b)
  | .cGlue φ u e b =>
      if entailsDec d Φ φ then
        wTm unfoldConst Φ Γ u
      else
        .ok (.cGlue φ u e b)
  | .glueTm φ U e B u a =>
      if entailsDec d Φ φ then
        wTm unfoldConst Φ Γ u
      else
        .ok (.glueTm φ U e B u a)
  | .unglue φ e B g =>
      if entailsDec d Φ φ then
        wTm unfoldConst Φ Γ (.app (.fst e) g)
      else
        (wTm true Φ Γ g).bind fun g' =>
          match g' with
          | .glueTm φ' _ e' B' _ a' =>
              ifSameGlue (fun Φ' Γ' A => wTy Φ' Γ' A)
                (fun Φ' Γ' t => wTm true Φ' Γ' t) fuel Φ Γ φ e B φ' e' B'
                (fun _ => wTm unfoldConst Φ Γ a') (fun _ => .ok (.unglue φ e B g'))
          | _ => .ok (.unglue φ e B g')
  | .lift a =>
      (wTm true Φ Γ a).bind fun a' =>
        match a' with
        | .cEmpty l => .ok (.cEmpty (.succ l))
        | .cUnit l => .ok (.cUnit (.succ l))
        | .cBool l => .ok (.cBool (.succ l))
        | .cNat l => .ok (.cNat (.succ l))
        | .cU l j => .ok (.cU (.succ l) j)
        | .cSum x y => .ok (.cSum (.lift x) (.lift y))
        | .cPi x y => .ok (.cPi (.lift x) (.lift y))
        | .cSigma x y => .ok (.cSigma (.lift x) (.lift y))
        | .cPathP x x0 x1 => .ok (.cPathP (.lift x) x0 x1)
        | .cGlue φ u e b => wTm unfoldConst Φ Γ (.cGlue φ (.lift u) e (.lift b))
        | .cList x => .ok (.cList (.lift x))
        | .cS1 l => .ok (.cS1 (.succ l))
        | .cTrunc x => .ok (.cTrunc (.lift x))
        | .cId x x0 x1 => .ok (.cId (.lift x) x0 x1)
        | .cQuot x y => .ok (.cQuot (.lift x) (.lift y))
        | .cPushout a b c f g => .ok (.cPushout (.lift a) (.lift b) (.lift c) f g)
        | _ => .ok (.lift a')
  | .var i => .ok (.var i)
  | .tt => .ok .tt
  | .true => .ok .true
  | .false => .ok .false
  | .zero => .ok .zero
  | .natLit k => .ok (.natLit k)
  | .succ k => .ok (.succ k)
  | .inl a => .ok (.inl a)
  | .inr b => .ok (.inr b)
  | .lam A b => .ok (.lam A b)
  | .pair a b => .ok (.pair a b)
  | .plam b => .ok (.plam b)
  | .abort => .ok .abort
  | .cEmpty l => .ok (.cEmpty l)
  | .cUnit l => .ok (.cUnit l)
  | .cBool l => .ok (.cBool l)
  | .cNat l => .ok (.cNat l)
  | .cU l j => .ok (.cU l j)
  | .cSum a b => .ok (.cSum a b)
  | .cPi a b => .ok (.cPi a b)
  | .cSigma a b => .ok (.cSigma a b)
  | .cPathP a a0 a1 => .ok (.cPathP a a0 a1)
  | .nil => .ok .nil
  | .cons h tl => .ok (.cons h tl)
  | .cList a => .ok (.cList a)
  | .base => .ok .base
  | .cS1 l => .ok (.cS1 l)
  | .inTrunc a => .ok (.inTrunc a)
  | .cTrunc a => .ok (.cTrunc a)
  | .idIn φ p => .ok (.idIn φ p)
  | .cId a a0 a1 => .ok (.cId a a0 a1)
  | .quotIn a => .ok (.quotIn a)
  | .cQuot a r => .ok (.cQuot a r)
  | .inlP a => .ok (.inlP a)
  | .inrP b => .ok (.inrP b)
  | .cPushout a b c f g => .ok (.cPushout a b c f g)

mutual
  /-- Fuel-bounded face-aware weak-head normalizer for `F3` types (`stepTy`). -/
  def whnfTy : Nat → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)
    | 0, _, _, _, _, _, _ => .outOfFuel .whnf
    | fuel + 1, S, _, _, Φ, Γ, A =>
        stepTy (fun Φ Γ A => whnfTy fuel S Φ Γ A) (fun u {_ _} Φ Γ t => whnfTm fuel u S Φ Γ t) Φ Γ A

  /-- Fuel-bounded face-aware weak-head normalizer for `F3` terms (`stepTm`). -/
  def whnfTm : Nat → Bool → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)
    | 0, _, _, _, _, _, _, _ => .outOfFuel .whnf
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, t =>
        stepTm fuel (fun Φ Γ A => whnfTy fuel S Φ Γ A) (fun u {_ _} Φ Γ t => whnfTm fuel u S Φ Γ t)
          unfoldConst S Φ Γ t
end


end Feijoa.Kernel

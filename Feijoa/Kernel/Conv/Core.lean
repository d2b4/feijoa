import Feijoa.Kernel.Eval.LitBase

/-!
# Type-Directed Face-Splitting Conversion Checking & Soundness (`Feijoa.Kernel.Conv`)

Fuel-bounded conversion checking for Fragment `F3`:
- `convTy`: face-splitting + unifier-pruning type conversion normalizing through
  `headTy` (decoding `El` codes and reducing `Glue` faces, handling `U l`,
  `Glue`, `El` split/neutral congruence, and `PathP` endpoints via `convTm`).
- `convTm`: face-splitting + unifier-pruning type-directed term conversion
  normalizing the type via `headTy`, with typed η for `Unit`, `Π`, `Σ`, `PathP`,
  and `Glue`, fast syntactic short-circuit, lazy transparent δ-unfolding, `split`
  case-splitting, canonical universe-code comparison at `U l`, and neutral comparison.
- `convNeut`: bidirectional neutral comparison synthesizing (and normalizing via
  `headTy`) the shared neutral type (including `papp` up to `Φ ⊢ r1 = r2`, `com`,
  `fhcom`, and `unglue`).
- Soundness (`convTy_sound`, `convTm_sound`, `convNeut_sound`), strictly `[propext, Quot.sound]`.
-/

namespace Feijoa.Syntax

abbrev FastTSub.inlPSub {d n : Nat} : FastTSub d (n + 1) (n + 1) :=
  .replace0 (.inlP (.var 0))

abbrev FastTSub.inrPSub {d n : Nat} : FastTSub d (n + 1) (n + 1) :=
  .replace0 (.inrP (.var 0))

abbrev FastTSub.appVarSub {d n : Nat} (f : Tm d n) : FastTSub d (n + 1) (n + 1) :=
  .replace0 (.app f.tshiftFast (.var 0))

abbrev FastTSub.gluePSub {d n : Nat} (f g : Tm d n) : FastTSub (d + 1) (n + 1) (n + 1) :=
  .replace0 (.glueP f.dshiftFast.tshiftFast g.dshiftFast.tshiftFast (.var 0) (.var 0))

end Feijoa.Syntax

namespace Feijoa.Kernel

open Feijoa.Syntax

/-! ## Callback-Factored Conversion Helpers -/

/-- Where a step of the comparison runs. A step computes heads (`Steps.give`) and calls the comparison on smaller parts
    (`Steps.bind`). `CheckOutcome` itself is the comparison that `convTyWith` and the others say, and `Stored`
    (`Feijoa.Kernel.Conv.Stored`) carries a table of answers along. -/
class Steps (M : Type → Type) where
  give {α : Type} : CheckOutcome α → M α
  bind {α β : Type} : M α → (α → M β) → M β

namespace Steps

variable {M : Type → Type} [Steps M] {α β : Type}

/-- Go on with what was computed. -/
@[inline] def after (o : CheckOutcome α) (f : α → M β) : M β := bind (give o) f

@[inline] def done (a : α) : M α := give (.ok a)

end Steps

open Steps (give after done)

instance : Steps CheckOutcome where
  give o := o
  bind := .bind

theorem Steps.give_outcome {α : Type} (o : CheckOutcome α) : (give o : CheckOutcome α) = o := rfl
theorem Steps.bind_outcome {α β : Type} (o : CheckOutcome α) (f : α → CheckOutcome β) :
    Steps.bind o f = o.bind f := rfl
theorem Steps.after_outcome {α β : Type} (o : CheckOutcome α) (f : α → CheckOutcome β) :
    after o f = o.bind f := rfl
theorem Steps.done_outcome {α : Type} (a : α) : (done a : CheckOutcome α) = .ok a := rfl

variable [cmp : GlueCmp]

abbrev ConvTyFn (M : Type → Type := CheckOutcome) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Ty d n → M Bool
abbrev ConvTmFn (M : Type → Type := CheckOutcome) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → Ty d n → M Bool
abbrev ConvNeutFn (M : Type → Type := CheckOutcome) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → M (Option (Ty d n))

variable {M : Type → Type} [Steps M]

@[inline] def convAnd (a : M Bool) (b : Unit → M Bool) : M Bool :=
  Steps.bind a fun ok => if ok then b () else done false

def convBranches {α : Type} : List α → (α → M Bool) → M Bool
  | [], _ => done true
  | x :: xs, f => convAnd (f x) fun _ => convBranches xs f

/-! ## Step Functions (`convTyStep`, `convNeutStep`, `convTmCanon`, `convTmStep`) -/

def convNeutBool (cneut : ConvNeutFn M) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : M Bool :=
  Steps.bind (cneut Φ Γ t u) fun
    | some _ => done true
    | none => done false

/-- Zero-fuel lazy head simplifier (no transparent δ-unfolding): strips `.ann`,
    reduces endpoint-reflexive `com`/`fhcom` (`Φ ⊢ r = r'`), and performs 1-step
    head β-reductions on `.app`/`.fst`/`.snd`/`.papp`. -/
def applyBetaSpine {d n : Nat} (head : Tm d n) (args : List (Tm d n)) : Tm d n :=
  match betaSpineStep head #[] rfl args with
  | some (reduced, rem) => mkApps reduced rem
  | none => mkApps head args

mutual
  def stripLazyApp {d n : Nat} (Φ : FaceCtx d) : Tm d n → List (Tm d n) → Tm d n
    | .app f u, args => stripLazyApp Φ f (u :: args)
    | .ann e _, args => stripLazyApp Φ e args
    | .com A r r' φ u b, args =>
        if entailsDec d Φ (.ceq r r') then stripLazyApp Φ b args
        else mkApps (.com A r r' φ u b) args
    | .fhcom A r r' φ u b, args =>
        if entailsDec d Φ (.ceq r r') then stripLazyApp Φ b args
        else mkApps (.fhcom A r r' φ u b) args
    | .fst p, args =>
        let h := match stripLazyHead Φ p with | .pair a _ => a | p' => .fst p'
        applyBetaSpine h args
    | .snd p, args =>
        let h := match stripLazyHead Φ p with | .pair _ b => b | p' => .snd p'
        applyBetaSpine h args
    | .papp p r, args =>
        let h := match stripLazyHead Φ p with | .plam body => body.dsubst1Fast r | p' => .papp p' r
        applyBetaSpine h args
    | .lam A body, args => applyBetaSpine (.lam A body) args
    | head, args => mkApps head args

  def stripLazyHead {d n : Nat} (Φ : FaceCtx d) : Tm d n → Tm d n
    | .ann e _ => stripLazyHead Φ e
    | .com A r r' φ u b =>
        if entailsDec d Φ (.ceq r r') then stripLazyHead Φ b else .com A r r' φ u b
    | .fhcom A r r' φ u b =>
        if entailsDec d Φ (.ceq r r') then stripLazyHead Φ b else .fhcom A r r' φ u b
    | .app f u => stripLazyApp Φ f [u]
    | .fst p =>
        match stripLazyHead Φ p with
        | .pair a _ => a
        | p' => .fst p'
    | .snd p =>
        match stripLazyHead Φ p with
        | .pair _ b => b
        | p' => .snd p'
    | .papp p r =>
        match stripLazyHead Φ p with
        | .plam body => body.dsubst1Fast r
        | p' => .papp p' r
    | t => t
end

/-- Zero-fuel 1-step δ-unfolding of the head `.const c` under an elimination
    spine (`.app`/`.fst`/`.snd`/`.papp`). Returns `(c, t')` iff `c` is a
    transparent `defDecl`. -/
def unfoldConstHeadOnce (S : Sig) {d n : Nat} : Tm d n → Option (DeclId × Tm d n)
  | .const c ls =>
      match S.lookup c with
      | some ⟨_, .defDecl body, u⟩ =>
          if ls.length = u then some (c, (body.lsubst ls).closedShiftFast) else none
      | _ => none
  | .app f u => (unfoldConstHeadOnce S f).map fun (c, f') => (c, .app f' u)
  | .fst p => (unfoldConstHeadOnce S p).map fun (c, p') => (c, .fst p')
  | .snd p => (unfoldConstHeadOnce S p).map fun (c, p') => (c, .snd p')
  | .papp p r => (unfoldConstHeadOnce S p).map fun (c, p') => (c, .papp p' r)
  | _ => none

/-- Zero-fuel structural head check guarding the speculative head-first neutral
    fast path in `convTyDirect` and `convTmDirect`: returns `true` iff `t` and `u`
    share an identical elimination spine headed by the same constant/variable,
    or share a `com`/`fhcom`/`natRec`/`listRec`/`s1Rec` head with syntactically
    identical motive/tube parameters. -/
def sameFastHead {d n : Nat} : Tm d n → Tm d n → Bool
  | .const c1 ls1, .const c2 ls2 => Nat.beq c1 c2 && Lvl.listEqDec ls1 ls2
  | .var x1, .var x2 => if x1 = x2 then true else false
  | .app f1 _, .app f2 _ => sameFastHead f1 f2
  | .fst p1, .fst p2 => sameFastHead p1 p2
  | .snd p1, .snd p2 => sameFastHead p1 p2
  | .papp p1 _, .papp p2 _ => sameFastHead p1 p2
  | .com A1 _ _ _ t1 _, .com A2 _ _ _ t2 _ => if A1 = A2 ∧ t1 = t2 then true else false
  | .fhcom A1 _ _ _ t1 _, .fhcom A2 _ _ _ t2 _ => if A1 = A2 ∧ t1 = t2 then true else false
  | .natRec C1 z1 s1 _, .natRec C2 z2 s2 _ => if C1 = C2 ∧ z1 = z2 ∧ s1 = s2 then true else false
  | .listRec C1 z1 c1 _, .listRec C2 z2 c2 _ => if C1 = C2 ∧ z1 = z2 ∧ c1 = c2 then true else false
  | .s1Rec C1 b1 l1 _, .s1Rec C2 b2 l2 _ => if C1 = C2 ∧ b1 = b2 ∧ l1 = l2 then true else false
  | .truncRec C1 f1 sq1 _, .truncRec C2 f2 sq2 _ =>
      if C1 = C2 ∧ f1 = f2 ∧ sq1 = sq2 then true else false
  | .coeTrunc A1 r1 r1' _, .coeTrunc A2 r2 r2' _ =>
      if A1 = A2 ∧ r1 = r2 ∧ r1' = r2' then true else false
  | .idRec A1 a1 C1 d1 _, .idRec A2 a2 C2 d2 _ =>
      if A1 = A2 ∧ a1 = a2 ∧ C1 = C2 ∧ d1 = d2 then true else false
  | .coeId A1 a01 a11 r1 r1' _, .coeId A2 a02 a12 r2 r2' _ =>
      if A1 = A2 ∧ a01 = a02 ∧ a11 = a12 ∧ r1 = r2 ∧ r1' = r2' then true else false
  | .quotRec C1 f1 eq1 tr1 _, .quotRec C2 f2 eq2 tr2 _ =>
      if C1 = C2 ∧ f1 = f2 ∧ eq1 = eq2 ∧ tr1 = tr2 then true else false
  | .coeQuot A1 R1 r1 r1' _, .coeQuot A2 R2 r2 r2' _ =>
      if A1 = A2 ∧ R1 = R2 ∧ r1 = r2 ∧ r1' = r2' then true else false
  | .pushoutRec M1 fl1 fr1 fg1 _, .pushoutRec M2 fl2 fr2 fg2 _ =>
      if M1 = M2 ∧ fl1 = fl2 ∧ fr1 = fr2 ∧ fg1 = fg2 then true else false
  | .coePushout A1 B1 C1 f1 g1 r1 r1' _, .coePushout A2 B2 C2 f2 g2 r2 r2' _ =>
      if A1 = A2 ∧ B1 = B2 ∧ C1 = C2 ∧ f1 = f2 ∧ g1 = g2 ∧ r1 = r2 ∧ r1' = r2' then true else false
  | _, _ => false

def convTyDirectCore (fuel : Nat) (S : Sig) (cty : ConvTyFn M) (ctm : ConvTmFn M) (cneut : ConvNeutFn M)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : M Bool :=
  after (headTy fuel S Φ Γ A) fun A' =>
    after (headTy fuel S Φ Γ B) fun B' =>
      if A' = B' then done true
      else
        match A', B' with
        | .sum A1 B1, .sum A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ Γ B1 B2
        | .list A1, .list A2 => cty Φ Γ A1 A2
        | .trunc A1, .trunc A2 => cty Φ Γ A1 A2
        | .id A1 a0 b0, .id A2 a1 b1 =>
            convAnd (cty Φ Γ A1 A2) fun _ =>
              convAnd (ctm Φ Γ a0 a1 A1) fun _ =>
                ctm Φ Γ b0 b1 A1
        | .quot A1 R1, .quot A2 R2 =>
            convAnd (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc (.snoc Γ A1) A1.tshiftFast) R1 R2
        | .pushout A1 B1 C1 f1 g1, .pushout A2 B2 C2 f2 g2 =>
            convAnd (cty Φ Γ A1 A2) fun _ =>
              convAnd (cty Φ Γ B1 B2) fun _ =>
                convAnd (cty Φ Γ C1 C2) fun _ =>
                  convAnd (ctm Φ Γ f1 f2 (.pi C1 A1.tshiftFast)) fun _ =>
                    ctm Φ Γ g1 g2 (.pi C1 B1.tshiftFast)
        | .pi A1 B1, .pi A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
        | .sigma A1 B1, .sigma A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
        | .pathP A1 a0 b0, .pathP A2 a1 b1 =>
            convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
              convAnd (ctm Φ Γ a0 a1 (A1.dsubst1Fast .zero)) fun _ =>
                ctm Φ Γ b0 b1 (A1.dsubst1Fast .one)
        | .u l1, .u l2 => done (Lvl.eqDec l1 l2)
        | .glue φ1 T1 e1 B1, .glue φ2 T2 e2 B2 =>
            if cofEqDec d Φ φ1 φ2 then
              convAnd (cty (φ1 :: Φ) Γ T1 T2) fun _ =>
                convAnd (cty Φ Γ B1 B2) fun _ =>
                  ctm (φ1 :: Φ) Γ e1 e2 (equivTyFast T1 B1)
            else done false
        | .el a1, .el a2 =>
            match a1 with
            | .split φ1 t1 ψ1 u1 =>
                convAnd (cty (φ1 :: Φ) Γ (.el t1) (.el a2)) fun _ =>
                  cty (ψ1 :: Φ) Γ (.el u1) (.el a2)
            | _ =>
                match a2 with
                | .split φ2 t2 ψ2 u2 =>
                    convAnd (cty (φ2 :: Φ) Γ (.el a1) (.el t2)) fun _ =>
                      cty (ψ2 :: Φ) Γ (.el a1) (.el u2)
                | _ => convNeutBool cneut Φ Γ a1 a2
        | _, _ => done false

def convTyDirect (tryFast : Bool) (fuel : Nat) (S : Sig) (cty ctyNoFast : ConvTyFn M)
    (ctm ctmNoFast : ConvTmFn M) (cneut cneutNoFast : ConvNeutFn M)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : M Bool :=
  match A, B with
  | .el a1, .el a2 =>
      let a1' := stripLazyHead Φ a1
      let a2' := stripLazyHead Φ a2
      if a1' = a2' then done true
      else if tryFast && sameFastHead a1' a2' then
        Steps.bind (convNeutBool cneut Φ Γ a1' a2') fun okFast =>
          if okFast then done true
          else convTyDirectCore fuel S ctyNoFast ctmNoFast cneutNoFast Φ Γ (.el a1) (.el a2)
      else convTyDirectCore fuel S cty ctm cneut Φ Γ (.el a1) (.el a2)
  | _, _ => convTyDirectCore fuel S cty ctm cneut Φ Γ A B

def convTyStep (tryFast : Bool) (fuel : Nat) (S : Sig) (cty ctyNoFast : ConvTyFn M)
    (ctm ctmNoFast : ConvTmFn M) (cneut cneutNoFast : ConvNeutFn M)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : M Bool :=
  if A = B then done true
  else if Φ.isEmpty then
    convTyDirect tryFast fuel S cty ctyNoFast ctm ctmNoFast cneut cneutNoFast Φ Γ A B
  else
    convBranches (faceSubsts d Φ) fun θ =>
      cty [] (Γ.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ)) (B.dsubstFast (.fn θ))

def convNeutCoeHitStep (cty : ConvTyFn M) (ctm : ConvTmFn M)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (H1 H2 : Ty (d + 1) n)
    (r1 r1' : Dim d) (b1 : Tm d n) (r2 r2' : Dim d) (b2 : Tm d n) : M (Option (Ty d n)) :=
  if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') then
    match H1, H2 with
    | .trunc A1, .trunc A2 =>
        let checks :=
          convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            ctm Φ Γ b1 b2 (.trunc (A1.dsubst1Fast r1))
        Steps.bind checks fun ok => if ok then done (some (.trunc (A1.dsubst1Fast r1'))) else done none
    | .id A1 a01 a11, .id A2 a02 a12 =>
        let checks :=
          convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            convAnd (ctm Φ.dshiftFast Γ.dshiftFast a01 a02 A1) fun _ =>
              convAnd (ctm Φ.dshiftFast Γ.dshiftFast a11 a12 A1) fun _ =>
                ctm Φ Γ b1 b2 (.id (A1.dsubst1Fast r1) (a01.dsubst1Fast r1) (a11.dsubst1Fast r1))
        Steps.bind checks fun ok =>
          if ok then done (some (.id (A1.dsubst1Fast r1') (a01.dsubst1Fast r1') (a11.dsubst1Fast r1'))) else done none
    | .quot A1 R1, .quot A2 R2 =>
        let checks :=
          convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            convAnd (cty Φ.dshiftFast (.snoc (.snoc Γ.dshiftFast A1) A1.tshiftFast) R1 R2) fun _ =>
              ctm Φ Γ b1 b2 (.quot (A1.dsubst1Fast r1) (R1.dsubst1Fast r1))
        Steps.bind checks fun ok =>
          if ok then done (some (.quot (A1.dsubst1Fast r1') (R1.dsubst1Fast r1'))) else done none
    | .pushout A1 B1 C1 f1 g1, .pushout A2 B2 C2 f2 g2 =>
        let checks :=
          convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            convAnd (cty Φ.dshiftFast Γ.dshiftFast B1 B2) fun _ =>
              convAnd (cty Φ.dshiftFast Γ.dshiftFast C1 C2) fun _ =>
                convAnd (ctm Φ.dshiftFast Γ.dshiftFast f1 f2 (.pi C1 A1.tshiftFast)) fun _ =>
                  convAnd (ctm Φ.dshiftFast Γ.dshiftFast g1 g2 (.pi C1 B1.tshiftFast)) fun _ =>
                    ctm Φ Γ b1 b2
                      (.pushout (A1.dsubst1Fast r1) (B1.dsubst1Fast r1) (C1.dsubst1Fast r1)
                        (f1.dsubst1Fast r1) (g1.dsubst1Fast r1))
        Steps.bind checks fun ok =>
          if ok then
            done (some (.pushout (A1.dsubst1Fast r1') (B1.dsubst1Fast r1') (C1.dsubst1Fast r1')
              (f1.dsubst1Fast r1') (g1.dsubst1Fast r1')))
          else done none
    | _, _ => done none
  else done none

def convNeutStep (fuel : Nat) (S : Sig) (cty : ConvTyFn M) (ctm : ConvTmFn M) (cneut : ConvNeutFn M)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : M (Option (Ty d n)) :=
  match t with
  | .var x =>
      match u with
      | .var y => if x = y then done (some (Γ.lookupFast x)) else done none
      | _ => done none
  | .const c1 ls1 =>
      match u with
      | .const c2 ls2 =>
          if c1 = c2 then
            match S.lookup c1 with
            | some decl =>
                if Nat.beq ls1.length decl.levelParams && Lvl.listEqDec ls1 ls2 then
                  done (some (decl.ty.lsubst ls1).closedShiftFast)
                else done none
            | none => done none
          else done none
      | _ => done none
  | .app f1 u1 =>
      match u with
      | .app f2 u2 =>
          Steps.bind (cneut Φ Γ f1 f2) fun
            | some Tf =>
                after (headTy fuel S Φ Γ Tf) fun
                  | .pi Dom Cod =>
                      Steps.bind (ctm Φ Γ u1 u2 Dom) fun ok =>
                        if ok then done (some (Cod.tsubst1Fast u1)) else done none
                  | _ => done none
            | none => done none
      | _ => done none
  | .fst p1 =>
      match u with
      | .fst p2 =>
          Steps.bind (cneut Φ Γ p1 p2) fun
            | some Tp =>
                after (headTy fuel S Φ Γ Tp) fun
                  | .sigma Dom _ => done (some Dom)
                  | _ => done none
            | none => done none
      | _ => done none
  | .snd p1 =>
      match u with
      | .snd p2 =>
          Steps.bind (cneut Φ Γ p1 p2) fun
            | some Tp =>
                after (headTy fuel S Φ Γ Tp) fun
                  | .sigma _ Cod => done (some (Cod.tsubst1Fast (.fst p1)))
                  | _ => done none
            | none => done none
      | _ => done none
  | .papp p1 r1 =>
      match u with
      | .papp p2 r2 =>
          if entailsDec d Φ (.ceq r1 r2) then
            Steps.bind (cneut Φ Γ p1 p2) fun
              | some Tp =>
                  after (headTy fuel S Φ Γ Tp) fun
                    | .pathP Body _ _ => done (some (Body.dsubst1Fast r1))
                    | _ => done none
              | none => done none
          else done none
      | _ => done none
  | .emptyRec C1 t1 =>
      match u with
      | .emptyRec C2 t2 =>
          Steps.bind (convAnd (cty Φ (.snoc Γ .empty) C1 C2) fun _ => ctm Φ Γ t1 t2 .empty) fun ok =>
            if ok then done (some (C1.tsubst1Fast t1)) else done none
      | _ => done none
  | .boolRec C1 t1 u0 v0 =>
      match u with
      | .boolRec C2 t2 u1 v1 =>
          let checks :=
            convAnd (cty Φ (.snoc Γ .bool) C1 C2) fun _ =>
              convAnd (ctm Φ Γ t1 t2 .bool) fun _ =>
                convAnd (ctm Φ Γ u0 u1 (C1.tsubst1Fast .true)) fun _ =>
                  ctm Φ Γ v0 v1 (C1.tsubst1Fast .false)
          Steps.bind checks fun ok => if ok then done (some (C1.tsubst1Fast t1)) else done none
      | _ => done none
  | .natRec C1 z1 s1 t1 =>
      match u with
      | .natRec C2 z2 s2 t2 =>
          let checks :=
            convAnd (cty Φ (.snoc Γ .nat) C1 C2) fun _ =>
              convAnd (ctm Φ Γ z1 z2 (C1.tsubst1Fast .zero)) fun _ =>
                convAnd (ctm Φ (.snoc (.snoc Γ .nat) C1) s1 s2 (C1.tsubstFast .natStep)) fun _ =>
                  ctm Φ Γ t1 t2 .nat
          Steps.bind checks fun ok => if ok then done (some (C1.tsubst1Fast t1)) else done none
      | _ => done none
  | .sumRec C1 u1 v1 t1 =>
      match u with
      | .sumRec C2 u2 v2 t2 =>
          Steps.bind (cneut Φ Γ t1 t2) fun
            | some Ts =>
                after (headTy fuel S Φ Γ Ts) fun
                  | .sum A1 B1 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.sum A1 B1)) C1 C2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A1) u1 u2 (C1.tsubstFast .inlSub)) fun _ =>
                            ctm Φ (.snoc Γ B1) v1 v2 (C1.tsubstFast .inrSub)
                      Steps.bind checks fun ok => if ok then done (some (C1.tsubst1Fast t1)) else done none
                  | _ => done none
            | none => done none
      | _ => done none
  | .listRec C1 z1 c1 xs1 =>
      match u with
      | .listRec C2 z2 c2 xs2 =>
          Steps.bind (cneut Φ Γ xs1 xs2) fun
            | some Ts =>
                after (headTy fuel S Φ Γ Ts) fun
                  | .list A0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.list A0)) C1 C2) fun _ =>
                          convAnd (ctm Φ Γ z1 z2 (C1.tsubst1Fast .nil)) fun _ =>
                            ctm Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshiftFast)) C1.listMotiveFast)
                              c1 c2 (C1.tsubstFast .listStep)
                      Steps.bind checks fun ok => if ok then done (some (C1.tsubst1Fast xs1)) else done none
                  | _ => done none
            | none => done none
      | _ => done none
  | .s1Rec C1 b1 l1 x1 =>
      match u with
      | .s1Rec C2 b2 l2 x2 =>
          let checks :=
            convAnd (cty Φ (.snoc Γ .s1) C1 C2) fun _ =>
              convAnd (ctm Φ Γ b1 b2 (C1.tsubst1Fast .base)) fun _ =>
                convAnd (ctm Φ.dshiftFast Γ.dshiftFast l1 l2 (C1.dshiftFast.tsubst1Fast (.loop (.var 0)))) fun _ =>
                  ctm Φ Γ x1 x2 .s1
          Steps.bind checks fun ok => if ok then done (some (C1.tsubst1Fast x1)) else done none
      | _ => done none
  | .truncRec C1 f1 sq1 x1 =>
      match u with
      | .truncRec C2 f2 sq2 x2 =>
          Steps.bind (cneut Φ Γ x1 x2) fun
            | some Ts =>
                after (headTy fuel S Φ Γ Ts) fun
                  | .trunc A0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.trunc A0)) C1 C2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A0) f1 f2 (C1.tsubstFast .inTruncSub)) fun _ =>
                            ctm Φ Γ sq1 sq2 (truncSqTyFast A0 C1)
                      Steps.bind checks fun ok => if ok then done (some (C1.tsubst1Fast x1)) else done none
                  | _ => done none
            | none => done none
      | _ => done none
  | .idRec A1 a01 C1 d1 e1 =>
      match u with
      | .idRec A2 a02 C2 d2 e2 =>
          Steps.bind (cneut Φ Γ e1 e2) fun
            | some Te =>
                after (headTy fuel S Φ Γ Te) fun
                  | .id _ _ a1 =>
                      let checks :=
                        convAnd (cty Φ Γ A1 A2) fun _ =>
                          convAnd (ctm Φ Γ a01 a02 A1) fun _ =>
                            convAnd (cty Φ (.snoc (.snoc Γ A1) (.id A1.tshiftFast a01.tshiftFast (.var 0))) C1 C2) fun _ =>
                              ctm Φ Γ d1 d2 (C1.tsubst2Fast a01 (Tm.reflIdFast a01))
                      Steps.bind checks fun ok => if ok then done (some (C1.tsubst2Fast a1 e1)) else done none
                  | _ => done none
            | none => done none
      | _ => done none
  | .quotRec C1 f1 eq1 tr1 x1 =>
      match u with
      | .quotRec C2 f2 eq2 tr2 x2 =>
          Steps.bind (cneut Φ Γ x1 x2) fun
            | some Tx =>
                after (headTy fuel S Φ Γ Tx) fun
                  | .quot A0 R0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.quot A0 R0)) C1 C2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A0) f1 f2 (C1.tsubstFast .quotInSub)) fun _ =>
                            convAnd (ctm Φ Γ eq1 eq2 (quotEqTyFast A0 R0 C1 f1)) fun _ =>
                              ctm Φ Γ tr1 tr2 (quotSetTyFast A0 R0 C1)
                      Steps.bind checks fun ok => if ok then done (some (C1.tsubst1Fast x1)) else done none
                  | _ => done none
            | none => done none
      | _ => done none
  | .pushoutRec M1 fl1 fr1 fg1 x1 =>
      match u with
      | .pushoutRec M2 fl2 fr2 fg2 x2 =>
          Steps.bind (cneut Φ Γ x1 x2) fun
            | some Tx =>
                after (headTy fuel S Φ Γ Tx) fun
                  | .pushout A0 B0 C0 f0 g0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.pushout A0 B0 C0 f0 g0)) M1 M2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A0) fl1 fl2 (M1.tsubstFast .inlPSub)) fun _ =>
                            convAnd (ctm Φ (.snoc Γ B0) fr1 fr2 (M1.tsubstFast .inrPSub)) fun _ =>
                              ctm Φ.dshiftFast (.snoc Γ.dshiftFast C0.dshiftFast) fg1 fg2
                                (M1.dshiftFast.tsubstFast (.gluePSub f0 g0))
                      Steps.bind checks fun ok => if ok then done (some (M1.tsubst1Fast x1)) else done none
                  | _ => done none
            | none => done none
      | _ => done none
  | .coeHit H1 r1 r1' b1 =>
      match u with
      | .coeHit H2 r2 r2' b2 => convNeutCoeHitStep cty ctm Φ Γ H1 H2 r1 r1' b1 r2 r2' b2
      | _ => done none
  | .com A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .com A2 r2 r2' φ2 t2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            let checks :=
              convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
                convAnd (ctm (φ1.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t1 t2 A1) fun _ =>
                  ctm Φ Γ b1 b2 (A1.dsubst1Fast r1)
            Steps.bind checks fun ok => if ok then done (some (A1.dsubst1Fast r1')) else done none
          else done none
      | _ => done none
  | .fhcom A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .fhcom A2 r2 r2' φ2 t2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            let checks :=
              convAnd (cty Φ Γ A1 A2) fun _ =>
                convAnd (ctm (φ1.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t1 t2 A1.dshiftFast) fun _ =>
                  ctm Φ Γ b1 b2 A1
            Steps.bind checks fun ok => if ok then done (some A1) else done none
          else done none
      | _ => done none
  | .unglue φ1 e1 B1 g1 =>
      match u with
      | .unglue φ2 e2 B2 g2 =>
          match cmp.glue with
          | .asWritten =>
              if φ1 = φ2 ∧ e1 = e2 ∧ B1 = B2 then
                Steps.bind (cneut Φ Γ g1 g2) fun
                  | some _ => done (some B1)
                  | none => done none
              else done none
          | .evaluated | .bodyLevels | .everyFace =>
              let checks :=
                convAnd (give (sameEquivWith (fun Φ' t => headTm fuel true S Φ' Γ t) Φ φ1 e1 φ2 e2)) fun _ =>
                  if B1 = B2 then done true else cty Φ Γ B1 B2
              Steps.bind checks fun ok =>
                if ok then
                  Steps.bind (cneut Φ Γ g1 g2) fun
                    | some _ => done (some B1)
                    | none => done none
                else done none
      | _ => done none
  | _ => done none

/-- Single-level structural code-level synthesis with a caller-supplied WHNF fallback `rec`.
    Whenever `HasType S Φ Γ a (.u l)` and this returns `.ok (some k)`, `TyEq S Φ Γ (.u l) (.u k)`
    holds directly (without requiring context strengthening across `cPi`/`cSigma` binders). -/
def inferCodeLvlExactStep (fuel : Nat) (S : Sig)
    (rec : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)) :
    {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)
  | _, _, _, _, .cEmpty l | _, _, _, _, .cUnit l | _, _, _, _, .cBool l
  | _, _, _, _, .cNat l | _, _, _, _, .cU l _ | _, _, _, _, .cS1 l => .ok (some l)
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvlExactStep fuel S rec Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvlExactStep fuel S rec Φ Γ b).bind fun
              | none => .ok none
              | some l2 => .ok (some (.lmax l1 l2))
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvlExactStep fuel S rec Φ.dshiftFast Γ.dshiftFast a
  | _, _, Φ, Γ, .cGlue _ _ _ b => inferCodeLvlExactStep fuel S rec Φ Γ b
  | _, _, Φ, Γ, .lift a => (inferCodeLvlExactStep fuel S rec Φ Γ a).map (Option.map .succ)
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvlExactStep fuel S rec Φ Γ a
  | _, _, Φ, Γ, .cPushout a b c _ _ =>
      (inferCodeLvlExactStep fuel S rec Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvlExactStep fuel S rec Φ Γ b).bind fun
              | none => .ok none
              | some l2 =>
                  (inferCodeLvlExactStep fuel S rec Φ Γ c).bind fun
                    | none => .ok none
                    | some l3 => .ok (some (.lmax l1 (.lmax l2 l3)))
  | _, _, _, _, .cPi _ _ | _, _, _, _, .cSigma _ _ | _, _, _, _, .cQuot _ _ => .ok none
  | _, _, Φ, Γ, .app f u =>
      let fallback :=
        (synthNeutralTyWith (headTy fuel S Φ Γ) S Γ (.app f u)).bind fun
          | some T =>
              (headTy fuel S Φ Γ T).bind fun
                | .u l => .ok (some l)
                | _ => rec Φ Γ (.app f u)
          | none => rec Φ Γ (.app f u)
      match f with
      | .lam A (.var ⟨0, _⟩) =>
          (headTy fuel S Φ Γ A).bind fun
            | .u l => .ok (some l)
            | _ => rec Φ Γ (.app (.lam A (.var ⟨0, Nat.zero_lt_succ _⟩)) u)
      | _ => fallback
  | _, _, Φ, Γ, t =>
      (synthNeutralTyWith (headTy fuel S Φ Γ) S Γ t).bind fun
        | some T =>
            (headTy fuel S Φ Γ T).bind fun
              | .u l => .ok (some l)
              | _ => rec Φ Γ t
        | none => rec Φ Γ t

/-- Exact universe-level synthesis for codes and reducible code terms (`D16`, Issue #4):
    reduces non-synthesizing terms (such as β-redexes and unannotated pair projections)
    via `headTm` while guaranteeing `TyEq S Φ Γ (.u l) (.u k)`. -/
def inferCodeLvlExact : Nat → Sig →
    {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)
  | 0, S, _, _, Φ, Γ, t =>
      inferCodeLvlExactStep 0 S (fun _ _ _ => .outOfFuel .conv) Φ Γ t
  | fuel + 1, S, _, _, Φ, Γ, t =>
      inferCodeLvlExactStep (fuel + 1) S (fun Φ' Γ' t' =>
        (headTm (fuel + 1) true S Φ' Γ' t').bind fun t'' =>
          if t'' = t' then .ok none
          else inferCodeLvlExact fuel S Φ' Γ' t'') Φ Γ t

mutual
/-- Synthesize the universe level `k` of a universe-code term `a : U l`, returning
    `some k` with `HasType S Φ Γ a (.u k)`. Handles all canonical universe codes,
    all neutral terms via `synthNeutralTyWith` + `headTy`, and reducible code terms
    (β-redexes, pair projections, etc.) via `inferCodeLvlExact`. That gives up on a redex whose value is
    a function type, a sigma type or a quotient, or has one inside. The way `bodyLevels` then reads the
    level from the body (`inferBodyLvl`). -/
def inferCodeLvl (fuel : Nat) (S : Sig) :
    {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)
  | _, _, _, _, .cEmpty l | _, _, _, _, .cUnit l | _, _, _, _, .cBool l
  | _, _, _, _, .cNat l | _, _, _, _, .cU l _ | _, _, _, _, .cS1 l => .ok (some l)
  | _, _, Φ, Γ, .cSum a b =>
      (inferCodeLvl fuel S Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvl fuel S Φ Γ b).bind fun
              | none => .ok none
              | some l2 => .ok (some (.lmax l1 l2))
  | _, _, Φ, Γ, .cPi a b =>
      (inferCodeLvl fuel S Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvl fuel S Φ (.snoc Γ (.el a)) b).bind fun
              | none => .ok none
              | some l2 => .ok (some (.lmax l1 l2))
  | _, _, Φ, Γ, .cSigma a b =>
      (inferCodeLvl fuel S Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvl fuel S Φ (.snoc Γ (.el a)) b).bind fun
              | none => .ok none
              | some l2 => .ok (some (.lmax l1 l2))
  | _, _, Φ, Γ, .cPathP a _ _ => inferCodeLvl fuel S Φ.dshiftFast Γ.dshiftFast a
  | _, _, Φ, Γ, .cGlue φ t _ b =>
      (inferCodeLvl fuel S (φ :: Φ) Γ t).bind fun
        | none => .ok none
        | some lt =>
            (inferCodeLvl fuel S Φ Γ b).bind fun
              | none => .ok none
              | some lb => if Lvl.eqDec lt lb then .ok (some lb) else .ok none
  | _, _, Φ, Γ, .lift a => (inferCodeLvl fuel S Φ Γ a).map (Option.map .succ)
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ =>
      inferCodeLvl fuel S Φ Γ a
  | _, _, Φ, Γ, .cQuot a r =>
      (inferCodeLvl fuel S Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvl fuel S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshiftFast) r).bind fun
              | none => .ok none
              | some l2 => .ok (some (.lmax l1 l2))
  | _, _, Φ, Γ, .cPushout a b c _ _ =>
      (inferCodeLvl fuel S Φ Γ a).bind fun
        | none => .ok none
        | some l1 =>
            (inferCodeLvl fuel S Φ Γ b).bind fun
              | none => .ok none
              | some l2 =>
                  (inferCodeLvl fuel S Φ Γ c).bind fun
                    | none => .ok none
                    | some l3 => .ok (some (.lmax l1 (.lmax l2 l3)))
  | _, _, Φ, Γ, .app f u =>
      (inferCodeLvlExact fuel S Φ Γ (.app f u)).bind fun
        | some l => .ok (some l)
        | none =>
            match cmp.glue with
            | .asWritten | .evaluated => .ok none
            | .bodyLevels | .everyFace => inferBodyLvl fuel S 0 Φ Γ f
  | _, _, Φ, Γ, t => inferCodeLvlExact fuel S Φ Γ t
termination_by structural _ _ _ _ t => t

/-- The level of the type that `t` gives when it is applied to `k + 1` arguments, read under the binders of
    `t` without computing the application (#588): a level does not depend on the arguments. `t` is a
    function of at least that many variables, or such a function applied. Otherwise `none`. -/
def inferBodyLvl (fuel : Nat) (S : Sig) :
    (k : Nat) → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)
  | k, _, _, Φ, Γ, .app f _ => inferBodyLvl fuel S (k + 1) Φ Γ f
  | k + 1, _, _, Φ, Γ, .lam A b => inferBodyLvl fuel S k Φ (.snoc Γ A) b
  | 0, _, _, Φ, Γ, .lam A b => inferCodeLvl fuel S Φ (.snoc Γ A) b
  | _, _, _, _, _, _ => .ok none
termination_by structural _ _ _ _ _ t => t
end

def convTmCanonCore (fuel : Nat) (S : Sig) (ctm : ConvTmFn M) (cneut : ConvNeutFn M) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : M Bool :=
  match A with
  | .bool =>
      match t with
      | .true => match u with | .true => done true | _ => convNeutBool cneut Φ Γ t u
      | .false => match u with | .false => done true | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .nat =>
      -- A literal is read as the constructor it stands for (`natCanon`).
      match natCanon t with
      | .zero =>
          match natCanon u with
          | .zero => done true
          | _ => convNeutBool cneut Φ Γ t u
      | .succ k1 =>
          match natCanon u with
          | .succ k2 => ctm Φ Γ k1 k2 .nat
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .sum A1 A2 =>
      match t with
      | .inl a1 => match u with | .inl a2 => ctm Φ Γ a1 a2 A1 | _ => convNeutBool cneut Φ Γ t u
      | .inr b1 => match u with | .inr b2 => ctm Φ Γ b1 b2 A2 | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .list A1 =>
      match t with
      | .nil => match u with | .nil => done true | _ => convNeutBool cneut Φ Γ t u
      | .cons h1 t1 =>
          match u with
          | .cons h2 t2 => convAnd (ctm Φ Γ h1 h2 A1) fun _ => ctm Φ Γ t1 t2 (.list A1)
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .s1 =>
      match t with
      | .base => match u with | .base => done true | _ => convNeutBool cneut Φ Γ t u
      | .loop r1 =>
          match u with
          | .loop r2 => if entailsDec d Φ (.ceq r1 r2) then done true else done false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .trunc A1 =>
      match t with
      | .inTrunc a1 =>
          match u with
          | .inTrunc a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBool cneut Φ Γ t u
      | .squash x1 y1 r1 =>
          match u with
          | .squash x2 y2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then
                convAnd (ctm Φ Γ x1 x2 (.trunc A1)) fun _ => ctm Φ Γ y1 y2 (.trunc A1)
              else done false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .id A1 a0 a1 =>
      match t with
      | .idIn φ1 p1 =>
          match u with
          | .idIn φ2 p2 =>
              if cofEqDec d Φ φ1 φ2 then
                ctm Φ Γ p1 p2 (.pathP A1.dshiftFast a0 a1)
              else done false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .quot A1 R1 =>
      match t with
      | .quotIn a1 =>
          match u with
          | .quotIn a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBool cneut Φ Γ t u
      | .quotEq a01 a11 rel1 r1 =>
          match u with
          | .quotEq a02 a12 rel2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then
                convAnd (ctm Φ Γ a01 a02 A1) fun _ =>
                  convAnd (ctm Φ Γ a11 a12 A1) fun _ =>
                    ctm Φ Γ rel1 rel2 (R1.tsubst2Fast a01 a11)
              else done false
          | _ => convNeutBool cneut Φ Γ t u
      | .quotTrunc x1 y1 p1 q1 r1 s1 =>
          match u with
          | .quotTrunc x2 y2 p2 q2 r2 s2 =>
              if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq s1 s2) then
                convAnd (ctm Φ Γ x1 x2 (.quot A1 R1)) fun _ =>
                  convAnd (ctm Φ Γ y1 y2 (.quot A1 R1)) fun _ =>
                    convAnd (ctm Φ Γ p1 p2 (.pathP (Ty.quot A1 R1).dshiftFast x1 y1)) fun _ =>
                      ctm Φ Γ q1 q2 (.pathP (Ty.quot A1 R1).dshiftFast x1 y1)
              else done false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .pushout A1 B1 C1 _ _ =>
      match t with
      | .inlP a1 =>
          match u with
          | .inlP a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBool cneut Φ Γ t u
      | .inrP b1 =>
          match u with
          | .inrP b2 => ctm Φ Γ b1 b2 B1
          | _ => convNeutBool cneut Φ Γ t u
      | .glueP _ _ c1 r1 =>
          match u with
          | .glueP _ _ c2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then
                ctm Φ Γ c1 c2 C1
              else done false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .u l =>
      match t with
      | .cEmpty l1 => match u with | .cEmpty l2 => done (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cUnit l1 => match u with | .cUnit l2 => done (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cBool l1 => match u with | .cBool l2 => done (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cNat l1 => match u with | .cNat l2 => done (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cU l1 j1 => match u with | .cU l2 j2 => done (Lvl.eqDec l1 l2 && Lvl.eqDec j1 j2) | _ => convNeutBool cneut Φ Γ t u
      | .cSum a1 b1 =>
          match u with
          | .cSum a2 b2 =>
              after (inferCodeLvl fuel S Φ Γ a1) fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    after (inferCodeLvl fuel S Φ Γ a2) fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          after (inferCodeLvl fuel S Φ Γ b1) fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                after (inferCodeLvl fuel S Φ Γ b2) fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ Γ b1 b2 (.u k2)
                                      else done false
          | _ => convNeutBool cneut Φ Γ t u
      | .cPi a1 b1 =>
          match u with
          | .cPi a2 b2 =>
              after (inferCodeLvl fuel S Φ Γ a1) fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    after (inferCodeLvl fuel S Φ Γ a2) fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          after (inferCodeLvl fuel S Φ (.snoc Γ (.el a1)) b1) fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                after (inferCodeLvl fuel S Φ (.snoc Γ (.el a2)) b2) fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2)
                                      else done false
          | _ => convNeutBool cneut Φ Γ t u
      | .cSigma a1 b1 =>
          match u with
          | .cSigma a2 b2 =>
              after (inferCodeLvl fuel S Φ Γ a1) fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    after (inferCodeLvl fuel S Φ Γ a2) fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          after (inferCodeLvl fuel S Φ (.snoc Γ (.el a1)) b1) fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                after (inferCodeLvl fuel S Φ (.snoc Γ (.el a2)) b2) fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2)
                                      else done false
          | _ => convNeutBool cneut Φ Γ t u
      | .cPathP a1 u0 v0 =>
          match u with
          | .cPathP a2 u1 v1 =>
              convAnd (ctm Φ.dshiftFast Γ.dshiftFast a1 a2 (.u l)) fun _ =>
                convAnd (ctm Φ Γ u0 u1 (.el (a1.dsubst1Fast .zero))) fun _ =>
                  ctm Φ Γ v0 v1 (.el (a1.dsubst1Fast .one))
          | _ => convNeutBool cneut Φ Γ t u
      | .cGlue φ1 t1 e1 b1 =>
          match u with
          | .cGlue φ2 t2 e2 b2 =>
              if cofEqDec d Φ φ1 φ2 then
                convAnd (ctm (φ1 :: Φ) Γ t1 t2 (.u l)) fun _ =>
                  convAnd (ctm Φ Γ b1 b2 (.u l)) fun _ =>
                    ctm (φ1 :: Φ) Γ e1 e2 (equivTyFast (.el t1) (.el b1))
              else done false
          | _ => convNeutBool cneut Φ Γ t u
      | .cList a1 =>
          match u with
          | .cList a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBool cneut Φ Γ t u
      | .cS1 l1 => match u with | .cS1 l2 => done (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cTrunc a1 =>
          match u with
          | .cTrunc a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBool cneut Φ Γ t u
      | .cId a1 u0 v0 =>
          match u with
          | .cId a2 u1 v1 =>
              convAnd (ctm Φ Γ a1 a2 (.u l)) fun _ =>
                convAnd (ctm Φ Γ u0 u1 (.el a1)) fun _ =>
                  ctm Φ Γ v0 v1 (.el a1)
          | _ => convNeutBool cneut Φ Γ t u
      | .cQuot a1 r1 =>
          match u with
          | .cQuot a2 r2 =>
              after (inferCodeLvl fuel S Φ Γ a1) fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    after (inferCodeLvl fuel S Φ Γ a2) fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          after (inferCodeLvl fuel S Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1) fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                after (inferCodeLvl fuel S Φ (.snoc (.snoc Γ (.el a2)) (Ty.el a2).tshiftFast) r2) fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ =>
                                          ctm Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1 r2 (.u k2)
                                      else done false
          | _ => convNeutBool cneut Φ Γ t u
      | .cPushout a1 b1 c1 f1 g1 =>
          match u with
          | .cPushout a2 b2 c2 f2 g2 =>
              after (inferCodeLvl fuel S Φ Γ a1) fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    after (inferCodeLvl fuel S Φ Γ a2) fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          after (inferCodeLvl fuel S Φ Γ b1) fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                after (inferCodeLvl fuel S Φ Γ b2) fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      after (inferCodeLvl fuel S Φ Γ c1) fun
                                        | none => convNeutBool cneut Φ Γ t u
                                        | some k3 =>
                                            after (inferCodeLvl fuel S Φ Γ c2) fun
                                              | none => convNeutBool cneut Φ Γ t u
                                              | some k3' =>
                                                  if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec k3 k3' &&
                                                      Lvl.eqDec (.lmax k1 (.lmax k2 k3)) l then
                                                    convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ =>
                                                      convAnd (ctm Φ Γ b1 b2 (.u k2)) fun _ =>
                                                        convAnd (ctm Φ Γ c1 c2 (.u k3)) fun _ =>
                                                          convAnd (ctm Φ Γ f1 f2 (.pi (.el c1) (Ty.el a1).tshiftFast)) fun _ =>
                                                            ctm Φ Γ g1 g2 (.pi (.el c1) (Ty.el b1).tshiftFast)
                                                  else done false
          | _ => convNeutBool cneut Φ Γ t u
      | .lift a1 =>
          match u with
          | .lift a2 =>
              match l with
              | .succ k => ctm Φ Γ a1 a2 (.u k)
              | _ =>
                  after (inferCodeLvl fuel S Φ Γ a1) fun
                    | none => convNeutBool cneut Φ Γ t u
                    | some k1 =>
                        after (inferCodeLvl fuel S Φ Γ a2) fun
                          | none => convNeutBool cneut Φ Γ t u
                          | some k2 =>
                              if Lvl.eqDec k1 k2 && Lvl.eqDec (.succ k1) l then
                                ctm Φ Γ a1 a2 (.u k1)
                              else done false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | _ => convNeutBool cneut Φ Γ t u

def convTmCanon (fuel : Nat) (S : Sig) (ctm : ConvTmFn M) (cneut : ConvNeutFn M) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : M Bool :=
  if t = u then done true
  else
    match t with
    | .split φ1 t1 ψ1 u1 =>
        convAnd (ctm (φ1 :: Φ) Γ t1 u A) fun _ => ctm (ψ1 :: Φ) Γ u1 u A
    | _ =>
        match u with
        | .split φ2 t2 ψ2 u2 =>
            convAnd (ctm (φ2 :: Φ) Γ t t2 A) fun _ => ctm (ψ2 :: Φ) Γ t u2 A
        | _ => convTmCanonCore fuel S ctm cneut Φ Γ t u A

/-- Comparison at a type without an η rule: reduce both sides without unfolding top-level
    transparent constants (lazy δ-unfolding), then fully, then compare heads. -/
def convTmLazy (fuel : Nat) (S : Sig) (ctm : ConvTmFn M) (cneut : ConvNeutFn M)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A' : Ty d n) : M Bool :=
  after (headTm fuel false S Φ Γ t) fun t1 =>
    after (headTm fuel false S Φ Γ u) fun u1 =>
      if t1 = u1 then done true
      else
        after (headTm fuel true S Φ Γ t1) fun t2 =>
          after (headTm fuel true S Φ Γ u1) fun u2 =>
            convTmCanon fuel S ctm cneut Φ Γ t2 u2 A'

/-- Literal comparison at `Nat` (`M10.0n`, design note §6.2). When a literal occurs along the
    application spine of either side (`hasLitArg`), both sides are evaluated by `evalNatLit` as
    given, and their values decide; when either has no value, `k` (the lazy path) decides. The
    terms are not put in weak-head normal form first: `headTm` would unroll a `natRec` over a
    literal lazily, one fuel level per step, before the evaluator could iterate it. The step budget
    is `litBudget fuel` for the `fuel` left at this comparison: about `1024 × --fuel` at a
    top-level comparison, less under nested conversion (η, path endpoints, the canonical `succ`
    case). A comparison with no literal is `k ()` unchanged. `k` is a thunk: compiled Lean
    evaluates an argument before the call, so a plain argument would run the lazy path, at full
    fuel, on every comparison the evaluator decides. -/
def convNatLit (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
    (k : Unit → M Bool) : M Bool :=
  if hasLitArg t || hasLitArg u then
    after (evalNatLit fuel S Φ Γ t) fun
      | some a =>
          after (evalNatLit fuel S Φ Γ u) fun
            | some b => done (Nat.beq a b)
            | none => k ()
      | none => k ()
  else k ()

def convTmDirectCore (fuel : Nat) (S : Sig) (ctm : ConvTmFn M) (cneut : ConvNeutFn M)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : M Bool :=
  after (headTy fuel S Φ Γ A) fun A' =>
    match A' with
    | .unit => done true
    | .pi Dom Cod =>
        ctm Φ (.snoc Γ Dom) (.app t.tshiftFast (.var 0)) (.app u.tshiftFast (.var 0)) Cod
    | .sigma Dom Cod =>
        convAnd (ctm Φ Γ (.fst t) (.fst u) Dom) fun _ =>
          ctm Φ Γ (.snd t) (.snd u) (Cod.tsubst1Fast (.fst t))
    | .pathP Body _ _ =>
        ctm Φ.dshiftFast Γ.dshiftFast (.papp t.dshiftFast (.var 0)) (.papp u.dshiftFast (.var 0)) Body
    | .glue φ T e B =>
        convAnd (ctm (φ :: Φ) Γ t u T) fun _ =>
          ctm Φ Γ (.unglue φ e B t) (.unglue φ e B u) B
    | .nat =>
        convNatLit fuel S Φ Γ t u
          (fun _ => convTmLazy fuel S ctm cneut Φ Γ t u .nat)
    | .empty | .bool | .sum _ _ | .list _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _
    | .pushout _ _ _ _ _ | .u _ | .el _ =>
        convTmLazy fuel S ctm cneut Φ Γ t u A'

def convTmDirect (tryFast : Bool) (fuel : Nat) (S : Sig) (ctm ctmNoFast : ConvTmFn M)
    (cneut cneutNoFast : ConvNeutFn M)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : M Bool :=
  let t0 := stripLazyHead Φ t
  let u0 := stripLazyHead Φ u
  if t0 = u0 then done true
  else if tryFast && sameFastHead t0 u0 then
    Steps.bind (convNeutBool cneut Φ Γ t0 u0) fun okFast =>
      if okFast then done true
      else convTmDirectCore fuel S ctmNoFast cneutNoFast Φ Γ t0 u0 A
  else
    match unfoldConstHeadOnce S t0, unfoldConstHeadOnce S u0 with
    | some (c1, t1), some (c2, u1) =>
        if c1 > c2 then ctm Φ Γ t1 u0 A
        else if c2 > c1 then ctm Φ Γ t0 u1 A
        else convTmDirectCore fuel S ctm cneut Φ Γ t0 u0 A
    | _, _ => convTmDirectCore fuel S ctm cneut Φ Γ t0 u0 A

def convTmStep (tryFast : Bool) (fuel : Nat) (S : Sig) (ctm ctmNoFast : ConvTmFn M)
    (cneut cneutNoFast : ConvNeutFn M)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : M Bool :=
  if t = u then done true
  else if Φ.isEmpty then
    convTmDirect tryFast fuel S ctm ctmNoFast cneut cneutNoFast Φ Γ t u A
  else
    convBranches (faceSubsts d Φ) fun θ =>
      ctm [] (Γ.dsubstFast (.fn θ)) (t.dsubstFast (.fn θ)) (u.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ))

/-! ## Top-Level Fuel Recursion (Direct Mutual `Nat` Recursion — ADR-21, D18) -/

mutual
  /-- Fuel-bounded judgmental type conversion parameterized by `tryFast` (`D18`, Issue #3):
      head-first neutral congruence runs with `tryFast = true` (preserving nested positive
      fast-path wins), while the unfolding fallback after a failed `sameFastHead` check
      runs with `tryFast = false`, preventing exponential re-comparison of mismatched
      arguments under nested transparent definitions. -/
  def convTyWith (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
      (A B : Ty d n) : CheckOutcome Bool :=
    match fuel with
    | 0 => .outOfFuel .conv
    | fuel + 1 =>
        convTyStep tryFast fuel S
          (convTyWith tryFast fuel S) (convTyWith false fuel S)
          (convTmWith tryFast fuel S) (convTmWith false fuel S)
          (convNeutWith tryFast fuel S) (convNeutWith false fuel S) Φ Γ A B
  termination_by structural fuel

  /-- Fuel-bounded type-directed judgmental term conversion parameterized by `tryFast`. -/
  def convTmWith (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
      (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
    match fuel with
    | 0 => .outOfFuel .conv
    | fuel + 1 =>
        convTmStep tryFast fuel S
          (convTmWith tryFast fuel S) (convTmWith false fuel S)
          (convNeutWith tryFast fuel S) (convNeutWith false fuel S) Φ Γ t u A
  termination_by structural fuel

  /-- Fuel-bounded structural neutral comparison parameterized by `tryFast`. -/
  def convNeutWith (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
      (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
    match fuel with
    | 0 => .outOfFuel .conv
    | fuel + 1 =>
        convNeutStep fuel S (convTyWith tryFast fuel S) (convTmWith tryFast fuel S)
          (convNeutWith tryFast fuel S) Φ Γ t u
  termination_by structural fuel
end

/-- Fuel-bounded structural neutral comparison returning the shared synthesized type. -/
abbrev convNeut (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  convNeutWith true fuel S Φ Γ t u

end Feijoa.Kernel

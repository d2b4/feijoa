import Feijoa.Kernel.Eval.LitBase

/-!
# Type-Directed Face-Splitting Conversion Checking & Soundness (`Feijoa.Kernel.Conv`)

Fuel-bounded conversion checking for Fragment `F3`:
- `convTy`: face-splitting + unifier-pruning type conversion normalizing through
  `whnfTy` (decoding `El` codes and reducing `Glue` faces, handling `U l`,
  `Glue`, `El` split/neutral congruence, and `PathP` endpoints via `convTm`).
- `convTm`: face-splitting + unifier-pruning type-directed term conversion
  normalizing the type via `whnfTy`, with typed η for `Unit`, `Π`, `Σ`, `PathP`,
  and `Glue`, fast syntactic short-circuit, lazy transparent δ-unfolding, `split`
  case-splitting, canonical universe-code comparison at `U l`, and neutral comparison.
- `convNeut`: bidirectional neutral comparison synthesizing (and normalizing via
  `whnfTy`) the shared neutral type (including `papp` up to `Φ ⊢ r1 = r2`, `com`,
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

abbrev ConvTyFn := {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Ty d n → CheckOutcome Bool
abbrev ConvTmFn := {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → Ty d n → CheckOutcome Bool
abbrev ConvNeutFn := {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → CheckOutcome (Option (Ty d n))

def convAnd (a : CheckOutcome Bool) (b : Unit → CheckOutcome Bool) : CheckOutcome Bool :=
  a.bind fun ok => if ok then b () else .ok false


def convBranches {α : Type} : List α → (α → CheckOutcome Bool) → CheckOutcome Bool
  | [], _ => .ok true
  | x :: xs, f => convAnd (f x) fun _ => convBranches xs f


/-! ## Step Functions (`convTyStep`, `convNeutStep`, `convTmCanon`, `convTmStep`) -/

def convNeutBool (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : CheckOutcome Bool :=
  (cneut Φ Γ t u).bind fun
    | some _ => .ok true
    | none => .ok false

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
  | .suspRec C1 n1 s1 m1 _, .suspRec C2 n2 s2 m2 _ =>
      if C1 = C2 ∧ n1 = n2 ∧ s1 = s2 ∧ m1 = m2 then true else false
  | .coeSusp A1 r1 r1' _, .coeSusp A2 r2 r2' _ =>
      if A1 = A2 ∧ r1 = r2 ∧ r1' = r2' then true else false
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

def convTyDirectCore (fuel : Nat) (S : Sig) (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  (whnfTy fuel S Φ Γ A).bind fun A' =>
    (whnfTy fuel S Φ Γ B).bind fun B' =>
      if A' = B' then .ok true
      else
        match A', B' with
        | .sum A1 B1, .sum A2 B2 => convAnd (cty Φ Γ A1 A2) fun _ => cty Φ Γ B1 B2
        | .list A1, .list A2 => cty Φ Γ A1 A2
        | .susp A1, .susp A2 => cty Φ Γ A1 A2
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
        | .u l1, .u l2 => .ok (Lvl.eqDec l1 l2)
        | .glue φ1 T1 e1 B1, .glue φ2 T2 e2 B2 =>
            if cofEqDec d Φ φ1 φ2 then
              convAnd (cty (φ1 :: Φ) Γ T1 T2) fun _ =>
                convAnd (cty Φ Γ B1 B2) fun _ =>
                  ctm (φ1 :: Φ) Γ e1 e2 (equivTyFast T1 B1)
            else .ok false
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
        | _, _ => .ok false

def convTyDirect (tryFast : Bool) (fuel : Nat) (S : Sig) (cty ctyNoFast : ConvTyFn)
    (ctm ctmNoFast : ConvTmFn) (cneut cneutNoFast : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  match A, B with
  | .el a1, .el a2 =>
      let a1' := stripLazyHead Φ a1
      let a2' := stripLazyHead Φ a2
      if a1' = a2' then .ok true
      else if tryFast && sameFastHead a1' a2' then
        (convNeutBool cneut Φ Γ a1' a2').bind fun okFast =>
          if okFast then .ok true
          else convTyDirectCore fuel S ctyNoFast ctmNoFast cneutNoFast Φ Γ (.el a1) (.el a2)
      else convTyDirectCore fuel S cty ctm cneut Φ Γ (.el a1) (.el a2)
  | _, _ => convTyDirectCore fuel S cty ctm cneut Φ Γ A B

def convTyStep (tryFast : Bool) (fuel : Nat) (S : Sig) (cty ctyNoFast : ConvTyFn)
    (ctm ctmNoFast : ConvTmFn) (cneut cneutNoFast : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  if A = B then .ok true
  else if Φ.isEmpty then
    convTyDirect tryFast fuel S cty ctyNoFast ctm ctmNoFast cneut cneutNoFast Φ Γ A B
  else
    convBranches (consistentChoices (Φ.map cofNf)) fun C =>
      match cofSolve DSub.id C with
      | none => .ok true
      | some θ => cty [] (Γ.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ)) (B.dsubstFast (.fn θ))

def convNeutCoeHitStep (cty : ConvTyFn) (ctm : ConvTmFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (H1 H2 : Ty (d + 1) n)
    (r1 r1' : Dim d) (b1 : Tm d n) (r2 r2' : Dim d) (b2 : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') then
    match H1, H2 with
    | .susp A1, .susp A2 =>
        let checks :=
          convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            ctm Φ Γ b1 b2 (.susp (A1.dsubst1Fast r1))
        checks.bind fun ok => if ok then .ok (some (.susp (A1.dsubst1Fast r1'))) else .ok none
    | .trunc A1, .trunc A2 =>
        let checks :=
          convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            ctm Φ Γ b1 b2 (.trunc (A1.dsubst1Fast r1))
        checks.bind fun ok => if ok then .ok (some (.trunc (A1.dsubst1Fast r1'))) else .ok none
    | .id A1 a01 a11, .id A2 a02 a12 =>
        let checks :=
          convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            convAnd (ctm Φ.dshiftFast Γ.dshiftFast a01 a02 A1) fun _ =>
              convAnd (ctm Φ.dshiftFast Γ.dshiftFast a11 a12 A1) fun _ =>
                ctm Φ Γ b1 b2 (.id (A1.dsubst1Fast r1) (a01.dsubst1Fast r1) (a11.dsubst1Fast r1))
        checks.bind fun ok =>
          if ok then .ok (some (.id (A1.dsubst1Fast r1') (a01.dsubst1Fast r1') (a11.dsubst1Fast r1'))) else .ok none
    | .quot A1 R1, .quot A2 R2 =>
        let checks :=
          convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            convAnd (cty Φ.dshiftFast (.snoc (.snoc Γ.dshiftFast A1) A1.tshiftFast) R1 R2) fun _ =>
              ctm Φ Γ b1 b2 (.quot (A1.dsubst1Fast r1) (R1.dsubst1Fast r1))
        checks.bind fun ok =>
          if ok then .ok (some (.quot (A1.dsubst1Fast r1') (R1.dsubst1Fast r1'))) else .ok none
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
        checks.bind fun ok =>
          if ok then
            .ok (some (.pushout (A1.dsubst1Fast r1') (B1.dsubst1Fast r1') (C1.dsubst1Fast r1')
              (f1.dsubst1Fast r1') (g1.dsubst1Fast r1')))
          else .ok none
    | _, _ => .ok none
  else .ok none

def convNeutStep (fuel : Nat) (S : Sig) (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  match t with
  | .var x =>
      match u with
      | .var y => if x = y then .ok (some (Γ.lookupFast x)) else .ok none
      | _ => .ok none
  | .const c1 ls1 =>
      match u with
      | .const c2 ls2 =>
          if c1 = c2 then
            match S.lookup c1 with
            | some decl =>
                if Nat.beq ls1.length decl.levelParams && Lvl.listEqDec ls1 ls2 then
                  .ok (some (decl.ty.lsubst ls1).closedShiftFast)
                else .ok none
            | none => .ok none
          else .ok none
      | _ => .ok none
  | .app f1 u1 =>
      match u with
      | .app f2 u2 =>
          (cneut Φ Γ f1 f2).bind fun
            | some Tf =>
                (whnfTy fuel S Φ Γ Tf).bind fun
                  | .pi Dom Cod =>
                      (ctm Φ Γ u1 u2 Dom).bind fun ok =>
                        if ok then .ok (some (Cod.tsubst1Fast u1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .fst p1 =>
      match u with
      | .fst p2 =>
          (cneut Φ Γ p1 p2).bind fun
            | some Tp =>
                (whnfTy fuel S Φ Γ Tp).bind fun
                  | .sigma Dom _ => .ok (some Dom)
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .snd p1 =>
      match u with
      | .snd p2 =>
          (cneut Φ Γ p1 p2).bind fun
            | some Tp =>
                (whnfTy fuel S Φ Γ Tp).bind fun
                  | .sigma _ Cod => .ok (some (Cod.tsubst1Fast (.fst p1)))
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .papp p1 r1 =>
      match u with
      | .papp p2 r2 =>
          if entailsDec d Φ (.ceq r1 r2) then
            (cneut Φ Γ p1 p2).bind fun
              | some Tp =>
                  (whnfTy fuel S Φ Γ Tp).bind fun
                    | .pathP Body _ _ => .ok (some (Body.dsubst1Fast r1))
                    | _ => .ok none
              | none => .ok none
          else .ok none
      | _ => .ok none
  | .emptyRec C1 t1 =>
      match u with
      | .emptyRec C2 t2 =>
          (convAnd (cty Φ (.snoc Γ .empty) C1 C2) fun _ => ctm Φ Γ t1 t2 .empty).bind fun ok =>
            if ok then .ok (some (C1.tsubst1Fast t1)) else .ok none
      | _ => .ok none
  | .boolRec C1 t1 u0 v0 =>
      match u with
      | .boolRec C2 t2 u1 v1 =>
          let checks :=
            convAnd (cty Φ (.snoc Γ .bool) C1 C2) fun _ =>
              convAnd (ctm Φ Γ t1 t2 .bool) fun _ =>
                convAnd (ctm Φ Γ u0 u1 (C1.tsubst1Fast .true)) fun _ =>
                  ctm Φ Γ v0 v1 (C1.tsubst1Fast .false)
          checks.bind fun ok => if ok then .ok (some (C1.tsubst1Fast t1)) else .ok none
      | _ => .ok none
  | .natRec C1 z1 s1 t1 =>
      match u with
      | .natRec C2 z2 s2 t2 =>
          let checks :=
            convAnd (cty Φ (.snoc Γ .nat) C1 C2) fun _ =>
              convAnd (ctm Φ Γ z1 z2 (C1.tsubst1Fast .zero)) fun _ =>
                convAnd (ctm Φ (.snoc (.snoc Γ .nat) C1) s1 s2 (C1.tsubstFast .natStep)) fun _ =>
                  ctm Φ Γ t1 t2 .nat
          checks.bind fun ok => if ok then .ok (some (C1.tsubst1Fast t1)) else .ok none
      | _ => .ok none
  | .sumRec C1 u1 v1 t1 =>
      match u with
      | .sumRec C2 u2 v2 t2 =>
          (cneut Φ Γ t1 t2).bind fun
            | some Ts =>
                (whnfTy fuel S Φ Γ Ts).bind fun
                  | .sum A1 B1 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.sum A1 B1)) C1 C2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A1) u1 u2 (C1.tsubstFast .inlSub)) fun _ =>
                            ctm Φ (.snoc Γ B1) v1 v2 (C1.tsubstFast .inrSub)
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst1Fast t1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .listRec C1 z1 c1 xs1 =>
      match u with
      | .listRec C2 z2 c2 xs2 =>
          (cneut Φ Γ xs1 xs2).bind fun
            | some Ts =>
                (whnfTy fuel S Φ Γ Ts).bind fun
                  | .list A0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.list A0)) C1 C2) fun _ =>
                          convAnd (ctm Φ Γ z1 z2 (C1.tsubst1Fast .nil)) fun _ =>
                            ctm Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshiftFast)) C1.listMotiveFast)
                              c1 c2 (C1.tsubstFast .listStep)
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst1Fast xs1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .s1Rec C1 b1 l1 x1 =>
      match u with
      | .s1Rec C2 b2 l2 x2 =>
          let checks :=
            convAnd (cty Φ (.snoc Γ .s1) C1 C2) fun _ =>
              convAnd (ctm Φ Γ b1 b2 (C1.tsubst1Fast .base)) fun _ =>
                convAnd (ctm Φ.dshiftFast Γ.dshiftFast l1 l2 (C1.dshiftFast.tsubst1Fast (.loop (.var 0)))) fun _ =>
                  ctm Φ Γ x1 x2 .s1
          checks.bind fun ok => if ok then .ok (some (C1.tsubst1Fast x1)) else .ok none
      | _ => .ok none
  | .suspRec C1 n1 s1 m1 x1 =>
      match u with
      | .suspRec C2 n2 s2 m2 x2 =>
          (cneut Φ Γ x1 x2).bind fun
            | some Ts =>
                (whnfTy fuel S Φ Γ Ts).bind fun
                  | .susp A0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.susp A0)) C1 C2) fun _ =>
                          convAnd (ctm Φ Γ n1 n2 (C1.tsubst1Fast .north)) fun _ =>
                            convAnd (ctm Φ Γ s1 s2 (C1.tsubst1Fast .south)) fun _ =>
                              ctm Φ.dshiftFast (.snoc Γ.dshiftFast A0.dshiftFast) m1 m2 (C1.dshiftFast.tsubstFast .suspMerid)
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst1Fast x1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .truncRec C1 f1 sq1 x1 =>
      match u with
      | .truncRec C2 f2 sq2 x2 =>
          (cneut Φ Γ x1 x2).bind fun
            | some Ts =>
                (whnfTy fuel S Φ Γ Ts).bind fun
                  | .trunc A0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.trunc A0)) C1 C2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A0) f1 f2 (C1.tsubstFast .inTruncSub)) fun _ =>
                            ctm Φ Γ sq1 sq2 (truncSqTyFast A0 C1)
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst1Fast x1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .idRec A1 a01 C1 d1 e1 =>
      match u with
      | .idRec A2 a02 C2 d2 e2 =>
          (cneut Φ Γ e1 e2).bind fun
            | some Te =>
                (whnfTy fuel S Φ Γ Te).bind fun
                  | .id _ _ a1 =>
                      let checks :=
                        convAnd (cty Φ Γ A1 A2) fun _ =>
                          convAnd (ctm Φ Γ a01 a02 A1) fun _ =>
                            convAnd (cty Φ (.snoc (.snoc Γ A1) (.id A1.tshiftFast a01.tshiftFast (.var 0))) C1 C2) fun _ =>
                              ctm Φ Γ d1 d2 (C1.tsubst2Fast a01 (Tm.reflIdFast a01))
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst2Fast a1 e1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .quotRec C1 f1 eq1 tr1 x1 =>
      match u with
      | .quotRec C2 f2 eq2 tr2 x2 =>
          (cneut Φ Γ x1 x2).bind fun
            | some Tx =>
                (whnfTy fuel S Φ Γ Tx).bind fun
                  | .quot A0 R0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.quot A0 R0)) C1 C2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A0) f1 f2 (C1.tsubstFast .quotInSub)) fun _ =>
                            convAnd (ctm Φ Γ eq1 eq2 (quotEqTyFast A0 R0 C1 f1)) fun _ =>
                              ctm Φ Γ tr1 tr2 (quotSetTyFast A0 R0 C1)
                      checks.bind fun ok => if ok then .ok (some (C1.tsubst1Fast x1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .pushoutRec M1 fl1 fr1 fg1 x1 =>
      match u with
      | .pushoutRec M2 fl2 fr2 fg2 x2 =>
          (cneut Φ Γ x1 x2).bind fun
            | some Tx =>
                (whnfTy fuel S Φ Γ Tx).bind fun
                  | .pushout A0 B0 C0 f0 g0 =>
                      let checks :=
                        convAnd (cty Φ (.snoc Γ (.pushout A0 B0 C0 f0 g0)) M1 M2) fun _ =>
                          convAnd (ctm Φ (.snoc Γ A0) fl1 fl2 (M1.tsubstFast .inlPSub)) fun _ =>
                            convAnd (ctm Φ (.snoc Γ B0) fr1 fr2 (M1.tsubstFast .inrPSub)) fun _ =>
                              ctm Φ.dshiftFast (.snoc Γ.dshiftFast C0.dshiftFast) fg1 fg2
                                (M1.dshiftFast.tsubstFast (.gluePSub f0 g0))
                      checks.bind fun ok => if ok then .ok (some (M1.tsubst1Fast x1)) else .ok none
                  | _ => .ok none
            | none => .ok none
      | _ => .ok none
  | .coeHit H1 r1 r1' b1 =>
      match u with
      | .coeHit H2 r2 r2' b2 => convNeutCoeHitStep cty ctm Φ Γ H1 H2 r1 r1' b1 r2 r2' b2
      | _ => .ok none
  | .com A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .com A2 r2 r2' φ2 t2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            let checks :=
              convAnd (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
                convAnd (ctm (φ1.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t1 t2 A1) fun _ =>
                  ctm Φ Γ b1 b2 (A1.dsubst1Fast r1)
            checks.bind fun ok => if ok then .ok (some (A1.dsubst1Fast r1')) else .ok none
          else .ok none
      | _ => .ok none
  | .fhcom A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .fhcom A2 r2 r2' φ2 t2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            let checks :=
              convAnd (cty Φ Γ A1 A2) fun _ =>
                convAnd (ctm (φ1.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t1 t2 A1.dshiftFast) fun _ =>
                  ctm Φ Γ b1 b2 A1
            checks.bind fun ok => if ok then .ok (some A1) else .ok none
          else .ok none
      | _ => .ok none
  | .unglue φ1 e1 B1 g1 =>
      match u with
      | .unglue φ2 e2 B2 g2 =>
          if φ1 = φ2 ∧ e1 = e2 ∧ B1 = B2 then
            (cneut Φ Γ g1 g2).bind fun
              | some _ => .ok (some B1)
              | none => .ok none
          else .ok none
      | _ => .ok none
  | _ => .ok none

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
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cSusp a | _, _, Φ, Γ, .cTrunc a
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
        (synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ (.app f u)).bind fun
          | some T =>
              (whnfTy fuel S Φ Γ T).bind fun
                | .u l => .ok (some l)
                | _ => rec Φ Γ (.app f u)
          | none => rec Φ Γ (.app f u)
      match f with
      | .lam A (.var ⟨0, _⟩) =>
          (whnfTy fuel S Φ Γ A).bind fun
            | .u l => .ok (some l)
            | _ => rec Φ Γ (.app (.lam A (.var ⟨0, Nat.zero_lt_succ _⟩)) u)
      | _ => fallback
  | _, _, Φ, Γ, t =>
      (synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ t).bind fun
        | some T =>
            (whnfTy fuel S Φ Γ T).bind fun
              | .u l => .ok (some l)
              | _ => rec Φ Γ t
        | none => rec Φ Γ t

/-- Exact universe-level synthesis for codes and reducible code terms (`D16`, Issue #4):
    reduces non-synthesizing terms (such as β-redexes and unannotated pair projections)
    via `whnfTm` while guaranteeing `TyEq S Φ Γ (.u l) (.u k)`. -/
def inferCodeLvlExact : Nat → Sig →
    {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Option Lvl)
  | 0, S, _, _, Φ, Γ, t =>
      inferCodeLvlExactStep 0 S (fun _ _ _ => .outOfFuel .conv) Φ Γ t
  | fuel + 1, S, _, _, Φ, Γ, t =>
      inferCodeLvlExactStep (fuel + 1) S (fun Φ' Γ' t' =>
        (whnfTm (fuel + 1) true S Φ' Γ' t').bind fun t'' =>
          if t'' = t' then .ok none
          else inferCodeLvlExact fuel S Φ' Γ' t'') Φ Γ t

/-- Synthesize the universe level `k` of a universe-code term `a : U l`, returning
    `some k` with `HasType S Φ Γ a (.u k)`. Handles all canonical universe codes,
    all neutral terms via `synthNeutralTyWith` + `whnfTy`, and reducible code terms
    (β-redexes, pair projections, etc.) via `inferCodeLvlExact`. -/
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
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cSusp a | _, _, Φ, Γ, .cTrunc a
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
  | _, _, Φ, Γ, t => inferCodeLvlExact fuel S Φ Γ t

def convTmCanonCore (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  match A with
  | .bool =>
      match t with
      | .true => match u with | .true => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .false => match u with | .false => .ok true | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .nat =>
      -- A literal is read as the constructor it stands for (`natCanon`).
      match natCanon t with
      | .zero =>
          match natCanon u with
          | .zero => .ok true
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
      | .nil => match u with | .nil => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .cons h1 t1 =>
          match u with
          | .cons h2 t2 => convAnd (ctm Φ Γ h1 h2 A1) fun _ => ctm Φ Γ t1 t2 (.list A1)
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .s1 =>
      match t with
      | .base => match u with | .base => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .loop r1 =>
          match u with
          | .loop r2 => if entailsDec d Φ (.ceq r1 r2) then .ok true else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .susp A1 =>
      match t with
      | .north => match u with | .north => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .south => match u with | .south => .ok true | _ => convNeutBool cneut Φ Γ t u
      | .merid a1 r1 =>
          match u with
          | .merid a2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then ctm Φ Γ a1 a2 A1 else .ok false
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
              else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .id A1 a0 a1 =>
      match t with
      | .idIn φ1 p1 =>
          match u with
          | .idIn φ2 p2 =>
              if cofEqDec d Φ φ1 φ2 then
                ctm Φ Γ p1 p2 (.pathP A1.dshiftFast a0 a1)
              else .ok false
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
              else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .quotTrunc x1 y1 p1 q1 r1 s1 =>
          match u with
          | .quotTrunc x2 y2 p2 q2 r2 s2 =>
              if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq s1 s2) then
                convAnd (ctm Φ Γ x1 x2 (.quot A1 R1)) fun _ =>
                  convAnd (ctm Φ Γ y1 y2 (.quot A1 R1)) fun _ =>
                    convAnd (ctm Φ Γ p1 p2 (.pathP (Ty.quot A1 R1).dshiftFast x1 y1)) fun _ =>
                      ctm Φ Γ q1 q2 (.pathP (Ty.quot A1 R1).dshiftFast x1 y1)
              else .ok false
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
              else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | .u l =>
      match t with
      | .cEmpty l1 => match u with | .cEmpty l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cUnit l1 => match u with | .cUnit l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cBool l1 => match u with | .cBool l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cNat l1 => match u with | .cNat l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cU l1 j1 => match u with | .cU l2 j2 => .ok (Lvl.eqDec l1 l2 && Lvl.eqDec j1 j2) | _ => convNeutBool cneut Φ Γ t u
      | .cSum a1 b1 =>
          match u with
          | .cSum a2 b2 =>
              (inferCodeLvl fuel S Φ Γ a1).bind fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    (inferCodeLvl fuel S Φ Γ a2).bind fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          (inferCodeLvl fuel S Φ Γ b1).bind fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                (inferCodeLvl fuel S Φ Γ b2).bind fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ Γ b1 b2 (.u k2)
                                      else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .cPi a1 b1 =>
          match u with
          | .cPi a2 b2 =>
              (inferCodeLvl fuel S Φ Γ a1).bind fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    (inferCodeLvl fuel S Φ Γ a2).bind fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          (inferCodeLvl fuel S Φ (.snoc Γ (.el a1)) b1).bind fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                (inferCodeLvl fuel S Φ (.snoc Γ (.el a2)) b2).bind fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2)
                                      else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .cSigma a1 b1 =>
          match u with
          | .cSigma a2 b2 =>
              (inferCodeLvl fuel S Φ Γ a1).bind fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    (inferCodeLvl fuel S Φ Γ a2).bind fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          (inferCodeLvl fuel S Φ (.snoc Γ (.el a1)) b1).bind fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                (inferCodeLvl fuel S Φ (.snoc Γ (.el a2)) b2).bind fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2)
                                      else .ok false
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
              else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .cList a1 =>
          match u with
          | .cList a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBool cneut Φ Γ t u
      | .cS1 l1 => match u with | .cS1 l2 => .ok (Lvl.eqDec l1 l2) | _ => convNeutBool cneut Φ Γ t u
      | .cSusp a1 =>
          match u with
          | .cSusp a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBool cneut Φ Γ t u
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
              (inferCodeLvl fuel S Φ Γ a1).bind fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    (inferCodeLvl fuel S Φ Γ a2).bind fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          (inferCodeLvl fuel S Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1).bind fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                (inferCodeLvl fuel S Φ (.snoc (.snoc Γ (.el a2)) (Ty.el a2).tshiftFast) r2).bind fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ =>
                                          ctm Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1 r2 (.u k2)
                                      else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .cPushout a1 b1 c1 f1 g1 =>
          match u with
          | .cPushout a2 b2 c2 f2 g2 =>
              (inferCodeLvl fuel S Φ Γ a1).bind fun
                | none => convNeutBool cneut Φ Γ t u
                | some k1 =>
                    (inferCodeLvl fuel S Φ Γ a2).bind fun
                      | none => convNeutBool cneut Φ Γ t u
                      | some k1' =>
                          (inferCodeLvl fuel S Φ Γ b1).bind fun
                            | none => convNeutBool cneut Φ Γ t u
                            | some k2 =>
                                (inferCodeLvl fuel S Φ Γ b2).bind fun
                                  | none => convNeutBool cneut Φ Γ t u
                                  | some k2' =>
                                      (inferCodeLvl fuel S Φ Γ c1).bind fun
                                        | none => convNeutBool cneut Φ Γ t u
                                        | some k3 =>
                                            (inferCodeLvl fuel S Φ Γ c2).bind fun
                                              | none => convNeutBool cneut Φ Γ t u
                                              | some k3' =>
                                                  if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec k3 k3' &&
                                                      Lvl.eqDec (.lmax k1 (.lmax k2 k3)) l then
                                                    convAnd (ctm Φ Γ a1 a2 (.u k1)) fun _ =>
                                                      convAnd (ctm Φ Γ b1 b2 (.u k2)) fun _ =>
                                                        convAnd (ctm Φ Γ c1 c2 (.u k3)) fun _ =>
                                                          convAnd (ctm Φ Γ f1 f2 (.pi (.el c1) (Ty.el a1).tshiftFast)) fun _ =>
                                                            ctm Φ Γ g1 g2 (.pi (.el c1) (Ty.el b1).tshiftFast)
                                                  else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | .lift a1 =>
          match u with
          | .lift a2 =>
              match l with
              | .succ k => ctm Φ Γ a1 a2 (.u k)
              | _ =>
                  (inferCodeLvl fuel S Φ Γ a1).bind fun
                    | none => convNeutBool cneut Φ Γ t u
                    | some k1 =>
                        (inferCodeLvl fuel S Φ Γ a2).bind fun
                          | none => convNeutBool cneut Φ Γ t u
                          | some k2 =>
                              if Lvl.eqDec k1 k2 && Lvl.eqDec (.succ k1) l then
                                ctm Φ Γ a1 a2 (.u k1)
                              else .ok false
          | _ => convNeutBool cneut Φ Γ t u
      | _ => convNeutBool cneut Φ Γ t u
  | _ => convNeutBool cneut Φ Γ t u

def convTmCanon (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  if t = u then .ok true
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
def convTmLazy (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A' : Ty d n) : CheckOutcome Bool :=
  (whnfTm fuel false S Φ Γ t).bind fun t1 =>
    (whnfTm fuel false S Φ Γ u).bind fun u1 =>
      if t1 = u1 then .ok true
      else
        (whnfTm fuel true S Φ Γ t1).bind fun t2 =>
          (whnfTm fuel true S Φ Γ u1).bind fun u2 =>
            convTmCanon fuel S ctm cneut Φ Γ t2 u2 A'

/-- Literal comparison at `Nat` (`M10.0n`, design note §6.2). When a literal occurs along the
    application spine of either side (`hasLitArg`), both sides are evaluated by `evalNatLit` as
    given, and their values decide; when either has no value, `k` (the lazy path) decides. The
    terms are not put in weak-head normal form first: `whnfTm` would unroll a `natRec` over a
    literal lazily, one fuel level per step, before the evaluator could iterate it. The step budget
    is `litBudget fuel` for the `fuel` left at this comparison: about `1024 × --fuel` at a
    top-level comparison, less under nested conversion (η, path endpoints, the canonical `succ`
    case). A comparison with no literal is `k ()` unchanged. `k` is a thunk: compiled Lean
    evaluates an argument before the call, so a plain argument would run the lazy path, at full
    fuel, on every comparison the evaluator decides. -/
def convNatLit (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
    (k : Unit → CheckOutcome Bool) : CheckOutcome Bool :=
  if hasLitArg t || hasLitArg u then
    (evalNatLit fuel S Φ Γ t).bind fun
      | some a =>
          (evalNatLit fuel S Φ Γ u).bind fun
            | some b => .ok (Nat.beq a b)
            | none => k ()
      | none => k ()
  else k ()

def convTmDirectCore (fuel : Nat) (S : Sig) (ctm : ConvTmFn) (cneut : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  (whnfTy fuel S Φ Γ A).bind fun A' =>
    match A' with
    | .unit => .ok true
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
    | .empty | .bool | .sum _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _
    | .pushout _ _ _ _ _ | .u _ | .el _ =>
        convTmLazy fuel S ctm cneut Φ Γ t u A'

def convTmDirect (tryFast : Bool) (fuel : Nat) (S : Sig) (ctm ctmNoFast : ConvTmFn)
    (cneut cneutNoFast : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  let t0 := stripLazyHead Φ t
  let u0 := stripLazyHead Φ u
  if t0 = u0 then .ok true
  else if tryFast && sameFastHead t0 u0 then
    (convNeutBool cneut Φ Γ t0 u0).bind fun okFast =>
      if okFast then .ok true
      else convTmDirectCore fuel S ctmNoFast cneutNoFast Φ Γ t0 u0 A
  else
    match unfoldConstHeadOnce S t0, unfoldConstHeadOnce S u0 with
    | some (c1, t1), some (c2, u1) =>
        if c1 > c2 then ctm Φ Γ t1 u0 A
        else if c2 > c1 then ctm Φ Γ t0 u1 A
        else convTmDirectCore fuel S ctm cneut Φ Γ t0 u0 A
    | _, _ => convTmDirectCore fuel S ctm cneut Φ Γ t0 u0 A

def convTmStep (tryFast : Bool) (fuel : Nat) (S : Sig) (ctm ctmNoFast : ConvTmFn)
    (cneut cneutNoFast : ConvNeutFn)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  if t = u then .ok true
  else if Φ.isEmpty then
    convTmDirect tryFast fuel S ctm ctmNoFast cneut cneutNoFast Φ Γ t u A
  else
    convBranches (consistentChoices (Φ.map cofNf)) fun C =>
      match cofSolve DSub.id C with
      | none => .ok true
      | some θ =>
          ctm [] (Γ.dsubstFast (.fn θ)) (t.dsubstFast (.fn θ)) (u.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ))

abbrev ConvTyFnM (m : Type → Type) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Ty d n → m (CheckOutcome Bool)
abbrev ConvTmFnM (m : Type → Type) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → Ty d n → m (CheckOutcome Bool)
abbrev ConvNeutFnM (m : Type → Type) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → m (CheckOutcome (Option (Ty d n)))

@[specialize] def bindM {m : Type → Type} [Monad m] {α β : Type} (x : m (CheckOutcome α))
    (f : α → m (CheckOutcome β)) : m (CheckOutcome β) := do
  match ← x with
  | .ok a => f a
  | .error e => pure (.error e)
  | .outOfFuel s => pure (.outOfFuel s)

@[specialize] def convAndM {m : Type → Type} [Monad m] [MonadTick m] (a : m (CheckOutcome Bool)) (b : Unit → m (CheckOutcome Bool)) : m (CheckOutcome Bool) :=
  bindM a fun ok => if ok then b () else pure (.ok false)

@[specialize] def convBranchesM {m : Type → Type} [Monad m] [MonadTick m] {α : Type} : List α → (α → m (CheckOutcome Bool)) → m (CheckOutcome Bool)
  | [], _ => pure (.ok true)
  | x :: xs, f => convAndM (f x) fun _ => convBranchesM xs f

@[specialize] def convNeutBoolM {m : Type → Type} [Monad m] [MonadTick m] (cneut : ConvNeutFnM m) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : m (CheckOutcome Bool) :=
  bindM (cneut Φ Γ t u) fun
    | some _ => pure (.ok true)
    | none => pure (.ok false)

@[specialize] def convTyDirectCoreM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig) (cty : ConvTyFnM m) (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : m (CheckOutcome Bool) :=
  bindM (pure (whnfTy fuel S Φ Γ A)) fun A' =>
    bindM (pure (whnfTy fuel S Φ Γ B)) fun B' =>
      if A' = B' then pure (.ok true)
      else
        match A', B' with
        | .sum A1 B1, .sum A2 B2 => convAndM (cty Φ Γ A1 A2) fun _ => cty Φ Γ B1 B2
        | .list A1, .list A2 => cty Φ Γ A1 A2
        | .susp A1, .susp A2 => cty Φ Γ A1 A2
        | .trunc A1, .trunc A2 => cty Φ Γ A1 A2
        | .id A1 a0 b0, .id A2 a1 b1 =>
            convAndM (cty Φ Γ A1 A2) fun _ =>
              convAndM (ctm Φ Γ a0 a1 A1) fun _ =>
                ctm Φ Γ b0 b1 A1
        | .quot A1 R1, .quot A2 R2 =>
            convAndM (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc (.snoc Γ A1) A1.tshiftFast) R1 R2
        | .pushout A1 B1 C1 f1 g1, .pushout A2 B2 C2 f2 g2 =>
            convAndM (cty Φ Γ A1 A2) fun _ =>
              convAndM (cty Φ Γ B1 B2) fun _ =>
                convAndM (cty Φ Γ C1 C2) fun _ =>
                  convAndM (ctm Φ Γ f1 f2 (.pi C1 A1.tshiftFast)) fun _ =>
                    ctm Φ Γ g1 g2 (.pi C1 B1.tshiftFast)
        | .pi A1 B1, .pi A2 B2 => convAndM (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
        | .sigma A1 B1, .sigma A2 B2 => convAndM (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
        | .pathP A1 a0 b0, .pathP A2 a1 b1 =>
            convAndM (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
              convAndM (ctm Φ Γ a0 a1 (A1.dsubst1Fast .zero)) fun _ =>
                ctm Φ Γ b0 b1 (A1.dsubst1Fast .one)
        | .u l1, .u l2 => pure (.ok (Lvl.eqDec l1 l2))
        | .glue φ1 T1 e1 B1, .glue φ2 T2 e2 B2 =>
            if cofEqDec d Φ φ1 φ2 then
              convAndM (cty (φ1 :: Φ) Γ T1 T2) fun _ =>
                convAndM (cty Φ Γ B1 B2) fun _ =>
                  ctm (φ1 :: Φ) Γ e1 e2 (equivTyFast T1 B1)
            else pure (.ok false)
        | .el a1, .el a2 =>
            match a1 with
            | .split φ1 t1 ψ1 u1 =>
                convAndM (cty (φ1 :: Φ) Γ (.el t1) (.el a2)) fun _ =>
                  cty (ψ1 :: Φ) Γ (.el u1) (.el a2)
            | _ =>
                match a2 with
                | .split φ2 t2 ψ2 u2 =>
                    convAndM (cty (φ2 :: Φ) Γ (.el a1) (.el t2)) fun _ =>
                      cty (ψ2 :: Φ) Γ (.el a1) (.el u2)
                | _ => convNeutBoolM cneut Φ Γ a1 a2
        | _, _ => pure (.ok false)

@[specialize] def convTyDirectM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool) (fuel : Nat) (S : Sig) (cty ctyNoFast : ConvTyFnM m)
    (ctm ctmNoFast : ConvTmFnM m) (cneut cneutNoFast : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : m (CheckOutcome Bool) :=
  match A, B with
  | .el a1, .el a2 =>
      let a1' := stripLazyHead Φ a1
      let a2' := stripLazyHead Φ a2
      if a1' = a2' then pure (.ok true)
      else if tryFast && sameFastHead a1' a2' then
        bindM (convNeutBoolM cneut Φ Γ a1' a2') fun okFast =>
          if okFast then pure (.ok true)
          else convTyDirectCoreM fuel S ctyNoFast ctmNoFast cneutNoFast Φ Γ (.el a1) (.el a2)
      else convTyDirectCoreM fuel S cty ctm cneut Φ Γ (.el a1) (.el a2)
  | _, _ => convTyDirectCoreM fuel S cty ctm cneut Φ Γ A B

@[specialize] def convTyStepM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool) (fuel : Nat) (S : Sig) (cty ctyNoFast : ConvTyFnM m)
    (ctm ctmNoFast : ConvTmFnM m) (cneut cneutNoFast : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : m (CheckOutcome Bool) :=
  if A = B then pure (.ok true)
  else if Φ.isEmpty then
    convTyDirectM tryFast fuel S cty ctyNoFast ctm ctmNoFast cneut cneutNoFast Φ Γ A B
  else
    convBranchesM (consistentChoices (Φ.map cofNf)) fun C =>
      match cofSolve DSub.id C with
      | none => pure (.ok true)
      | some θ => cty [] (Γ.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ)) (B.dsubstFast (.fn θ))

@[specialize] def convNeutCoeHitStepM {m : Type → Type} [Monad m] [MonadTick m] (cty : ConvTyFnM m) (ctm : ConvTmFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (H1 H2 : Ty (d + 1) n)
    (r1 r1' : Dim d) (b1 : Tm d n) (r2 r2' : Dim d) (b2 : Tm d n) : m (CheckOutcome (Option (Ty d n))) :=
  if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') then
    match H1, H2 with
    | .susp A1, .susp A2 =>
        let checks :=
          convAndM (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            ctm Φ Γ b1 b2 (.susp (A1.dsubst1Fast r1))
        bindM checks fun ok => if ok then pure (.ok (some (.susp (A1.dsubst1Fast r1')))) else pure (.ok none)
    | .trunc A1, .trunc A2 =>
        let checks :=
          convAndM (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            ctm Φ Γ b1 b2 (.trunc (A1.dsubst1Fast r1))
        bindM checks fun ok => if ok then pure (.ok (some (.trunc (A1.dsubst1Fast r1')))) else pure (.ok none)
    | .id A1 a01 a11, .id A2 a02 a12 =>
        let checks :=
          convAndM (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            convAndM (ctm Φ.dshiftFast Γ.dshiftFast a01 a02 A1) fun _ =>
              convAndM (ctm Φ.dshiftFast Γ.dshiftFast a11 a12 A1) fun _ =>
                ctm Φ Γ b1 b2 (.id (A1.dsubst1Fast r1) (a01.dsubst1Fast r1) (a11.dsubst1Fast r1))
        bindM checks fun ok =>
          if ok then pure (.ok (some (.id (A1.dsubst1Fast r1') (a01.dsubst1Fast r1') (a11.dsubst1Fast r1')))) else pure (.ok none)
    | .quot A1 R1, .quot A2 R2 =>
        let checks :=
          convAndM (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            convAndM (cty Φ.dshiftFast (.snoc (.snoc Γ.dshiftFast A1) A1.tshiftFast) R1 R2) fun _ =>
              ctm Φ Γ b1 b2 (.quot (A1.dsubst1Fast r1) (R1.dsubst1Fast r1))
        bindM checks fun ok =>
          if ok then pure (.ok (some (.quot (A1.dsubst1Fast r1') (R1.dsubst1Fast r1')))) else pure (.ok none)
    | .pushout A1 B1 C1 f1 g1, .pushout A2 B2 C2 f2 g2 =>
        let checks :=
          convAndM (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
            convAndM (cty Φ.dshiftFast Γ.dshiftFast B1 B2) fun _ =>
              convAndM (cty Φ.dshiftFast Γ.dshiftFast C1 C2) fun _ =>
                convAndM (ctm Φ.dshiftFast Γ.dshiftFast f1 f2 (.pi C1 A1.tshiftFast)) fun _ =>
                  convAndM (ctm Φ.dshiftFast Γ.dshiftFast g1 g2 (.pi C1 B1.tshiftFast)) fun _ =>
                    ctm Φ Γ b1 b2
                      (.pushout (A1.dsubst1Fast r1) (B1.dsubst1Fast r1) (C1.dsubst1Fast r1)
                        (f1.dsubst1Fast r1) (g1.dsubst1Fast r1))
        bindM checks fun ok =>
          if ok then
            pure (.ok (some (.pushout (A1.dsubst1Fast r1') (B1.dsubst1Fast r1') (C1.dsubst1Fast r1')
              (f1.dsubst1Fast r1') (g1.dsubst1Fast r1'))))
          else pure (.ok none)
    | _, _ => pure (.ok none)
  else pure (.ok none)

@[specialize] def convNeutStepM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig) (cty : ConvTyFnM m) (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : m (CheckOutcome (Option (Ty d n))) :=
  match t with
  | .var x =>
      match u with
      | .var y => if x = y then pure (.ok (some (Γ.lookupFast x))) else pure (.ok none)
      | _ => pure (.ok none)
  | .const c1 ls1 =>
      match u with
      | .const c2 ls2 =>
          if c1 = c2 then
            match S.lookup c1 with
            | some decl =>
                if Nat.beq ls1.length decl.levelParams && Lvl.listEqDec ls1 ls2 then
                  pure (.ok (some (decl.ty.lsubst ls1).closedShiftFast))
                else pure (.ok none)
            | none => pure (.ok none)
          else pure (.ok none)
      | _ => pure (.ok none)
  | .app f1 u1 =>
      match u with
      | .app f2 u2 =>
          bindM (cneut Φ Γ f1 f2) fun
            | some Tf =>
                bindM (pure (whnfTy fuel S Φ Γ Tf)) fun
                  | .pi Dom Cod =>
                      bindM (ctm Φ Γ u1 u2 Dom) fun ok =>
                        if ok then pure (.ok (some (Cod.tsubst1Fast u1))) else pure (.ok none)
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .fst p1 =>
      match u with
      | .fst p2 =>
          bindM (cneut Φ Γ p1 p2) fun
            | some Tp =>
                bindM (pure (whnfTy fuel S Φ Γ Tp)) fun
                  | .sigma Dom _ => pure (.ok (some Dom))
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .snd p1 =>
      match u with
      | .snd p2 =>
          bindM (cneut Φ Γ p1 p2) fun
            | some Tp =>
                bindM (pure (whnfTy fuel S Φ Γ Tp)) fun
                  | .sigma _ Cod => pure (.ok (some (Cod.tsubst1Fast (.fst p1))))
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .papp p1 r1 =>
      match u with
      | .papp p2 r2 =>
          if entailsDec d Φ (.ceq r1 r2) then
            bindM (cneut Φ Γ p1 p2) fun
              | some Tp =>
                  bindM (pure (whnfTy fuel S Φ Γ Tp)) fun
                    | .pathP Body _ _ => pure (.ok (some (Body.dsubst1Fast r1)))
                    | _ => pure (.ok none)
              | none => pure (.ok none)
          else pure (.ok none)
      | _ => pure (.ok none)
  | .emptyRec C1 t1 =>
      match u with
      | .emptyRec C2 t2 =>
          bindM (convAndM (cty Φ (.snoc Γ .empty) C1 C2) fun _ => ctm Φ Γ t1 t2 .empty) fun ok =>
            if ok then pure (.ok (some (C1.tsubst1Fast t1))) else pure (.ok none)
      | _ => pure (.ok none)
  | .boolRec C1 t1 u0 v0 =>
      match u with
      | .boolRec C2 t2 u1 v1 =>
          let checks :=
            convAndM (cty Φ (.snoc Γ .bool) C1 C2) fun _ =>
              convAndM (ctm Φ Γ t1 t2 .bool) fun _ =>
                convAndM (ctm Φ Γ u0 u1 (C1.tsubst1Fast .true)) fun _ =>
                  ctm Φ Γ v0 v1 (C1.tsubst1Fast .false)
          bindM checks fun ok => if ok then pure (.ok (some (C1.tsubst1Fast t1))) else pure (.ok none)
      | _ => pure (.ok none)
  | .natRec C1 z1 s1 t1 =>
      match u with
      | .natRec C2 z2 s2 t2 =>
          let checks :=
            convAndM (cty Φ (.snoc Γ .nat) C1 C2) fun _ =>
              convAndM (ctm Φ Γ z1 z2 (C1.tsubst1Fast .zero)) fun _ =>
                convAndM (ctm Φ (.snoc (.snoc Γ .nat) C1) s1 s2 (C1.tsubstFast .natStep)) fun _ =>
                  ctm Φ Γ t1 t2 .nat
          bindM checks fun ok => if ok then pure (.ok (some (C1.tsubst1Fast t1))) else pure (.ok none)
      | _ => pure (.ok none)
  | .sumRec C1 u1 v1 t1 =>
      match u with
      | .sumRec C2 u2 v2 t2 =>
          bindM (cneut Φ Γ t1 t2) fun
            | some Ts =>
                bindM (pure (whnfTy fuel S Φ Γ Ts)) fun
                  | .sum A1 B1 =>
                      let checks :=
                        convAndM (cty Φ (.snoc Γ (.sum A1 B1)) C1 C2) fun _ =>
                          convAndM (ctm Φ (.snoc Γ A1) u1 u2 (C1.tsubstFast .inlSub)) fun _ =>
                            ctm Φ (.snoc Γ B1) v1 v2 (C1.tsubstFast .inrSub)
                      bindM checks fun ok => if ok then pure (.ok (some (C1.tsubst1Fast t1))) else pure (.ok none)
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .listRec C1 z1 c1 xs1 =>
      match u with
      | .listRec C2 z2 c2 xs2 =>
          bindM (cneut Φ Γ xs1 xs2) fun
            | some Ts =>
                bindM (pure (whnfTy fuel S Φ Γ Ts)) fun
                  | .list A0 =>
                      let checks :=
                        convAndM (cty Φ (.snoc Γ (.list A0)) C1 C2) fun _ =>
                          convAndM (ctm Φ Γ z1 z2 (C1.tsubst1Fast .nil)) fun _ =>
                            ctm Φ (.snoc (.snoc (.snoc Γ A0) (.list A0.tshiftFast)) C1.listMotiveFast)
                              c1 c2 (C1.tsubstFast .listStep)
                      bindM checks fun ok => if ok then pure (.ok (some (C1.tsubst1Fast xs1))) else pure (.ok none)
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .s1Rec C1 b1 l1 x1 =>
      match u with
      | .s1Rec C2 b2 l2 x2 =>
          let checks :=
            convAndM (cty Φ (.snoc Γ .s1) C1 C2) fun _ =>
              convAndM (ctm Φ Γ b1 b2 (C1.tsubst1Fast .base)) fun _ =>
                convAndM (ctm Φ.dshiftFast Γ.dshiftFast l1 l2 (C1.dshiftFast.tsubst1Fast (.loop (.var 0)))) fun _ =>
                  ctm Φ Γ x1 x2 .s1
          bindM checks fun ok => if ok then pure (.ok (some (C1.tsubst1Fast x1))) else pure (.ok none)
      | _ => pure (.ok none)
  | .suspRec C1 n1 s1 m1 x1 =>
      match u with
      | .suspRec C2 n2 s2 m2 x2 =>
          bindM (cneut Φ Γ x1 x2) fun
            | some Ts =>
                bindM (pure (whnfTy fuel S Φ Γ Ts)) fun
                  | .susp A0 =>
                      let checks :=
                        convAndM (cty Φ (.snoc Γ (.susp A0)) C1 C2) fun _ =>
                          convAndM (ctm Φ Γ n1 n2 (C1.tsubst1Fast .north)) fun _ =>
                            convAndM (ctm Φ Γ s1 s2 (C1.tsubst1Fast .south)) fun _ =>
                              ctm Φ.dshiftFast (.snoc Γ.dshiftFast A0.dshiftFast) m1 m2 (C1.dshiftFast.tsubstFast .suspMerid)
                      bindM checks fun ok => if ok then pure (.ok (some (C1.tsubst1Fast x1))) else pure (.ok none)
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .truncRec C1 f1 sq1 x1 =>
      match u with
      | .truncRec C2 f2 sq2 x2 =>
          bindM (cneut Φ Γ x1 x2) fun
            | some Ts =>
                bindM (pure (whnfTy fuel S Φ Γ Ts)) fun
                  | .trunc A0 =>
                      let checks :=
                        convAndM (cty Φ (.snoc Γ (.trunc A0)) C1 C2) fun _ =>
                          convAndM (ctm Φ (.snoc Γ A0) f1 f2 (C1.tsubstFast .inTruncSub)) fun _ =>
                            ctm Φ Γ sq1 sq2 (truncSqTyFast A0 C1)
                      bindM checks fun ok => if ok then pure (.ok (some (C1.tsubst1Fast x1))) else pure (.ok none)
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .idRec A1 a01 C1 d1 e1 =>
      match u with
      | .idRec A2 a02 C2 d2 e2 =>
          bindM (cneut Φ Γ e1 e2) fun
            | some Te =>
                bindM (pure (whnfTy fuel S Φ Γ Te)) fun
                  | .id _ _ a1 =>
                      let checks :=
                        convAndM (cty Φ Γ A1 A2) fun _ =>
                          convAndM (ctm Φ Γ a01 a02 A1) fun _ =>
                            convAndM (cty Φ (.snoc (.snoc Γ A1) (.id A1.tshiftFast a01.tshiftFast (.var 0))) C1 C2) fun _ =>
                              ctm Φ Γ d1 d2 (C1.tsubst2Fast a01 (Tm.reflIdFast a01))
                      bindM checks fun ok => if ok then pure (.ok (some (C1.tsubst2Fast a1 e1))) else pure (.ok none)
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .quotRec C1 f1 eq1 tr1 x1 =>
      match u with
      | .quotRec C2 f2 eq2 tr2 x2 =>
          bindM (cneut Φ Γ x1 x2) fun
            | some Tx =>
                bindM (pure (whnfTy fuel S Φ Γ Tx)) fun
                  | .quot A0 R0 =>
                      let checks :=
                        convAndM (cty Φ (.snoc Γ (.quot A0 R0)) C1 C2) fun _ =>
                          convAndM (ctm Φ (.snoc Γ A0) f1 f2 (C1.tsubstFast .quotInSub)) fun _ =>
                            convAndM (ctm Φ Γ eq1 eq2 (quotEqTyFast A0 R0 C1 f1)) fun _ =>
                              ctm Φ Γ tr1 tr2 (quotSetTyFast A0 R0 C1)
                      bindM checks fun ok => if ok then pure (.ok (some (C1.tsubst1Fast x1))) else pure (.ok none)
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .pushoutRec M1 fl1 fr1 fg1 x1 =>
      match u with
      | .pushoutRec M2 fl2 fr2 fg2 x2 =>
          bindM (cneut Φ Γ x1 x2) fun
            | some Tx =>
                bindM (pure (whnfTy fuel S Φ Γ Tx)) fun
                  | .pushout A0 B0 C0 f0 g0 =>
                      let checks :=
                        convAndM (cty Φ (.snoc Γ (.pushout A0 B0 C0 f0 g0)) M1 M2) fun _ =>
                          convAndM (ctm Φ (.snoc Γ A0) fl1 fl2 (M1.tsubstFast .inlPSub)) fun _ =>
                            convAndM (ctm Φ (.snoc Γ B0) fr1 fr2 (M1.tsubstFast .inrPSub)) fun _ =>
                              ctm Φ.dshiftFast (.snoc Γ.dshiftFast C0.dshiftFast) fg1 fg2
                                (M1.dshiftFast.tsubstFast (.gluePSub f0 g0))
                      bindM checks fun ok => if ok then pure (.ok (some (M1.tsubst1Fast x1))) else pure (.ok none)
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .coeHit H1 r1 r1' b1 =>
      match u with
      | .coeHit H2 r2 r2' b2 => convNeutCoeHitStepM cty ctm Φ Γ H1 H2 r1 r1' b1 r2 r2' b2
      | _ => pure (.ok none)
  | .com A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .com A2 r2 r2' φ2 t2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            let checks :=
              convAndM (cty Φ.dshiftFast Γ.dshiftFast A1 A2) fun _ =>
                convAndM (ctm (φ1.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t1 t2 A1) fun _ =>
                  ctm Φ Γ b1 b2 (A1.dsubst1Fast r1)
            bindM checks fun ok => if ok then pure (.ok (some (A1.dsubst1Fast r1'))) else pure (.ok none)
          else pure (.ok none)
      | _ => pure (.ok none)
  | .fhcom A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .fhcom A2 r2 r2' φ2 t2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            let checks :=
              convAndM (cty Φ Γ A1 A2) fun _ =>
                convAndM (ctm (φ1.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t1 t2 A1.dshiftFast) fun _ =>
                  ctm Φ Γ b1 b2 A1
            bindM checks fun ok => if ok then pure (.ok (some A1)) else pure (.ok none)
          else pure (.ok none)
      | _ => pure (.ok none)
  | .unglue φ1 e1 B1 g1 =>
      match u with
      | .unglue φ2 e2 B2 g2 =>
          if φ1 = φ2 ∧ e1 = e2 ∧ B1 = B2 then
            bindM (cneut Φ Γ g1 g2) fun
              | some _ => pure (.ok (some B1))
              | none => pure (.ok none)
          else pure (.ok none)
      | _ => pure (.ok none)
  | _ => pure (.ok none)

@[specialize] def convTmCanonCoreM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig) (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) :=
  match A with
  | .bool =>
      match t with
      | .true => match u with | .true => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .false => match u with | .false => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .nat =>
      -- A literal is read as the constructor it stands for (`natCanon`).
      match natCanon t with
      | .zero =>
          match natCanon u with
          | .zero => pure (.ok true)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .succ k1 =>
          match natCanon u with
          | .succ k2 => ctm Φ Γ k1 k2 .nat
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .sum A1 A2 =>
      match t with
      | .inl a1 => match u with | .inl a2 => ctm Φ Γ a1 a2 A1 | _ => convNeutBoolM cneut Φ Γ t u
      | .inr b1 => match u with | .inr b2 => ctm Φ Γ b1 b2 A2 | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .list A1 =>
      match t with
      | .nil => match u with | .nil => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .cons h1 t1 =>
          match u with
          | .cons h2 t2 => convAndM (ctm Φ Γ h1 h2 A1) fun _ => ctm Φ Γ t1 t2 (.list A1)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .s1 =>
      match t with
      | .base => match u with | .base => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .loop r1 =>
          match u with
          | .loop r2 => if entailsDec d Φ (.ceq r1 r2) then pure (.ok true) else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .susp A1 =>
      match t with
      | .north => match u with | .north => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .south => match u with | .south => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .merid a1 r1 =>
          match u with
          | .merid a2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then ctm Φ Γ a1 a2 A1 else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .trunc A1 =>
      match t with
      | .inTrunc a1 =>
          match u with
          | .inTrunc a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBoolM cneut Φ Γ t u
      | .squash x1 y1 r1 =>
          match u with
          | .squash x2 y2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then
                convAndM (ctm Φ Γ x1 x2 (.trunc A1)) fun _ => ctm Φ Γ y1 y2 (.trunc A1)
              else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .id A1 a0 a1 =>
      match t with
      | .idIn φ1 p1 =>
          match u with
          | .idIn φ2 p2 =>
              if cofEqDec d Φ φ1 φ2 then
                ctm Φ Γ p1 p2 (.pathP A1.dshiftFast a0 a1)
              else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .quot A1 R1 =>
      match t with
      | .quotIn a1 =>
          match u with
          | .quotIn a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBoolM cneut Φ Γ t u
      | .quotEq a01 a11 rel1 r1 =>
          match u with
          | .quotEq a02 a12 rel2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then
                convAndM (ctm Φ Γ a01 a02 A1) fun _ =>
                  convAndM (ctm Φ Γ a11 a12 A1) fun _ =>
                    ctm Φ Γ rel1 rel2 (R1.tsubst2Fast a01 a11)
              else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .quotTrunc x1 y1 p1 q1 r1 s1 =>
          match u with
          | .quotTrunc x2 y2 p2 q2 r2 s2 =>
              if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq s1 s2) then
                convAndM (ctm Φ Γ x1 x2 (.quot A1 R1)) fun _ =>
                  convAndM (ctm Φ Γ y1 y2 (.quot A1 R1)) fun _ =>
                    convAndM (ctm Φ Γ p1 p2 (.pathP (Ty.quot A1 R1).dshiftFast x1 y1)) fun _ =>
                      ctm Φ Γ q1 q2 (.pathP (Ty.quot A1 R1).dshiftFast x1 y1)
              else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .pushout A1 B1 C1 _ _ =>
      match t with
      | .inlP a1 =>
          match u with
          | .inlP a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBoolM cneut Φ Γ t u
      | .inrP b1 =>
          match u with
          | .inrP b2 => ctm Φ Γ b1 b2 B1
          | _ => convNeutBoolM cneut Φ Γ t u
      | .glueP _ _ c1 r1 =>
          match u with
          | .glueP _ _ c2 r2 =>
              if entailsDec d Φ (.ceq r1 r2) then
                ctm Φ Γ c1 c2 C1
              else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .u l =>
      match t with
      | .cEmpty l1 => match u with | .cEmpty l2 => pure (.ok (Lvl.eqDec l1 l2)) | _ => convNeutBoolM cneut Φ Γ t u
      | .cUnit l1 => match u with | .cUnit l2 => pure (.ok (Lvl.eqDec l1 l2)) | _ => convNeutBoolM cneut Φ Γ t u
      | .cBool l1 => match u with | .cBool l2 => pure (.ok (Lvl.eqDec l1 l2)) | _ => convNeutBoolM cneut Φ Γ t u
      | .cNat l1 => match u with | .cNat l2 => pure (.ok (Lvl.eqDec l1 l2)) | _ => convNeutBoolM cneut Φ Γ t u
      | .cU l1 j1 => match u with | .cU l2 j2 => pure (.ok (Lvl.eqDec l1 l2 && Lvl.eqDec j1 j2)) | _ => convNeutBoolM cneut Φ Γ t u
      | .cSum a1 b1 =>
          match u with
          | .cSum a2 b2 =>
              bindM (pure (inferCodeLvl fuel S Φ Γ a1)) fun
                | none => convNeutBoolM cneut Φ Γ t u
                | some k1 =>
                    bindM (pure (inferCodeLvl fuel S Φ Γ a2)) fun
                      | none => convNeutBoolM cneut Φ Γ t u
                      | some k1' =>
                          bindM (pure (inferCodeLvl fuel S Φ Γ b1)) fun
                            | none => convNeutBoolM cneut Φ Γ t u
                            | some k2 =>
                                bindM (pure (inferCodeLvl fuel S Φ Γ b2)) fun
                                  | none => convNeutBoolM cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAndM (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ Γ b1 b2 (.u k2)
                                      else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cPi a1 b1 =>
          match u with
          | .cPi a2 b2 =>
              bindM (pure (inferCodeLvl fuel S Φ Γ a1)) fun
                | none => convNeutBoolM cneut Φ Γ t u
                | some k1 =>
                    bindM (pure (inferCodeLvl fuel S Φ Γ a2)) fun
                      | none => convNeutBoolM cneut Φ Γ t u
                      | some k1' =>
                          bindM (pure (inferCodeLvl fuel S Φ (.snoc Γ (.el a1)) b1)) fun
                            | none => convNeutBoolM cneut Φ Γ t u
                            | some k2 =>
                                bindM (pure (inferCodeLvl fuel S Φ (.snoc Γ (.el a2)) b2)) fun
                                  | none => convNeutBoolM cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAndM (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2)
                                      else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cSigma a1 b1 =>
          match u with
          | .cSigma a2 b2 =>
              bindM (pure (inferCodeLvl fuel S Φ Γ a1)) fun
                | none => convNeutBoolM cneut Φ Γ t u
                | some k1 =>
                    bindM (pure (inferCodeLvl fuel S Φ Γ a2)) fun
                      | none => convNeutBoolM cneut Φ Γ t u
                      | some k1' =>
                          bindM (pure (inferCodeLvl fuel S Φ (.snoc Γ (.el a1)) b1)) fun
                            | none => convNeutBoolM cneut Φ Γ t u
                            | some k2 =>
                                bindM (pure (inferCodeLvl fuel S Φ (.snoc Γ (.el a2)) b2)) fun
                                  | none => convNeutBoolM cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAndM (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ (.snoc Γ (.el a1)) b1 b2 (.u k2)
                                      else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cPathP a1 u0 v0 =>
          match u with
          | .cPathP a2 u1 v1 =>
              convAndM (ctm Φ.dshiftFast Γ.dshiftFast a1 a2 (.u l)) fun _ =>
                convAndM (ctm Φ Γ u0 u1 (.el (a1.dsubst1Fast .zero))) fun _ =>
                  ctm Φ Γ v0 v1 (.el (a1.dsubst1Fast .one))
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cGlue φ1 t1 e1 b1 =>
          match u with
          | .cGlue φ2 t2 e2 b2 =>
              if cofEqDec d Φ φ1 φ2 then
                convAndM (ctm (φ1 :: Φ) Γ t1 t2 (.u l)) fun _ =>
                  convAndM (ctm Φ Γ b1 b2 (.u l)) fun _ =>
                    ctm (φ1 :: Φ) Γ e1 e2 (equivTyFast (.el t1) (.el b1))
              else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cList a1 =>
          match u with
          | .cList a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cS1 l1 => match u with | .cS1 l2 => pure (.ok (Lvl.eqDec l1 l2)) | _ => convNeutBoolM cneut Φ Γ t u
      | .cSusp a1 =>
          match u with
          | .cSusp a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cTrunc a1 =>
          match u with
          | .cTrunc a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cId a1 u0 v0 =>
          match u with
          | .cId a2 u1 v1 =>
              convAndM (ctm Φ Γ a1 a2 (.u l)) fun _ =>
                convAndM (ctm Φ Γ u0 u1 (.el a1)) fun _ =>
                  ctm Φ Γ v0 v1 (.el a1)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cQuot a1 r1 =>
          match u with
          | .cQuot a2 r2 =>
              bindM (pure (inferCodeLvl fuel S Φ Γ a1)) fun
                | none => convNeutBoolM cneut Φ Γ t u
                | some k1 =>
                    bindM (pure (inferCodeLvl fuel S Φ Γ a2)) fun
                      | none => convNeutBoolM cneut Φ Γ t u
                      | some k1' =>
                          bindM (pure (inferCodeLvl fuel S Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1)) fun
                            | none => convNeutBoolM cneut Φ Γ t u
                            | some k2 =>
                                bindM (pure (inferCodeLvl fuel S Φ (.snoc (.snoc Γ (.el a2)) (Ty.el a2).tshiftFast) r2)) fun
                                  | none => convNeutBoolM cneut Φ Γ t u
                                  | some k2' =>
                                      if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec (.lmax k1 k2) l then
                                        convAndM (ctm Φ Γ a1 a2 (.u k1)) fun _ =>
                                          ctm Φ (.snoc (.snoc Γ (.el a1)) (Ty.el a1).tshiftFast) r1 r2 (.u k2)
                                      else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cPushout a1 b1 c1 f1 g1 =>
          match u with
          | .cPushout a2 b2 c2 f2 g2 =>
              bindM (pure (inferCodeLvl fuel S Φ Γ a1)) fun
                | none => convNeutBoolM cneut Φ Γ t u
                | some k1 =>
                    bindM (pure (inferCodeLvl fuel S Φ Γ a2)) fun
                      | none => convNeutBoolM cneut Φ Γ t u
                      | some k1' =>
                          bindM (pure (inferCodeLvl fuel S Φ Γ b1)) fun
                            | none => convNeutBoolM cneut Φ Γ t u
                            | some k2 =>
                                bindM (pure (inferCodeLvl fuel S Φ Γ b2)) fun
                                  | none => convNeutBoolM cneut Φ Γ t u
                                  | some k2' =>
                                      bindM (pure (inferCodeLvl fuel S Φ Γ c1)) fun
                                        | none => convNeutBoolM cneut Φ Γ t u
                                        | some k3 =>
                                            bindM (pure (inferCodeLvl fuel S Φ Γ c2)) fun
                                              | none => convNeutBoolM cneut Φ Γ t u
                                              | some k3' =>
                                                  if Lvl.eqDec k1 k1' && Lvl.eqDec k2 k2' && Lvl.eqDec k3 k3' &&
                                                      Lvl.eqDec (.lmax k1 (.lmax k2 k3)) l then
                                                    convAndM (ctm Φ Γ a1 a2 (.u k1)) fun _ =>
                                                      convAndM (ctm Φ Γ b1 b2 (.u k2)) fun _ =>
                                                        convAndM (ctm Φ Γ c1 c2 (.u k3)) fun _ =>
                                                          convAndM (ctm Φ Γ f1 f2 (.pi (.el c1) (Ty.el a1).tshiftFast)) fun _ =>
                                                            ctm Φ Γ g1 g2 (.pi (.el c1) (Ty.el b1).tshiftFast)
                                                  else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .lift a1 =>
          match u with
          | .lift a2 =>
              match l with
              | .succ k => ctm Φ Γ a1 a2 (.u k)
              | _ =>
                  bindM (pure (inferCodeLvl fuel S Φ Γ a1)) fun
                    | none => convNeutBoolM cneut Φ Γ t u
                    | some k1 =>
                        bindM (pure (inferCodeLvl fuel S Φ Γ a2)) fun
                          | none => convNeutBoolM cneut Φ Γ t u
                          | some k2 =>
                              if Lvl.eqDec k1 k2 && Lvl.eqDec (.succ k1) l then
                                ctm Φ Γ a1 a2 (.u k1)
                              else pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | _ => convNeutBoolM cneut Φ Γ t u

@[specialize] def convTmCanonM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig) (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) :=
  if t = u then pure (.ok true)
  else
    match t with
    | .split φ1 t1 ψ1 u1 =>
        convAndM (ctm (φ1 :: Φ) Γ t1 u A) fun _ => ctm (ψ1 :: Φ) Γ u1 u A
    | _ =>
        match u with
        | .split φ2 t2 ψ2 u2 =>
            convAndM (ctm (φ2 :: Φ) Γ t t2 A) fun _ => ctm (ψ2 :: Φ) Γ t u2 A
        | _ => convTmCanonCoreM fuel S ctm cneut Φ Γ t u A

@[specialize] def convTmLazyM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig) (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A' : Ty d n) : m (CheckOutcome Bool) :=
  bindM (pure (whnfTm fuel false S Φ Γ t)) fun t1 =>
    bindM (pure (whnfTm fuel false S Φ Γ u)) fun u1 =>
      if t1 = u1 then pure (.ok true)
      else
        bindM (pure (whnfTm fuel true S Φ Γ t1)) fun t2 =>
          bindM (pure (whnfTm fuel true S Φ Γ u1)) fun u2 =>
            convTmCanonM fuel S ctm cneut Φ Γ t2 u2 A'

@[specialize] def convNatLitM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
    (k : Unit → m (CheckOutcome Bool)) : m (CheckOutcome Bool) :=
  if hasLitArg t || hasLitArg u then
    bindM (pure (evalNatLit fuel S Φ Γ t)) fun
      | some a =>
          bindM (pure (evalNatLit fuel S Φ Γ u)) fun
            | some b => pure (.ok (Nat.beq a b))
            | none => k ()
      | none => k ()
  else k ()

@[specialize] def convTmDirectCoreM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig) (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) :=
  bindM (pure (whnfTy fuel S Φ Γ A)) fun A' =>
    match A' with
    | .unit => pure (.ok true)
    | .pi Dom Cod =>
        ctm Φ (.snoc Γ Dom) (.app t.tshiftFast (.var 0)) (.app u.tshiftFast (.var 0)) Cod
    | .sigma Dom Cod =>
        convAndM (ctm Φ Γ (.fst t) (.fst u) Dom) fun _ =>
          ctm Φ Γ (.snd t) (.snd u) (Cod.tsubst1Fast (.fst t))
    | .pathP Body _ _ =>
        ctm Φ.dshiftFast Γ.dshiftFast (.papp t.dshiftFast (.var 0)) (.papp u.dshiftFast (.var 0)) Body
    | .glue φ T e B =>
        convAndM (ctm (φ :: Φ) Γ t u T) fun _ =>
          ctm Φ Γ (.unglue φ e B t) (.unglue φ e B u) B
    | .nat =>
        convNatLitM fuel S Φ Γ t u
          (fun _ => convTmLazyM fuel S ctm cneut Φ Γ t u .nat)
    | .empty | .bool | .sum _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _
    | .pushout _ _ _ _ _ | .u _ | .el _ =>
        convTmLazyM fuel S ctm cneut Φ Γ t u A'

@[specialize] def convTmDirectM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool) (fuel : Nat) (S : Sig) (ctm ctmNoFast : ConvTmFnM m)
    (cneut cneutNoFast : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) :=
  let t0 := stripLazyHead Φ t
  let u0 := stripLazyHead Φ u
  if t0 = u0 then pure (.ok true)
  else if tryFast && sameFastHead t0 u0 then
    bindM (convNeutBoolM cneut Φ Γ t0 u0) fun okFast =>
      if okFast then pure (.ok true)
      else convTmDirectCoreM fuel S ctmNoFast cneutNoFast Φ Γ t0 u0 A
  else
    match unfoldConstHeadOnce S t0, unfoldConstHeadOnce S u0 with
    | some (c1, t1), some (c2, u1) =>
        if c1 > c2 then ctm Φ Γ t1 u0 A
        else if c2 > c1 then ctm Φ Γ t0 u1 A
        else convTmDirectCoreM fuel S ctm cneut Φ Γ t0 u0 A
    | _, _ => convTmDirectCoreM fuel S ctm cneut Φ Γ t0 u0 A

@[specialize] def convTmStepM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool) (fuel : Nat) (S : Sig) (ctm ctmNoFast : ConvTmFnM m)
    (cneut cneutNoFast : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) :=
  if t = u then pure (.ok true)
  else if Φ.isEmpty then
    convTmDirectM tryFast fuel S ctm ctmNoFast cneut cneutNoFast Φ Γ t u A
  else
    convBranchesM (consistentChoices (Φ.map cofNf)) fun C =>
      match cofSolve DSub.id C with
      | none => pure (.ok true)
      | some θ =>
          ctm [] (Γ.dsubstFast (.fn θ)) (t.dsubstFast (.fn θ)) (u.dsubstFast (.fn θ)) (A.dsubstFast (.fn θ))

mutual
  /-- Fuel-bounded judgmental type conversion parameterized by `tryFast` (`D18`, Issue #3):
      head-first neutral congruence runs with `tryFast = true` (preserving nested positive
      fast-path wins), while the unfolding fallback after a failed `sameFastHead` check
      runs with `tryFast = false`, preventing exponential re-comparison of mismatched
      arguments under nested transparent definitions. -/
  @[specialize] def convTyWithM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
      (A B : Ty d n) : m (CheckOutcome Bool) := do
    MonadTick.tick
    match fuel with
    | 0 => pure (.outOfFuel .conv)
    | fuel + 1 =>
        convTyStepM tryFast fuel S
          (convTyWithM tryFast fuel S) (convTyWithM false fuel S)
          (convTmWithM tryFast fuel S) (convTmWithM false fuel S)
          (convNeutWithM tryFast fuel S) (convNeutWithM false fuel S) Φ Γ A B
  termination_by structural fuel

  /-- Fuel-bounded type-directed judgmental term conversion parameterized by `tryFast`. -/
  @[specialize] def convTmWithM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
      (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) := do
    MonadTick.tick
    match fuel with
    | 0 => pure (.outOfFuel .conv)
    | fuel + 1 =>
        convTmStepM tryFast fuel S
          (convTmWithM tryFast fuel S) (convTmWithM false fuel S)
          (convNeutWithM tryFast fuel S) (convNeutWithM false fuel S) Φ Γ t u A
  termination_by structural fuel

  /-- Fuel-bounded structural neutral comparison parameterized by `tryFast`. -/
  @[specialize] def convNeutWithM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
      (t u : Tm d n) : m (CheckOutcome (Option (Ty d n))) := do
    MonadTick.tick
    match fuel with
    | 0 => pure (.outOfFuel .conv)
    | fuel + 1 =>
        convNeutStepM fuel S (convTyWithM tryFast fuel S) (convTmWithM tryFast fuel S)
          (convNeutWithM tryFast fuel S) Φ Γ t u
  termination_by structural fuel
end

def convTyWithProd (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A B : Ty d n) : CheckOutcome Bool :=
  Id.run (convTyWithM (m := Id) tryFast fuel S Φ Γ A B)
def convTmWithProd (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  Id.run (convTmWithM (m := Id) tryFast fuel S Φ Γ t u A)
def convNeutWithProd (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  Id.run (convNeutWithM (m := Id) tryFast fuel S Φ Γ t u)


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

set_option maxHeartbeats 0 in
section
theorem a1 (fuel S) (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n} (Φ : FaceCtx d) (Γ : Ctx d n) A B :
  convTyDirectCoreM (m := Id) fuel S cty ctm cneut Φ Γ A B = convTyDirectCore fuel S cty ctm cneut Φ Γ A B := rfl
theorem convBranchesM_id {α : Type} (l : List α) (f : α → CheckOutcome Bool) :
    convBranchesM (m := Id) l f = convBranches l f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [convBranchesM, convBranches, ← ih]; rfl
theorem a2 (tf fuel S) (cty c2 : ConvTyFn) (ctm c3 : ConvTmFn) (cneut c4 : ConvNeutFn) {d n} (Φ : FaceCtx d) (Γ : Ctx d n) A B :
  convTyStepM (m := Id) tf fuel S cty c2 ctm c3 cneut c4 Φ Γ A B = convTyStep tf fuel S cty c2 ctm c3 cneut c4 Φ Γ A B := by
  unfold convTyStepM convTyStep; rw [convBranchesM_id]; rfl
theorem a3 (fuel S) (cty : ConvTyFn) (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n} (Φ : FaceCtx d) (Γ : Ctx d n) t u :
  convNeutStepM (m := Id) fuel S cty ctm cneut Φ Γ t u = convNeutStep fuel S cty ctm cneut Φ Γ t u := rfl
theorem a4 (fuel S) (ctm : ConvTmFn) (cneut : ConvNeutFn) {d n} (Φ : FaceCtx d) (Γ : Ctx d n) t u A :
  convTmCanonCoreM (m := Id) fuel S ctm cneut Φ Γ t u A = convTmCanonCore fuel S ctm cneut Φ Γ t u A := rfl
theorem a5 (tf fuel S) (ctm c3 : ConvTmFn) (cneut c4 : ConvNeutFn) {d n} (Φ : FaceCtx d) (Γ : Ctx d n) t u A :
  convTmStepM (m := Id) tf fuel S ctm c3 cneut c4 Φ Γ t u A = convTmStep tf fuel S ctm c3 cneut c4 Φ Γ t u A := by
  unfold convTmStepM convTmStep; rw [convBranchesM_id]; rfl
theorem convWithM_id (fuel : Nat) :
    (∀ tf S, (@convTyWithM Id _ _ tf fuel S : ConvTyFn) = (convTyWith tf fuel S : ConvTyFn)) ∧
    (∀ tf S, (@convTmWithM Id _ _ tf fuel S : ConvTmFn) = (convTmWith tf fuel S : ConvTmFn)) ∧
    (∀ tf S, (@convNeutWithM Id _ _ tf fuel S : ConvNeutFn) = (convNeutWith tf fuel S : ConvNeutFn)) := by
  induction fuel with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun tf S => ?_, fun tf S => ?_, fun tf S => ?_⟩
    · funext d n Φ Γ A B
      show convTyStepM (m := Id) tf k S (convTyWithM tf k S) (convTyWithM false k S)
          (convTmWithM tf k S) (convTmWithM false k S)
          (convNeutWithM tf k S) (convNeutWithM false k S) Φ Γ A B = _
      rw [h1, h1, h2, h2, h3, h3, a2]; rfl
    · funext d n Φ Γ t u A
      show convTmStepM (m := Id) tf k S (convTmWithM tf k S) (convTmWithM false k S)
          (convNeutWithM tf k S) (convNeutWithM false k S) Φ Γ t u A = _
      rw [h2, h2, h3, h3, a5]; rfl
    · funext d n Φ Γ t u
      show convNeutStepM (m := Id) k S (convTyWithM tf k S) (convTmWithM tf k S)
          (convNeutWithM tf k S) Φ Γ t u = _
      rw [h1, h2, h3, a3]; rfl
end

def convTy (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A B : Ty d n) : CheckOutcome Bool :=
  Id.run (convTyWithM true fuel S Φ Γ A B)
def convTm (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  Id.run (convTmWithM true fuel S Φ Γ t u A)
def convNeut (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  Id.run (convNeutWithM true fuel S Φ Γ t u)

theorem convTy_eq (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
    convTy fuel S Φ Γ A B = convTyWith true fuel S Φ Γ A B := by
  show convTyWithM (m := Id) true fuel S Φ Γ A B = _; rw [(convWithM_id fuel).1]
theorem convTm_eq (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    convTm fuel S Φ Γ t u A = convTmWith true fuel S Φ Γ t u A := by
  show convTmWithM (m := Id) true fuel S Φ Γ t u A = _; rw [(convWithM_id fuel).2.1]
theorem convNeut_eq (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
    convNeut fuel S Φ Γ t u = convNeutWith true fuel S Φ Γ t u := by
  show convNeutWithM (m := Id) true fuel S Φ Γ t u = _; rw [(convWithM_id fuel).2.2]

end Feijoa.Kernel

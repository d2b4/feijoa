import Feijoa.Frontend.AST

/-!
# Independent Inductive `V1` Grammar (`Feijoa.Frontend.Grammar`)

Authoritative declarative specification of the `V1` `.fj` grammar from
`docs/design/language.md` over token streams `List Tok`, completely independent
of the executable parser in `Feijoa/Frontend/Parser.lean`.

`ParsesTokens toks m` requires consuming the **entire** token stream (`rem = []`),
preventing silent truncation or trailing-token acceptance.
-/

namespace Feijoa.Frontend

/-- Predicate recognizing tokens that may begin an `Atom` in application position. -/
def isAtomStart : TokKind → Bool
  | .kwEmpty | .kwUnit | .kwBool | .kwNat | .kwS1
  | .kwTt | .kwTrue | .kwFalse | .kwZero | .kwAbort | .kwNil | .kwBase
  | .kwNorth | .kwSouth
  | .natLit _ | .ident _ | .lparen => true
  | _ => false

/-- Zero or more `. Ident` segments following an initial identifier. -/
inductive ParsesDotNames : List Tok → List Name → List Tok → Prop where
  | nil {ts : List Tok} :
      (ts = [] ∨ ∃ t rest, ts = t :: rest ∧ t.kind ≠ .dot) →
      ParsesDotNames ts [] ts
  | cons {tDot tId : Tok} {rest rem : List Tok} {x : Name} {xs : List Name} :
      tDot.kind = .dot → tId.kind = .ident x →
      ParsesDotNames rest xs rem →
      ParsesDotNames (tDot :: tId :: rest) (x :: xs) rem

/-- Nonempty dot-separated module name `Ident ("." Ident)*`. -/
inductive ParsesModName : List Tok → ModName → List Tok → Prop where
  | mk {t0 : Tok} {rest rem : List Tok} {x0 : Name} {xs : List Name} :
      t0.kind = .ident x0 →
      ParsesDotNames rest xs rem →
      ParsesModName (t0 :: rest) (x0 :: xs) rem

/-- Dimension term `0 | 1 | Ident`. -/
inductive ParsesDim : List Tok → SDim → List Tok → Prop where
  | zero {t : Tok} {rest : List Tok} :
      t.kind = .natLit 0 → ParsesDim (t :: rest) .zero rest
  | one {t : Tok} {rest : List Tok} :
      t.kind = .natLit 1 → ParsesDim (t :: rest) .one rest
  | var {t : Tok} {rest : List Tok} {x : Name} :
      t.kind = .ident x → ParsesDim (t :: rest) (.var x) rest

mutual
  /-- Atomic universe level `Nat | Ident | "(" LvlExpr ")"`. -/
  inductive ParsesLvlAtom : List Tok → SLvl → List Tok → Prop where
    | nat {t : Tok} {rest : List Tok} {n : Nat} :
        t.kind = .natLit n → ParsesLvlAtom (t :: rest) (.nat n) rest
    | var {t : Tok} {rest : List Tok} {x : Name} :
        t.kind = .ident x → ParsesLvlAtom (t :: rest) (.var x) rest
    | paren {tLp tRp : Tok} {ts1 rem : List Tok} {l : SLvl} :
        tLp.kind = .lparen →
        ParsesLvlExpr ts1 l (tRp :: rem) → tRp.kind = .rparen →
        ParsesLvlAtom (tLp :: ts1) l rem

  /-- Universe level expression `"succ" LvlAtom | "max" LvlAtom LvlAtom | LvlAtom`. -/
  inductive ParsesLvlExpr : List Tok → SLvl → List Tok → Prop where
    | succ {tKw : Tok} {ts1 rem : List Tok} {l : SLvl} :
        tKw.kind = .kwSucc → ParsesLvlAtom ts1 l rem →
        ParsesLvlExpr (tKw :: ts1) (.succ l) rem
    | lmax {tKw : Tok} {ts1 ts2 rem : List Tok} {a b : SLvl} :
        tKw.kind = .ident ['m', 'a', 'x'] →
        ParsesLvlAtom ts1 a ts2 → ParsesLvlAtom ts2 b rem →
        ParsesLvlExpr (tKw :: ts1) (.lmax a b) rem
    | atom {ts rem : List Tok} {l : SLvl} :
        ParsesLvlAtom ts l rem → ParsesLvlExpr ts l rem
end

/-- Comma-separated tail of level expressions ending with `}`. -/
inductive ParsesLvlListRest : List Tok → List SLvl → List Tok → Prop where
  | nil {tRb : Tok} {rem : List Tok} :
      tRb.kind = .rbrace → ParsesLvlListRest (tRb :: rem) [] rem
  | cons {tComma : Tok} {ts1 ts2 rem : List Tok} {l : SLvl} {ls : List SLvl} :
      tComma.kind = .comma →
      ParsesLvlExpr ts1 l ts2 →
      ParsesLvlListRest ts2 ls rem →
      ParsesLvlListRest (tComma :: ts1) (l :: ls) rem

/-- Optional level instantiation `.{ l1, l2, ... }` following a global name. -/
inductive ParsesOptLvlInst : List Tok → List SLvl → List Tok → Prop where
  | none {ts : List Tok} :
      (ts = [] ∨ ∃ t rest, ts = t :: rest ∧ t.kind ≠ .dotLBrace) →
      ParsesOptLvlInst ts [] ts
  | some {tDLB : Tok} {ts1 ts2 rem : List Tok} {l : SLvl} {ls : List SLvl} :
      tDLB.kind = .dotLBrace →
      ParsesLvlExpr ts1 l ts2 →
      ParsesLvlListRest ts2 ls rem →
      ParsesOptLvlInst (tDLB :: ts1) (l :: ls) rem

/-- Comma-separated tail of level parameter names ending with `}`. -/
inductive ParsesLvlParamsRest : List Tok → List Name → List Tok → Prop where
  | nil {tRb : Tok} {rem : List Tok} :
      tRb.kind = .rbrace → ParsesLvlParamsRest (tRb :: rem) [] rem
  | cons {tComma tId : Tok} {ts1 rem : List Tok} {u : Name} {us : List Name} :
      tComma.kind = .comma → tId.kind = .ident u →
      ParsesLvlParamsRest ts1 us rem →
      ParsesLvlParamsRest (tComma :: tId :: ts1) (u :: us) rem

/-- Optional declaration level parameters `.{ u, v, ... }` following a declaration name. -/
inductive ParsesOptLvlParams : List Tok → List Name → List Tok → Prop where
  | none {ts : List Tok} :
      (ts = [] ∨ ∃ t rest, ts = t :: rest ∧ t.kind ≠ .dotLBrace) →
      ParsesOptLvlParams ts [] ts
  | some {tDLB tId : Tok} {ts1 rem : List Tok} {u : Name} {us : List Name} :
      tDLB.kind = .dotLBrace → tId.kind = .ident u →
      ParsesLvlParamsRest ts1 us rem →
      ParsesOptLvlParams (tDLB :: tId :: ts1) (u :: us) rem

mutual
  /-- Surface Cartesian cofibration (`forall i. φ` or disjunction `φ \/ ψ`). -/
  inductive ParsesCof : List Tok → SCof → List Tok → Prop where
    | all {tKw tId tDot : Tok} {ts1 rem : List Tok} {i : Name} {a : SCof} :
        tKw.kind = .kwForall → tId.kind = .ident i → tDot.kind = .dot →
        ParsesCof ts1 a rem →
        ParsesCof (tKw :: tId :: tDot :: ts1) (.all i a) rem
    | or {ts rem : List Tok} {a : SCof} :
        ParsesCofOr ts a rem → ParsesCof ts a rem

  /-- Right-associative cofibration disjunction `CofAnd ("\/" CofOr)?`. -/
  inductive ParsesCofOr : List Tok → SCof → List Tok → Prop where
    | single {ts rem : List Tok} {a : SCof} :
        ParsesCofAnd ts a rem →
        (rem = [] ∨ ∃ t rest, rem = t :: rest ∧ t.kind ≠ .orOp) →
        ParsesCofOr ts a rem
    | cons {ts ts1 rem : List Tok} {tOr : Tok} {a b : SCof} :
        ParsesCofAnd ts a (tOr :: ts1) → tOr.kind = .orOp →
        ParsesCofOr ts1 b rem →
        ParsesCofOr ts (.or a b) rem

  /-- Right-associative cofibration conjunction `CofAtom ("/\" CofAnd)?`. -/
  inductive ParsesCofAnd : List Tok → SCof → List Tok → Prop where
    | single {ts rem : List Tok} {a : SCof} :
        ParsesCofAtom ts a rem →
        (rem = [] ∨ ∃ t rest, rem = t :: rest ∧ t.kind ≠ .andOp) →
        ParsesCofAnd ts a rem
    | cons {ts ts1 rem : List Tok} {tAnd : Tok} {a b : SCof} :
        ParsesCofAtom ts a (tAnd :: ts1) → tAnd.kind = .andOp →
        ParsesCofAnd ts1 b rem →
        ParsesCofAnd ts (.and a b) rem

  /-- Atomic cofibration `"(" Cof ")" | Dim "=" Dim`. -/
  inductive ParsesCofAtom : List Tok → SCof → List Tok → Prop where
    | paren {tLp tRp : Tok} {ts1 rem : List Tok} {a : SCof} :
        tLp.kind = .lparen →
        ParsesCof ts1 a (tRp :: rem) → tRp.kind = .rparen →
        ParsesCofAtom (tLp :: ts1) a rem
    | eq {ts ts1 rem : List Tok} {tEq : Tok} {r s : SDim} :
        ParsesDim ts r (tEq :: ts1) → tEq.kind = .eqSign →
        ParsesDim ts1 s rem →
        ParsesCofAtom ts (.eq r s) rem
end

mutual
  /-- Full `V1` surface expression. -/
  inductive ParsesExpr : List Tok → SExpr → List Tok → Prop where
    | sum {tKw : Tok} {ts1 ts2 rem : List Tok} {A B : SExpr} :
        tKw.kind = .kwSum →
        ParsesAtom ts1 A ts2 → ParsesAtom ts2 B rem →
        ParsesExpr (tKw :: ts1) (.sum A B) rem
    | pi {tKw tLp tId tCol tRp tArr : Tok} {ts1 ts2 rem : List Tok}
        {x : Name} {A B : SExpr} :
        tKw.kind = .kwPi → tLp.kind = .lparen → tId.kind = .ident x → tCol.kind = .colon →
        ParsesExpr ts1 A (tRp :: tArr :: ts2) →
        tRp.kind = .rparen → tArr.kind = .arrow →
        ParsesExpr ts2 B rem →
        ParsesExpr (tKw :: tLp :: tId :: tCol :: ts1) (.pi x A B) rem
    | sigma {tKw tLp tId tCol tRp tStar : Tok} {ts1 ts2 rem : List Tok}
        {x : Name} {A B : SExpr} :
        tKw.kind = .kwSigma → tLp.kind = .lparen → tId.kind = .ident x → tCol.kind = .colon →
        ParsesExpr ts1 A (tRp :: tStar :: ts2) →
        tRp.kind = .rparen → tStar.kind = .star →
        ParsesExpr ts2 B rem →
        ParsesExpr (tKw :: tLp :: tId :: tCol :: ts1) (.sigma x A B) rem
    | pathP {tKw tLp tId tDot tRp : Tok} {ts1 ts2 ts3 rem : List Tok}
        {i : Name} {A a0 a1 : SExpr} :
        tKw.kind = .kwPathP → tLp.kind = .lparen → tId.kind = .ident i → tDot.kind = .dot →
        ParsesExpr ts1 A (tRp :: ts2) →
        tRp.kind = .rparen →
        ParsesAtom ts2 a0 ts3 → ParsesAtom ts3 a1 rem →
        ParsesExpr (tKw :: tLp :: tId :: tDot :: ts1) (.pathP i A a0 a1) rem
    | lam {tKw tLp tId tCol tRp tFat : Tok} {ts1 ts2 rem : List Tok}
        {x : Name} {A body : SExpr} :
        tKw.kind = .kwFun → tLp.kind = .lparen → tId.kind = .ident x → tCol.kind = .colon →
        ParsesExpr ts1 A (tRp :: tFat :: ts2) →
        tRp.kind = .rparen → tFat.kind = .fatArrow →
        ParsesExpr ts2 body rem →
        ParsesExpr (tKw :: tLp :: tId :: tCol :: ts1) (.lam x A body) rem
    | plam {tLt tId tGt : Tok} {ts1 rem : List Tok} {i : Name} {body : SExpr} :
        tLt.kind = .lt → tId.kind = .ident i → tGt.kind = .gt →
        ParsesExpr ts1 body rem →
        ParsesExpr (tLt :: tId :: tGt :: ts1) (.plam i body) rem
    | succ {tKw : Tok} {ts1 rem : List Tok} {t : SExpr} :
        tKw.kind = .kwSucc → ParsesAtom ts1 t rem →
        ParsesExpr (tKw :: ts1) (.succ t) rem
    | inl {tKw : Tok} {ts1 rem : List Tok} {t : SExpr} :
        tKw.kind = .kwInl → ParsesAtom ts1 t rem →
        ParsesExpr (tKw :: ts1) (.inl t) rem
    | inr {tKw : Tok} {ts1 rem : List Tok} {t : SExpr} :
        tKw.kind = .kwInr → ParsesAtom ts1 t rem →
        ParsesExpr (tKw :: ts1) (.inr t) rem
    | fst {tKw : Tok} {ts1 rem : List Tok} {p : SExpr} :
        tKw.kind = .kwFst → ParsesAtom ts1 p rem →
        ParsesExpr (tKw :: ts1) (.fst p) rem
    | snd {tKw : Tok} {ts1 rem : List Tok} {p : SExpr} :
        tKw.kind = .kwSnd → ParsesAtom ts1 p rem →
        ParsesExpr (tKw :: ts1) (.snd p) rem
    | emptyRec {tKw tLp tId tDot tRp : Tok} {ts1 ts2 rem : List Tok}
        {x : Name} {C t : SExpr} :
        tKw.kind = .kwEmptyRec → tLp.kind = .lparen → tId.kind = .ident x → tDot.kind = .dot →
        ParsesExpr ts1 C (tRp :: ts2) → tRp.kind = .rparen →
        ParsesAtom ts2 t rem →
        ParsesExpr (tKw :: tLp :: tId :: tDot :: ts1) (.emptyRec x C t) rem
    | boolRec {tKw tLp tId tDot tRp : Tok} {ts1 ts2 ts3 ts4 rem : List Tok}
        {x : Name} {C t u0 u1 : SExpr} :
        tKw.kind = .kwBoolRec → tLp.kind = .lparen → tId.kind = .ident x → tDot.kind = .dot →
        ParsesExpr ts1 C (tRp :: ts2) → tRp.kind = .rparen →
        ParsesAtom ts2 t ts3 → ParsesAtom ts3 u0 ts4 → ParsesAtom ts4 u1 rem →
        ParsesExpr (tKw :: tLp :: tId :: tDot :: ts1) (.boolRec x C t u0 u1) rem
    | natRec {tKw tLp1 tId1 tDot1 tRp1 tLp2 tK tR tDot2 tRp2 : Tok}
        {ts1 ts2 ts3 ts4 rem : List Tok}
        {x k r : Name} {C z s t : SExpr} :
        tKw.kind = .kwNatRec → tLp1.kind = .lparen → tId1.kind = .ident x → tDot1.kind = .dot →
        ParsesExpr ts1 C (tRp1 :: ts2) → tRp1.kind = .rparen →
        ParsesAtom ts2 z (tLp2 :: tK :: tR :: tDot2 :: ts3) →
        tLp2.kind = .lparen → tK.kind = .ident k → tR.kind = .ident r → tDot2.kind = .dot →
        ParsesExpr ts3 s (tRp2 :: ts4) → tRp2.kind = .rparen →
        ParsesAtom ts4 t rem →
        ParsesExpr (tKw :: tLp1 :: tId1 :: tDot1 :: ts1) (.natRec x C z k r s t) rem
    | sumRec {tKw tLp1 tId1 tDot1 tRp1 tLp2 tA tDot2 tRp2 tLp3 tB tDot3 tRp3 : Tok}
        {ts1 ts2 ts3 ts4 rem : List Tok}
        {x a b : Name} {C u v t : SExpr} :
        tKw.kind = .kwSumRec → tLp1.kind = .lparen → tId1.kind = .ident x → tDot1.kind = .dot →
        ParsesExpr ts1 C (tRp1 :: tLp2 :: tA :: tDot2 :: ts2) → tRp1.kind = .rparen →
        tLp2.kind = .lparen → tA.kind = .ident a → tDot2.kind = .dot →
        ParsesExpr ts2 u (tRp2 :: tLp3 :: tB :: tDot3 :: ts3) → tRp2.kind = .rparen →
        tLp3.kind = .lparen → tB.kind = .ident b → tDot3.kind = .dot →
        ParsesExpr ts3 v (tRp3 :: ts4) → tRp3.kind = .rparen →
        ParsesAtom ts4 t rem →
        ParsesExpr (tKw :: tLp1 :: tId1 :: tDot1 :: ts1) (.sumRec x C a u b v t) rem
    | split {tKw tLb tArr1 tPipe tArr2 tRb : Tok} {ts1 ts2 ts3 ts4 rem : List Tok}
        {φ ψ : SCof} {t u : SExpr} :
        tKw.kind = .kwSplit → tLb.kind = .lbracket →
        ParsesCof ts1 φ (tArr1 :: ts2) → tArr1.kind = .arrow →
        ParsesExpr ts2 t (tPipe :: ts3) → tPipe.kind = .pipe →
        ParsesCof ts3 ψ (tArr2 :: ts4) → tArr2.kind = .arrow →
        ParsesExpr ts4 u (tRb :: rem) → tRb.kind = .rbracket →
        ParsesExpr (tKw :: tLb :: ts1) (.split φ t ψ u) rem
    | com {tKw tLp tId1 tDot1 tRp tLb tArr tId2 tDot2 tRb : Tok}
        {ts1 ts2 ts3 ts4 ts5 ts6 rem : List Tok}
        {i j : Name} {A t b : SExpr} {r r' : SDim} {φ : SCof} :
        tKw.kind = .kwCom → tLp.kind = .lparen → tId1.kind = .ident i → tDot1.kind = .dot →
        ParsesExpr ts1 A (tRp :: ts2) → tRp.kind = .rparen →
        ParsesDim ts2 r ts3 → ParsesDim ts3 r' (tLb :: ts4) →
        tLb.kind = .lbracket →
        ParsesCof ts4 φ (tArr :: tId2 :: tDot2 :: ts5) →
        tArr.kind = .arrow → tId2.kind = .ident j → tDot2.kind = .dot →
        ParsesExpr ts5 t (tRb :: ts6) → tRb.kind = .rbracket →
        ParsesAtom ts6 b rem →
        ParsesExpr (tKw :: tLp :: tId1 :: tDot1 :: ts1) (.com i A r r' φ j t b) rem
    | fhcom {tKw tLb tArr tId2 tDot2 tRb : Tok}
        {ts1 ts2 ts3 ts4 ts5 ts6 rem : List Tok}
        {j : Name} {A t b : SExpr} {r r' : SDim} {φ : SCof} :
        tKw.kind = .kwFhcom →
        ParsesAtom ts1 A ts2 →
        ParsesDim ts2 r ts3 → ParsesDim ts3 r' (tLb :: ts4) →
        tLb.kind = .lbracket →
        ParsesCof ts4 φ (tArr :: tId2 :: tDot2 :: ts5) →
        tArr.kind = .arrow → tId2.kind = .ident j → tDot2.kind = .dot →
        ParsesExpr ts5 t (tRb :: ts6) → tRb.kind = .rbracket →
        ParsesAtom ts6 b rem →
        ParsesExpr (tKw :: ts1) (.fhcom A r r' φ j t b) rem
    | coe {tKw tLp tId1 tDot1 tRp : Tok} {ts1 ts2 ts3 ts4 rem : List Tok}
        {i : Name} {A b : SExpr} {r r' : SDim} :
        tKw.kind = .kwCoe → tLp.kind = .lparen → tId1.kind = .ident i → tDot1.kind = .dot →
        ParsesExpr ts1 A (tRp :: ts2) → tRp.kind = .rparen →
        ParsesDim ts2 r ts3 → ParsesDim ts3 r' ts4 →
        ParsesAtom ts4 b rem →
        ParsesExpr (tKw :: tLp :: tId1 :: tDot1 :: ts1) (.coe i A r r' b) rem
    | hcom {tKw tLb tArr tId2 tDot2 tRb : Tok}
        {ts1 ts2 ts3 ts4 ts5 ts6 rem : List Tok}
        {j : Name} {A t b : SExpr} {r r' : SDim} {φ : SCof} :
        tKw.kind = .kwHcom →
        ParsesAtom ts1 A ts2 →
        ParsesDim ts2 r ts3 → ParsesDim ts3 r' (tLb :: ts4) →
        tLb.kind = .lbracket →
        ParsesCof ts4 φ (tArr :: tId2 :: tDot2 :: ts5) →
        tArr.kind = .arrow → tId2.kind = .ident j → tDot2.kind = .dot →
        ParsesExpr ts5 t (tRb :: ts6) → tRb.kind = .rbracket →
        ParsesAtom ts6 b rem →
        ParsesExpr (tKw :: ts1) (.hcom A r r' φ j t b) rem
    | u {tKw : Tok} {ts1 rem : List Tok} {l : SLvl} :
        tKw.kind = .kwU → ParsesLvlAtom ts1 l rem →
        ParsesExpr (tKw :: ts1) (.u l) rem
    | el {tKw : Tok} {ts1 rem : List Tok} {a : SExpr} :
        tKw.kind = .kwEl → ParsesAtom ts1 a rem →
        ParsesExpr (tKw :: ts1) (.el a) rem
    | lift {tKw : Tok} {ts1 rem : List Tok} {a : SExpr} :
        tKw.kind = .kwLift → ParsesAtom ts1 a rem →
        ParsesExpr (tKw :: ts1) (.lift a) rem
    | cEmpty {tKw : Tok} {ts1 rem : List Tok} {l : SLvl} :
        tKw.kind = .kwCEmpty → ParsesLvlAtom ts1 l rem →
        ParsesExpr (tKw :: ts1) (.cEmpty l) rem
    | cUnit {tKw : Tok} {ts1 rem : List Tok} {l : SLvl} :
        tKw.kind = .kwCUnit → ParsesLvlAtom ts1 l rem →
        ParsesExpr (tKw :: ts1) (.cUnit l) rem
    | cBool {tKw : Tok} {ts1 rem : List Tok} {l : SLvl} :
        tKw.kind = .kwCBool → ParsesLvlAtom ts1 l rem →
        ParsesExpr (tKw :: ts1) (.cBool l) rem
    | cNat {tKw : Tok} {ts1 rem : List Tok} {l : SLvl} :
        tKw.kind = .kwCNat → ParsesLvlAtom ts1 l rem →
        ParsesExpr (tKw :: ts1) (.cNat l) rem
    | cU {tKw : Tok} {ts1 ts2 rem : List Tok} {l j : SLvl} :
        tKw.kind = .kwCU → ParsesLvlAtom ts1 l ts2 → ParsesLvlAtom ts2 j rem →
        ParsesExpr (tKw :: ts1) (.cU l j) rem
    | cSum {tKw : Tok} {ts1 ts2 rem : List Tok} {a b : SExpr} :
        tKw.kind = .kwCSum →
        ParsesAtom ts1 a ts2 → ParsesAtom ts2 b rem →
        ParsesExpr (tKw :: ts1) (.cSum a b) rem
    | cPi {tKw tLp tId tCol tRp tArr : Tok} {ts1 ts2 rem : List Tok}
        {x : Name} {a b : SExpr} :
        tKw.kind = .kwCPi → tLp.kind = .lparen → tId.kind = .ident x → tCol.kind = .colon →
        ParsesExpr ts1 a (tRp :: tArr :: ts2) →
        tRp.kind = .rparen → tArr.kind = .arrow →
        ParsesExpr ts2 b rem →
        ParsesExpr (tKw :: tLp :: tId :: tCol :: ts1) (.cPi x a b) rem
    | cSigma {tKw tLp tId tCol tRp tStar : Tok} {ts1 ts2 rem : List Tok}
        {x : Name} {a b : SExpr} :
        tKw.kind = .kwCSigma → tLp.kind = .lparen → tId.kind = .ident x → tCol.kind = .colon →
        ParsesExpr ts1 a (tRp :: tStar :: ts2) →
        tRp.kind = .rparen → tStar.kind = .star →
        ParsesExpr ts2 b rem →
        ParsesExpr (tKw :: tLp :: tId :: tCol :: ts1) (.cSigma x a b) rem
    | cPathP {tKw tLp tId tDot tRp : Tok} {ts1 ts2 ts3 rem : List Tok}
        {i : Name} {a a0 a1 : SExpr} :
        tKw.kind = .kwCPathP → tLp.kind = .lparen → tId.kind = .ident i → tDot.kind = .dot →
        ParsesExpr ts1 a (tRp :: ts2) →
        tRp.kind = .rparen →
        ParsesAtom ts2 a0 ts3 → ParsesAtom ts3 a1 rem →
        ParsesExpr (tKw :: tLp :: tId :: tDot :: ts1) (.cPathP i a a0 a1) rem
    | glue {tKw tLb tArr tLp tCom tRp tRb : Tok} {ts1 ts2 ts3 ts4 rem : List Tok}
        {φ : SCof} {T e B : SExpr} :
        tKw.kind = .kwGlue → tLb.kind = .lbracket →
        ParsesCof ts1 φ (tArr :: tLp :: ts2) → tArr.kind = .arrow → tLp.kind = .lparen →
        ParsesExpr ts2 T (tCom :: ts3) → tCom.kind = .comma →
        ParsesExpr ts3 e (tRp :: tRb :: ts4) → tRp.kind = .rparen → tRb.kind = .rbracket →
        ParsesAtom ts4 B rem →
        ParsesExpr (tKw :: tLb :: ts1) (.glue φ T e B) rem
    | cGlue {tKw tLb tArr tLp tCom tRp tRb : Tok} {ts1 ts2 ts3 ts4 rem : List Tok}
        {φ : SCof} {t e b : SExpr} :
        tKw.kind = .kwCGlue → tLb.kind = .lbracket →
        ParsesCof ts1 φ (tArr :: tLp :: ts2) → tArr.kind = .arrow → tLp.kind = .lparen →
        ParsesExpr ts2 t (tCom :: ts3) → tCom.kind = .comma →
        ParsesExpr ts3 e (tRp :: tRb :: ts4) → tRp.kind = .rparen → tRb.kind = .rbracket →
        ParsesAtom ts4 b rem →
        ParsesExpr (tKw :: tLb :: ts1) (.cGlue φ t e b) rem
    | glueTm {tKw tLb tArr tLp tCom1 tCom2 tRp tRb : Tok}
        {ts1 ts2 ts3 ts4 ts5 ts6 rem : List Tok}
        {φ : SCof} {T e t B a : SExpr} :
        tKw.kind = .kwGlueTm → tLb.kind = .lbracket →
        ParsesCof ts1 φ (tArr :: tLp :: ts2) → tArr.kind = .arrow → tLp.kind = .lparen →
        ParsesExpr ts2 T (tCom1 :: ts3) → tCom1.kind = .comma →
        ParsesExpr ts3 e (tCom2 :: ts4) → tCom2.kind = .comma →
        ParsesExpr ts4 t (tRp :: tRb :: ts5) → tRp.kind = .rparen → tRb.kind = .rbracket →
        ParsesAtom ts5 B ts6 → ParsesAtom ts6 a rem →
        ParsesExpr (tKw :: tLb :: ts1) (.glueTm φ T e t B a) rem
    | unglue {tKw tLb tArr tRb : Tok} {ts1 ts2 ts3 ts4 rem : List Tok}
        {φ : SCof} {e B g : SExpr} :
        tKw.kind = .kwUnglue → tLb.kind = .lbracket →
        ParsesCof ts1 φ (tArr :: ts2) → tArr.kind = .arrow →
        ParsesExpr ts2 e (tRb :: ts3) → tRb.kind = .rbracket →
        ParsesAtom ts3 B ts4 → ParsesAtom ts4 g rem →
        ParsesExpr (tKw :: tLb :: ts1) (.unglue φ e B g) rem
    | list {tKw : Tok} {ts1 rem : List Tok} {A : SExpr} :
        tKw.kind = .kwList → ParsesAtom ts1 A rem →
        ParsesExpr (tKw :: ts1) (.list A) rem
    | cList {tKw : Tok} {ts1 rem : List Tok} {a : SExpr} :
        tKw.kind = .kwCList → ParsesAtom ts1 a rem →
        ParsesExpr (tKw :: ts1) (.cList a) rem
    | cons {tKw : Tok} {ts1 ts2 rem : List Tok} {h t : SExpr} :
        tKw.kind = .kwCons →
        ParsesAtom ts1 h ts2 → ParsesAtom ts2 t rem →
        ParsesExpr (tKw :: ts1) (.cons h t) rem
    | listRec {tKw tLp1 tId1 tDot1 tRp1 tLp2 tH tT tR tDot2 tRp2 : Tok}
        {ts1 ts2 ts3 ts4 rem : List Tok}
        {x h t r : Name} {C z c xs : SExpr} :
        tKw.kind = .kwListRec → tLp1.kind = .lparen → tId1.kind = .ident x → tDot1.kind = .dot →
        ParsesExpr ts1 C (tRp1 :: ts2) → tRp1.kind = .rparen →
        ParsesAtom ts2 z (tLp2 :: tH :: tT :: tR :: tDot2 :: ts3) →
        tLp2.kind = .lparen → tH.kind = .ident h → tT.kind = .ident t → tR.kind = .ident r → tDot2.kind = .dot →
        ParsesExpr ts3 c (tRp2 :: ts4) → tRp2.kind = .rparen →
        ParsesAtom ts4 xs rem →
        ParsesExpr (tKw :: tLp1 :: tId1 :: tDot1 :: ts1) (.listRec x C z h t r c xs) rem
    | cS1 {tKw : Tok} {ts1 rem : List Tok} {l : SLvl} :
        tKw.kind = .kwCS1 → ParsesLvlAtom ts1 l rem →
        ParsesExpr (tKw :: ts1) (.cS1 l) rem
    | loop {tKw : Tok} {ts1 rem : List Tok} {r : SDim} :
        tKw.kind = .kwLoop → ParsesDim ts1 r rem →
        ParsesExpr (tKw :: ts1) (.loop r) rem
    | s1Rec {tKw tLp1 tId1 tDot1 tRp1 tLp2 tI tDot2 tRp2 : Tok}
        {ts1 ts2 ts3 ts4 rem : List Tok}
        {x i : Name} {C b l scrut : SExpr} :
        tKw.kind = .kwS1Rec → tLp1.kind = .lparen → tId1.kind = .ident x → tDot1.kind = .dot →
        ParsesExpr ts1 C (tRp1 :: ts2) → tRp1.kind = .rparen →
        ParsesAtom ts2 b (tLp2 :: tI :: tDot2 :: ts3) →
        tLp2.kind = .lparen → tI.kind = .ident i → tDot2.kind = .dot →
        ParsesExpr ts3 l (tRp2 :: ts4) → tRp2.kind = .rparen →
        ParsesAtom ts4 scrut rem →
        ParsesExpr (tKw :: tLp1 :: tId1 :: tDot1 :: ts1) (.s1Rec x C b i l scrut) rem
    | susp {tKw : Tok} {ts1 rem : List Tok} {A : SExpr} :
        tKw.kind = .kwSusp → ParsesAtom ts1 A rem →
        ParsesExpr (tKw :: ts1) (.susp A) rem
    | cSusp {tKw : Tok} {ts1 rem : List Tok} {a : SExpr} :
        tKw.kind = .kwCSusp → ParsesAtom ts1 a rem →
        ParsesExpr (tKw :: ts1) (.cSusp a) rem
    | merid {tKw : Tok} {ts1 ts2 rem : List Tok} {a : SExpr} {r : SDim} :
        tKw.kind = .kwMerid → ParsesAtom ts1 a ts2 → ParsesDim ts2 r rem →
        ParsesExpr (tKw :: ts1) (.merid a r) rem
    | suspRec {tKw tLp1 tId1 tDot1 tRp1 tLp2 tA tI tDot2 tRp2 : Tok}
        {ts1 ts2 ts3 ts4 ts5 rem : List Tok}
        {x a i : Name} {C nTerm sTerm m scrut : SExpr} :
        tKw.kind = .kwSuspRec → tLp1.kind = .lparen → tId1.kind = .ident x → tDot1.kind = .dot →
        ParsesExpr ts1 C (tRp1 :: ts2) → tRp1.kind = .rparen →
        ParsesAtom ts2 nTerm ts3 →
        ParsesAtom ts3 sTerm (tLp2 :: tA :: tI :: tDot2 :: ts4) →
        tLp2.kind = .lparen → tA.kind = .ident a → tI.kind = .ident i → tDot2.kind = .dot →
        ParsesExpr ts4 m (tRp2 :: ts5) → tRp2.kind = .rparen →
        ParsesAtom ts5 scrut rem →
        ParsesExpr (tKw :: tLp1 :: tId1 :: tDot1 :: ts1) (.suspRec x C nTerm sTerm a i m scrut) rem
    | coeSusp {tKw tLp tId1 tDot1 tRp : Tok} {ts1 ts2 ts3 ts4 rem : List Tok}
        {i : Name} {A b : SExpr} {r r' : SDim} :
        tKw.kind = .kwCoeSusp → tLp.kind = .lparen → tId1.kind = .ident i → tDot1.kind = .dot →
        ParsesExpr ts1 A (tRp :: ts2) → tRp.kind = .rparen →
        ParsesDim ts2 r ts3 → ParsesDim ts3 r' ts4 →
        ParsesAtom ts4 b rem →
        ParsesExpr (tKw :: tLp :: tId1 :: tDot1 :: ts1) (.coeSusp i A r r' b) rem
    | trunc {tKw : Tok} {ts1 rem : List Tok} {A : SExpr} :
        tKw.kind = .kwTrunc → ParsesAtom ts1 A rem →
        ParsesExpr (tKw :: ts1) (.trunc A) rem
    | cTrunc {tKw : Tok} {ts1 rem : List Tok} {a : SExpr} :
        tKw.kind = .kwCTrunc → ParsesAtom ts1 a rem →
        ParsesExpr (tKw :: ts1) (.cTrunc a) rem
    | inTrunc {tKw : Tok} {ts1 rem : List Tok} {a : SExpr} :
        tKw.kind = .kwInTrunc → ParsesAtom ts1 a rem →
        ParsesExpr (tKw :: ts1) (.inTrunc a) rem
    | squash {tKw : Tok} {ts1 ts2 ts3 rem : List Tok} {x y : SExpr} {r : SDim} :
        tKw.kind = .kwSquash → ParsesAtom ts1 x ts2 → ParsesAtom ts2 y ts3 → ParsesDim ts3 r rem →
        ParsesExpr (tKw :: ts1) (.squash x y r) rem
    | truncRec {tKw tLp1 tId1 tDot1 tRp1 tLp2 tA tDot2 tRp2 : Tok}
        {ts1 ts2 ts3 ts4 rem : List Tok}
        {x a : Name} {C f sq scrut : SExpr} :
        tKw.kind = .kwTruncRec → tLp1.kind = .lparen → tId1.kind = .ident x → tDot1.kind = .dot →
        ParsesExpr ts1 C (tRp1 :: tLp2 :: tA :: tDot2 :: ts2) → tRp1.kind = .rparen →
        tLp2.kind = .lparen → tA.kind = .ident a → tDot2.kind = .dot →
        ParsesExpr ts2 f (tRp2 :: ts3) → tRp2.kind = .rparen →
        ParsesAtom ts3 sq ts4 →
        ParsesAtom ts4 scrut rem →
        ParsesExpr (tKw :: tLp1 :: tId1 :: tDot1 :: ts1) (.truncRec x C a f sq scrut) rem
    | coeTrunc {tKw tLp tId1 tDot1 tRp : Tok} {ts1 ts2 ts3 ts4 rem : List Tok}
        {i : Name} {A b : SExpr} {r r' : SDim} :
        tKw.kind = .kwCoeTrunc → tLp.kind = .lparen → tId1.kind = .ident i → tDot1.kind = .dot →
        ParsesExpr ts1 A (tRp :: ts2) → tRp.kind = .rparen →
        ParsesDim ts2 r ts3 → ParsesDim ts3 r' ts4 →
        ParsesAtom ts4 b rem →
        ParsesExpr (tKw :: tLp :: tId1 :: tDot1 :: ts1) (.coeTrunc i A r r' b) rem
    | id {tKw : Tok} {ts1 ts2 ts3 rem : List Tok} {A a0 a1 : SExpr} :
        tKw.kind = .kwId → ParsesAtom ts1 A ts2 → ParsesAtom ts2 a0 ts3 → ParsesAtom ts3 a1 rem →
        ParsesExpr (tKw :: ts1) (.id A a0 a1) rem
    | cId {tKw : Tok} {ts1 ts2 ts3 rem : List Tok} {a a0 a1 : SExpr} :
        tKw.kind = .kwCId → ParsesAtom ts1 a ts2 → ParsesAtom ts2 a0 ts3 → ParsesAtom ts3 a1 rem →
        ParsesExpr (tKw :: ts1) (.cId a a0 a1) rem
    | idIn {tKw tLb tRb : Tok} {ts1 ts2 rem : List Tok} {φ : SCof} {p : SExpr} :
        tKw.kind = .kwIdIn → tLb.kind = .lbracket →
        ParsesCof ts1 φ (tRb :: ts2) → tRb.kind = .rbracket →
        ParsesAtom ts2 p rem →
        ParsesExpr (tKw :: tLb :: ts1) (.idIn φ p) rem
    | idRec {tKw tLp tY tP tDot tRp : Tok} {ts1 ts2 ts3 ts4 ts5 rem : List Tok}
        {y p : Name} {C A a0 d e : SExpr} :
        tKw.kind = .kwIdRec → tLp.kind = .lparen → tY.kind = .ident y → tP.kind = .ident p →
        tDot.kind = .dot →
        ParsesExpr ts1 C (tRp :: ts2) → tRp.kind = .rparen →
        ParsesAtom ts2 A ts3 → ParsesAtom ts3 a0 ts4 →
        ParsesAtom ts4 d ts5 → ParsesAtom ts5 e rem →
        ParsesExpr (tKw :: tLp :: tY :: tP :: tDot :: ts1) (.idRec y p C A a0 d e) rem
    | coeId {tKw tLp tId1 tDot1 tC1 tC2 tRp : Tok} {ts1 ts2 ts3 ts4 ts5 ts6 rem : List Tok}
        {i : Name} {A a0 a1 b : SExpr} {r r' : SDim} :
        tKw.kind = .kwCoeId → tLp.kind = .lparen → tId1.kind = .ident i → tDot1.kind = .dot →
        ParsesExpr ts1 A (tC1 :: ts2) → tC1.kind = .comma →
        ParsesExpr ts2 a0 (tC2 :: ts3) → tC2.kind = .comma →
        ParsesExpr ts3 a1 (tRp :: ts4) → tRp.kind = .rparen →
        ParsesDim ts4 r ts5 → ParsesDim ts5 r' ts6 →
        ParsesAtom ts6 b rem →
        ParsesExpr (tKw :: tLp :: tId1 :: tDot1 :: ts1) (.coeId i A a0 a1 r r' b) rem
    | quot {tKw tLp tX tY tDot tRp : Tok} {ts1 ts2 rem : List Tok}
        {x y : Name} {A R : SExpr} :
        tKw.kind = .kwQuot →
        ParsesAtom ts1 A (tLp :: tX :: tY :: tDot :: ts2) →
        tLp.kind = .lparen → tX.kind = .ident x → tY.kind = .ident y → tDot.kind = .dot →
        ParsesExpr ts2 R (tRp :: rem) → tRp.kind = .rparen →
        ParsesExpr (tKw :: ts1) (.quot A x y R) rem
    | cQuot {tKw tLp tX tY tDot tRp : Tok} {ts1 ts2 rem : List Tok}
        {x y : Name} {a r : SExpr} :
        tKw.kind = .kwCQuot →
        ParsesAtom ts1 a (tLp :: tX :: tY :: tDot :: ts2) →
        tLp.kind = .lparen → tX.kind = .ident x → tY.kind = .ident y → tDot.kind = .dot →
        ParsesExpr ts2 r (tRp :: rem) → tRp.kind = .rparen →
        ParsesExpr (tKw :: ts1) (.cQuot a x y r) rem
    | quotIn {tKw : Tok} {ts1 rem : List Tok} {a : SExpr} :
        tKw.kind = .kwQuotIn → ParsesAtom ts1 a rem →
        ParsesExpr (tKw :: ts1) (.quotIn a) rem
    | quotEq {tKw : Tok} {ts1 ts2 ts3 ts4 rem : List Tok} {a0 a1 rel : SExpr} {r : SDim} :
        tKw.kind = .kwQuotEq →
        ParsesAtom ts1 a0 ts2 → ParsesAtom ts2 a1 ts3 → ParsesAtom ts3 rel ts4 →
        ParsesDim ts4 r rem →
        ParsesExpr (tKw :: ts1) (.quotEq a0 a1 rel r) rem
    | quotTrunc {tKw : Tok} {ts1 ts2 ts3 ts4 ts5 ts6 rem : List Tok}
        {x y p q : SExpr} {r s : SDim} :
        tKw.kind = .kwQuotTrunc →
        ParsesAtom ts1 x ts2 → ParsesAtom ts2 y ts3 →
        ParsesAtom ts3 p ts4 → ParsesAtom ts4 q ts5 →
        ParsesDim ts5 r ts6 → ParsesDim ts6 s rem →
        ParsesExpr (tKw :: ts1) (.quotTrunc x y p q r s) rem
    | quotRec {tKw tLp1 tId1 tDot1 tRp1 tLp2 tA tDot2 tRp2 : Tok}
        {ts1 ts2 ts3 ts4 ts5 rem : List Tok}
        {x a : Name} {C f eq tr scrut : SExpr} :
        tKw.kind = .kwQuotRec → tLp1.kind = .lparen → tId1.kind = .ident x → tDot1.kind = .dot →
        ParsesExpr ts1 C (tRp1 :: tLp2 :: tA :: tDot2 :: ts2) → tRp1.kind = .rparen →
        tLp2.kind = .lparen → tA.kind = .ident a → tDot2.kind = .dot →
        ParsesExpr ts2 f (tRp2 :: ts3) → tRp2.kind = .rparen →
        ParsesAtom ts3 eq ts4 → ParsesAtom ts4 tr ts5 → ParsesAtom ts5 scrut rem →
        ParsesExpr (tKw :: tLp1 :: tId1 :: tDot1 :: ts1) (.quotRec x C a f eq tr scrut) rem
    | coeQuot {tKw tLp1 tId1 tDot1 tC1 tLp2 tX tY tDot2 tRp2 tRp1 : Tok}
        {ts1 ts2 ts3 ts4 ts5 rem : List Tok}
        {i x y : Name} {A R b : SExpr} {r r' : SDim} :
        tKw.kind = .kwCoeQuot → tLp1.kind = .lparen → tId1.kind = .ident i → tDot1.kind = .dot →
        ParsesExpr ts1 A (tC1 :: tLp2 :: tX :: tY :: tDot2 :: ts2) → tC1.kind = .comma →
        tLp2.kind = .lparen → tX.kind = .ident x → tY.kind = .ident y → tDot2.kind = .dot →
        ParsesExpr ts2 R (tRp2 :: tRp1 :: ts3) → tRp2.kind = .rparen → tRp1.kind = .rparen →
        ParsesDim ts3 r ts4 → ParsesDim ts4 r' ts5 →
        ParsesAtom ts5 b rem →
        ParsesExpr (tKw :: tLp1 :: tId1 :: tDot1 :: ts1) (.coeQuot i A x y R r r' b) rem
    | pushout {tKw : Tok} {ts1 ts2 ts3 ts4 ts5 rem : List Tok} {A B C f g : SExpr} :
        tKw.kind = .kwPushout →
        ParsesAtom ts1 A ts2 → ParsesAtom ts2 B ts3 → ParsesAtom ts3 C ts4 →
        ParsesAtom ts4 f ts5 → ParsesAtom ts5 g rem →
        ParsesExpr (tKw :: ts1) (.pushout A B C f g) rem
    | cPushout {tKw : Tok} {ts1 ts2 ts3 ts4 ts5 rem : List Tok} {a b c f g : SExpr} :
        tKw.kind = .kwCPushout →
        ParsesAtom ts1 a ts2 → ParsesAtom ts2 b ts3 → ParsesAtom ts3 c ts4 →
        ParsesAtom ts4 f ts5 → ParsesAtom ts5 g rem →
        ParsesExpr (tKw :: ts1) (.cPushout a b c f g) rem
    | inlP {tKw : Tok} {ts1 rem : List Tok} {a : SExpr} :
        tKw.kind = .kwInlP → ParsesAtom ts1 a rem →
        ParsesExpr (tKw :: ts1) (.inlP a) rem
    | inrP {tKw : Tok} {ts1 rem : List Tok} {b : SExpr} :
        tKw.kind = .kwInrP → ParsesAtom ts1 b rem →
        ParsesExpr (tKw :: ts1) (.inrP b) rem
    | glueP {tKw : Tok} {ts1 ts2 ts3 ts4 rem : List Tok} {f g c : SExpr} {r : SDim} :
        tKw.kind = .kwGlueP →
        ParsesAtom ts1 f ts2 → ParsesAtom ts2 g ts3 → ParsesAtom ts3 c ts4 →
        ParsesDim ts4 r rem →
        ParsesExpr (tKw :: ts1) (.glueP f g c r) rem
    | pushoutRec {tKw tLp1 tX tDot1 tRp1 tLp2 tA tDot2 tRp2 tLp3 tB tDot3 tRp3
        tLp4 tC tI tDot4 tRp4 : Tok}
        {ts1 ts2 ts3 ts4 ts5 rem : List Tok}
        {x a b c i : Name} {M fl fr fg scrut : SExpr} :
        tKw.kind = .kwPushoutRec → tLp1.kind = .lparen → tX.kind = .ident x → tDot1.kind = .dot →
        ParsesExpr ts1 M (tRp1 :: tLp2 :: tA :: tDot2 :: ts2) → tRp1.kind = .rparen →
        tLp2.kind = .lparen → tA.kind = .ident a → tDot2.kind = .dot →
        ParsesExpr ts2 fl (tRp2 :: tLp3 :: tB :: tDot3 :: ts3) → tRp2.kind = .rparen →
        tLp3.kind = .lparen → tB.kind = .ident b → tDot3.kind = .dot →
        ParsesExpr ts3 fr (tRp3 :: tLp4 :: tC :: tI :: tDot4 :: ts4) → tRp3.kind = .rparen →
        tLp4.kind = .lparen → tC.kind = .ident c → tI.kind = .ident i → tDot4.kind = .dot →
        ParsesExpr ts4 fg (tRp4 :: ts5) → tRp4.kind = .rparen →
        ParsesAtom ts5 scrut rem →
        ParsesExpr (tKw :: tLp1 :: tX :: tDot1 :: ts1)
          (.pushoutRec x M a fl b fr c i fg scrut) rem
    | coePushout {tKw tLp tId1 tDot1 tC1 tC2 tC3 tC4 tRp : Tok}
        {ts1 ts2 ts3 ts4 ts5 ts6 ts7 ts8 rem : List Tok}
        {i : Name} {A B C f g b : SExpr} {r r' : SDim} :
        tKw.kind = .kwCoePushout → tLp.kind = .lparen → tId1.kind = .ident i → tDot1.kind = .dot →
        ParsesExpr ts1 A (tC1 :: ts2) → tC1.kind = .comma →
        ParsesExpr ts2 B (tC2 :: ts3) → tC2.kind = .comma →
        ParsesExpr ts3 C (tC3 :: ts4) → tC3.kind = .comma →
        ParsesExpr ts4 f (tC4 :: ts5) → tC4.kind = .comma →
        ParsesExpr ts5 g (tRp :: ts6) → tRp.kind = .rparen →
        ParsesDim ts6 r ts7 → ParsesDim ts7 r' ts8 →
        ParsesAtom ts8 b rem →
        ParsesExpr (tKw :: tLp :: tId1 :: tDot1 :: ts1) (.coePushout i A B C f g r r' b) rem
    | app {ts rem : List Tok} {e : SExpr} :
        ParsesApp ts e rem → ParsesExpr ts e rem

  /-- Left-associative application and path-application spine `Atom (Atom | "@" Dim)*`. -/
  inductive ParsesApp : List Tok → SExpr → List Tok → Prop where
    | mk {ts ts1 rem : List Tok} {head res : SExpr} :
        ParsesAtom ts head ts1 →
        ParsesAppRest head ts1 res rem →
        ParsesApp ts res rem

  /-- Postfix continuation of an application / path-application spine. -/
  inductive ParsesAppRest : SExpr → List Tok → SExpr → List Tok → Prop where
    | done {e : SExpr} {ts : List Tok} :
        (ts = [] ∨ ∃ t rest, ts = t :: rest ∧ t.kind ≠ .atSign ∧ isAtomStart t.kind = false) →
        ParsesAppRest e ts e ts
    | papp {e res : SExpr} {tAt : Tok} {ts1 ts2 rem : List Tok} {r : SDim} :
        tAt.kind = .atSign →
        ParsesDim ts1 r ts2 →
        ParsesAppRest (.papp e r) ts2 res rem →
        ParsesAppRest e (tAt :: ts1) res rem
    | app {e arg res : SExpr} {ts1 ts2 rem : List Tok} :
        ParsesAtom ts1 arg ts2 →
        ParsesAppRest (.app e arg) ts2 res rem →
        ParsesAppRest e ts1 res rem

  /-- Atomic surface expression. -/
  inductive ParsesAtom : List Tok → SExpr → List Tok → Prop where
    | empty {t : Tok} {rest : List Tok} : t.kind = .kwEmpty → ParsesAtom (t :: rest) .empty rest
    | unit {t : Tok} {rest : List Tok} : t.kind = .kwUnit → ParsesAtom (t :: rest) .unit rest
    | bool {t : Tok} {rest : List Tok} : t.kind = .kwBool → ParsesAtom (t :: rest) .bool rest
    | nat {t : Tok} {rest : List Tok} : t.kind = .kwNat → ParsesAtom (t :: rest) .nat rest
    | tt {t : Tok} {rest : List Tok} : t.kind = .kwTt → ParsesAtom (t :: rest) .tt rest
    | true {t : Tok} {rest : List Tok} : t.kind = .kwTrue → ParsesAtom (t :: rest) .true rest
    | false {t : Tok} {rest : List Tok} : t.kind = .kwFalse → ParsesAtom (t :: rest) .false rest
    | zero {t : Tok} {rest : List Tok} : t.kind = .kwZero → ParsesAtom (t :: rest) .zero rest
    | natLit {t : Tok} {rest : List Tok} {k : Nat} :
        t.kind = .natLit k → ParsesAtom (t :: rest) (.natLit k) rest
    | abort {t : Tok} {rest : List Tok} : t.kind = .kwAbort → ParsesAtom (t :: rest) .abort rest
    | nil {t : Tok} {rest : List Tok} : t.kind = .kwNil → ParsesAtom (t :: rest) .nil rest
    | s1 {t : Tok} {rest : List Tok} : t.kind = .kwS1 → ParsesAtom (t :: rest) .s1 rest
    | base {t : Tok} {rest : List Tok} : t.kind = .kwBase → ParsesAtom (t :: rest) .base rest
    | north {t : Tok} {rest : List Tok} : t.kind = .kwNorth → ParsesAtom (t :: rest) .north rest
    | south {t : Tok} {rest : List Tok} : t.kind = .kwSouth → ParsesAtom (t :: rest) .south rest
    | ident {t0 : Tok} {rest ts1 rem : List Tok} {x0 : Name} {xs : List Name} {ls : List SLvl} :
        t0.kind = .ident x0 →
        ParsesDotNames rest xs ts1 →
        ParsesOptLvlInst ts1 ls rem →
        ParsesAtom (t0 :: rest) (mkQualExpr x0 xs ls) rem
    | paren {tLp tRp : Tok} {ts1 rem : List Tok} {e : SExpr} :
        tLp.kind = .lparen →
        ParsesExpr ts1 e (tRp :: rem) → tRp.kind = .rparen →
        ParsesAtom (tLp :: ts1) e rem
    | pair {tLp tComma tRp : Tok} {ts1 ts2 rem : List Tok} {e1 e2 : SExpr} :
        tLp.kind = .lparen →
        ParsesExpr ts1 e1 (tComma :: ts2) → tComma.kind = .comma →
        ParsesExpr ts2 e2 (tRp :: rem) → tRp.kind = .rparen →
        ParsesAtom (tLp :: ts1) (.pair e1 e2) rem
    | ann {tLp tCol tRp : Tok} {ts1 ts2 rem : List Tok} {e ty : SExpr} :
        tLp.kind = .lparen →
        ParsesExpr ts1 e (tCol :: ts2) → tCol.kind = .colon →
        ParsesExpr ts2 ty (tRp :: rem) → tRp.kind = .rparen →
        ParsesAtom (tLp :: ts1) (.ann e ty) rem
end

/-- Top-level declaration (`def`, `opaque`, `theorem`, `axiom`) with optional `.{u, v}`. -/
inductive ParsesDecl : List Tok → SDecl → List Tok → Prop where
  | defDecl {tKw tId tCol tCe : Tok} {ts0 ts1 ts2 rem : List Tok}
      {x : Name} {us : List Name} {ty body : SExpr} :
      tKw.kind = .kwDef → tId.kind = .ident x →
      ParsesOptLvlParams ts0 us (tCol :: ts1) → tCol.kind = .colon →
      ParsesExpr ts1 ty (tCe :: ts2) → tCe.kind = .colonEq →
      ParsesExpr ts2 body rem →
      ParsesDecl (tKw :: tId :: ts0)
        { span := tKw.span, kind := .defDecl, name := x, levelParams := us, ty := ty, body := some body } rem
  | opaqueDecl {tKw tId tCol tCe : Tok} {ts0 ts1 ts2 rem : List Tok}
      {x : Name} {us : List Name} {ty body : SExpr} :
      tKw.kind = .kwOpaque → tId.kind = .ident x →
      ParsesOptLvlParams ts0 us (tCol :: ts1) → tCol.kind = .colon →
      ParsesExpr ts1 ty (tCe :: ts2) → tCe.kind = .colonEq →
      ParsesExpr ts2 body rem →
      ParsesDecl (tKw :: tId :: ts0)
        { span := tKw.span, kind := .opaqueDecl, name := x, levelParams := us, ty := ty, body := some body } rem
  | theoremDecl {tKw tId tCol tCe : Tok} {ts0 ts1 ts2 rem : List Tok}
      {x : Name} {us : List Name} {ty body : SExpr} :
      tKw.kind = .kwTheorem → tId.kind = .ident x →
      ParsesOptLvlParams ts0 us (tCol :: ts1) → tCol.kind = .colon →
      ParsesExpr ts1 ty (tCe :: ts2) → tCe.kind = .colonEq →
      ParsesExpr ts2 body rem →
      ParsesDecl (tKw :: tId :: ts0)
        { span := tKw.span, kind := .theoremDecl, name := x, levelParams := us, ty := ty, body := some body } rem
  | axiomDecl {tKw tId tCol : Tok} {ts0 ts1 rem : List Tok}
      {x : Name} {us : List Name} {ty : SExpr} :
      tKw.kind = .kwAxiom → tId.kind = .ident x →
      ParsesOptLvlParams ts0 us (tCol :: ts1) → tCol.kind = .colon →
      ParsesExpr ts1 ty rem →
      ParsesDecl (tKw :: tId :: ts0)
        { span := tKw.span, kind := .axiomDecl, name := x, levelParams := us, ty := ty, body := none } rem

/-- Zero or more `import ModName` directives. -/
inductive ParsesImports : List Tok → List (Span × ModName) → List Tok → Prop where
  | nil {ts : List Tok} :
      (ts = [] ∨ ∃ t rest, ts = t :: rest ∧ t.kind ≠ .kwImport) →
      ParsesImports ts [] ts
  | cons {tKw : Tok} {ts1 ts2 rem : List Tok} {m : ModName} {ms : List (Span × ModName)} :
      tKw.kind = .kwImport →
      ParsesModName ts1 m ts2 →
      ParsesImports ts2 ms rem →
      ParsesImports (tKw :: ts1) ((tKw.span, m) :: ms) rem

/-- Zero or more top-level declarations consuming until end-of-file. -/
inductive ParsesDecls : List Tok → List SDecl → List Tok → Prop where
  | nil : ParsesDecls [] [] []
  | cons {ts ts1 rem : List Tok} {d : SDecl} {ds : List SDecl} :
      ParsesDecl ts d ts1 →
      ParsesDecls ts1 ds rem →
      ParsesDecls ts (d :: ds) rem

/-- Complete `V1` module consuming the entire token stream. -/
inductive ParsesModule : List Tok → SModule → List Tok → Prop where
  | mk {tMod : Tok} {ts1 ts2 ts3 rem : List Tok}
      {name : ModName} {imps : List (Span × ModName)} {decls : List SDecl} :
      tMod.kind = .kwModule →
      ParsesModName ts1 name ts2 →
      ParsesImports ts2 imps ts3 →
      ParsesDecls ts3 decls rem →
      ParsesModule (tMod :: ts1) { name := name, imports := imps, decls := decls } rem

/-- Top-level token-stream parsing specification (requires full consumption, `rem = []`). -/
def ParsesTokens (toks : List Tok) (m : SModule) : Prop :=
  ParsesModule toks m []

/-- Character-stream parsing specification. -/
def ParsesCharSource (cs : List Char) (m : SModule) : Prop :=
  ∃ toks, lexChars cs = .ok toks ∧ ParsesTokens toks m

end Feijoa.Frontend

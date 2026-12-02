import Feijoa.Frontend.V2.AST
import Feijoa.Frontend.V2.Lexer
import Feijoa.Frontend.V2.Struct
import Feijoa.Frontend.V2.Section

/-!
# Total `V2` Parser & Acyclic Module Graph Loader (`Feijoa.Frontend.V2.Parser`)

Backwards-compatible, fuel-bounded recursive-descent parser for `V2` `.fj` files
(accepting 100% of existing `V1` `.fj` modules plus `V2` syntax: parameter telescopes,
`A -> B`, `A * B`, `a = b`, `a =[A] b`, contextual `Path A a0 a1`, multi-binders in
`Pi`/`Sigma`/`fun`, optional eliminator motives `_`, `let`, `match ... with ... end`,
`by { ... }` batch tactics, anonymous `_`, named `?h`, and `@f` explicit override).

All functions are strictly total (explicit `fuel : Nat`, zero `partial`).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

def v2TokSpan : List V2Tok → Span
  | t :: _ => t.span
  | [] => ⟨0, 0⟩

def isV2AtomStart : V2TokKind → Bool
  | .v1 k => isAtomStart k || k == .atSign
  | .question => true
  | _ => false

def isIdentName (n : Name) (s : List Char) : Bool := nameEq n s

def parseV2DotNames : Nat → List V2Tok → Except FrontErr (List Name × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | fuel + 1, { kind := .v1 .dot, .. } :: { kind := .v1 (.ident x), .. } :: rest => do
      let (xs, rem) ← parseV2DotNames fuel rest
      .ok (x :: xs, rem)
  | _, ts => .ok ([], ts)

def parseV2ModName (fuel : Nat) : List V2Tok → Except FrontErr (ModName × List V2Tok)
  | { kind := .v1 (.ident x), .. } :: rest => do
      let (xs, rem) ← parseV2DotNames fuel rest
      .ok (x :: xs, rem)
  | ts => .error (.expectedIdent (v2TokSpan ts))

def parseV2Dim : List V2Tok → Except FrontErr (SDim × List V2Tok)
  | { kind := .v1 (.natLit 0), .. } :: rest => .ok (.zero, rest)
  | { kind := .v1 (.natLit 1), .. } :: rest => .ok (.one, rest)
  | { kind := .v1 (.ident x), .. } :: rest => .ok (.var x, rest)
  | ts => .error (.expectedToken (v2TokSpan ts))

def expectV1Tok (k : TokKind) : List V2Tok → Except FrontErr (List V2Tok)
  | t :: rest => if t.kind == .v1 k then .ok rest else .error (.expectedToken t.span)
  | [] => .error (.unexpectedEof ⟨0, 0⟩)

def expectV2Tok (k : V2TokKind) : List V2Tok → Except FrontErr (List V2Tok)
  | t :: rest => if t.kind == k then .ok rest else .error (.expectedToken t.span)
  | [] => .error (.unexpectedEof ⟨0, 0⟩)

def expectV2Ident : List V2Tok → Except FrontErr (Name × List V2Tok)
  | { kind := .v1 (.ident x), .. } :: rest => .ok (x, rest)
  | ts => .error (.expectedIdent (v2TokSpan ts))

def expectV2NatLit : List V2Tok → Except FrontErr (Nat × List V2Tok)
  | { kind := .v1 (.natLit n), .. } :: rest => .ok (n, rest)
  | ts => .error (.expectedNatLit (v2TokSpan ts))

def isV2LvlAtomStart : V2TokKind → Bool
  | .v1 (.natLit _) | .v1 (.ident _) | .v1 .lparen => true
  | _ => false

mutual
  def parseV2LvlAtom : Nat → List V2Tok → Except FrontErr (SLvl × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | _ + 1, { kind := .v1 (.natLit n), .. } :: rest => .ok (.nat n, rest)
    | _ + 1, { kind := .v1 (.ident x), .. } :: rest => .ok (.var x, rest)
    | fuel + 1, { kind := .v1 .lparen, .. } :: rest => do
        let (l, r1) ← parseV2LvlExpr fuel rest
        let r2 ← expectV1Tok .rparen r1
        .ok (l, r2)
    | _, ts => .error (.expectedLevel (v2TokSpan ts))

  def parseV2LvlExpr : Nat → List V2Tok → Except FrontErr (SLvl × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, { kind := .v1 .kwSucc, .. } :: rest => do
        let (l, r1) ← parseV2LvlAtom fuel rest
        .ok (.succ l, r1)
    | fuel + 1, { kind := .v1 (.ident ['m', 'a', 'x']), .. } :: rest =>
        if match rest with | t :: _ => isV2LvlAtomStart t.kind | [] => false then do
          let (a, r1) ← parseV2LvlAtom fuel rest
          let (b, r2) ← parseV2LvlAtom fuel r1
          .ok (.lmax a b, r2)
        else
          .ok (.var ['m', 'a', 'x'], rest)
    | fuel + 1, ts => parseV2LvlAtom fuel ts
end

def parseV2LvlListRest : Nat → List V2Tok → Except FrontErr (List SLvl × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | _ + 1, { kind := .rbrace, .. } :: rest => .ok ([], rest)
  | fuel + 1, { kind := .v1 .comma, .. } :: rest => do
      let (l, r1) ← parseV2LvlExpr fuel rest
      let (more, r2) ← parseV2LvlListRest fuel r1
      .ok (l :: more, r2)
  | _, ts => .error (.expectedToken (v2TokSpan ts))

def parseV2OptLvlInst (fuel : Nat) : List V2Tok → Except FrontErr (Option (List SLvl) × List V2Tok)
  | { kind := .v1 .dotLBrace, .. } :: rest => do
      let (l, r1) ← parseV2LvlExpr fuel rest
      let (more, r2) ← parseV2LvlListRest fuel r1
      .ok (some (l :: more), r2)
  | ts => .ok (none, ts)

def parseV2LvlParamsRest : Nat → List V2Tok → Except FrontErr (List Name × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | _ + 1, { kind := .rbrace, .. } :: rest => .ok ([], rest)
  | fuel + 1, { kind := .v1 .comma, .. } :: rest => do
      let (x, r1) ← expectV2Ident rest
      let (more, r2) ← parseV2LvlParamsRest fuel r1
      .ok (x :: more, r2)
  | _, ts => .error (.expectedToken (v2TokSpan ts))

def parseV2OptLvlParams (fuel : Nat) : List V2Tok → Except FrontErr (List Name × List V2Tok)
  | { kind := .v1 .dotLBrace, .. } :: rest => do
      let (x, r1) ← expectV2Ident rest
      let (more, r2) ← parseV2LvlParamsRest fuel r1
      .ok (x :: more, r2)
  | ts => .ok ([], ts)

/-! ## 1. Cofibration Parser -/

mutual
  def parseV2Cof : Nat → List V2Tok → Except FrontErr (SCof × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, { kind := .v1 .kwForall, .. } :: { kind := .v1 (.ident i), .. } :: { kind := .v1 .dot, .. } :: rest => do
        let (a, rem) ← parseV2Cof fuel rest
        .ok (.all i a, rem)
    | fuel + 1, ts => parseV2CofOr fuel ts

  def parseV2CofOr : Nat → List V2Tok → Except FrontErr (SCof × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts => do
        let (a, rem1) ← parseV2CofAnd fuel ts
        match rem1 with
        | { kind := .v1 .orOp, .. } :: rest => do
            let (b, rem2) ← parseV2CofOr fuel rest
            .ok (.or a b, rem2)
        | _ => .ok (a, rem1)

  def parseV2CofAnd : Nat → List V2Tok → Except FrontErr (SCof × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts => do
        let (a, rem1) ← parseV2CofAtom fuel ts
        match rem1 with
        | { kind := .v1 .andOp, .. } :: rest => do
            let (b, rem2) ← parseV2CofAnd fuel rest
            .ok (.and a b, rem2)
        | _ => .ok (a, rem1)

  def parseV2CofAtom : Nat → List V2Tok → Except FrontErr (SCof × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, { kind := .v1 .lparen, .. } :: rest => do
        let (a, rem1) ← parseV2Cof fuel rest
        let rem2 ← expectV1Tok .rparen rem1
        .ok (a, rem2)
    | _ + 1, ts => do
        let (r, rem1) ← parseV2Dim ts
        let rem2 ← expectV1Tok .eqSign rem1
        let (s, rem3) ← parseV2Dim rem2
        .ok (.eq r s, rem3)
end

/-! ## 2. Expression, Binder, Pattern & Tactic Parsers -/

def parseIdentPlus : Nat → List V2Tok → Except FrontErr (List Name × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | fuel + 1, ts => do
      let (x, rem1) ← expectV2Ident ts
      let rec more : Nat → List V2Tok → List Name × List V2Tok
        | 0, r => ([], r)
        | k + 1, { kind := .v1 (.ident y), .. } :: r =>
            let (ys, r') := more k r
            (y :: ys, r')
        | _, r => ([], r)
      let (xs, rem2) := more fuel rem1
      .ok (x :: xs, rem2)

def parseV2Pat : List V2Tok → Except FrontErr (V2Pat × List V2Tok)
  | { kind := .v1 .kwTrue, .. } :: rest => .ok (.pTrue, rest)
  | { kind := .v1 .kwFalse, .. } :: rest => .ok (.pFalse, rest)
  | { kind := .v1 .kwZero, .. } :: rest => .ok (.pZero, rest)
  | { kind := .v1 .kwSucc, .. } :: rest => do let (k, r) ← expectV2Ident rest; .ok (.pSucc k, r)
  | { kind := .v1 .kwInl, .. } :: rest => do let (a, r) ← expectV2Ident rest; .ok (.pInl a, r)
  | { kind := .v1 .kwInr, .. } :: rest => do let (b, r) ← expectV2Ident rest; .ok (.pInr b, r)
  | { kind := .v1 .kwNil, .. } :: rest => .ok (.pNil, rest)
  | { kind := .v1 .kwCons, .. } :: rest => do
      let (h, r1) ← expectV2Ident rest
      let (t, r2) ← expectV2Ident r1
      .ok (.pCons h t, r2)
  | { kind := .v1 .kwBase, .. } :: rest => .ok (.pBase, rest)
  | { kind := .v1 .kwLoop, .. } :: rest => do let (i, r) ← expectV2Ident rest; .ok (.pLoop i, r)
  | { kind := .v1 .kwNorth, .. } :: rest => .ok (.pNorth, rest)
  | { kind := .v1 .kwSouth, .. } :: rest => .ok (.pSouth, rest)
  | { kind := .v1 .kwMerid, .. } :: rest => do
      let (a, r1) ← expectV2Ident rest
      let (i, r2) ← expectV2Ident r1
      .ok (.pMerid a i, r2)
  | { kind := .v1 .kwInTrunc, .. } :: rest => do let (a, r) ← expectV2Ident rest; .ok (.pInTrunc a, r)
  | { kind := .v1 .kwSquash, .. } :: rest => .ok (.pSquash, rest)
  | ts => .error (.expectedToken (v2TokSpan ts))

mutual
  /-- Top-level `V2` expression (`Arrow`, right-associative `A -> B`). -/
  def parseV2Expr : Nat → List V2Tok → Except FrontErr (V2Expr × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts => do
        let (lhs, rem1) ← parseV2Prod fuel ts
        match rem1 with
        | { kind := .v1 .arrow, .. } :: rest => do
            let (rhs, rem2) ← parseV2Expr fuel rest
            .ok (.arrow lhs rhs, rem2)
        | _ => .ok (lhs, rem1)

  /-- Right-associative non-dependent product `A * B`. -/
  def parseV2Prod : Nat → List V2Tok → Except FrontErr (V2Expr × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts => do
        let (lhs, rem1) ← parseV2PathEq fuel ts
        match rem1 with
        | { kind := .v1 .star, .. } :: rest => do
            let (rhs, rem2) ← parseV2Prod fuel rest
            .ok (.prod lhs rhs, rem2)
        | _ => .ok (lhs, rem1)

  /-- Non-associative path equality `a = b` or explicit-carrier `a =[A] b`. -/
  def parseV2PathEq : Nat → List V2Tok → Except FrontErr (V2Expr × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts => do
        let (lhs, rem1) ← parseV2Core fuel ts
        match rem1 with
        | { kind := .v1 .eqSign, .. } :: { kind := .v1 .lbracket, .. } :: rest => do
            let (A, rem2) ← parseV2Expr fuel rest
            let rem3 ← expectV1Tok .rbracket rem2
            let (rhs, rem4) ← parseV2Core fuel rem3
            .ok (.path A lhs rhs, rem4)
        | { kind := .v1 .eqSign, .. } :: rest => do
            let (rhs, rem2) ← parseV2Core fuel rest
            .ok (.eqPath lhs rhs, rem2)
        | _ => .ok (lhs, rem1)

  /-- Parse one parameter group `(x y : A)` or `{x y : A}`. -/
  def parseV2ParamGroup : Nat → List V2Tok → Except FrontErr (List V2Param × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, { kind := .v1 .lparen, .. } :: rest => do
        let (xs, rem1) ← parseIdentPlus fuel rest
        let rem2 ← expectV1Tok .colon rem1
        let (ty, rem3) ← parseV2Expr fuel rem2
        let rem4 ← expectV1Tok .rparen rem3
        .ok (xs.map (fun x => ⟨.explicit, x, ty⟩), rem4)
    | fuel + 1, { kind := .lbrace, .. } :: rest => do
        let (xs, rem1) ← parseIdentPlus fuel rest
        let rem2 ← expectV1Tok .colon rem1
        let (ty, rem3) ← parseV2Expr fuel rem2
        let rem4 ← expectV2Tok .rbrace rem3
        .ok (xs.map (fun x => ⟨.implicit, x, ty⟩), rem4)
    | _, ts => .error (.expectedToken (v2TokSpan ts))

  /-- Parse zero or more parameter groups (`(x : A)` / `{x : A}`). -/
  def parseV2Params : Nat → List V2Tok → Except FrontErr (List V2Param × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts =>
        match ts with
        | { kind := .v1 .lparen, .. } :: _ | { kind := .lbrace, .. } :: _ => do
            let (ps, rem1) ← parseV2ParamGroup fuel ts
            let (rest, rem2) ← parseV2Params fuel rem1
            .ok (ps ++ rest, rem2)
        | _ => .ok ([], ts)

  /-- Parse one or more lambda parameters: `x`, `(x y : A)`, or `{x y : A}`. -/
  def parseV2LamParams : Nat → List V2Tok → Except FrontErr (List (Name × Option V2Expr) × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts =>
        match ts with
        | { kind := .v1 .lparen, .. } :: _ | { kind := .lbrace, .. } :: _ => do
            let (ps, rem1) ← parseV2ParamGroup fuel ts
            let more ←
              match rem1 with
              | { kind := .v1 .fatArrow, .. } :: _ => .ok ([], rem1)
              | _ => parseV2LamParams fuel rem1
            .ok (ps.map (fun p => (p.name, some p.ty)) ++ more.1, more.2)
        | { kind := .v1 (.ident x), .. } :: rem1 => do
            let more ←
              match rem1 with
              | { kind := .v1 .fatArrow, .. } :: _ => .ok ([], rem1)
              | _ => parseV2LamParams fuel rem1
            .ok ((x, none) :: more.1, more.2)
        | _ => .error (.expectedToken (v2TokSpan ts))

  /-- Parse optional eliminator motive: `_` (`none`) or `(x. Expr)` (`some (x, C)`). -/
  def parseV2OptMotive : Nat → List V2Tok → Except FrontErr (Option (Name × V2Expr) × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | _ + 1, { kind := .v1 (.ident ['_']), .. } :: rest => .ok (none, rest)
    | fuel + 1, ts => do
        let rem1 ← expectV1Tok .lparen ts
        let (x, rem2) ← expectV2Ident rem1
        let rem3 ← expectV1Tok .dot rem2
        let (C, rem4) ← parseV2Expr fuel rem3
        let rem5 ← expectV1Tok .rparen rem4
        .ok (some (x, C), rem5)

  /-- Parse zero or more `| Pat => Expr` match branches up to `end`. -/
  def parseV2Branches : Nat → List V2Tok → Except FrontErr (List (V2Pat × V2Expr) × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, { kind := .v1 .pipe, .. } :: rest => do
        let (pat, rem1) ← parseV2Pat rest
        let rem2 ← expectV1Tok .fatArrow rem1
        let (body, rem3) ← parseV2Expr fuel rem2
        let (more, rem4) ← parseV2Branches fuel rem3
        .ok ((pat, body) :: more, rem4)
    | _ + 1, ts => .ok ([], ts)

  /-- Parse one tactic inside `by { ... }` (tactic verbs are contextual identifiers!). -/
  def parseV2Tactic : Nat → List V2Tok → Except FrontErr (V2Tactic × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, { kind := .v1 (.ident w), span := sp } :: rest =>
        match w with
        | ['i', 'n', 't', 'r', 'o'] =>
            match rest with
            | { kind := .v1 .lt, .. } :: { kind := .v1 (.ident i), .. } :: { kind := .v1 .gt, .. } :: rem =>
                .ok (.introDim i, rem)
            | _ => do
                let (xs, rem) ← parseIdentPlus fuel rest
                .ok (.intro xs, rem)
        | ['e', 'x', 'a', 'c', 't'] => do
            let (e, rem) ← parseV2Expr fuel rest; .ok (.exact e, rem)
        | ['r', 'e', 'f', 'i', 'n', 'e'] => do
            let (e, rem) ← parseV2Expr fuel rest; .ok (.refine e, rem)
        | ['a', 'p', 'p', 'l', 'y'] => do
            let (e, rem) ← parseV2Expr fuel rest; .ok (.apply e, rem)
        | ['r', 'f', 'l'] => .ok (.rfl, rest)
        | ['s', 'y', 'm'] => .ok (.sym, rest)
        | ['t', 'r', 'a', 'n', 's'] => do
            let (e, rem) ← parseV2Expr fuel rest; .ok (.trans e, rem)
        | ['a', 'p'] | ['c', 'o', 'n', 'g'] => do
            let (e, rem) ← parseV2Expr fuel rest; .ok (.ap e, rem)
        | ['c', 'a', 's', 'e', 's'] => do
            let (x, rem) ← expectV2Ident rest; .ok (.cases x, rem)
        | ['i', 'n', 'd', 'u', 'c', 't', 'i', 'o', 'n'] => do
            let (x, rem) ← expectV2Ident rest; .ok (.induction x, rem)
        | ['r', 'e', 'w', 'r', 'i', 't', 'e'] =>
            match rest with
            | { kind := .lArrow, .. } :: rem1 => do
                let (p, rem2) ← parseV2Expr fuel rem1; .ok (.rewrite true p, rem2)
            | _ => do
                let (p, rem2) ← parseV2Expr fuel rest; .ok (.rewrite false p, rem2)
        | _ => .error (.expectedToken sp)
    | _ + 1, { kind := .v1 .kwSplit, .. } :: rest => .ok (.splitGoal, rest)
    | _, ts => .error (.expectedToken (v2TokSpan ts))

  /-- Parse `;`-separated tactic list inside `{ ... }`. -/
  def parseV2Tactics : Nat → List V2Tok → Except FrontErr (List V2Tactic × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | _ + 1, { kind := .rbrace, .. } :: rest => .ok ([], rest)
    | fuel + 1, ts => do
        let (tac, rem1) ← parseV2Tactic fuel ts
        match rem1 with
        | { kind := .semicolon, .. } :: rest => do
            let (more, rem2) ← parseV2Tactics fuel rest
            .ok (tac :: more, rem2)
        | { kind := .rbrace, .. } :: rest => .ok ([tac], rest)
        | _ => .error (.expectedToken (v2TokSpan rem1))

  /-- Core `V1` + `V2` prefix expressions and applications. -/
  def parseV2Core : Nat → List V2Tok → Except FrontErr (V2Expr × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts =>
        match ts with
        | { kind := .v1 .kwSum, .. } :: rest => do
            let (A, r1) ← parseV2Atom fuel rest; let (B, r2) ← parseV2Atom fuel r1
            .ok (.binOp .sum A B, r2)
        | { kind := .v1 .kwPi, .. } :: rest => do
            let (ps, r1) ← parseV2Params fuel rest
            if ps.isEmpty then .error (.expectedToken (v2TokSpan r1))
            else do
              let r2 ← expectV1Tok .arrow r1
              let (B, r3) ← parseV2Expr fuel r2
              .ok (ps.foldr (fun p acc => .pi p.mode p.name p.ty acc) B, r3)
        | { kind := .v1 .kwSigma, .. } :: rest => do
            let (ps, r1) ← parseV2Params fuel rest
            if ps.isEmpty then .error (.expectedToken (v2TokSpan r1))
            else do
              let r2 ← expectV1Tok .star r1
              let (B, r3) ← parseV2Expr fuel r2
              .ok (ps.foldr (fun p acc => .sigma p.name p.ty acc) B, r3)
        | { kind := .v1 .kwPathP, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest
            let (i, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .dot r2
            let (A, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .rparen r4
            let (a0, r6) ← parseV2Atom fuel r5
            let (a1, r7) ← parseV2Atom fuel r6
            .ok (.pathP i A a0 a1, r7)
        | { kind := .v1 (.ident ['P', 'a', 't', 'h']), .. } :: rest =>
            if match rest with | t :: _ => isV2AtomStart t.kind | [] => false then do
              let (A, r1) ← parseV2Atom fuel rest
              let (a0, r2) ← parseV2Atom fuel r1
              let (a1, r3) ← parseV2Atom fuel r2
              .ok (.path A a0 a1, r3)
            else parseV2App fuel ts
        | { kind := .v1 .kwU, .. } :: rest => do let (l, r) ← parseV2LvlAtom fuel rest; .ok (.leaf (.u l), r)
        | { kind := .v1 .kwEl, .. } :: rest => do let (a, r) ← parseV2Atom fuel rest; .ok (.unOp .el a, r)
        | { kind := .v1 .kwLift, .. } :: rest => do let (a, r) ← parseV2Atom fuel rest; .ok (.unOp .lift a, r)
        | { kind := .v1 .kwCEmpty, .. } :: rest => do let (l, r) ← parseV2LvlAtom fuel rest; .ok (.leaf (.cEmpty l), r)
        | { kind := .v1 .kwCUnit, .. } :: rest => do let (l, r) ← parseV2LvlAtom fuel rest; .ok (.leaf (.cUnit l), r)
        | { kind := .v1 .kwCBool, .. } :: rest => do let (l, r) ← parseV2LvlAtom fuel rest; .ok (.leaf (.cBool l), r)
        | { kind := .v1 .kwCNat, .. } :: rest => do let (l, r) ← parseV2LvlAtom fuel rest; .ok (.leaf (.cNat l), r)
        | { kind := .v1 .kwCS1, .. } :: rest => do let (l, r) ← parseV2LvlAtom fuel rest; .ok (.leaf (.cS1 l), r)
        | { kind := .v1 .kwCU, .. } :: rest => do
            let (l, r1) ← parseV2LvlAtom fuel rest; let (j, r2) ← parseV2LvlAtom fuel r1
            .ok (.leaf (.cU l j), r2)
        | { kind := .v1 .kwCSum, .. } :: rest => do
            let (a, r1) ← parseV2Atom fuel rest; let (b, r2) ← parseV2Atom fuel r1
            .ok (.binOp .cSum a b, r2)
        | { kind := .v1 .kwList, .. } :: rest => do let (A, r) ← parseV2Atom fuel rest; .ok (.unOp .list A, r)
        | { kind := .v1 .kwCList, .. } :: rest => do let (a, r) ← parseV2Atom fuel rest; .ok (.unOp .cList a, r)
        | { kind := .v1 .kwSusp, .. } :: rest => do let (A, r) ← parseV2Atom fuel rest; .ok (.unOp .susp A, r)
        | { kind := .v1 .kwCSusp, .. } :: rest => do let (a, r) ← parseV2Atom fuel rest; .ok (.unOp .cSusp a, r)
        | { kind := .v1 .kwTrunc, .. } :: rest => do let (A, r) ← parseV2Atom fuel rest; .ok (.unOp .trunc A, r)
        | { kind := .v1 .kwCTrunc, .. } :: rest => do let (a, r) ← parseV2Atom fuel rest; .ok (.unOp .cTrunc a, r)
        | { kind := .v1 .kwId, .. } :: rest => do
            let (A, r1) ← parseV2Atom fuel rest; let (a0, r2) ← parseV2Atom fuel r1
            let (a1, r3) ← parseV2Atom fuel r2
            .ok (.id A a0 a1, r3)
        | { kind := .v1 .kwCId, .. } :: rest => do
            let (a, r1) ← parseV2Atom fuel rest; let (a0, r2) ← parseV2Atom fuel r1
            let (a1, r3) ← parseV2Atom fuel r2
            .ok (.cId a a0 a1, r3)
        | { kind := .v1 .kwIdIn, .. } :: rest => do
            let r1 ← expectV1Tok .lbracket rest; let (φ, r2) ← parseV2Cof fuel r1
            let r3 ← expectV1Tok .rbracket r2; let (p, r4) ← parseV2Atom fuel r3
            .ok (.unOp (.idIn φ) p, r4)
        | { kind := .v1 .kwQuot, .. } :: rest => do
            let (A, r1) ← parseV2Atom fuel rest
            let r2 ← expectV1Tok .lparen r1; let (x, r3) ← expectV2Ident r2
            let (y, r4) ← expectV2Ident r3; let r5 ← expectV1Tok .dot r4
            let (R, r6) ← parseV2Expr fuel r5; let r7 ← expectV1Tok .rparen r6
            .ok (.quot A x y R, r7)
        | { kind := .v1 .kwCQuot, .. } :: rest => do
            let (a, r1) ← parseV2Atom fuel rest
            let r2 ← expectV1Tok .lparen r1; let (x, r3) ← expectV2Ident r2
            let (y, r4) ← expectV2Ident r3; let r5 ← expectV1Tok .dot r4
            let (r, r6) ← parseV2Expr fuel r5; let r7 ← expectV1Tok .rparen r6
            .ok (.cQuot a x y r, r7)
        | { kind := .v1 .kwQuotIn, .. } :: rest => do
            let (a, r) ← parseV2Atom fuel rest
            .ok (.unOp .quotIn a, r)
        | { kind := .v1 .kwQuotEq, .. } :: rest => do
            let (a0, r1) ← parseV2Atom fuel rest; let (a1, r2) ← parseV2Atom fuel r1
            let (rel, r3) ← parseV2Atom fuel r2; let (d, r4) ← parseV2Dim r3
            .ok (.quotEq a0 a1 rel d, r4)
        | { kind := .v1 .kwQuotTrunc, .. } :: rest => do
            let (x, r1) ← parseV2Atom fuel rest; let (y, r2) ← parseV2Atom fuel r1
            let (p, r3) ← parseV2Atom fuel r2; let (q, r4) ← parseV2Atom fuel r3
            let (dr, r5) ← parseV2Dim r4; let (ds, r6) ← parseV2Dim r5
            .ok (.quotTrunc x y p q dr ds, r6)
        | { kind := .v1 .kwPushout, .. } :: rest => do
            let (A, r1) ← parseV2Atom fuel rest; let (B, r2) ← parseV2Atom fuel r1
            let (C, r3) ← parseV2Atom fuel r2; let (f, r4) ← parseV2Atom fuel r3
            let (g, r5) ← parseV2Atom fuel r4
            .ok (.pushout A B C f g, r5)
        | { kind := .v1 .kwCPushout, .. } :: rest => do
            let (a, r1) ← parseV2Atom fuel rest; let (b, r2) ← parseV2Atom fuel r1
            let (c, r3) ← parseV2Atom fuel r2; let (f, r4) ← parseV2Atom fuel r3
            let (g, r5) ← parseV2Atom fuel r4
            .ok (.cPushout a b c f g, r5)
        | { kind := .v1 .kwInlP, .. } :: rest => do
            let (a, r) ← parseV2Atom fuel rest
            .ok (.unOp .inlP a, r)
        | { kind := .v1 .kwInrP, .. } :: rest => do
            let (b, r) ← parseV2Atom fuel rest
            .ok (.unOp .inrP b, r)
        | { kind := .v1 .kwGlueP, .. } :: rest => do
            let (a1, r1) ← parseV2Atom fuel rest
            let twoArg : Except FrontErr (V2Expr × List V2Tok) := do
              let (d, r2) ← parseV2Dim r1
              .ok (.glueP none none a1 d, r2)
            match r1 with
            | t1 :: _ =>
                if isV2AtomStart t1.kind then
                  match parseV2Atom fuel r1 with
                  | .ok (a2, r2) =>
                      match r2 with
                      | t2 :: _ =>
                          if isV2AtomStart t2.kind then do
                            let (a3, r3) ← parseV2Atom fuel r2
                            let (d, r4) ← parseV2Dim r3
                            .ok (.glueP (some a1) (some a2) a3 d, r4)
                          else twoArg
                      | [] => twoArg
                  | .error _ => twoArg
                else twoArg
            | [] => twoArg
        | { kind := .v1 .kwCPi, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (x, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .colon r2; let (a, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .rparen r4; let r6 ← expectV1Tok .arrow r5
            let (b, r7) ← parseV2Expr fuel r6
            .ok (.cPi x a b, r7)
        | { kind := .v1 .kwCSigma, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (x, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .colon r2; let (a, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .rparen r4; let r6 ← expectV1Tok .star r5
            let (b, r7) ← parseV2Expr fuel r6
            .ok (.cSigma x a b, r7)
        | { kind := .v1 .kwCPathP, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (i, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .dot r2; let (a, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .rparen r4
            let (a0, r6) ← parseV2Atom fuel r5; let (a1, r7) ← parseV2Atom fuel r6
            .ok (.cPathP i a a0 a1, r7)
        | { kind := .v1 .kwGlue, .. } :: rest => do
            let r1 ← expectV1Tok .lbracket rest; let (φ, r2) ← parseV2Cof fuel r1
            let r3 ← expectV1Tok .arrow r2; let r4 ← expectV1Tok .lparen r3
            let (T, r5) ← parseV2Expr fuel r4; let r6 ← expectV1Tok .comma r5
            let (e, r7) ← parseV2Expr fuel r6; let r8 ← expectV1Tok .rparen r7
            let r9 ← expectV1Tok .rbracket r8; let (B, r10) ← parseV2Atom fuel r9
            .ok (.glue φ T e B, r10)
        | { kind := .v1 .kwCGlue, .. } :: rest => do
            let r1 ← expectV1Tok .lbracket rest; let (φ, r2) ← parseV2Cof fuel r1
            let r3 ← expectV1Tok .arrow r2; let r4 ← expectV1Tok .lparen r3
            let (t, r5) ← parseV2Expr fuel r4; let r6 ← expectV1Tok .comma r5
            let (e, r7) ← parseV2Expr fuel r6; let r8 ← expectV1Tok .rparen r7
            let r9 ← expectV1Tok .rbracket r8; let (b, r10) ← parseV2Atom fuel r9
            .ok (.cGlue φ t e b, r10)
        | { kind := .v1 .kwGlueTm, .. } :: rest => do
            let r1 ← expectV1Tok .lbracket rest; let (φ, r2) ← parseV2Cof fuel r1
            let r3 ← expectV1Tok .arrow r2; let r4 ← expectV1Tok .lparen r3
            let (T, r5) ← parseV2Expr fuel r4; let r6 ← expectV1Tok .comma r5
            let (e, r7) ← parseV2Expr fuel r6; let r8 ← expectV1Tok .comma r7
            let (t, r9) ← parseV2Expr fuel r8; let r10 ← expectV1Tok .rparen r9
            let r11 ← expectV1Tok .rbracket r10
            let (B, r12) ← parseV2Atom fuel r11; let (a, r13) ← parseV2Atom fuel r12
            .ok (.glueTm φ T e t B a, r13)
        | { kind := .v1 .kwUnglue, .. } :: rest => do
            let r1 ← expectV1Tok .lbracket rest; let (φ, r2) ← parseV2Cof fuel r1
            let r3 ← expectV1Tok .arrow r2; let (e, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .rbracket r4
            let (B, r6) ← parseV2Atom fuel r5; let (g, r7) ← parseV2Atom fuel r6
            .ok (.unglue φ e B g, r7)
        | { kind := .v1 .kwFun, .. } :: rest => do
            let (ps, r1) ← parseV2LamParams fuel rest
            let r2 ← expectV1Tok .fatArrow r1
            let (body, r3) ← parseV2Expr fuel r2
            .ok (ps.foldr (fun (x, ty?) acc => .lam x ty? acc) body, r3)
        | { kind := .v1 .lt, .. } :: rest => do
            let (i, r1) ← expectV2Ident rest; let r2 ← expectV1Tok .gt r1
            let (body, r3) ← parseV2Expr fuel r2
            .ok (.plam i body, r3)
        | { kind := .v1 .kwFst, .. } :: rest => do
            let (p, r) ← parseV2Atom fuel rest
            parseV2AppTail fuel (.unOp .fst p) r
        | { kind := .v1 .kwSnd, .. } :: rest => do
            let (p, r) ← parseV2Atom fuel rest
            parseV2AppTail fuel (.unOp .snd p) r
        | { kind := .v1 .kwSucc, .. } :: rest => do let (t, r) ← parseV2Atom fuel rest; .ok (.unOp .succ t, r)
        | { kind := .v1 .kwInl, .. } :: rest => do let (t, r) ← parseV2Atom fuel rest; .ok (.unOp .inl t, r)
        | { kind := .v1 .kwInr, .. } :: rest => do let (t, r) ← parseV2Atom fuel rest; .ok (.unOp .inr t, r)
        | { kind := .v1 .kwCons, .. } :: rest => do
            let (h, r1) ← parseV2Atom fuel rest; let (t, r2) ← parseV2Atom fuel r1
            .ok (.binOp .cons h t, r2)
        | { kind := .v1 .kwLoop, .. } :: rest => do let (d, r) ← parseV2Dim rest; .ok (.leaf (.loop d), r)
        | { kind := .v1 .kwMerid, .. } :: rest => do
            let (a, r1) ← parseV2Atom fuel rest; let (d, r2) ← parseV2Dim r1
            .ok (.unOp (.merid d) a, r2)
        | { kind := .v1 .kwInTrunc, .. } :: rest => do
            let (a, r) ← parseV2Atom fuel rest
            .ok (.unOp .inTrunc a, r)
        | { kind := .v1 .kwSquash, .. } :: rest => do
            let (x, r1) ← parseV2Atom fuel rest
            let (y, r2) ← parseV2Atom fuel r1
            let (d, r3) ← parseV2Dim r2
            .ok (.binOp (.squash d) x y, r3)
        | { kind := .v1 .kwEmptyRec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest; let (t, r2) ← parseV2Atom fuel r1
            .ok (.emptyRec m? t, r2)
        | { kind := .v1 .kwBoolRec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest
            let (t, r2) ← parseV2Atom fuel r1; let (u0, r3) ← parseV2Atom fuel r2
            let (u1, r4) ← parseV2Atom fuel r3
            .ok (.boolRec m? t u0 u1, r4)
        | { kind := .v1 .kwNatRec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest
            let (z, r2) ← parseV2Atom fuel r1
            let r3 ← expectV1Tok .lparen r2; let (k, r4) ← expectV2Ident r3
            let (r, r5) ← expectV2Ident r4; let r6 ← expectV1Tok .dot r5
            let (s, r7) ← parseV2Expr fuel r6; let r8 ← expectV1Tok .rparen r7
            let (t, r9) ← parseV2Atom fuel r8
            .ok (.natRec m? z k r s t, r9)
        | { kind := .v1 .kwSumRec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest
            let r2 ← expectV1Tok .lparen r1; let (a, r3) ← expectV2Ident r2
            let r4 ← expectV1Tok .dot r3; let (u, r5) ← parseV2Expr fuel r4
            let r6 ← expectV1Tok .rparen r5
            let r7 ← expectV1Tok .lparen r6; let (b, r8) ← expectV2Ident r7
            let r9 ← expectV1Tok .dot r8; let (v, r10) ← parseV2Expr fuel r9
            let r11 ← expectV1Tok .rparen r10; let (t, r12) ← parseV2Atom fuel r11
            .ok (.sumRec m? a u b v t, r12)
        | { kind := .v1 .kwListRec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest
            let (z, r2) ← parseV2Atom fuel r1
            let r3 ← expectV1Tok .lparen r2; let (h, r4) ← expectV2Ident r3
            let (t, r5) ← expectV2Ident r4; let (r, r6) ← expectV2Ident r5
            let r7 ← expectV1Tok .dot r6; let (c, r8) ← parseV2Expr fuel r7
            let r9 ← expectV1Tok .rparen r8; let (xs, r10) ← parseV2Atom fuel r9
            .ok (.listRec m? z h t r c xs, r10)
        | { kind := .v1 .kwS1Rec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest
            let (b, r2) ← parseV2Atom fuel r1
            let r3 ← expectV1Tok .lparen r2; let (i, r4) ← expectV2Ident r3
            let r5 ← expectV1Tok .dot r4; let (l, r6) ← parseV2Expr fuel r5
            let r7 ← expectV1Tok .rparen r6; let (sc, r8) ← parseV2Atom fuel r7
            .ok (.s1Rec m? b i l sc, r8)
        | { kind := .v1 .kwSuspRec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest
            let (nT, r2) ← parseV2Atom fuel r1
            let (sT, r3) ← parseV2Atom fuel r2
            let r4 ← expectV1Tok .lparen r3; let (a, r5) ← expectV2Ident r4
            let (i, r6) ← expectV2Ident r5; let r7 ← expectV1Tok .dot r6
            let (m, r8) ← parseV2Expr fuel r7
            let r9 ← expectV1Tok .rparen r8; let (sc, r10) ← parseV2Atom fuel r9
            .ok (.suspRec m? nT sT a i m sc, r10)
        | { kind := .v1 .kwTruncRec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest
            let r2 ← expectV1Tok .lparen r1; let (a, r3) ← expectV2Ident r2
            let r4 ← expectV1Tok .dot r3; let (f, r5) ← parseV2Expr fuel r4
            let r6 ← expectV1Tok .rparen r5
            let (sq, r7) ← parseV2Atom fuel r6
            let (sc, r8) ← parseV2Atom fuel r7
            .ok (.truncRec m? a f sq sc, r8)
        | { kind := .v1 .kwIdRec, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (y, r2) ← expectV2Ident r1
            let (p, r3) ← expectV2Ident r2; let r4 ← expectV1Tok .dot r3
            let (C, r5) ← parseV2Expr fuel r4; let r6 ← expectV1Tok .rparen r5
            let (A, r7) ← parseV2Atom fuel r6; let (a0, r8) ← parseV2Atom fuel r7
            let (d, r9) ← parseV2Atom fuel r8; let (e, r10) ← parseV2Atom fuel r9
            .ok (.idRec y p C A a0 d e, r10)
        | { kind := .v1 .kwQuotRec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest
            let r2 ← expectV1Tok .lparen r1; let (a, r3) ← expectV2Ident r2
            let r4 ← expectV1Tok .dot r3; let (f, r5) ← parseV2Expr fuel r4
            let r6 ← expectV1Tok .rparen r5
            let (eq, r7) ← parseV2Atom fuel r6
            let (tr, r8) ← parseV2Atom fuel r7
            let (sc, r9) ← parseV2Atom fuel r8
            .ok (.quotRec m? a f eq tr sc, r9)
        | { kind := .v1 .kwPushoutRec, .. } :: rest => do
            let (m?, r1) ← parseV2OptMotive fuel rest
            let r2 ← expectV1Tok .lparen r1; let (a, r3) ← expectV2Ident r2
            let r4 ← expectV1Tok .dot r3; let (fl, r5) ← parseV2Expr fuel r4
            let r6 ← expectV1Tok .rparen r5
            let r7 ← expectV1Tok .lparen r6; let (b, r8) ← expectV2Ident r7
            let r9 ← expectV1Tok .dot r8; let (fr, r10) ← parseV2Expr fuel r9
            let r11 ← expectV1Tok .rparen r10
            let r12 ← expectV1Tok .lparen r11; let (c, r13) ← expectV2Ident r12
            let (i, r14) ← expectV2Ident r13; let r15 ← expectV1Tok .dot r14
            let (fg, r16) ← parseV2Expr fuel r15; let r17 ← expectV1Tok .rparen r16
            let (sc, r18) ← parseV2Atom fuel r17
            .ok (.pushoutRec m? a fl b fr c i fg sc, r18)
        | { kind := .v1 .kwSplit, .. } :: rest => do
            let r1 ← expectV1Tok .lbracket rest; let (φ, r2) ← parseV2Cof fuel r1
            let r3 ← expectV1Tok .arrow r2; let (t, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .pipe r4; let (ψ, r6) ← parseV2Cof fuel r5
            let r7 ← expectV1Tok .arrow r6; let (u, r8) ← parseV2Expr fuel r7
            let r9 ← expectV1Tok .rbracket r8
            .ok (.split φ t ψ u, r9)
        | { kind := .v1 .kwCom, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (i, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .dot r2; let (A, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .rparen r4
            let (r, r6) ← parseV2Dim r5; let (r', r7) ← parseV2Dim r6
            let r8 ← expectV1Tok .lbracket r7; let (φ, r9) ← parseV2Cof fuel r8
            let r10 ← expectV1Tok .arrow r9; let (j, r11) ← expectV2Ident r10
            let r12 ← expectV1Tok .dot r11; let (t, r13) ← parseV2Expr fuel r12
            let r14 ← expectV1Tok .rbracket r13; let (b, r15) ← parseV2Atom fuel r14
            .ok (.com i A r r' φ j t b, r15)
        | { kind := .v1 .kwFhcom, .. } :: rest => do
            let (A, r1) ← parseV2Atom fuel rest
            let (r, r2) ← parseV2Dim r1; let (r', r3) ← parseV2Dim r2
            let r4 ← expectV1Tok .lbracket r3; let (φ, r5) ← parseV2Cof fuel r4
            let r6 ← expectV1Tok .arrow r5; let (j, r7) ← expectV2Ident r6
            let r8 ← expectV1Tok .dot r7; let (t, r9) ← parseV2Expr fuel r8
            let r10 ← expectV1Tok .rbracket r9; let (b, r11) ← parseV2Atom fuel r10
            .ok (.fhcom A r r' φ j t b, r11)
        | { kind := .v1 .kwCoe, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (i, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .dot r2; let (A, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .rparen r4
            let (r, r6) ← parseV2Dim r5; let (r', r7) ← parseV2Dim r6
            let (b, r8) ← parseV2Atom fuel r7
            .ok (.coe i A r r' b, r8)
        | { kind := .v1 .kwCoeSusp, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (i, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .dot r2; let (A, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .rparen r4
            let (r, r6) ← parseV2Dim r5; let (r', r7) ← parseV2Dim r6
            let (b, r8) ← parseV2Atom fuel r7
            .ok (.coeSusp i A r r' b, r8)
        | { kind := .v1 .kwCoeTrunc, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (i, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .dot r2; let (A, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .rparen r4
            let (r, r6) ← parseV2Dim r5; let (r', r7) ← parseV2Dim r6
            let (b, r8) ← parseV2Atom fuel r7
            .ok (.coeTrunc i A r r' b, r8)
        | { kind := .v1 .kwCoeId, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (i, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .dot r2; let (A, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .comma r4; let (a0, r6) ← parseV2Expr fuel r5
            let r7 ← expectV1Tok .comma r6; let (a1, r8) ← parseV2Expr fuel r7
            let r9 ← expectV1Tok .rparen r8
            let (r, r10) ← parseV2Dim r9; let (r', r11) ← parseV2Dim r10
            let (b, r12) ← parseV2Atom fuel r11
            .ok (.coeId i A a0 a1 r r' b, r12)
        | { kind := .v1 .kwCoeQuot, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (i, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .dot r2; let (A, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .comma r4
            let r6 ← expectV1Tok .lparen r5; let (x, r7) ← expectV2Ident r6
            let (y, r8) ← expectV2Ident r7; let r9 ← expectV1Tok .dot r8
            let (R, r10) ← parseV2Expr fuel r9; let r11 ← expectV1Tok .rparen r10
            let r12 ← expectV1Tok .rparen r11
            let (r, r13) ← parseV2Dim r12; let (r', r14) ← parseV2Dim r13
            let (b, r15) ← parseV2Atom fuel r14
            .ok (.coeQuot i A x y R r r' b, r15)
        | { kind := .v1 .kwCoePushout, .. } :: rest => do
            let r1 ← expectV1Tok .lparen rest; let (i, r2) ← expectV2Ident r1
            let r3 ← expectV1Tok .dot r2; let (A, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .comma r4; let (B, r6) ← parseV2Expr fuel r5
            let r7 ← expectV1Tok .comma r6; let (C, r8) ← parseV2Expr fuel r7
            let r9 ← expectV1Tok .comma r8; let (f, r10) ← parseV2Expr fuel r9
            let r11 ← expectV1Tok .comma r10; let (g, r12) ← parseV2Expr fuel r11
            let r13 ← expectV1Tok .rparen r12
            let (r, r14) ← parseV2Dim r13; let (r', r15) ← parseV2Dim r14
            let (b, r16) ← parseV2Atom fuel r15
            .ok (.coePushout i A B C f g r r' b, r16)
        | { kind := .v1 .kwHcom, .. } :: rest => do
            let (A, r1) ← parseV2Atom fuel rest
            let (r, r2) ← parseV2Dim r1; let (r', r3) ← parseV2Dim r2
            let r4 ← expectV1Tok .lbracket r3; let (φ, r5) ← parseV2Cof fuel r4
            let r6 ← expectV1Tok .arrow r5; let (j, r7) ← expectV2Ident r6
            let r8 ← expectV1Tok .dot r7; let (t, r9) ← parseV2Expr fuel r8
            let r10 ← expectV1Tok .rbracket r9; let (b, r11) ← parseV2Atom fuel r10
            .ok (.hcom A r r' φ j t b, r11)
        | { kind := .kwLet, .. } :: rest => do
            let (x, r1) ← expectV2Ident rest
            let (ty?, r2) ←
              match r1 with
              | { kind := .v1 .colon, .. } :: r1' => do
                  let (A, r1'') ← parseV2Expr fuel r1'; .ok (some A, r1'')
              | _ => .ok (none, r1)
            let r3 ← expectV1Tok .colonEq r2
            let (eVal, r4) ← parseV2Expr fuel r3
            let r5 ← expectV2Tok .kwIn r4
            let (body, r6) ← parseV2Expr fuel r5
            .ok (.letIn x ty? eVal body, r6)
        | { kind := .kwMatch, .. } :: rest => do
            let (sc, r1) ← parseV2Expr fuel rest
            let (m?, r2) ←
              match r1 with
              | { kind := .kwReturn, .. } :: r1' => parseV2OptMotive fuel r1'
              | _ => .ok (none, r1)
            let r3 ← expectV2Tok .kwWith r2
            let (brs, r4) ← parseV2Branches fuel r3
            let r5 ← expectV2Tok .kwEnd r4
            .ok (.matchExpr sc m? brs, r5)
        | { kind := .kwBy, .. } :: rest => do
            let r1 ← expectV2Tok .lbrace rest
            let (tacs, r2) ← parseV2Tactics fuel r1
            .ok (.byTactics tacs, r2)
        | _ => parseV2App fuel ts

  /-- Left-associative application & postfix path application `f u @ r`. -/
  def parseV2App : Nat → List V2Tok → Except FrontErr (V2Expr × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts => do
        let (hd, rem1) ← parseV2Atom fuel ts
        parseV2AppTail fuel hd rem1

  def parseV2AppTail : Nat → V2Expr → List V2Tok → Except FrontErr (V2Expr × List V2Tok)
    | 0, _, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, acc, ts =>
        match ts with
        | { kind := .v1 .atSign, .. } :: rest => do
            let (r, rem1) ← parseV2Dim rest
            parseV2AppTail fuel (.unOp (.papp r) acc) rem1
        | t :: _ =>
            if isV2AtomStart t.kind then do
              let (arg, rem1) ← parseV2Atom fuel ts
              parseV2AppTail fuel (.app acc arg) rem1
            else .ok (acc, ts)
        | [] => .ok (acc, [])

  /-- Postfix `.field` projection chain on any parsed atom (`M10.3`). -/
  def parseV2ProjTail : Nat → V2Expr → List V2Tok → Except FrontErr (V2Expr × List V2Tok)
    | 0, _, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, acc, { kind := .v1 .dot, .. } :: { kind := .v1 (.ident f), .. } :: rest =>
        parseV2ProjTail fuel (.proj acc f) rest
    | _ + 1, acc, ts => .ok (acc, ts)

  /-- Atomic `V1` + `V2` expression (with postfix `.field` projections). -/
  def parseV2Atom : Nat → List V2Tok → Except FrontErr (V2Expr × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts => do
        let (base, rem) ←
          match ts with
          | { kind := .v1 .kwEmpty, .. } :: rest => .ok (.leaf .empty, rest)
          | { kind := .v1 .kwUnit, .. } :: rest => .ok (.leaf .unit, rest)
          | { kind := .v1 .kwBool, .. } :: rest => .ok (.leaf .bool, rest)
          | { kind := .v1 .kwNat, .. } :: rest => .ok (.leaf .nat, rest)
          | { kind := .v1 .kwS1, .. } :: rest => .ok (.leaf .s1, rest)
          | { kind := .v1 .kwTt, .. } :: rest => .ok (.leaf .tt, rest)
          | { kind := .v1 .kwTrue, .. } :: rest => .ok (.leaf .true, rest)
          | { kind := .v1 .kwFalse, .. } :: rest => .ok (.leaf .false, rest)
          | { kind := .v1 .kwZero, .. } :: rest => .ok (.leaf .zero, rest)
          | { kind := .v1 (.natLit k), .. } :: rest => .ok (.leaf (.natLit k), rest)
          | { kind := .v1 .kwAbort, .. } :: rest => .ok (.leaf .abort, rest)
          | { kind := .v1 .kwNil, .. } :: rest => .ok (.leaf .nil, rest)
          | { kind := .v1 .kwBase, .. } :: rest => .ok (.leaf .base, rest)
          | { kind := .v1 .kwNorth, .. } :: rest => .ok (.leaf .north, rest)
          | { kind := .v1 .kwSouth, .. } :: rest => .ok (.leaf .south, rest)
          | { kind := .v1 (.ident ['_']), .. } :: rest => .ok (.hole none, rest)
          | { kind := .question, .. } :: rest => do
              let (h, r) ← expectV2Ident rest; .ok (.hole (some h), r)
          | { kind := .v1 .atSign, .. } :: rest => do
              let (segs, r1) ← parseV2ModName fuel rest
              let (lvls?, r2) ← parseV2OptLvlInst fuel r1
              match segs.reverse with
              | [] => .error (.expectedIdent (v2TokSpan rest))
              | [x] => .ok (.noImpVar x lvls?, r2)
              | x :: revMod => .ok (.noImpQVar revMod.reverse x lvls?, r2)
          | { kind := .v1 (.ident x), .. } :: rest => do
              let (xs, rem1) ← parseV2DotNames fuel rest
              let (lvls?, rem2) ← parseV2OptLvlInst fuel rem1
              match (x :: xs).reverse with
              | [] => .ok (.var x lvls?, rem2)
              | [single] => .ok (.var single lvls?, rem2)
              | last :: revMod => .ok (.qvar revMod.reverse last lvls?, rem2)
          | { kind := .v1 .lparen, .. } :: rest => do
              let (e1, r1) ← parseV2Expr fuel rest
              match r1 with
              | { kind := .v1 .comma, .. } :: r2 => do
                  let (e2, r3) ← parseV2Expr fuel r2
                  let r4 ← expectV1Tok .rparen r3
                  .ok (.binOp .pair e1 e2, r4)
              | { kind := .v1 .colon, .. } :: r2 => do
                  let (ty, r3) ← parseV2Expr fuel r2
                  let r4 ← expectV1Tok .rparen r3
                  .ok (.binOp .ann e1 ty, r4)
              | { kind := .v1 .rparen, .. } :: r2 => .ok (e1, r2)
              | _ => .error (.expectedToken (v2TokSpan r1))
          | _ => .error (.expectedToken (v2TokSpan ts))
        parseV2ProjTail fuel base rem
end

/-! ## 3. Declaration, Structure, Module & Multi-Module Graph Loader -/

private def extractStructParentHead : V2Expr → Option (Option ModName × Name)
  | .app f _ => extractStructParentHead f
  | .var nm _ | .noImpVar nm _ => some (none, nm)
  | .qvar mod nm _ | .noImpQVar mod nm _ => some (some mod, nm)
  | _ => none

private def parseV2StructParents : Nat → List V2Tok → Except FrontErr (List V2StructParent × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | fuel + 1, ts => do
      let sp := v2TokSpan ts
      let (p, r1) ←
        match ts with
        | { kind := .v1 (.ident fn), .. } :: { kind := .v1 .colon, .. } :: rest => do
            let (pTy, r1) ← parseV2Expr fuel rest
            match extractStructParentHead pTy with
            | some (pm?, pn) => .ok ({ span := sp, fieldName := fn, parentMod? := pm?, parentName := pn, ty := pTy }, r1)
            | none => .error (.expectedIdent sp)
        | _ => do
            let (pTy, r1) ← parseV2Expr fuel ts
            match extractStructParentHead pTy with
            | some (pm?, pn) =>
                .ok ({ span := sp, fieldName := defaultParentFieldName pn, parentMod? := pm?, parentName := pn, ty := pTy }, r1)
            | none => .error (.expectedIdent sp)
      match r1 with
      | { kind := .v1 .comma, .. } :: r2 => do
          let (more, r3) ← parseV2StructParents fuel r2
          .ok (p :: more, r3)
      | _ => .ok ([p], r1)

private def parseV2StructFields : Nat → List V2Tok → Except FrontErr (List V2StructField × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | _ + 1, { kind := .kwEnd, .. } :: rest => .ok ([], rest)
  | fuel + 1, ts => do
      let sp := v2TokSpan ts
      let (fn, r1) ← expectV2Ident ts
      let r2 ← expectV1Tok .colon r1
      let (fty, r3) ← parseV2Expr fuel r2
      let fld : V2StructField := { span := sp, name := fn, ty := fty }
      match r3 with
      | { kind := .semicolon, .. } :: r4 => do
          let (more, r5) ← parseV2StructFields fuel r4
          .ok (fld :: more, r5)
      | { kind := .kwEnd, .. } :: r4 => .ok ([fld], r4)
      | _ => .error (.expectedToken (v2TokSpan r3))

private def checkStructParamNames (sp : Span) : List Name → List Name → Except FrontErr Unit
  | _, [] => .ok ()
  | seen, p :: ps =>
      if nameEq p wildcardName then .error (.expectedIdent sp)
      else if seen.any (nameEq p) then .error (.duplicateParam sp p)
      else checkStructParamNames sp (p :: seen) ps

private def checkStructFieldNames (sp : Span) (paramNames : List Name) :
    List Name → List Name → Except FrontErr Unit
  | _, [] => .ok ()
  | seen, f :: fs =>
      if nameEq f wildcardName then .error (.expectedIdent sp)
      else if seen.any (nameEq f) || paramNames.any (nameEq f) then
        .error (.duplicateParam sp f)
      else checkStructFieldNames sp paramNames (f :: seen) fs

def parseV2Decl (fuel : Nat) (ts : List V2Tok) : Except FrontErr (List V2Decl × List V2Tok) :=
  match ts with
  | { kind := .v1 .kwDef, span := sp } :: rest => do
      let (nm, r0) ← expectV2Ident rest
      let (lps, r1) ← parseV2OptLvlParams fuel r0
      let (ps, r2) ← parseV2Params fuel r1
      let r3 ← expectV1Tok .colon r2
      let (retTy, r4) ← parseV2Expr fuel r3
      let r5 ← expectV1Tok .colonEq r4
      let (body, r6) ← parseV2Expr fuel r5
      .ok ([{ span := sp, kind := .defDecl, name := nm, levelParams := lps, params := ps, retTy := retTy, body := some body }], r6)
  | { kind := .v1 .kwOpaque, span := sp } :: rest => do
      let (nm, r0) ← expectV2Ident rest
      let (lps, r1) ← parseV2OptLvlParams fuel r0
      let (ps, r2) ← parseV2Params fuel r1
      let r3 ← expectV1Tok .colon r2
      let (retTy, r4) ← parseV2Expr fuel r3
      let r5 ← expectV1Tok .colonEq r4
      let (body, r6) ← parseV2Expr fuel r5
      .ok ([{ span := sp, kind := .opaqueDecl, name := nm, levelParams := lps, params := ps, retTy := retTy, body := some body }], r6)
  | { kind := .v1 .kwTheorem, span := sp } :: rest => do
      let (nm, r0) ← expectV2Ident rest
      let (lps, r1) ← parseV2OptLvlParams fuel r0
      let (ps, r2) ← parseV2Params fuel r1
      let r3 ← expectV1Tok .colon r2
      let (retTy, r4) ← parseV2Expr fuel r3
      let r5 ← expectV1Tok .colonEq r4
      let (body, r6) ← parseV2Expr fuel r5
      .ok ([{ span := sp, kind := .theoremDecl, name := nm, levelParams := lps, params := ps, retTy := retTy, body := some body }], r6)
  | { kind := .v1 .kwAxiom, span := sp } :: rest => do
      let (nm, r0) ← expectV2Ident rest
      let (lps, r1) ← parseV2OptLvlParams fuel r0
      let (ps, r2) ← parseV2Params fuel r1
      let r3 ← expectV1Tok .colon r2
      let (retTy, r4) ← parseV2Expr fuel r3
      .ok ([{ span := sp, kind := .axiomDecl, name := nm, levelParams := lps, params := ps, retTy := retTy, body := none }], r4)
  | { kind := .kwStructure, span := sp } :: rest => do
      let (nm, r0) ← expectV2Ident rest
      let (lps, r1) ← parseV2OptLvlParams fuel r0
      let (ps, r2) ← parseV2Params fuel r1
      let r3 ← expectV1Tok .colon r2
      let (retTy, r4) ← parseV2Expr fuel r3
      let (parents, r5) ←
        match r4 with
        | { kind := .kwExtends, .. } :: r4' => parseV2StructParents fuel r4'
        | _ => .ok ([], r4)
      let r6 ← expectV2Tok .kwWhere r5
      let (fields, r7) ← parseV2StructFields fuel r6
      let paramNames := ps.map (·.name)
      checkStructParamNames sp [] paramNames
      let allFieldNames := parents.map (·.fieldName) ++ fields.map (·.name)
      checkStructFieldNames sp paramNames [] allFieldNames
      let sd : V2StructDecl :=
        { span := sp, name := nm, levelParams := lps, params := ps,
          retTy := retTy, parents := parents, fields := fields }
      .ok (expandStructDecl sd, r7)
  | _ => .error (.expectedToken (v2TokSpan ts))

private def kwQualifiedChars : Name := ['q', 'u', 'a', 'l', 'i', 'f', 'i', 'e', 'd']
private def kwAsChars : Name := ['a', 's']
private def kwHidingChars : Name := ['h', 'i', 'd', 'i', 'n', 'g']

private def parseV2ImportNameListRest : Nat → List V2Tok → Except FrontErr (List Name × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | fuel + 1, { kind := .v1 .comma, .. } :: rest => do
      let (x, r1) ← expectV2Ident rest
      let (more, r2) ← parseV2ImportNameListRest fuel r1
      .ok (x :: more, r2)
  | _ + 1, { kind := .v1 .rparen, .. } :: rest => .ok ([], rest)
  | _ + 1, ts => .error (.expectedToken (v2TokSpan ts))

private def parseV2ImportNameList (fuel : Nat) : List V2Tok → Except FrontErr (List Name × List V2Tok)
  | { kind := .v1 .rparen, .. } :: rest => .ok ([], rest)
  | ts => do
      let (x, r1) ← expectV2Ident ts
      let (more, r2) ← parseV2ImportNameListRest fuel r1
      .ok (x :: more, r2)

/-- Parse `V2` import declarations supporting plain, aliased (`as Alias`), selective (`(a, b)`),
    excluding (`hiding (a, b)`), and `qualified` imports (`Phase 11.4`).
    `qualified`, `as`, and `hiding` are purely contextual and remain ordinary identifiers elsewhere. -/
def parseV2ImportSpecs : Nat → List V2Tok → Except FrontErr (List V2ImportSpec × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | fuel + 1, { kind := .v1 .kwImport, span := sp } :: rest => do
      let (isQual, r0) :=
        match rest with
        | { kind := .v1 (.ident x), .. } :: next@{ kind := .v1 (.ident _), .. } :: rRest =>
            if nameEq x kwQualifiedChars then (true, next :: rRest) else (false, rest)
        | _ => (false, rest)
      let (imp, r1) ← parseV2ModName fuel r0
      let (alias?, r2) ←
        match r1 with
        | { kind := .v1 (.ident x), .. } :: r1' =>
            if nameEq x kwAsChars then do
              let (al, r1'') ← parseV2ModName fuel r1'
              .ok (some al, r1'')
            else .ok (none, r1)
        | _ => .ok (none, r1)
      let (filt, r3) ←
        if isQual then
          match r2 with
          | { kind := .v1 .lparen, span := spBad } :: _ => .error (.expectedToken spBad)
          | { kind := .v1 (.ident x), span := spBad } :: _ =>
              if nameEq x kwHidingChars then .error (.expectedToken spBad)
              else .ok (.qualified, r2)
          | _ => .ok (.qualified, r2)
        else
          match r2 with
          | { kind := .v1 .lparen, .. } :: r2' => do
              let (ns, r2'') ← parseV2ImportNameList fuel r2'
              .ok (.only ns, r2'')
          | { kind := .v1 (.ident x), .. } :: r2' =>
              if nameEq x kwHidingChars then do
                let r2p ← expectV1Tok .lparen r2'
                let (ns, r2'') ← parseV2ImportNameList fuel r2p
                .ok (.hiding ns, r2'')
              else .ok (.all, r2)
          | _ => .ok (.all, r2)
      let (more, r4) ← parseV2ImportSpecs fuel r3
      .ok ({ span := sp, mod := imp, alias? := alias?, filter := filt } :: more, r4)
  | _ + 1, ts => .ok ([], ts)

def parseV2Imports (fuel : Nat) (ts : List V2Tok) : Except FrontErr (List (Span × ModName) × List V2Tok) := do
  let (specs, rest) ← parseV2ImportSpecs fuel ts
  .ok (specs.map (fun s => (s.span, s.mod)), rest)

private def addModAliasesChecked (acc : List (ModName × ModName)) :
    List V2ImportSpec → Except FrontErr (List (ModName × ModName))
  | [] => .ok acc
  | s :: rest =>
      match s.alias? with
      | none => addModAliasesChecked acc rest
      | some al =>
          if acc.any (fun p => modNameEq p.1 al && !modNameEq p.2 s.mod) then
            .error (.conflictingImportAlias s.span al)
          else
            addModAliasesChecked ((al, s.mod) :: acc) rest

/-- Build the `(prefix, canonicalMod)` lookup table for `curMod` and its `specs`, rejecting
    any import alias that conflicts with `curMod`, another imported module's real name, or
    another alias pointing to a different module. -/
def buildModAliasesChecked (curMod : ModName) (specs : List V2ImportSpec) :
    Except FrontErr (List (ModName × ModName)) :=
  let base : List (ModName × ModName) := (curMod, curMod) :: specs.map (fun s => (s.mod, s.mod))
  addModAliasesChecked base specs

private theorem addModAliasesChecked_consistent
    {acc aliases : List (ModName × ModName)} {specs : List V2ImportSpec}
    (hBase : ∀ p ∈ acc, ∀ q ∈ acc, p.1 = q.1 → p.2 = q.2)
    (h : addModAliasesChecked acc specs = .ok aliases) :
    ∀ p ∈ aliases, ∀ q ∈ aliases, p.1 = q.1 → p.2 = q.2 := by
  induction specs generalizing acc with
  | nil =>
      simp only [addModAliasesChecked, Except.ok.injEq] at h
      subst h; exact hBase
  | cons s rest ih =>
      simp only [addModAliasesChecked] at h
      cases hAl : s.alias? with
      | none =>
          rw [hAl] at h
          exact ih hBase h
      | some al =>
          rw [hAl] at h
          dsimp only at h
          cases hConf : acc.any (fun p => modNameEq p.1 al && !modNameEq p.2 s.mod) with
          | true => rw [hConf] at h; simp only [↓reduceIte] at h; cases h
          | false =>
              rw [hConf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hStep : ∀ p ∈ (al, s.mod) :: acc, ∀ q ∈ (al, s.mod) :: acc, p.1 = q.1 → p.2 = q.2 := by
                have hNoConf : ∀ r ∈ acc, r.1 = al → r.2 = s.mod := by
                  intro r hMem hEq
                  have hF : (modNameEq r.1 al && !modNameEq r.2 s.mod) = false := by
                    cases hb : (modNameEq r.1 al && !modNameEq r.2 s.mod) with
                    | false => rfl
                    | true =>
                        have hAny : acc.any (fun p => modNameEq p.1 al && !modNameEq p.2 s.mod) = true :=
                          List.any_eq_true.mpr ⟨r, hMem, hb⟩
                        rw [hAny] at hConf; cases hConf
                  rw [modNameEq_true_iff.mpr hEq, Bool.true_and, Bool.not_eq_false'] at hF
                  exact modNameEq_true_iff.mp hF
                intro p hp q hq hEq
                cases hp with
                | head =>
                    cases hq with
                    | head => rfl
                    | tail _ hq' => exact (hNoConf q hq' hEq.symm).symm
                | tail _ hp' =>
                    cases hq with
                    | head => exact hNoConf p hp' hEq
                    | tail _ hq' => exact hBase p hp' q hq' hEq
              exact ih hStep h

/-- Specification (`Phase 11.4`, `[propext]`): every alias map accepted by
    `buildModAliasesChecked` is a deterministic partial function — no prefix or alias ever
    maps to two distinct target modules. -/
theorem buildModAliasesChecked_consistent {curMod : ModName} {specs : List V2ImportSpec}
    {aliases : List (ModName × ModName)}
    (h : buildModAliasesChecked curMod specs = .ok aliases) :
    ∀ p ∈ aliases, ∀ q ∈ aliases, p.1 = q.1 → p.2 = q.2 := by
  unfold buildModAliasesChecked at h
  refine addModAliasesChecked_consistent ?_ h
  intro p hp q hq hEq
  have hId : ∀ r ∈ (curMod, curMod) :: specs.map (fun s => (s.mod, s.mod)), r.1 = r.2 := by
    intro r hr
    cases hr with
    | head => rfl
    | tail _ hr' =>
        rcases List.mem_map.mp hr' with ⟨s, _, rfl⟩
        rfl
  rw [← hId p hp, ← hId q hq, hEq]

private def parseV2IdentListRest : Nat → List V2Tok → Except FrontErr (List Name × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | fuel + 1, { kind := .v1 (.ident x), .. } :: rest => do
      let (more, r1) ← parseV2IdentListRest fuel rest
      .ok (x :: more, r1)
  | _ + 1, ts => .ok ([], ts)

private def parseV2IdentList1 (fuel : Nat) (ts : List V2Tok) : Except FrontErr (List Name × List V2Tok) := do
  let (x, r1) ← expectV2Ident ts
  let (more, r2) ← parseV2IdentListRest fuel r1
  .ok (x :: more, r2)

mutual
  /-- Parse one top-level or section-scoped `V2Item` (`def`/`opaque`/`theorem`/`axiom`/`structure`/
      `universe`/`variable`/`include`/`section ... end`). -/
  def parseV2Item : Nat → List V2Tok → Except FrontErr (V2Item × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | fuel + 1, ts =>
        match ts with
        | { kind := .v1 .kwDef, span := sp } :: rest => do
            let (nm, r0) ← expectV2Ident rest
            let (lps, r1) ← parseV2OptLvlParams fuel r0
            let (ps, r2) ← parseV2Params fuel r1
            let r3 ← expectV1Tok .colon r2
            let (retTy, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .colonEq r4
            let (body, r6) ← parseV2Expr fuel r5
            .ok (.decl { span := sp, kind := .defDecl, name := nm, levelParams := lps, params := ps, retTy := retTy, body := some body }, r6)
        | { kind := .v1 .kwOpaque, span := sp } :: rest => do
            let (nm, r0) ← expectV2Ident rest
            let (lps, r1) ← parseV2OptLvlParams fuel r0
            let (ps, r2) ← parseV2Params fuel r1
            let r3 ← expectV1Tok .colon r2
            let (retTy, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .colonEq r4
            let (body, r6) ← parseV2Expr fuel r5
            .ok (.decl { span := sp, kind := .opaqueDecl, name := nm, levelParams := lps, params := ps, retTy := retTy, body := some body }, r6)
        | { kind := .v1 .kwTheorem, span := sp } :: rest => do
            let (nm, r0) ← expectV2Ident rest
            let (lps, r1) ← parseV2OptLvlParams fuel r0
            let (ps, r2) ← parseV2Params fuel r1
            let r3 ← expectV1Tok .colon r2
            let (retTy, r4) ← parseV2Expr fuel r3
            let r5 ← expectV1Tok .colonEq r4
            let (body, r6) ← parseV2Expr fuel r5
            .ok (.decl { span := sp, kind := .theoremDecl, name := nm, levelParams := lps, params := ps, retTy := retTy, body := some body }, r6)
        | { kind := .v1 .kwAxiom, span := sp } :: rest => do
            let (nm, r0) ← expectV2Ident rest
            let (lps, r1) ← parseV2OptLvlParams fuel r0
            let (ps, r2) ← parseV2Params fuel r1
            let r3 ← expectV1Tok .colon r2
            let (retTy, r4) ← parseV2Expr fuel r3
            .ok (.decl { span := sp, kind := .axiomDecl, name := nm, levelParams := lps, params := ps, retTy := retTy, body := none }, r4)
        | { kind := .kwStructure, span := sp } :: rest => do
            let (nm, r0) ← expectV2Ident rest
            let (lps, r1) ← parseV2OptLvlParams fuel r0
            let (ps, r2) ← parseV2Params fuel r1
            let r3 ← expectV1Tok .colon r2
            let (retTy, r4) ← parseV2Expr fuel r3
            let (parents, r5) ←
              match r4 with
              | { kind := .kwExtends, .. } :: r4' => parseV2StructParents fuel r4'
              | _ => .ok ([], r4)
            let r6 ← expectV2Tok .kwWhere r5
            let (fields, r7) ← parseV2StructFields fuel r6
            let paramNames := ps.map (·.name)
            checkStructParamNames sp [] paramNames
            let allFieldNames := parents.map (·.fieldName) ++ fields.map (·.name)
            checkStructFieldNames sp paramNames [] allFieldNames
            let sd : V2StructDecl :=
              { span := sp, name := nm, levelParams := lps, params := ps,
                retTy := retTy, parents := parents, fields := fields }
            .ok (.structDecl sd, r7)
        | { kind := .kwUniverse, span := sp } :: rest => do
            let (ns, r1) ← parseV2IdentList1 fuel rest
            .ok (.universeDir sp ns, r1)
        | { kind := .kwVariable, span := sp } :: rest => do
            let (ps, r1) ← parseV2Params fuel rest
            if ps.isEmpty then .error (.expectedToken sp)
            else .ok (.variableDir sp ps, r1)
        | { kind := .kwInclude, span := sp } :: rest => do
            let (ns, r1) ← parseV2IdentList1 fuel rest
            .ok (.includeDir sp ns, r1)
        | { kind := .kwSection, span := sp } :: rest => do
            let (secName?, r1) :=
              match rest with
              | { kind := .v1 (.ident nm), .. } :: r0 => (some nm, r0)
              | _ => (none, rest)
            let (subItems, r2) ← parseV2SectionItems sp secName? fuel r1
            match r2 with
            | { kind := .kwEnd, span := endSp } :: r3 =>
                match r3 with
                | { kind := .v1 (.ident endNm), .. } :: r4 =>
                    match secName? with
                    | some openNm =>
                        if nameEq openNm endNm then .ok (.sectionBlock sp secName? subItems, r4)
                        else .error (.sectionNameMismatch endSp secName? endNm)
                    | none => .error (.sectionNameMismatch endSp none endNm)
                | _ => .ok (.sectionBlock sp secName? subItems, r3)
            | _ => .error (.expectedToken (v2TokSpan r2))
        | _ => .error (.expectedToken (v2TokSpan ts))

  /-- Parse items inside a `section ... end` block, stopping before the matching `end`.
      `openSp` and `secName?` are the `section` keyword's span and name, reported if the file
      ends before the `end`. -/
  def parseV2SectionItems (openSp : Span) (secName? : Option Name) :
      Nat → List V2Tok → Except FrontErr (List V2Item × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | _ + 1, ts@({ kind := .kwEnd, .. } :: _) => .ok ([], ts)
    | _ + 1, [] => .error (.unclosedSection openSp secName?)
    | fuel + 1, ts => do
        let (it, r1) ← parseV2Item fuel ts
        let (more, r2) ← parseV2SectionItems openSp secName? fuel r1
        .ok (it :: more, r2)

  /-- Parse top-level items to end-of-file. -/
  def parseV2Items : Nat → List V2Tok → Except FrontErr (List V2Item × List V2Tok)
    | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
    | _ + 1, [] => .ok ([], [])
    | fuel + 1, ts => do
        let (it, r1) ← parseV2Item fuel ts
        let (more, r2) ← parseV2Items fuel r1
        .ok (it :: more, r2)
end

def parseV2Decls : Nat → List V2Tok → Except FrontErr (List V2Decl × List V2Tok)
  | 0, ts => .error (.parseFuelExhausted (v2TokSpan ts))
  | _ + 1, [] => .ok ([], [])
  | fuel + 1, ts => do
      let (ds, r1) ← parseV2Decl fuel ts
      let (more, r2) ← parseV2Decls fuel r1
      .ok (ds ++ more, r2)

def parseV2ModuleTokens (ts : List V2Tok) : Except FrontErr V2Module := do
  let fuel := ts.length * 4 + 64
  let r1 ← expectV1Tok .kwModule ts
  let (mname, r2) ← parseV2ModName fuel r1
  let (specs, r3) ← parseV2ImportSpecs fuel r2
  let (items, r4) ← parseV2Items fuel r3
  match r4 with
  | [] => do
      let modAliases ← buildModAliasesChecked mname specs
      let imps := specs.map fun s => (s.span, s.mod)
      let decls ← expandSectionItems (rewriteKnownModItems modAliases items)
      .ok { name := mname, imports := imps, importSpecs := specs, decls := decls }
  | t :: _ => .error (.trailingTokens t.span)

def parseV2Chars (cs : List Char) : Except FrontErr V2Module := do
  let toks ← lexV2Chars cs
  parseV2ModuleTokens toks

def hasLoadedV2 (acc : List V2Module) (mod : ModName) : Bool :=
  match acc with
  | [] => false
  | m :: rest => if modNameEq m.name mod then true else hasLoadedV2 rest mod

theorem hasLoadedV2_true_iff {acc : List V2Module} {mod : ModName} :
    hasLoadedV2 acc mod = true ↔ ∃ m ∈ acc, m.name = mod := by
  induction acc with
  | nil => simp [hasLoadedV2]
  | cons hd tl ih =>
      simp only [hasLoadedV2]
      cases hEq : modNameEq hd.name mod with
      | true =>
          simp only [↓reduceIte, true_iff]
          exact ⟨hd, List.mem_cons_self .., modNameEq_true_iff.mp hEq⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ih]
          constructor
          · rintro ⟨m, hm, hnm⟩; exact ⟨m, List.mem_cons_of_mem hd hm, hnm⟩
          · rintro ⟨m, hm, hnm⟩
            cases List.mem_cons.mp hm with
            | inl h =>
                subst h
                have : modNameEq m.name mod = true := modNameEq_true_iff.mpr hnm
                rw [this] at hEq; cases hEq
            | inr h => exact ⟨m, h, hnm⟩

theorem hasLoadedV2_false_iff {acc : List V2Module} {mod : ModName} :
    hasLoadedV2 acc mod = false ↔ ∀ m ∈ acc, m.name ≠ mod := by
  constructor
  · intro h m hm hnm
    have ht : hasLoadedV2 acc mod = true := hasLoadedV2_true_iff.mpr ⟨m, hm, hnm⟩
    rw [ht] at h; cases h
  · intro hall
    cases h : hasLoadedV2 acc mod with
    | false => rfl
    | true =>
        obtain ⟨m, hm, hnm⟩ := hasLoadedV2_true_iff.mp h
        exact False.elim (hall m hm hnm)

/-- `V2` source parsing relation (`docs/design/v2-elaborator.md`, ADR-07):
    the total `V2` parser parses character stream `cs` cleanly to `m`. -/
def ParsesV2CharSource (cs : List Char) (m : V2Module) : Prop :=
  parseV2Chars cs = .ok m

/-- Reverse-topological invariant for a loaded `V2` module list: every module parses
    cleanly from `files`, has a distinct `ModName`, and has all its imports
    already present strictly deeper in the tail. -/
inductive V2RevTopoOk (files : ModName → Option (List Char)) : List V2Module → Prop where
  | nil : V2RevTopoOk files []
  | cons {m : V2Module} {rest : List V2Module} :
      (∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m) →
      (∀ m' ∈ rest, m'.name ≠ m.name) →
      (∀ sp imp, (sp, imp) ∈ m.imports → ∃ m' ∈ rest, m'.name = imp) →
      V2RevTopoOk files rest →
      V2RevTopoOk files (m :: rest)

/-- Declarative validity of a loaded `V2` module graph in forward topological order
    (imports strictly before importers, rooted at `root`). -/
def V2ModuleGraphValid (files : ModName → Option (List Char)) (root : ModName)
    (mods : List V2Module) : Prop :=
  V2RevTopoOk files mods.reverse ∧ (∃ m ∈ mods, m.name = root)

theorem V2RevTopoOk.all_parse {files : ModName → Option (List Char)} :
    ∀ {revMods : List V2Module}, V2RevTopoOk files revMods →
      ∀ m ∈ revMods, ∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m
  | [], _, _, h => nomatch h
  | _ :: _, .cons hp _ _ hrest, m', hm' => by
      cases List.mem_cons.mp hm' with
      | inl heq => subst heq; exact hp
      | inr htail => exact hrest.all_parse m' htail

theorem V2ModuleGraphValid.all_parse {files : ModName → Option (List Char)} {root : ModName}
    {mods : List V2Module} (hv : V2ModuleGraphValid files root mods) :
    ∀ m ∈ mods, ∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m := by
  intro m hm
  exact hv.1.all_parse m (List.mem_reverse.mpr hm)

/-- Load a list of imported `V2` module names sequentially using `step`. -/
def loadV2ModList (step : List V2Module → ModName → Except FrontErr (List V2Module)) :
    List V2Module → List (Span × ModName) → Except FrontErr (List V2Module)
  | acc, [] => .ok acc
  | acc, (_, imp) :: rest => do
      let acc' ← step acc imp
      loadV2ModList step acc' rest

/-- Fuel-bounded DFS topological `V2` module loader (non-mutual, structurally recursive on `fuel`). -/
def loadV2Mod : Nat → (ModName → Option (List Char)) → List ModName → List V2Module →
    ModName → Except FrontErr (List V2Module)
  | 0, _, _, _, mod => .error (.loadFuelExhausted mod)
  | fuel + 1, files, visiting, acc, mod =>
      if hasLoadedV2 acc mod then .ok acc
      else if memMod mod visiting then .error (.importCycle mod)
      else
        match files mod with
        | none => .error (.missingModule mod)
        | some cs => do
            let m ← (parseV2Chars cs).mapError (fun e => .inModule mod (e.withEofSpan (eofSpan cs)))
            if modNameEq m.name mod then do
              let acc' ← loadV2ModList (loadV2Mod fuel files (mod :: visiting)) acc m.imports
              .ok (m :: acc')
            else
              .error (.moduleNameMismatch mod m.name)

private theorem loadV2ModList_sound
    {files : ModName → Option (List Char)}
    {visiting : List ModName}
    {step : List V2Module → ModName → Except FrontErr (List V2Module)}
    (hstep : ∀ {acc acc' : List V2Module} {mod : ModName},
      V2RevTopoOk files acc →
      (∀ v ∈ visiting, ∀ m ∈ acc, m.name ≠ v) →
      step acc mod = .ok acc' →
      V2RevTopoOk files acc' ∧
      (∀ m ∈ acc, m ∈ acc') ∧
      (∀ v ∈ visiting, ∀ m ∈ acc', m.name ≠ v) ∧
      (∃ m ∈ acc', m.name = mod)) :
    ∀ {imps : List (Span × ModName)} {acc acc' : List V2Module},
      V2RevTopoOk files acc →
      (∀ v ∈ visiting, ∀ m ∈ acc, m.name ≠ v) →
      loadV2ModList step acc imps = .ok acc' →
      V2RevTopoOk files acc' ∧
      (∀ m ∈ acc, m ∈ acc') ∧
      (∀ v ∈ visiting, ∀ m ∈ acc', m.name ≠ v) ∧
      (∀ sp imp, (sp, imp) ∈ imps → ∃ m ∈ acc', m.name = imp)
  | [], acc, acc', htop, hvis, h => by
      simp only [loadV2ModList, Except.ok.injEq] at h
      subst h
      exact ⟨htop, fun _ hm => hm, hvis, fun _ _ hm => nomatch hm⟩
  | (sp0, imp0) :: rest, acc, acc', htop, hvis, h => by
      simp only [loadV2ModList] at h
      obtain ⟨acc1, h1, h2⟩ := except_bind_ok h
      obtain ⟨htop1, hsub1, hvis1, hhas1⟩ := hstep htop hvis h1
      obtain ⟨htop2, hsub2, hvis2, himps2⟩ := loadV2ModList_sound hstep htop1 hvis1 h2
      refine ⟨htop2, fun m hm => hsub2 m (hsub1 m hm), hvis2, ?_⟩
      intro sp imp hmem
      cases List.mem_cons.mp hmem with
      | inl heq =>
          injection heq with _ himp; subst himp
          obtain ⟨m, hm, hnm⟩ := hhas1
          exact ⟨m, hsub2 m hm, hnm⟩
      | inr htail => exact himps2 sp imp htail

private theorem loadV2Mod_sound (fuel : Nat) (files : ModName → Option (List Char)) :
    ∀ {visiting : List ModName} {acc acc' : List V2Module} {mod : ModName},
      V2RevTopoOk files acc →
      (∀ v ∈ visiting, ∀ m ∈ acc, m.name ≠ v) →
      loadV2Mod fuel files visiting acc mod = .ok acc' →
      V2RevTopoOk files acc' ∧
      (∀ m ∈ acc, m ∈ acc') ∧
      (∀ v ∈ visiting, ∀ m ∈ acc', m.name ≠ v) ∧
      (∃ m ∈ acc', m.name = mod) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
      intro visiting acc acc' mod htop hvis h
      simp only [loadV2Mod] at h
      cases hloaded : hasLoadedV2 acc mod with
      | true =>
          rw [hloaded] at h; simp only [↓reduceIte, Except.ok.injEq] at h; subst h
          exact ⟨htop, fun _ hm => hm, hvis, hasLoadedV2_true_iff.mp hloaded⟩
      | false =>
          rw [hloaded] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hvisMem : memMod mod visiting with
          | true => rw [hvisMem] at h; simp only [↓reduceIte] at h; cases h
          | false =>
              rw [hvisMem] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases hfile : files mod with
              | none => rw [hfile] at h; cases h
              | some cs =>
                  rw [hfile] at h
                  obtain ⟨m, hparse, h1⟩ := except_bind_ok h
                  cases hnm : modNameEq m.name mod with
                  | false => rw [hnm] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; cases h1
                  | true =>
                      rw [hnm] at h1; simp only [↓reduceIte] at h1
                      have hmName : m.name = mod := modNameEq_true_iff.mp hnm
                      obtain ⟨acc1, hImps, h2⟩ := except_bind_ok h1
                      injection h2 with hacc; subst hacc
                      have hvis' : ∀ v ∈ mod :: visiting, ∀ m' ∈ acc, m'.name ≠ v := by
                        intro v hv m' hm'
                        cases List.mem_cons.mp hv with
                        | inl heq => subst heq; exact hasLoadedV2_false_iff.mp hloaded m' hm'
                        | inr htail => exact hvis v htail m' hm'
                      obtain ⟨htop1, hsub1, hvis1, hhasImps⟩ :=
                        loadV2ModList_sound (fun ht hv hs => ih ht hv hs) htop hvis' hImps
                      have hfresh : ∀ m' ∈ acc1, m'.name ≠ m.name := by
                        rw [hmName]; exact hvis1 mod (List.mem_cons_self ..)
                      have hparsed : ∃ cs', files m.name = some cs' ∧ ParsesV2CharSource cs' m := by
                        rw [hmName]; exact ⟨cs, hfile, except_mapError_ok hparse⟩
                      refine ⟨.cons hparsed hfresh hhasImps htop1, ?_, ?_, ?_⟩
                      · intro m' hm'; exact List.mem_cons_of_mem m (hsub1 m' hm')
                      · intro v hv m' hm'
                        cases List.mem_cons.mp hm' with
                        | inl heq =>
                            subst heq; rw [hmName]
                            intro hvm; subst hvm
                            exact memMod_false_iff.mp hvisMem hv
                        | inr htail => exact hvis1 v (List.mem_cons_of_mem mod hv) m' htail
                      · exact ⟨m, List.mem_cons_self .., hmName⟩

/-- Load an acyclic topological list of `V2Module`s (imports strictly before importers). -/
def loadV2ModuleGraph (fuel : Nat) (files : ModName → Option (List Char)) (root : ModName) :
    Except FrontErr (List V2Module) := do
  let revMods ← loadV2Mod fuel files [] [] root
  .ok revMods.reverse

/-- Soundness of the `V2` module graph loader (strictly `[propext]`):
    binds `mods` directly to `files` and `root` with acyclic topological order and `ParsesV2CharSource`. -/
theorem loadV2ModuleGraph_sound {fuel : Nat} {files : ModName → Option (List Char)}
    {root : ModName} {mods : List V2Module}
    (h : loadV2ModuleGraph fuel files root = .ok mods) :
    V2ModuleGraphValid files root mods ∧
    (∀ m ∈ mods, ∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m) := by
  unfold loadV2ModuleGraph at h
  obtain ⟨revMods, hLoad, hOk⟩ := except_bind_ok h
  injection hOk with hmods; subst hmods
  obtain ⟨htop, _, _, ⟨m, hm, hnm⟩⟩ :=
    loadV2Mod_sound fuel files (visiting := []) .nil (fun _ hv => by cases hv) hLoad
  have hGraph : V2ModuleGraphValid files root revMods.reverse := by
    refine ⟨?_, ⟨m, List.mem_reverse.mpr hm, hnm⟩⟩
    rw [List.reverse_reverse]
    exact htop
  exact ⟨hGraph, hGraph.all_parse⟩

end Feijoa.Frontend.V2

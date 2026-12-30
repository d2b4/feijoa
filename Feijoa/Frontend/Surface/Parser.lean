import Feijoa.Frontend.Surface.AST
import Feijoa.Frontend.Surface.Lexer
import Feijoa.Frontend.Surface.Struct
import Feijoa.Frontend.Surface.Section

/-!
# Total Surface Parser & Acyclic Module Graph Loader (`Feijoa.Frontend.Surface.Parser`)

Backwards-compatible, fuel-bounded recursive-descent parser for surface `.fj` files
(accepting 100% of fully explicit `.fj` modules plus surface syntax: parameter telescopes,
`A -> B`, `A * B`, `a = b`, `a =[A] b`, contextual `Path A a0 a1`, multi-binders in
`Pi`/`Sigma`/`fun`, optional eliminator motives `_`, `let`, `match ... with ... end`,
`by { ... }` batch tactics, anonymous `_`, named `?h`, and `@f` explicit override).

All functions are strictly total (explicit `fuel : Nat`, zero `partial`).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

def surfaceTokSpan : List SurfaceTok → Span
  | t :: _ => t.span
  | [] => ⟨0, 0⟩

/-- Predicate recognizing tokens that may begin an `Atom` in application position. -/
def isAtomStart : TokKind → Bool
  | .kwEmpty | .kwUnit | .kwBool | .kwNat | .kwS1
  | .kwTt | .kwTrue | .kwFalse | .kwZero | .kwAbort | .kwNil | .kwBase
  | .kwNorth | .kwSouth
  | .natLit _ | .ident _ | .lparen => true
  | _ => false

def isSurfaceAtomStart : SurfaceTokKind → Bool
  | .v1 k => isAtomStart k || k == .atSign
  | .question => true
  | _ => false

/-- Whether a telescope has an instance binder `[x : A]`, which only declarations and section
    `variable` lines may have (ADR-19 stage 1). -/
def hasInstParam : List SurfaceParam → Bool
  | [] => false
  | p :: ps =>
      match p.mode with
      | .inst => true
      | .explicit | .implicit => hasInstParam ps

def parseSurfaceDotNames : Nat → List SurfaceTok → Except FrontErr (List Name × List SurfaceTok)
  | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
  | fuel + 1, { kind := .v1 .dot, .. } :: { kind := .v1 (.ident x), .. } :: rest => do
      let (xs, rem) ← parseSurfaceDotNames fuel rest
      .ok (x :: xs, rem)
  | _, ts => .ok ([], ts)

def parseSurfaceModName (fuel : Nat) : List SurfaceTok → Except FrontErr (ModName × List SurfaceTok)
  | { kind := .v1 (.ident x), .. } :: rest => do
      let (xs, rem) ← parseSurfaceDotNames fuel rest
      .ok (x :: xs, rem)
  | ts => .error (.expectedIdent (surfaceTokSpan ts))

def parseSurfaceDim : List SurfaceTok → Except FrontErr (SDim × List SurfaceTok)
  | { kind := .v1 (.natLit 0), .. } :: rest => .ok (.zero, rest)
  | { kind := .v1 (.natLit 1), .. } :: rest => .ok (.one, rest)
  | { kind := .v1 (.ident x), .. } :: rest => .ok (.var x, rest)
  | ts => .error (.expectedToken (surfaceTokSpan ts))

def expectCoreTok (k : TokKind) : List SurfaceTok → Except FrontErr (List SurfaceTok)
  | t :: rest => if t.kind == .v1 k then .ok rest else .error (.expectedToken t.span)
  | [] => .error (.unexpectedEof ⟨0, 0⟩)

def expectSurfaceTok (k : SurfaceTokKind) : List SurfaceTok → Except FrontErr (List SurfaceTok)
  | t :: rest => if t.kind == k then .ok rest else .error (.expectedToken t.span)
  | [] => .error (.unexpectedEof ⟨0, 0⟩)

def expectSurfaceIdent : List SurfaceTok → Except FrontErr (Name × List SurfaceTok)
  | { kind := .v1 (.ident x), .. } :: rest => .ok (x, rest)
  | ts => .error (.expectedIdent (surfaceTokSpan ts))

def isSurfaceLvlAtomStart : SurfaceTokKind → Bool
  | .v1 (.natLit _) | .v1 (.ident _) | .v1 .lparen => true
  | _ => false

mutual
  def parseSurfaceLvlAtom : Nat → List SurfaceTok → Except FrontErr (SLvl × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | _ + 1, { kind := .v1 (.natLit n), .. } :: rest => .ok (.nat n, rest)
    | _ + 1, { kind := .v1 (.ident x), .. } :: rest => .ok (.var x, rest)
    | fuel + 1, { kind := .v1 .lparen, .. } :: rest => do
        let (l, r1) ← parseSurfaceLvlExpr fuel rest
        let r2 ← expectCoreTok .rparen r1
        .ok (l, r2)
    | _, ts => .error (.expectedLevel (surfaceTokSpan ts))

  def parseSurfaceLvlExpr : Nat → List SurfaceTok → Except FrontErr (SLvl × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, { kind := .v1 .kwSucc, .. } :: rest => do
        let (l, r1) ← parseSurfaceLvlAtom fuel rest
        .ok (.succ l, r1)
    | fuel + 1, { kind := .v1 (.ident ['m', 'a', 'x']), .. } :: rest =>
        if match rest with | t :: _ => isSurfaceLvlAtomStart t.kind | [] => false then do
          let (a, r1) ← parseSurfaceLvlAtom fuel rest
          let (b, r2) ← parseSurfaceLvlAtom fuel r1
          .ok (.lmax a b, r2)
        else
          .ok (.var ['m', 'a', 'x'], rest)
    | fuel + 1, ts => parseSurfaceLvlAtom fuel ts
end

def parseSurfaceLvlListRest : Nat → List SurfaceTok → Except FrontErr (List SLvl × List SurfaceTok)
  | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
  | _ + 1, { kind := .rbrace, .. } :: rest => .ok ([], rest)
  | fuel + 1, { kind := .v1 .comma, .. } :: rest => do
      let (l, r1) ← parseSurfaceLvlExpr fuel rest
      let (more, r2) ← parseSurfaceLvlListRest fuel r1
      .ok (l :: more, r2)
  | _, ts => .error (.expectedToken (surfaceTokSpan ts))

def parseSurfaceOptLvlInst (fuel : Nat) : List SurfaceTok → Except FrontErr (Option (List SLvl) × List SurfaceTok)
  | { kind := .v1 .dotLBrace, .. } :: rest => do
      let (l, r1) ← parseSurfaceLvlExpr fuel rest
      let (more, r2) ← parseSurfaceLvlListRest fuel r1
      .ok (some (l :: more), r2)
  | ts => .ok (none, ts)

def parseSurfaceLvlParamsRest : Nat → List SurfaceTok → Except FrontErr (List Name × List SurfaceTok)
  | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
  | _ + 1, { kind := .rbrace, .. } :: rest => .ok ([], rest)
  | fuel + 1, { kind := .v1 .comma, .. } :: rest => do
      let (x, r1) ← expectSurfaceIdent rest
      let (more, r2) ← parseSurfaceLvlParamsRest fuel r1
      .ok (x :: more, r2)
  | _, ts => .error (.expectedToken (surfaceTokSpan ts))

def parseSurfaceOptLvlParams (fuel : Nat) : List SurfaceTok → Except FrontErr (List Name × List SurfaceTok)
  | { kind := .v1 .dotLBrace, .. } :: rest => do
      let (x, r1) ← expectSurfaceIdent rest
      let (more, r2) ← parseSurfaceLvlParamsRest fuel r1
      .ok (x :: more, r2)
  | ts => .ok ([], ts)

/-! ## 1. Cofibration Parser -/

mutual
  def parseSurfaceCof : Nat → List SurfaceTok → Except FrontErr (SCof × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, { kind := .v1 .kwForall, .. } :: { kind := .v1 (.ident i), .. } :: { kind := .v1 .dot, .. } :: rest => do
        let (a, rem) ← parseSurfaceCof fuel rest
        .ok (.all i a, rem)
    | fuel + 1, ts => parseSurfaceCofOr fuel ts

  def parseSurfaceCofOr : Nat → List SurfaceTok → Except FrontErr (SCof × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts => do
        let (a, rem1) ← parseSurfaceCofAnd fuel ts
        match rem1 with
        | { kind := .v1 .orOp, .. } :: rest => do
            let (b, rem2) ← parseSurfaceCofOr fuel rest
            .ok (.or a b, rem2)
        | _ => .ok (a, rem1)

  def parseSurfaceCofAnd : Nat → List SurfaceTok → Except FrontErr (SCof × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts => do
        let (a, rem1) ← parseSurfaceCofAtom fuel ts
        match rem1 with
        | { kind := .v1 .andOp, .. } :: rest => do
            let (b, rem2) ← parseSurfaceCofAnd fuel rest
            .ok (.and a b, rem2)
        | _ => .ok (a, rem1)

  def parseSurfaceCofAtom : Nat → List SurfaceTok → Except FrontErr (SCof × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, { kind := .v1 .lparen, .. } :: rest => do
        let (a, rem1) ← parseSurfaceCof fuel rest
        let rem2 ← expectCoreTok .rparen rem1
        .ok (a, rem2)
    | _ + 1, ts => do
        let (r, rem1) ← parseSurfaceDim ts
        let rem2 ← expectCoreTok .eqSign rem1
        let (s, rem3) ← parseSurfaceDim rem2
        .ok (.eq r s, rem3)
end

/-! ## 2. Expression, Binder, Pattern & Tactic Parsers -/

def parseIdentPlus : Nat → List SurfaceTok → Except FrontErr (List Name × List SurfaceTok)
  | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
  | fuel + 1, ts => do
      let (x, rem1) ← expectSurfaceIdent ts
      let rec more : Nat → List SurfaceTok → List Name × List SurfaceTok
        | 0, r => ([], r)
        | k + 1, { kind := .v1 (.ident y), .. } :: r =>
            let (ys, r') := more k r
            (y :: ys, r')
        | _, r => ([], r)
      let (xs, rem2) := more fuel rem1
      .ok (x :: xs, rem2)

def parseSurfacePat : List SurfaceTok → Except FrontErr (SurfacePat × List SurfaceTok)
  | { kind := .v1 .kwTrue, .. } :: rest => .ok (.pTrue, rest)
  | { kind := .v1 .kwFalse, .. } :: rest => .ok (.pFalse, rest)
  | { kind := .v1 .kwZero, .. } :: rest => .ok (.pZero, rest)
  | { kind := .v1 .kwSucc, .. } :: rest => do let (k, r) ← expectSurfaceIdent rest; .ok (.pSucc k, r)
  | { kind := .v1 .kwInl, .. } :: rest => do let (a, r) ← expectSurfaceIdent rest; .ok (.pInl a, r)
  | { kind := .v1 .kwInr, .. } :: rest => do let (b, r) ← expectSurfaceIdent rest; .ok (.pInr b, r)
  | { kind := .v1 .kwNil, .. } :: rest => .ok (.pNil, rest)
  | { kind := .v1 .kwCons, .. } :: rest => do
      let (h, r1) ← expectSurfaceIdent rest
      let (t, r2) ← expectSurfaceIdent r1
      .ok (.pCons h t, r2)
  | { kind := .v1 .kwBase, .. } :: rest => .ok (.pBase, rest)
  | { kind := .v1 .kwLoop, .. } :: rest => do let (i, r) ← expectSurfaceIdent rest; .ok (.pLoop i, r)
  | { kind := .v1 .kwNorth, .. } :: rest => .ok (.pNorth, rest)
  | { kind := .v1 .kwSouth, .. } :: rest => .ok (.pSouth, rest)
  | { kind := .v1 .kwMerid, .. } :: rest => do
      let (a, r1) ← expectSurfaceIdent rest
      let (i, r2) ← expectSurfaceIdent r1
      .ok (.pMerid a i, r2)
  | { kind := .v1 .kwInTrunc, .. } :: rest => do let (a, r) ← expectSurfaceIdent rest; .ok (.pInTrunc a, r)
  | { kind := .v1 .kwSquash, .. } :: rest => .ok (.pSquash, rest)
  | ts => .error (.expectedToken (surfaceTokSpan ts))

section Located

/-- `e`, marked with the position of the first token of `ts` when `loc` is set. -/
private def mark (loc : Bool) (ts : List SurfaceTok) (e : SurfaceExpr) : SurfaceExpr :=
  if loc then e.markAt (surfaceTokSpan ts) else e

/- Whether to mark positions. The parse that is checked never does; `SurfaceDecl.located` parses
    again with marks. A mark goes on every expression except the head of an application and the base
    of a projection, whose shape the elaborator reads: the application or projection around it has
    the same position. -/
variable (loc : Bool)

mutual
  /-- Top-level surface expression (`Arrow`, right-associative `A -> B`). -/
  def parseSurfaceExpr : Nat → List SurfaceTok → Except FrontErr (SurfaceExpr × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts => do
        let (lhs, rem1) ← parseSurfaceProd fuel ts
        match rem1 with
        | { kind := .v1 .arrow, .. } :: rest => do
            let (rhs, rem2) ← parseSurfaceExpr fuel rest
            .ok (mark loc ts (.arrow lhs rhs), rem2)
        | _ => .ok (mark loc ts lhs, rem1)

  /-- Right-associative non-dependent product `A * B`. -/
  def parseSurfaceProd : Nat → List SurfaceTok → Except FrontErr (SurfaceExpr × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts => do
        let (lhs, rem1) ← parseSurfacePathEq fuel ts
        match rem1 with
        | { kind := .v1 .star, .. } :: rest => do
            let (rhs, rem2) ← parseSurfaceProd fuel rest
            .ok (mark loc ts (.prod lhs rhs), rem2)
        | _ => .ok (lhs, rem1)

  /-- Non-associative path equality `a = b` or explicit-carrier `a =[A] b`. -/
  def parseSurfacePathEq : Nat → List SurfaceTok → Except FrontErr (SurfaceExpr × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts => do
        let (lhs0, rem1) ← parseSurfaceCore fuel ts
        let lhs := mark loc ts lhs0
        match rem1 with
        | { kind := .v1 .eqSign, .. } :: { kind := .v1 .lbracket, .. } :: rest => do
            let (A, rem2) ← parseSurfaceExpr fuel rest
            let rem3 ← expectCoreTok .rbracket rem2
            let (rhs, rem4) ← parseSurfaceCore fuel rem3
            .ok (mark loc ts (.path A lhs (mark loc rem3 rhs)), rem4)
        | { kind := .v1 .eqSign, .. } :: rest => do
            let (rhs, rem2) ← parseSurfaceCore fuel rest
            .ok (mark loc ts (.eqPath lhs (mark loc rest rhs)), rem2)
        | _ => .ok (lhs, rem1)

  /-- Parse one parameter group `(x y : A)`, `{x y : A}` or the instance binder `[x y : A]`. -/
  def parseSurfaceParamGroup : Nat → List SurfaceTok → Except FrontErr (List SurfaceParam × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, { kind := .v1 .lparen, .. } :: rest => do
        let (xs, rem1) ← parseIdentPlus fuel rest
        let rem2 ← expectCoreTok .colon rem1
        let (ty, rem3) ← parseSurfaceExpr fuel rem2
        let rem4 ← expectCoreTok .rparen rem3
        .ok (xs.map (fun x => ⟨.explicit, x, ty⟩), rem4)
    | fuel + 1, { kind := .lbrace, .. } :: rest => do
        let (xs, rem1) ← parseIdentPlus fuel rest
        let rem2 ← expectCoreTok .colon rem1
        let (ty, rem3) ← parseSurfaceExpr fuel rem2
        let rem4 ← expectSurfaceTok .rbrace rem3
        .ok (xs.map (fun x => ⟨.implicit, x, ty⟩), rem4)
    | fuel + 1, { kind := .v1 .lbracket, .. } :: rest => do
        let (xs, rem1) ← parseIdentPlus fuel rest
        let rem2 ← expectCoreTok .colon rem1
        let (ty, rem3) ← parseSurfaceExpr fuel rem2
        let rem4 ← expectCoreTok .rbracket rem3
        .ok (xs.map (fun x => ⟨.inst, x, ty⟩), rem4)
    | _, ts => .error (.expectedToken (surfaceTokSpan ts))

  /-- Parse zero or more parameter groups (`(x : A)` / `{x : A}` / `[x : A]`). -/
  def parseSurfaceParams : Nat → List SurfaceTok → Except FrontErr (List SurfaceParam × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts =>
        match ts with
        | { kind := .v1 .lparen, .. } :: _ | { kind := .lbrace, .. } :: _
        | { kind := .v1 .lbracket, .. } :: _ => do
            let (ps, rem1) ← parseSurfaceParamGroup fuel ts
            let (rest, rem2) ← parseSurfaceParams fuel rem1
            .ok (ps ++ rest, rem2)
        | _ => .ok ([], ts)

  /-- Parse one or more lambda parameters: `x`, `(x y : A)`, or `{x y : A}`. -/
  def parseSurfaceLamParams : Nat → List SurfaceTok → Except FrontErr (List (Name × Option SurfaceExpr) × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts =>
        match ts with
        | { kind := .v1 .lparen, .. } :: _ | { kind := .lbrace, .. } :: _ => do
            let (ps, rem1) ← parseSurfaceParamGroup fuel ts
            let more ←
              match rem1 with
              | { kind := .v1 .fatArrow, .. } :: _ => .ok ([], rem1)
              | _ => parseSurfaceLamParams fuel rem1
            .ok (ps.map (fun p => (p.name, some p.ty)) ++ more.1, more.2)
        | { kind := .v1 (.ident x), .. } :: rem1 => do
            let more ←
              match rem1 with
              | { kind := .v1 .fatArrow, .. } :: _ => .ok ([], rem1)
              | _ => parseSurfaceLamParams fuel rem1
            .ok ((x, none) :: more.1, more.2)
        | _ => .error (.expectedToken (surfaceTokSpan ts))

  /-- Parse optional eliminator motive: `_` (`none`) or `(x. Expr)` (`some (x, C)`). -/
  def parseSurfaceOptMotive : Nat → List SurfaceTok → Except FrontErr (Option (Name × SurfaceExpr) × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | _ + 1, { kind := .v1 (.ident ['_']), .. } :: rest => .ok (none, rest)
    | fuel + 1, ts => do
        let rem1 ← expectCoreTok .lparen ts
        let (x, rem2) ← expectSurfaceIdent rem1
        let rem3 ← expectCoreTok .dot rem2
        let (C, rem4) ← parseSurfaceExpr fuel rem3
        let rem5 ← expectCoreTok .rparen rem4
        .ok (some (x, C), rem5)

  /-- Parse zero or more `| Pat => Expr` match branches up to `end`. -/
  def parseSurfaceBranches : Nat → List SurfaceTok → Except FrontErr (List (SurfacePat × SurfaceExpr) × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, { kind := .v1 .pipe, .. } :: rest => do
        let (pat, rem1) ← parseSurfacePat rest
        let rem2 ← expectCoreTok .fatArrow rem1
        let (body, rem3) ← parseSurfaceExpr fuel rem2
        let (more, rem4) ← parseSurfaceBranches fuel rem3
        .ok ((pat, body) :: more, rem4)
    | _ + 1, ts => .ok ([], ts)

  /-- Parse zero or more `, Expr` (the non-zero hypotheses of `ring F, h1, ..., hk`). -/
  def parseSurfaceCommaExprs : Nat → List SurfaceTok → Except FrontErr (List SurfaceExpr × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, { kind := .v1 .comma, .. } :: rest => do
        let (e, rem1) ← parseSurfaceExpr fuel rest
        let (more, rem2) ← parseSurfaceCommaExprs fuel rem1
        .ok (e :: more, rem2)
    | _ + 1, ts => .ok ([], ts)

  /-- Parse one tactic inside `by { ... }` (tactic verbs are contextual identifiers!). -/
  def parseSurfaceTactic : Nat → List SurfaceTok → Except FrontErr (SurfaceTactic × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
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
            let (e, rem) ← parseSurfaceExpr fuel rest; .ok (.exact e, rem)
        | ['r', 'e', 'f', 'i', 'n', 'e'] => do
            let (e, rem) ← parseSurfaceExpr fuel rest; .ok (.refine e, rem)
        | ['a', 'p', 'p', 'l', 'y'] => do
            let (e, rem) ← parseSurfaceExpr fuel rest; .ok (.apply e, rem)
        | ['r', 'f', 'l'] => .ok (.rfl, rest)
        | ['s', 'y', 'm'] => .ok (.sym, rest)
        | ['t', 'r', 'a', 'n', 's'] => do
            let (e, rem) ← parseSurfaceExpr fuel rest; .ok (.trans e, rem)
        | ['a', 'p'] | ['c', 'o', 'n', 'g'] => do
            let (e, rem) ← parseSurfaceExpr fuel rest; .ok (.ap e, rem)
        | ['c', 'a', 's', 'e', 's'] => do
            let (x, rem) ← expectSurfaceIdent rest; .ok (.cases x, rem)
        | ['i', 'n', 'd', 'u', 'c', 't', 'i', 'o', 'n'] => do
            let (x, rem) ← expectSurfaceIdent rest; .ok (.induction x, rem)
        | ['r', 'e', 'w', 'r', 'i', 't', 'e'] =>
            match rest with
            | { kind := .lArrow, .. } :: rem1 => do
                let (p, rem2) ← parseSurfaceExpr fuel rem1; .ok (.rewrite true p, rem2)
            | _ => do
                let (p, rem2) ← parseSurfaceExpr fuel rest; .ok (.rewrite false p, rem2)
        | ['r', 'i', 'n', 'g'] => do
            let (e, rem) ← parseSurfaceExpr fuel rest
            let (hs, rem2) ← parseSurfaceCommaExprs fuel rem
            .ok (.ring e hs, rem2)
        | ['l', 'i', 'n', 'a', 'r', 'i', 't', 'h'] => do
            let (e, rem) ← parseSurfaceExpr fuel rest
            let (hs, rem2) ← parseSurfaceCommaExprs fuel rem
            .ok (.linarith e hs, rem2)
        | _ => .error (.expectedToken sp)
    | _ + 1, { kind := .v1 .kwSplit, .. } :: rest => .ok (.splitGoal, rest)
    | _, ts => .error (.expectedToken (surfaceTokSpan ts))

  /-- Parse `;`-separated tactic list inside `{ ... }`. -/
  def parseSurfaceTactics : Nat → List SurfaceTok → Except FrontErr (List SurfaceTactic × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | _ + 1, { kind := .rbrace, .. } :: rest => .ok ([], rest)
    | fuel + 1, ts => do
        let (tac, rem1) ← parseSurfaceTactic fuel ts
        let withPos (tacs : List SurfaceTactic) := if loc then .at (surfaceTokSpan ts) :: tacs else tacs
        match rem1 with
        | { kind := .semicolon, .. } :: rest => do
            let (more, rem2) ← parseSurfaceTactics fuel rest
            .ok (withPos (tac :: more), rem2)
        | { kind := .rbrace, .. } :: rest => .ok (withPos [tac], rest)
        | _ => .error (.expectedToken (surfaceTokSpan rem1))

  /-- Prefix expressions and applications, core and surface. -/
  def parseSurfaceCore : Nat → List SurfaceTok → Except FrontErr (SurfaceExpr × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts =>
        match ts with
        | { kind := .v1 .kwSum, .. } :: rest => do
            let (A, r1) ← parseSurfaceAtom fuel rest; let (B, r2) ← parseSurfaceAtom fuel r1
            .ok (.binOp .sum A B, r2)
        | { kind := .v1 .kwPi, .. } :: rest => do
            let (ps, r1) ← parseSurfaceParams fuel rest
            -- Instance binders belong to declarations and section `variable` lines only (ADR-19).
            if ps.isEmpty || hasInstParam ps then .error (.expectedToken (surfaceTokSpan rest))
            else do
              let r2 ← expectCoreTok .arrow r1
              let (B, r3) ← parseSurfaceExpr fuel r2
              .ok (ps.foldr (fun p acc => .pi p.mode p.name p.ty acc) B, r3)
        | { kind := .v1 .kwSigma, .. } :: rest => do
            let (ps, r1) ← parseSurfaceParams fuel rest
            if ps.isEmpty || hasInstParam ps then .error (.expectedToken (surfaceTokSpan rest))
            else do
              let r2 ← expectCoreTok .star r1
              let (B, r3) ← parseSurfaceExpr fuel r2
              .ok (ps.foldr (fun p acc => .sigma p.name p.ty acc) B, r3)
        | { kind := .v1 .kwPathP, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest
            let (i, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .dot r2
            let (A, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .rparen r4
            let (a0, r6) ← parseSurfaceAtom fuel r5
            let (a1, r7) ← parseSurfaceAtom fuel r6
            .ok (.pathP i A a0 a1, r7)
        | { kind := .v1 (.ident ['P', 'a', 't', 'h']), .. } :: rest =>
            if match rest with | t :: _ => isSurfaceAtomStart t.kind | [] => false then do
              let (A, r1) ← parseSurfaceAtom fuel rest
              let (a0, r2) ← parseSurfaceAtom fuel r1
              let (a1, r3) ← parseSurfaceAtom fuel r2
              .ok (.path A a0 a1, r3)
            else parseSurfaceApp fuel ts
        | { kind := .v1 .kwU, .. } :: rest => do let (l, r) ← parseSurfaceLvlAtom fuel rest; .ok (.leaf (.u l), r)
        | { kind := .v1 .kwEl, .. } :: rest => do let (a, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .el a, r)
        | { kind := .v1 .kwLift, .. } :: rest => do let (a, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .lift a, r)
        | { kind := .v1 .kwCEmpty, .. } :: rest => do let (l, r) ← parseSurfaceLvlAtom fuel rest; .ok (.leaf (.cEmpty l), r)
        | { kind := .v1 .kwCUnit, .. } :: rest => do let (l, r) ← parseSurfaceLvlAtom fuel rest; .ok (.leaf (.cUnit l), r)
        | { kind := .v1 .kwCBool, .. } :: rest => do let (l, r) ← parseSurfaceLvlAtom fuel rest; .ok (.leaf (.cBool l), r)
        | { kind := .v1 .kwCNat, .. } :: rest => do let (l, r) ← parseSurfaceLvlAtom fuel rest; .ok (.leaf (.cNat l), r)
        | { kind := .v1 .kwCS1, .. } :: rest => do let (l, r) ← parseSurfaceLvlAtom fuel rest; .ok (.leaf (.cS1 l), r)
        | { kind := .v1 .kwCU, .. } :: rest => do
            let (l, r1) ← parseSurfaceLvlAtom fuel rest; let (j, r2) ← parseSurfaceLvlAtom fuel r1
            .ok (.leaf (.cU l j), r2)
        | { kind := .v1 .kwCSum, .. } :: rest => do
            let (a, r1) ← parseSurfaceAtom fuel rest; let (b, r2) ← parseSurfaceAtom fuel r1
            .ok (.binOp .cSum a b, r2)
        | { kind := .v1 .kwList, .. } :: rest => do let (A, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .list A, r)
        | { kind := .v1 .kwCList, .. } :: rest => do let (a, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .cList a, r)
        | { kind := .v1 .kwSusp, .. } :: rest => do let (A, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .susp A, r)
        | { kind := .v1 .kwCSusp, .. } :: rest => do let (a, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .cSusp a, r)
        | { kind := .v1 .kwTrunc, .. } :: rest => do let (A, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .trunc A, r)
        | { kind := .v1 .kwCTrunc, .. } :: rest => do let (a, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .cTrunc a, r)
        | { kind := .v1 .kwId, .. } :: rest => do
            let (A, r1) ← parseSurfaceAtom fuel rest; let (a0, r2) ← parseSurfaceAtom fuel r1
            let (a1, r3) ← parseSurfaceAtom fuel r2
            .ok (.id A a0 a1, r3)
        | { kind := .v1 .kwCId, .. } :: rest => do
            let (a, r1) ← parseSurfaceAtom fuel rest; let (a0, r2) ← parseSurfaceAtom fuel r1
            let (a1, r3) ← parseSurfaceAtom fuel r2
            .ok (.cId a a0 a1, r3)
        | { kind := .v1 .kwIdIn, .. } :: rest => do
            let r1 ← expectCoreTok .lbracket rest; let (φ, r2) ← parseSurfaceCof fuel r1
            let r3 ← expectCoreTok .rbracket r2; let (p, r4) ← parseSurfaceAtom fuel r3
            .ok (.unOp (.idIn φ) p, r4)
        | { kind := .v1 .kwQuot, .. } :: rest => do
            let (A, r1) ← parseSurfaceAtom fuel rest
            let r2 ← expectCoreTok .lparen r1; let (x, r3) ← expectSurfaceIdent r2
            let (y, r4) ← expectSurfaceIdent r3; let r5 ← expectCoreTok .dot r4
            let (R, r6) ← parseSurfaceExpr fuel r5; let r7 ← expectCoreTok .rparen r6
            .ok (.quot A x y R, r7)
        | { kind := .v1 .kwCQuot, .. } :: rest => do
            let (a, r1) ← parseSurfaceAtom fuel rest
            let r2 ← expectCoreTok .lparen r1; let (x, r3) ← expectSurfaceIdent r2
            let (y, r4) ← expectSurfaceIdent r3; let r5 ← expectCoreTok .dot r4
            let (r, r6) ← parseSurfaceExpr fuel r5; let r7 ← expectCoreTok .rparen r6
            .ok (.cQuot a x y r, r7)
        | { kind := .v1 .kwQuotIn, .. } :: rest => do
            let (a, r) ← parseSurfaceAtom fuel rest
            .ok (.unOp .quotIn a, r)
        | { kind := .v1 .kwQuotEq, .. } :: rest => do
            let (a0, r1) ← parseSurfaceAtom fuel rest; let (a1, r2) ← parseSurfaceAtom fuel r1
            let (rel, r3) ← parseSurfaceAtom fuel r2; let (d, r4) ← parseSurfaceDim r3
            .ok (.quotEq a0 a1 rel d, r4)
        | { kind := .v1 .kwQuotTrunc, .. } :: rest => do
            let (x, r1) ← parseSurfaceAtom fuel rest; let (y, r2) ← parseSurfaceAtom fuel r1
            let (p, r3) ← parseSurfaceAtom fuel r2; let (q, r4) ← parseSurfaceAtom fuel r3
            let (dr, r5) ← parseSurfaceDim r4; let (ds, r6) ← parseSurfaceDim r5
            .ok (.quotTrunc x y p q dr ds, r6)
        | { kind := .v1 .kwPushout, .. } :: rest => do
            let (A, r1) ← parseSurfaceAtom fuel rest; let (B, r2) ← parseSurfaceAtom fuel r1
            let (C, r3) ← parseSurfaceAtom fuel r2; let (f, r4) ← parseSurfaceAtom fuel r3
            let (g, r5) ← parseSurfaceAtom fuel r4
            .ok (.pushout A B C f g, r5)
        | { kind := .v1 .kwCPushout, .. } :: rest => do
            let (a, r1) ← parseSurfaceAtom fuel rest; let (b, r2) ← parseSurfaceAtom fuel r1
            let (c, r3) ← parseSurfaceAtom fuel r2; let (f, r4) ← parseSurfaceAtom fuel r3
            let (g, r5) ← parseSurfaceAtom fuel r4
            .ok (.cPushout a b c f g, r5)
        | { kind := .v1 .kwInlP, .. } :: rest => do
            let (a, r) ← parseSurfaceAtom fuel rest
            .ok (.unOp .inlP a, r)
        | { kind := .v1 .kwInrP, .. } :: rest => do
            let (b, r) ← parseSurfaceAtom fuel rest
            .ok (.unOp .inrP b, r)
        | { kind := .v1 .kwGlueP, .. } :: rest => do
            let (a1, r1) ← parseSurfaceAtom fuel rest
            let twoArg : Except FrontErr (SurfaceExpr × List SurfaceTok) := do
              let (d, r2) ← parseSurfaceDim r1
              .ok (.glueP none none a1 d, r2)
            match r1 with
            | t1 :: _ =>
                if isSurfaceAtomStart t1.kind then
                  match parseSurfaceAtom fuel r1 with
                  | .ok (a2, r2) =>
                      match r2 with
                      | t2 :: _ =>
                          if isSurfaceAtomStart t2.kind then do
                            let (a3, r3) ← parseSurfaceAtom fuel r2
                            let (d, r4) ← parseSurfaceDim r3
                            .ok (.glueP (some a1) (some a2) a3 d, r4)
                          else twoArg
                      | [] => twoArg
                  | .error _ => twoArg
                else twoArg
            | [] => twoArg
        | { kind := .v1 .kwCPi, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (x, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .colon r2; let (a, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .rparen r4; let r6 ← expectCoreTok .arrow r5
            let (b, r7) ← parseSurfaceExpr fuel r6
            .ok (.cPi x a b, r7)
        | { kind := .v1 .kwCSigma, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (x, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .colon r2; let (a, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .rparen r4; let r6 ← expectCoreTok .star r5
            let (b, r7) ← parseSurfaceExpr fuel r6
            .ok (.cSigma x a b, r7)
        | { kind := .v1 .kwCPathP, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (i, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .dot r2; let (a, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .rparen r4
            let (a0, r6) ← parseSurfaceAtom fuel r5; let (a1, r7) ← parseSurfaceAtom fuel r6
            .ok (.cPathP i a a0 a1, r7)
        | { kind := .v1 .kwGlue, .. } :: rest => do
            let r1 ← expectCoreTok .lbracket rest; let (φ, r2) ← parseSurfaceCof fuel r1
            let r3 ← expectCoreTok .arrow r2; let r4 ← expectCoreTok .lparen r3
            let (T, r5) ← parseSurfaceExpr fuel r4; let r6 ← expectCoreTok .comma r5
            let (e, r7) ← parseSurfaceExpr fuel r6; let r8 ← expectCoreTok .rparen r7
            let r9 ← expectCoreTok .rbracket r8; let (B, r10) ← parseSurfaceAtom fuel r9
            .ok (.glue φ T e B, r10)
        | { kind := .v1 .kwCGlue, .. } :: rest => do
            let r1 ← expectCoreTok .lbracket rest; let (φ, r2) ← parseSurfaceCof fuel r1
            let r3 ← expectCoreTok .arrow r2; let r4 ← expectCoreTok .lparen r3
            let (t, r5) ← parseSurfaceExpr fuel r4; let r6 ← expectCoreTok .comma r5
            let (e, r7) ← parseSurfaceExpr fuel r6; let r8 ← expectCoreTok .rparen r7
            let r9 ← expectCoreTok .rbracket r8; let (b, r10) ← parseSurfaceAtom fuel r9
            .ok (.cGlue φ t e b, r10)
        | { kind := .v1 .kwGlueTm, .. } :: rest => do
            let r1 ← expectCoreTok .lbracket rest; let (φ, r2) ← parseSurfaceCof fuel r1
            let r3 ← expectCoreTok .arrow r2; let r4 ← expectCoreTok .lparen r3
            let (T, r5) ← parseSurfaceExpr fuel r4; let r6 ← expectCoreTok .comma r5
            let (e, r7) ← parseSurfaceExpr fuel r6; let r8 ← expectCoreTok .comma r7
            let (t, r9) ← parseSurfaceExpr fuel r8; let r10 ← expectCoreTok .rparen r9
            let r11 ← expectCoreTok .rbracket r10
            let (B, r12) ← parseSurfaceAtom fuel r11; let (a, r13) ← parseSurfaceAtom fuel r12
            .ok (.glueTm φ T e t B a, r13)
        | { kind := .v1 .kwUnglue, .. } :: rest => do
            let r1 ← expectCoreTok .lbracket rest; let (φ, r2) ← parseSurfaceCof fuel r1
            let r3 ← expectCoreTok .arrow r2; let (e, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .rbracket r4
            let (B, r6) ← parseSurfaceAtom fuel r5; let (g, r7) ← parseSurfaceAtom fuel r6
            .ok (.unglue φ e B g, r7)
        | { kind := .v1 .kwFun, .. } :: rest => do
            let (ps, r1) ← parseSurfaceLamParams fuel rest
            let r2 ← expectCoreTok .fatArrow r1
            let (body, r3) ← parseSurfaceExpr fuel r2
            .ok (ps.foldr (fun (x, ty?) acc => .lam x ty? acc) body, r3)
        | { kind := .v1 .lt, .. } :: rest => do
            let (i, r1) ← expectSurfaceIdent rest; let r2 ← expectCoreTok .gt r1
            let (body, r3) ← parseSurfaceExpr fuel r2
            .ok (.plam i body, r3)
        | { kind := .v1 .kwFst, .. } :: rest => do
            let (p, r) ← parseSurfaceAtom fuel rest
            parseSurfaceAppTail fuel (.unOp .fst p) r
        | { kind := .v1 .kwSnd, .. } :: rest => do
            let (p, r) ← parseSurfaceAtom fuel rest
            parseSurfaceAppTail fuel (.unOp .snd p) r
        | { kind := .v1 .kwSucc, .. } :: rest => do let (t, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .succ t, r)
        | { kind := .v1 .kwInl, .. } :: rest => do let (t, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .inl t, r)
        | { kind := .v1 .kwInr, .. } :: rest => do let (t, r) ← parseSurfaceAtom fuel rest; .ok (.unOp .inr t, r)
        | { kind := .v1 .kwCons, .. } :: rest => do
            let (h, r1) ← parseSurfaceAtom fuel rest; let (t, r2) ← parseSurfaceAtom fuel r1
            .ok (.binOp .cons h t, r2)
        | { kind := .v1 .kwLoop, .. } :: rest => do let (d, r) ← parseSurfaceDim rest; .ok (.leaf (.loop d), r)
        | { kind := .v1 .kwMerid, .. } :: rest => do
            let (a, r1) ← parseSurfaceAtom fuel rest; let (d, r2) ← parseSurfaceDim r1
            .ok (.unOp (.merid d) a, r2)
        | { kind := .v1 .kwInTrunc, .. } :: rest => do
            let (a, r) ← parseSurfaceAtom fuel rest
            .ok (.unOp .inTrunc a, r)
        | { kind := .v1 .kwSquash, .. } :: rest => do
            let (x, r1) ← parseSurfaceAtom fuel rest
            let (y, r2) ← parseSurfaceAtom fuel r1
            let (d, r3) ← parseSurfaceDim r2
            .ok (.binOp (.squash d) x y, r3)
        | { kind := .v1 .kwEmptyRec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest; let (t, r2) ← parseSurfaceAtom fuel r1
            .ok (.emptyRec m? t, r2)
        | { kind := .v1 .kwBoolRec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest
            let (t, r2) ← parseSurfaceAtom fuel r1; let (u0, r3) ← parseSurfaceAtom fuel r2
            let (u1, r4) ← parseSurfaceAtom fuel r3
            .ok (.boolRec m? t u0 u1, r4)
        | { kind := .v1 .kwNatRec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest
            let (z, r2) ← parseSurfaceAtom fuel r1
            let r3 ← expectCoreTok .lparen r2; let (k, r4) ← expectSurfaceIdent r3
            let (r, r5) ← expectSurfaceIdent r4; let r6 ← expectCoreTok .dot r5
            let (s, r7) ← parseSurfaceExpr fuel r6; let r8 ← expectCoreTok .rparen r7
            let (t, r9) ← parseSurfaceAtom fuel r8
            .ok (.natRec m? z k r s t, r9)
        | { kind := .v1 .kwSumRec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest
            let r2 ← expectCoreTok .lparen r1; let (a, r3) ← expectSurfaceIdent r2
            let r4 ← expectCoreTok .dot r3; let (u, r5) ← parseSurfaceExpr fuel r4
            let r6 ← expectCoreTok .rparen r5
            let r7 ← expectCoreTok .lparen r6; let (b, r8) ← expectSurfaceIdent r7
            let r9 ← expectCoreTok .dot r8; let (v, r10) ← parseSurfaceExpr fuel r9
            let r11 ← expectCoreTok .rparen r10; let (t, r12) ← parseSurfaceAtom fuel r11
            .ok (.sumRec m? a u b v t, r12)
        | { kind := .v1 .kwListRec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest
            let (z, r2) ← parseSurfaceAtom fuel r1
            let r3 ← expectCoreTok .lparen r2; let (h, r4) ← expectSurfaceIdent r3
            let (t, r5) ← expectSurfaceIdent r4; let (r, r6) ← expectSurfaceIdent r5
            let r7 ← expectCoreTok .dot r6; let (c, r8) ← parseSurfaceExpr fuel r7
            let r9 ← expectCoreTok .rparen r8; let (xs, r10) ← parseSurfaceAtom fuel r9
            .ok (.listRec m? z h t r c xs, r10)
        | { kind := .v1 .kwS1Rec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest
            let (b, r2) ← parseSurfaceAtom fuel r1
            let r3 ← expectCoreTok .lparen r2; let (i, r4) ← expectSurfaceIdent r3
            let r5 ← expectCoreTok .dot r4; let (l, r6) ← parseSurfaceExpr fuel r5
            let r7 ← expectCoreTok .rparen r6; let (sc, r8) ← parseSurfaceAtom fuel r7
            .ok (.s1Rec m? b i l sc, r8)
        | { kind := .v1 .kwSuspRec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest
            let (nT, r2) ← parseSurfaceAtom fuel r1
            let (sT, r3) ← parseSurfaceAtom fuel r2
            let r4 ← expectCoreTok .lparen r3; let (a, r5) ← expectSurfaceIdent r4
            let (i, r6) ← expectSurfaceIdent r5; let r7 ← expectCoreTok .dot r6
            let (m, r8) ← parseSurfaceExpr fuel r7
            let r9 ← expectCoreTok .rparen r8; let (sc, r10) ← parseSurfaceAtom fuel r9
            .ok (.suspRec m? nT sT a i m sc, r10)
        | { kind := .v1 .kwTruncRec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest
            let r2 ← expectCoreTok .lparen r1; let (a, r3) ← expectSurfaceIdent r2
            let r4 ← expectCoreTok .dot r3; let (f, r5) ← parseSurfaceExpr fuel r4
            let r6 ← expectCoreTok .rparen r5
            let (sq, r7) ← parseSurfaceAtom fuel r6
            let (sc, r8) ← parseSurfaceAtom fuel r7
            .ok (.truncRec m? a f sq sc, r8)
        | { kind := .v1 .kwIdRec, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (y, r2) ← expectSurfaceIdent r1
            let (p, r3) ← expectSurfaceIdent r2; let r4 ← expectCoreTok .dot r3
            let (C, r5) ← parseSurfaceExpr fuel r4; let r6 ← expectCoreTok .rparen r5
            let (A, r7) ← parseSurfaceAtom fuel r6; let (a0, r8) ← parseSurfaceAtom fuel r7
            let (d, r9) ← parseSurfaceAtom fuel r8; let (e, r10) ← parseSurfaceAtom fuel r9
            .ok (.idRec y p C A a0 d e, r10)
        | { kind := .v1 .kwQuotRec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest
            let r2 ← expectCoreTok .lparen r1; let (a, r3) ← expectSurfaceIdent r2
            let r4 ← expectCoreTok .dot r3; let (f, r5) ← parseSurfaceExpr fuel r4
            let r6 ← expectCoreTok .rparen r5
            let (eq, r7) ← parseSurfaceAtom fuel r6
            let (tr, r8) ← parseSurfaceAtom fuel r7
            let (sc, r9) ← parseSurfaceAtom fuel r8
            .ok (.quotRec m? a f eq tr sc, r9)
        | { kind := .v1 .kwPushoutRec, .. } :: rest => do
            let (m?, r1) ← parseSurfaceOptMotive fuel rest
            let r2 ← expectCoreTok .lparen r1; let (a, r3) ← expectSurfaceIdent r2
            let r4 ← expectCoreTok .dot r3; let (fl, r5) ← parseSurfaceExpr fuel r4
            let r6 ← expectCoreTok .rparen r5
            let r7 ← expectCoreTok .lparen r6; let (b, r8) ← expectSurfaceIdent r7
            let r9 ← expectCoreTok .dot r8; let (fr, r10) ← parseSurfaceExpr fuel r9
            let r11 ← expectCoreTok .rparen r10
            let r12 ← expectCoreTok .lparen r11; let (c, r13) ← expectSurfaceIdent r12
            let (i, r14) ← expectSurfaceIdent r13; let r15 ← expectCoreTok .dot r14
            let (fg, r16) ← parseSurfaceExpr fuel r15; let r17 ← expectCoreTok .rparen r16
            let (sc, r18) ← parseSurfaceAtom fuel r17
            .ok (.pushoutRec m? a fl b fr c i fg sc, r18)
        | { kind := .v1 .kwSplit, .. } :: rest => do
            let r1 ← expectCoreTok .lbracket rest; let (φ, r2) ← parseSurfaceCof fuel r1
            let r3 ← expectCoreTok .arrow r2; let (t, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .pipe r4; let (ψ, r6) ← parseSurfaceCof fuel r5
            let r7 ← expectCoreTok .arrow r6; let (u, r8) ← parseSurfaceExpr fuel r7
            let r9 ← expectCoreTok .rbracket r8
            .ok (.split φ t ψ u, r9)
        | { kind := .v1 .kwCom, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (i, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .dot r2; let (A, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .rparen r4
            let (r, r6) ← parseSurfaceDim r5; let (r', r7) ← parseSurfaceDim r6
            let r8 ← expectCoreTok .lbracket r7; let (φ, r9) ← parseSurfaceCof fuel r8
            let r10 ← expectCoreTok .arrow r9; let (j, r11) ← expectSurfaceIdent r10
            let r12 ← expectCoreTok .dot r11; let (t, r13) ← parseSurfaceExpr fuel r12
            let r14 ← expectCoreTok .rbracket r13; let (b, r15) ← parseSurfaceAtom fuel r14
            .ok (.com i A r r' φ j t b, r15)
        | { kind := .v1 .kwFhcom, .. } :: rest => do
            let (A, r1) ← parseSurfaceAtom fuel rest
            let (r, r2) ← parseSurfaceDim r1; let (r', r3) ← parseSurfaceDim r2
            let r4 ← expectCoreTok .lbracket r3; let (φ, r5) ← parseSurfaceCof fuel r4
            let r6 ← expectCoreTok .arrow r5; let (j, r7) ← expectSurfaceIdent r6
            let r8 ← expectCoreTok .dot r7; let (t, r9) ← parseSurfaceExpr fuel r8
            let r10 ← expectCoreTok .rbracket r9; let (b, r11) ← parseSurfaceAtom fuel r10
            .ok (.fhcom A r r' φ j t b, r11)
        | { kind := .v1 .kwCoe, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (i, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .dot r2; let (A, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .rparen r4
            let (r, r6) ← parseSurfaceDim r5; let (r', r7) ← parseSurfaceDim r6
            let (b, r8) ← parseSurfaceAtom fuel r7
            .ok (.coe i A r r' b, r8)
        | { kind := .v1 .kwCoeSusp, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (i, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .dot r2; let (A, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .rparen r4
            let (r, r6) ← parseSurfaceDim r5; let (r', r7) ← parseSurfaceDim r6
            let (b, r8) ← parseSurfaceAtom fuel r7
            .ok (.coeSusp i A r r' b, r8)
        | { kind := .v1 .kwCoeTrunc, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (i, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .dot r2; let (A, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .rparen r4
            let (r, r6) ← parseSurfaceDim r5; let (r', r7) ← parseSurfaceDim r6
            let (b, r8) ← parseSurfaceAtom fuel r7
            .ok (.coeTrunc i A r r' b, r8)
        | { kind := .v1 .kwCoeId, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (i, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .dot r2; let (A, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .comma r4; let (a0, r6) ← parseSurfaceExpr fuel r5
            let r7 ← expectCoreTok .comma r6; let (a1, r8) ← parseSurfaceExpr fuel r7
            let r9 ← expectCoreTok .rparen r8
            let (r, r10) ← parseSurfaceDim r9; let (r', r11) ← parseSurfaceDim r10
            let (b, r12) ← parseSurfaceAtom fuel r11
            .ok (.coeId i A a0 a1 r r' b, r12)
        | { kind := .v1 .kwCoeQuot, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (i, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .dot r2; let (A, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .comma r4
            let r6 ← expectCoreTok .lparen r5; let (x, r7) ← expectSurfaceIdent r6
            let (y, r8) ← expectSurfaceIdent r7; let r9 ← expectCoreTok .dot r8
            let (R, r10) ← parseSurfaceExpr fuel r9; let r11 ← expectCoreTok .rparen r10
            let r12 ← expectCoreTok .rparen r11
            let (r, r13) ← parseSurfaceDim r12; let (r', r14) ← parseSurfaceDim r13
            let (b, r15) ← parseSurfaceAtom fuel r14
            .ok (.coeQuot i A x y R r r' b, r15)
        | { kind := .v1 .kwCoePushout, .. } :: rest => do
            let r1 ← expectCoreTok .lparen rest; let (i, r2) ← expectSurfaceIdent r1
            let r3 ← expectCoreTok .dot r2; let (A, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectCoreTok .comma r4; let (B, r6) ← parseSurfaceExpr fuel r5
            let r7 ← expectCoreTok .comma r6; let (C, r8) ← parseSurfaceExpr fuel r7
            let r9 ← expectCoreTok .comma r8; let (f, r10) ← parseSurfaceExpr fuel r9
            let r11 ← expectCoreTok .comma r10; let (g, r12) ← parseSurfaceExpr fuel r11
            let r13 ← expectCoreTok .rparen r12
            let (r, r14) ← parseSurfaceDim r13; let (r', r15) ← parseSurfaceDim r14
            let (b, r16) ← parseSurfaceAtom fuel r15
            .ok (.coePushout i A B C f g r r' b, r16)
        | { kind := .v1 .kwHcom, .. } :: rest => do
            let (A, r1) ← parseSurfaceAtom fuel rest
            let (r, r2) ← parseSurfaceDim r1; let (r', r3) ← parseSurfaceDim r2
            let r4 ← expectCoreTok .lbracket r3; let (φ, r5) ← parseSurfaceCof fuel r4
            let r6 ← expectCoreTok .arrow r5; let (j, r7) ← expectSurfaceIdent r6
            let r8 ← expectCoreTok .dot r7; let (t, r9) ← parseSurfaceExpr fuel r8
            let r10 ← expectCoreTok .rbracket r9; let (b, r11) ← parseSurfaceAtom fuel r10
            .ok (.hcom A r r' φ j t b, r11)
        | { kind := .kwLet, .. } :: rest => do
            let (x, r1) ← expectSurfaceIdent rest
            let (ty?, r2) ←
              match r1 with
              | { kind := .v1 .colon, .. } :: r1' => do
                  let (A, r1'') ← parseSurfaceExpr fuel r1'; .ok (some A, r1'')
              | _ => .ok (none, r1)
            let r3 ← expectCoreTok .colonEq r2
            let (eVal, r4) ← parseSurfaceExpr fuel r3
            let r5 ← expectSurfaceTok .kwIn r4
            let (body, r6) ← parseSurfaceExpr fuel r5
            .ok (.letIn x ty? eVal body, r6)
        | { kind := .kwMatch, .. } :: rest => do
            let (sc, r1) ← parseSurfaceExpr fuel rest
            let (m?, r2) ←
              match r1 with
              | { kind := .kwReturn, .. } :: r1' => parseSurfaceOptMotive fuel r1'
              | _ => .ok (none, r1)
            let r3 ← expectSurfaceTok .kwWith r2
            let (brs, r4) ← parseSurfaceBranches fuel r3
            let r5 ← expectSurfaceTok .kwEnd r4
            .ok (.matchExpr sc m? brs, r5)
        | { kind := .kwBy, .. } :: rest => do
            let r1 ← expectSurfaceTok .lbrace rest
            let (tacs, r2) ← parseSurfaceTactics fuel r1
            .ok (.byTactics tacs, r2)
        | _ => parseSurfaceApp fuel ts

  /-- Left-associative application & postfix path application `f u @ r`. -/
  def parseSurfaceApp : Nat → List SurfaceTok → Except FrontErr (SurfaceExpr × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts => do
        let (hd, rem1) ← parseSurfaceAtom fuel ts
        parseSurfaceAppTail fuel hd rem1

  def parseSurfaceAppTail : Nat → SurfaceExpr → List SurfaceTok → Except FrontErr (SurfaceExpr × List SurfaceTok)
    | 0, _, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, acc, ts =>
        match ts with
        | { kind := .v1 .atSign, .. } :: rest => do
            let (r, rem1) ← parseSurfaceDim rest
            parseSurfaceAppTail fuel (.unOp (.papp r) acc) rem1
        | { kind := .lbrace, .. } :: { kind := .lbrace, .. } :: rest => do
            -- `f {{e}}`: an explicit instance argument (ADR-19)
            let (arg, rem1) ← parseSurfaceExpr fuel rest
            let rem2 ← expectSurfaceTok .rbrace rem1
            let rem3 ← expectSurfaceTok .rbrace rem2
            parseSurfaceAppTail fuel (.app (if loc then acc.unmark else acc) (.unOp .instArg arg)) rem3
        | t :: _ =>
            if isSurfaceAtomStart t.kind then do
              let (arg, rem1) ← parseSurfaceAtom fuel ts
              parseSurfaceAppTail fuel (.app (if loc then acc.unmark else acc) arg) rem1
            else .ok (acc, ts)
        | [] => .ok (acc, [])

  /-- Postfix `.field` projection chain on any parsed atom (`M10.3`). -/
  def parseSurfaceProjTail : Nat → SurfaceExpr → List SurfaceTok → Except FrontErr (SurfaceExpr × List SurfaceTok)
    | 0, _, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, acc, { kind := .v1 .dot, .. } :: { kind := .v1 (.ident f), .. } :: rest =>
        parseSurfaceProjTail fuel (.proj (if loc then acc.unmark else acc) f) rest
    | _ + 1, acc, ts => .ok (acc, ts)

  /-- Atomic core + surface expression (with postfix `.field` projections). -/
  def parseSurfaceAtom : Nat → List SurfaceTok → Except FrontErr (SurfaceExpr × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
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
              let (h, r) ← expectSurfaceIdent rest; .ok (.hole (some h), r)
          | { kind := .v1 .atSign, .. } :: rest => do
              let (segs, r1) ← parseSurfaceModName fuel rest
              let (lvls?, r2) ← parseSurfaceOptLvlInst fuel r1
              match segs.reverse with
              | [] => .error (.expectedIdent (surfaceTokSpan rest))
              | [x] => .ok (.noImpVar x lvls?, r2)
              | x :: revMod => .ok (.noImpQVar revMod.reverse x lvls?, r2)
          | { kind := .v1 (.ident x), .. } :: rest => do
              let (xs, rem1) ← parseSurfaceDotNames fuel rest
              let (lvls?, rem2) ← parseSurfaceOptLvlInst fuel rem1
              match (x :: xs).reverse with
              | [] => .ok (.var x lvls?, rem2)
              | [single] => .ok (.var single lvls?, rem2)
              | last :: revMod => .ok (.qvar revMod.reverse last lvls?, rem2)
          | { kind := .v1 .lparen, .. } :: rest => do
              let (e1, r1) ← parseSurfaceExpr fuel rest
              match r1 with
              | { kind := .v1 .comma, .. } :: r2 => do
                  let (e2, r3) ← parseSurfaceExpr fuel r2
                  let r4 ← expectCoreTok .rparen r3
                  .ok (.binOp .pair e1 e2, r4)
              | { kind := .v1 .colon, .. } :: r2 => do
                  let (ty, r3) ← parseSurfaceExpr fuel r2
                  let r4 ← expectCoreTok .rparen r3
                  .ok (.binOp .ann e1 ty, r4)
              | { kind := .v1 .rparen, .. } :: r2 => .ok (e1, r2)
              | _ => .error (.expectedToken (surfaceTokSpan r1))
          | _ => .error (.expectedToken (surfaceTokSpan ts))
        let (e, rem1) ← parseSurfaceProjTail fuel base rem
        .ok (mark loc ts e, rem1)
end

/-! ## 3. Declaration, Structure, Module & Multi-Module Graph Loader -/

private def extractStructParentHead : SurfaceExpr → Option (Option ModName × Name)
  | .app f _ => extractStructParentHead f
  | .var nm _ | .noImpVar nm _ => some (none, nm)
  | .qvar mod nm _ | .noImpQVar mod nm _ => some (some mod, nm)
  | _ => none

private def parseSurfaceStructParents : Nat → List SurfaceTok → Except FrontErr (List SurfaceStructParent × List SurfaceTok)
  | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
  | fuel + 1, ts => do
      let sp := surfaceTokSpan ts
      let (p, r1) ←
        match ts with
        | { kind := .v1 (.ident fn), .. } :: { kind := .v1 .colon, .. } :: rest => do
            let (pTy, r1) ← parseSurfaceExpr loc fuel rest
            match extractStructParentHead (if loc then pTy.unmark else pTy) with
            | some (pm?, pn) => .ok ({ span := sp, fieldName := fn, parentMod? := pm?, parentName := pn, ty := pTy }, r1)
            | none => .error (.expectedIdent sp)
        | _ => do
            let (pTy, r1) ← parseSurfaceExpr loc fuel ts
            match extractStructParentHead (if loc then pTy.unmark else pTy) with
            | some (pm?, pn) =>
                .ok ({ span := sp, fieldName := defaultParentFieldName pn, parentMod? := pm?, parentName := pn, ty := pTy }, r1)
            | none => .error (.expectedIdent sp)
      match r1 with
      | { kind := .v1 .comma, .. } :: r2 => do
          let (more, r3) ← parseSurfaceStructParents fuel r2
          .ok (p :: more, r3)
      | _ => .ok ([p], r1)

private def parseSurfaceStructFields : Nat → List SurfaceTok → Except FrontErr (List SurfaceStructField × List SurfaceTok)
  | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
  | _ + 1, { kind := .kwEnd, .. } :: rest => .ok ([], rest)
  | fuel + 1, ts => do
      let sp := surfaceTokSpan ts
      let (fn, r1) ← expectSurfaceIdent ts
      let r2 ← expectCoreTok .colon r1
      let (fty, r3) ← parseSurfaceExpr loc fuel r2
      let fld : SurfaceStructField := { span := sp, name := fn, ty := fty }
      match r3 with
      | { kind := .semicolon, .. } :: r4 => do
          let (more, r5) ← parseSurfaceStructFields fuel r4
          .ok (fld :: more, r5)
      | { kind := .kwEnd, .. } :: r4 => .ok ([fld], r4)
      | _ => .error (.expectedToken (surfaceTokSpan r3))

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

private def kwQualifiedChars : Name := ['q', 'u', 'a', 'l', 'i', 'f', 'i', 'e', 'd']
private def kwAsChars : Name := ['a', 's']
private def kwHidingChars : Name := ['h', 'i', 'd', 'i', 'n', 'g']

private def parseSurfaceImportNameListRest : Nat → List SurfaceTok → Except FrontErr (List Name × List SurfaceTok)
  | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
  | fuel + 1, { kind := .v1 .comma, .. } :: rest => do
      let (x, r1) ← expectSurfaceIdent rest
      let (more, r2) ← parseSurfaceImportNameListRest fuel r1
      .ok (x :: more, r2)
  | _ + 1, { kind := .v1 .rparen, .. } :: rest => .ok ([], rest)
  | _ + 1, ts => .error (.expectedToken (surfaceTokSpan ts))

private def parseSurfaceImportNameList (fuel : Nat) : List SurfaceTok → Except FrontErr (List Name × List SurfaceTok)
  | { kind := .v1 .rparen, .. } :: rest => .ok ([], rest)
  | ts => do
      let (x, r1) ← expectSurfaceIdent ts
      let (more, r2) ← parseSurfaceImportNameListRest fuel r1
      .ok (x :: more, r2)

/-- Parse surface import declarations supporting plain, aliased (`as Alias`), selective (`(a, b)`),
    excluding (`hiding (a, b)`), and `qualified` imports (`Phase 11.4`).
    `qualified`, `as`, and `hiding` are purely contextual and remain ordinary identifiers elsewhere. -/
def parseSurfaceImportSpecs : Nat → List SurfaceTok → Except FrontErr (List SurfaceImportSpec × List SurfaceTok)
  | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
  | fuel + 1, { kind := .v1 .kwImport, span := sp } :: rest => do
      let (isQual, r0) :=
        match rest with
        | { kind := .v1 (.ident x), .. } :: next@{ kind := .v1 (.ident _), .. } :: rRest =>
            if nameEq x kwQualifiedChars then (true, next :: rRest) else (false, rest)
        | _ => (false, rest)
      let (imp, r1) ← parseSurfaceModName fuel r0
      let (alias?, r2) ←
        match r1 with
        | { kind := .v1 (.ident x), .. } :: r1' =>
            if nameEq x kwAsChars then do
              let (al, r1'') ← parseSurfaceModName fuel r1'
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
              let (ns, r2'') ← parseSurfaceImportNameList fuel r2'
              .ok (.only ns, r2'')
          | { kind := .v1 (.ident x), .. } :: r2' =>
              if nameEq x kwHidingChars then do
                let r2p ← expectCoreTok .lparen r2'
                let (ns, r2'') ← parseSurfaceImportNameList fuel r2p
                .ok (.hiding ns, r2'')
              else .ok (.all, r2)
          | _ => .ok (.all, r2)
      let (more, r4) ← parseSurfaceImportSpecs fuel r3
      .ok ({ span := sp, mod := imp, alias? := alias?, filter := filt } :: more, r4)
  | _ + 1, ts => .ok ([], ts)

private def addModAliasesChecked (acc : List (ModName × ModName)) :
    List SurfaceImportSpec → Except FrontErr (List (ModName × ModName))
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
def buildModAliasesChecked (curMod : ModName) (specs : List SurfaceImportSpec) :
    Except FrontErr (List (ModName × ModName)) :=
  let base : List (ModName × ModName) := (curMod, curMod) :: specs.map (fun s => (s.mod, s.mod))
  addModAliasesChecked base specs

private theorem addModAliasesChecked_consistent
    {acc aliases : List (ModName × ModName)} {specs : List SurfaceImportSpec}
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
theorem buildModAliasesChecked_consistent {curMod : ModName} {specs : List SurfaceImportSpec}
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

private def parseSurfaceIdentListRest : Nat → List SurfaceTok → Except FrontErr (List Name × List SurfaceTok)
  | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
  | fuel + 1, { kind := .v1 (.ident x), .. } :: rest => do
      let (more, r1) ← parseSurfaceIdentListRest fuel rest
      .ok (x :: more, r1)
  | _ + 1, ts => .ok ([], ts)

private def parseSurfaceIdentList1 (fuel : Nat) (ts : List SurfaceTok) : Except FrontErr (List Name × List SurfaceTok) := do
  let (x, r1) ← expectSurfaceIdent ts
  let (more, r2) ← parseSurfaceIdentListRest fuel r1
  .ok (x :: more, r2)

mutual
  /-- Parse the shared `name (.<lvls>)? <params> : <retTy> := <body>` tail of `def`/`opaque`/`theorem` (#148). -/
  def parseSurfaceBodyDecl (sp : Span) (kind : SDeclKind) (fuel : Nat)
      (rest : List SurfaceTok) : Except FrontErr (SurfaceItem × List SurfaceTok) := do
    let (nm, r0) ← expectSurfaceIdent rest
    let (lps, r1) ← parseSurfaceOptLvlParams fuel r0
    let (ps, r2) ← parseSurfaceParams loc fuel r1
    let r3 ← expectCoreTok .colon r2
    let (retTy, r4) ← parseSurfaceExpr loc fuel r3
    let r5 ← expectCoreTok .colonEq r4
    let (body, r6) ← parseSurfaceExpr loc fuel r5
    .ok (.decl { span := sp, kind := kind, name := nm, levelParams := lps, params := ps, retTy := retTy, body := some body }, r6)

  /-- Parse one top-level or section-scoped `SurfaceItem` (`def`/`opaque`/`theorem`/`axiom`/`structure`/
      `universe`/`variable`/`include`/`section ... end`). -/
  def parseSurfaceItem : Nat → List SurfaceTok → Except FrontErr (SurfaceItem × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | fuel + 1, ts =>
        match ts with
        | { kind := .v1 .kwDef, span := sp } :: rest => parseSurfaceBodyDecl sp .defDecl fuel rest
        -- `instance def`: a declared instance (ADR-19 rule 4).
        | { kind := .kwInstance, span := sp } :: { kind := .v1 .kwDef, .. } :: rest => do
            let (it, r) ← parseSurfaceBodyDecl sp .defDecl fuel rest
            match it with
            | .decl d => .ok (.decl { d with isInstance := true }, r)
            | _ => .ok (it, r)
        | { kind := .v1 .kwOpaque, span := sp } :: rest => parseSurfaceBodyDecl sp .opaqueDecl fuel rest
        | { kind := .v1 .kwTheorem, span := sp } :: rest => parseSurfaceBodyDecl sp .theoremDecl fuel rest
        | { kind := .v1 .kwAxiom, span := sp } :: rest => do
            let (nm, r0) ← expectSurfaceIdent rest
            let (lps, r1) ← parseSurfaceOptLvlParams fuel r0
            let (ps, r2) ← parseSurfaceParams loc fuel r1
            let r3 ← expectCoreTok .colon r2
            let (retTy, r4) ← parseSurfaceExpr loc fuel r3
            .ok (.decl { span := sp, kind := .axiomDecl, name := nm, levelParams := lps, params := ps, retTy := retTy, body := none }, r4)
        | { kind := .kwStructure, span := sp } :: rest => do
            let (nm, r0) ← expectSurfaceIdent rest
            let (lps, r1) ← parseSurfaceOptLvlParams fuel r0
            let (ps, r2) ← parseSurfaceParams loc fuel r1
            if hasInstParam ps then throw (.expectedToken (surfaceTokSpan r1))
            let r3 ← expectCoreTok .colon r2
            let (retTy, r4) ← parseSurfaceExpr loc fuel r3
            let (parents, r5) ←
              match r4 with
              | { kind := .kwExtends, .. } :: r4' => parseSurfaceStructParents loc fuel r4'
              | _ => .ok ([], r4)
            let r6 ← expectSurfaceTok .kwWhere r5
            let (fields, r7) ← parseSurfaceStructFields loc fuel r6
            let paramNames := ps.map (·.name)
            checkStructParamNames sp [] paramNames
            let allFieldNames := parents.map (·.fieldName) ++ fields.map (·.name)
            checkStructFieldNames sp paramNames [] allFieldNames
            let sd : SurfaceStructDecl :=
              { span := sp, name := nm, levelParams := lps, params := ps,
                retTy := retTy, parents := parents, fields := fields }
            .ok (.structDecl sd, r7)
        | { kind := .kwUniverse, span := sp } :: rest => do
            let (ns, r1) ← parseSurfaceIdentList1 fuel rest
            .ok (.universeDir sp ns, r1)
        | { kind := .kwVariable, span := sp } :: rest => do
            let (ps, r1) ← parseSurfaceParams loc fuel rest
            if ps.isEmpty then .error (.expectedToken sp)
            else .ok (.variableDir sp ps, r1)
        | { kind := .kwInclude, span := sp } :: rest => do
            let (ns, r1) ← parseSurfaceIdentList1 fuel rest
            .ok (.includeDir sp ns, r1)
        | { kind := .kwSection, span := sp } :: rest => do
            let (secName?, r1) :=
              match rest with
              | { kind := .v1 (.ident nm), .. } :: r0 => (some nm, r0)
              | _ => (none, rest)
            let (subItems, r2) ← parseSurfaceSectionItems sp secName? fuel r1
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
            | _ => .error (.expectedToken (surfaceTokSpan r2))
        | _ => .error (.expectedToken (surfaceTokSpan ts))

  /-- Parse items inside a `section ... end` block, stopping before the matching `end`.
      `openSp` and `secName?` are the `section` keyword's span and name, reported if the file
      ends before the `end`. -/
  def parseSurfaceSectionItems (openSp : Span) (secName? : Option Name) :
      Nat → List SurfaceTok → Except FrontErr (List SurfaceItem × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | _ + 1, ts@({ kind := .kwEnd, .. } :: _) => .ok ([], ts)
    | _ + 1, [] => .error (.unclosedSection openSp secName?)
    | fuel + 1, ts => do
        let (it, r1) ← parseSurfaceItem fuel ts
        let (more, r2) ← parseSurfaceSectionItems openSp secName? fuel r1
        .ok (it :: more, r2)

  /-- Parse top-level items to end-of-file. -/
  def parseSurfaceItems : Nat → List SurfaceTok → Except FrontErr (List SurfaceItem × List SurfaceTok)
    | 0, ts => .error (.parseFuelExhausted (surfaceTokSpan ts))
    | _ + 1, [] => .ok ([], [])
    | fuel + 1, ts => do
        let (it, r1) ← parseSurfaceItem fuel ts
        let (more, r2) ← parseSurfaceItems fuel r1
        .ok (it :: more, r2)
end

/-- The module that `ts` spells, with positions marked if `loc` is set. -/
def parseSurfaceModuleTokens (ts : List SurfaceTok) : Except FrontErr SurfaceModule := do
  let fuel := ts.length * 4 + 64
  let r1 ← expectCoreTok .kwModule ts
  let (mname, r2) ← parseSurfaceModName fuel r1
  let (specs, r3) ← parseSurfaceImportSpecs fuel r2
  let (items, r4) ← parseSurfaceItems loc fuel r3
  match r4 with
  | [] => do
      let modAliases ← buildModAliasesChecked mname specs
      let imps := specs.map fun s => (s.span, s.mod)
      let decls ← expandSectionItems (rewriteKnownModItems modAliases items)
      .ok { name := mname, imports := imps, importSpecs := specs, decls := decls }
  | t :: _ => .error (.trailingTokens t.span)

end Located

/-- `cs` in three bytes a character. A list of characters takes 24. -/
def packChars (cs : List Char) : ByteArray :=
  cs.foldl (fun b c => ((b.push c.toNat.toUInt8).push (c.toNat / 256).toUInt8).push (c.toNat / 65536).toUInt8)
    (ByteArray.emptyWithCapacity (3 * cs.length))

/-- The first `n` characters of `packChars cs`, followed by `acc`. -/
def unpackChars (b : ByteArray) : (n : Nat) → (acc : List Char := []) → List Char
  | 0, acc => acc
  | n + 1, acc =>
      let byte (i : Nat) : Nat := ((b[3 * n + i]?).getD 0).toNat
      unpackChars b n (Char.ofNat (byte 0 + 256 * byte 1 + 65536 * byte 2) :: acc)

/-- The module that the packed source `src` spells, with positions marked. -/
def parseLocated (src : ByteArray) : Except FrontErr SurfaceModule := do
  parseSurfaceModuleTokens true (← lexSurfaceChars (unpackChars src (src.size / 3)))

/-- `decls`, the declarations from the `i`-th on of the module with the packed source `src`, each
    with its located copy: the declaration at the same place in the parse with marks. -/
def attachLocated (src : ByteArray) (i : Nat) : List SurfaceDecl → List SurfaceDecl
  | [] => []
  | d :: ds =>
      { d with
        located := fun _ =>
          match parseLocated src with
          | .ok m => m.decls[i]?.map fun e => { params := e.params, retTy := e.retTy, body := e.body }
          | .error _ => none } :: attachLocated src (i + 1) ds

def parseSurfaceChars (cs : List Char) : Except FrontErr SurfaceModule := do
  let toks ← lexSurfaceChars cs
  let m ← parseSurfaceModuleTokens false toks
  .ok { m with decls := attachLocated (packChars cs) 0 m.decls }

def hasLoadedSurface (acc : List SurfaceModule) (mod : ModName) : Bool :=
  match acc with
  | [] => false
  | m :: rest => if modNameEq m.name mod then true else hasLoadedSurface rest mod

theorem hasLoadedSurface_true_iff {acc : List SurfaceModule} {mod : ModName} :
    hasLoadedSurface acc mod = true ↔ ∃ m ∈ acc, m.name = mod := by
  induction acc with
  | nil => simp [hasLoadedSurface]
  | cons hd tl ih =>
      simp only [hasLoadedSurface]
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

theorem hasLoadedSurface_false_iff {acc : List SurfaceModule} {mod : ModName} :
    hasLoadedSurface acc mod = false ↔ ∀ m ∈ acc, m.name ≠ mod := by
  constructor
  · intro h m hm hnm
    have ht : hasLoadedSurface acc mod = true := hasLoadedSurface_true_iff.mpr ⟨m, hm, hnm⟩
    rw [ht] at h; cases h
  · intro hall
    cases h : hasLoadedSurface acc mod with
    | false => rfl
    | true =>
        obtain ⟨m, hm, hnm⟩ := hasLoadedSurface_true_iff.mp h
        exact False.elim (hall m hm hnm)

/-- Surface source parsing relation (`docs/design/elaborator.md`, ADR-07):
    the total surface parser parses character stream `cs` cleanly to `m`. -/
def ParsesSurfaceCharSource (cs : List Char) (m : SurfaceModule) : Prop :=
  parseSurfaceChars cs = .ok m

/-- Reverse-topological invariant for a loaded surface module list: every module parses
    cleanly from `files`, has a distinct `ModName`, and has all its imports
    already present strictly deeper in the tail. -/
inductive SurfaceRevTopoOk (files : ModName → Option (List Char)) : List SurfaceModule → Prop where
  | nil : SurfaceRevTopoOk files []
  | cons {m : SurfaceModule} {rest : List SurfaceModule} :
      (∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m) →
      (∀ m' ∈ rest, m'.name ≠ m.name) →
      (∀ sp imp, (sp, imp) ∈ m.imports → ∃ m' ∈ rest, m'.name = imp) →
      SurfaceRevTopoOk files rest →
      SurfaceRevTopoOk files (m :: rest)

/-- Declarative validity of a loaded surface module graph in forward topological order
    (imports strictly before importers, rooted at `root`). -/
def SurfaceModuleGraphValid (files : ModName → Option (List Char)) (root : ModName)
    (mods : List SurfaceModule) : Prop :=
  SurfaceRevTopoOk files mods.reverse ∧ (∃ m ∈ mods, m.name = root)

theorem SurfaceRevTopoOk.all_parse {files : ModName → Option (List Char)} :
    ∀ {revMods : List SurfaceModule}, SurfaceRevTopoOk files revMods →
      ∀ m ∈ revMods, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m
  | [], _, _, h => nomatch h
  | _ :: _, .cons hp _ _ hrest, m', hm' => by
      cases List.mem_cons.mp hm' with
      | inl heq => subst heq; exact hp
      | inr htail => exact hrest.all_parse m' htail

theorem SurfaceModuleGraphValid.all_parse {files : ModName → Option (List Char)} {root : ModName}
    {mods : List SurfaceModule} (hv : SurfaceModuleGraphValid files root mods) :
    ∀ m ∈ mods, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m := by
  intro m hm
  exact hv.1.all_parse m (List.mem_reverse.mpr hm)

/-- Load a list of imported surface module names sequentially using `step`. -/
def loadSurfaceModList (step : List SurfaceModule → ModName → Except FrontErr (List SurfaceModule)) :
    List SurfaceModule → List (Span × ModName) → Except FrontErr (List SurfaceModule)
  | acc, [] => .ok acc
  | acc, (_, imp) :: rest => do
      let acc' ← step acc imp
      loadSurfaceModList step acc' rest

/-- Fuel-bounded DFS topological surface module loader (non-mutual, structurally recursive on `fuel`). -/
def loadSurfaceMod : Nat → (ModName → Option (List Char)) → List ModName → List SurfaceModule →
    ModName → Except FrontErr (List SurfaceModule)
  | 0, _, _, _, mod => .error (.loadFuelExhausted mod)
  | fuel + 1, files, visiting, acc, mod =>
      if hasLoadedSurface acc mod then .ok acc
      else if memMod mod visiting then .error (.importCycle mod)
      else
        match files mod with
        | none => .error (.missingModule mod)
        | some cs => do
            let m ← (parseSurfaceChars cs).mapError (fun e => .inModule mod (e.withEofSpan (eofSpan cs)))
            if modNameEq m.name mod then do
              let acc' ← loadSurfaceModList (loadSurfaceMod fuel files (mod :: visiting)) acc m.imports
              .ok (m :: acc')
            else
              .error (.moduleNameMismatch mod m.name)

private theorem loadSurfaceModList_sound
    {files : ModName → Option (List Char)}
    {visiting : List ModName}
    {step : List SurfaceModule → ModName → Except FrontErr (List SurfaceModule)}
    (hstep : ∀ {acc acc' : List SurfaceModule} {mod : ModName},
      SurfaceRevTopoOk files acc →
      (∀ v ∈ visiting, ∀ m ∈ acc, m.name ≠ v) →
      step acc mod = .ok acc' →
      SurfaceRevTopoOk files acc' ∧
      (∀ m ∈ acc, m ∈ acc') ∧
      (∀ v ∈ visiting, ∀ m ∈ acc', m.name ≠ v) ∧
      (∃ m ∈ acc', m.name = mod)) :
    ∀ {imps : List (Span × ModName)} {acc acc' : List SurfaceModule},
      SurfaceRevTopoOk files acc →
      (∀ v ∈ visiting, ∀ m ∈ acc, m.name ≠ v) →
      loadSurfaceModList step acc imps = .ok acc' →
      SurfaceRevTopoOk files acc' ∧
      (∀ m ∈ acc, m ∈ acc') ∧
      (∀ v ∈ visiting, ∀ m ∈ acc', m.name ≠ v) ∧
      (∀ sp imp, (sp, imp) ∈ imps → ∃ m ∈ acc', m.name = imp)
  | [], acc, acc', htop, hvis, h => by
      simp only [loadSurfaceModList, Except.ok.injEq] at h
      subst h
      exact ⟨htop, fun _ hm => hm, hvis, fun _ _ hm => nomatch hm⟩
  | (sp0, imp0) :: rest, acc, acc', htop, hvis, h => by
      simp only [loadSurfaceModList] at h
      obtain ⟨acc1, h1, h2⟩ := except_bind_ok h
      obtain ⟨htop1, hsub1, hvis1, hhas1⟩ := hstep htop hvis h1
      obtain ⟨htop2, hsub2, hvis2, himps2⟩ := loadSurfaceModList_sound hstep htop1 hvis1 h2
      refine ⟨htop2, fun m hm => hsub2 m (hsub1 m hm), hvis2, ?_⟩
      intro sp imp hmem
      cases List.mem_cons.mp hmem with
      | inl heq =>
          injection heq with _ himp; subst himp
          obtain ⟨m, hm, hnm⟩ := hhas1
          exact ⟨m, hsub2 m hm, hnm⟩
      | inr htail => exact himps2 sp imp htail

private theorem loadSurfaceMod_sound (fuel : Nat) (files : ModName → Option (List Char)) :
    ∀ {visiting : List ModName} {acc acc' : List SurfaceModule} {mod : ModName},
      SurfaceRevTopoOk files acc →
      (∀ v ∈ visiting, ∀ m ∈ acc, m.name ≠ v) →
      loadSurfaceMod fuel files visiting acc mod = .ok acc' →
      SurfaceRevTopoOk files acc' ∧
      (∀ m ∈ acc, m ∈ acc') ∧
      (∀ v ∈ visiting, ∀ m ∈ acc', m.name ≠ v) ∧
      (∃ m ∈ acc', m.name = mod) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
      intro visiting acc acc' mod htop hvis h
      simp only [loadSurfaceMod] at h
      cases hloaded : hasLoadedSurface acc mod with
      | true =>
          rw [hloaded] at h; simp only [↓reduceIte, Except.ok.injEq] at h; subst h
          exact ⟨htop, fun _ hm => hm, hvis, hasLoadedSurface_true_iff.mp hloaded⟩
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
                        | inl heq => subst heq; exact hasLoadedSurface_false_iff.mp hloaded m' hm'
                        | inr htail => exact hvis v htail m' hm'
                      obtain ⟨htop1, hsub1, hvis1, hhasImps⟩ :=
                        loadSurfaceModList_sound (fun ht hv hs => ih ht hv hs) htop hvis' hImps
                      have hfresh : ∀ m' ∈ acc1, m'.name ≠ m.name := by
                        rw [hmName]; exact hvis1 mod (List.mem_cons_self ..)
                      have hparsed : ∃ cs', files m.name = some cs' ∧ ParsesSurfaceCharSource cs' m := by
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

/-- Load an acyclic topological list of `SurfaceModule`s (imports strictly before importers). -/
def loadSurfaceModuleGraph (fuel : Nat) (files : ModName → Option (List Char)) (root : ModName) :
    Except FrontErr (List SurfaceModule) := do
  let revMods ← loadSurfaceMod fuel files [] [] root
  .ok revMods.reverse

/-- Soundness of the surface module graph loader (strictly `[propext]`):
    binds `mods` directly to `files` and `root` with acyclic topological order and `ParsesSurfaceCharSource`. -/
theorem loadSurfaceModuleGraph_sound {fuel : Nat} {files : ModName → Option (List Char)}
    {root : ModName} {mods : List SurfaceModule}
    (h : loadSurfaceModuleGraph fuel files root = .ok mods) :
    SurfaceModuleGraphValid files root mods ∧
    (∀ m ∈ mods, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m) := by
  unfold loadSurfaceModuleGraph at h
  obtain ⟨revMods, hLoad, hOk⟩ := except_bind_ok h
  injection hOk with hmods; subst hmods
  obtain ⟨htop, _, _, ⟨m, hm, hnm⟩⟩ :=
    loadSurfaceMod_sound fuel files (visiting := []) .nil (fun _ hv => by cases hv) hLoad
  have hGraph : SurfaceModuleGraphValid files root revMods.reverse := by
    refine ⟨?_, ⟨m, List.mem_reverse.mpr hm, hnm⟩⟩
    rw [List.reverse_reverse]
    exact htop
  exact ⟨hGraph, hGraph.all_parse⟩

end Feijoa.Frontend.Surface

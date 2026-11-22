import Feijoa.Frontend.Grammar

/-!
# Directly Verified `V1` LL(1) Parser (`Feijoa.Frontend.Parser`)

Total, fuel-bounded LL(1) single-token-dispatch recursive-descent parser for
Fragment `F1` (`V1` annotated `.fj` syntax), structurally recursive over `Nat`
via `ParseFns` + `parseAll` (no `@[irreducible]` well-founded recursion, so
parsing tests reduce cleanly by `rfl`).

Headline theorems (strictly `[propext]`):
- `parseModuleTokens_sound : parseModuleTokens toks = .ok m → ParsesTokens toks m`
- `parseChars_sound : parseChars cs = .ok m → ParsesCharSource cs m`
-/

namespace Feijoa.Frontend

/-! ## 1. Single-Token Dispatch Helpers & Inversion Lemmas -/

def tokSpan : List Tok → Span
  | [] => ⟨0, 0⟩
  | t :: _ => t.span

def expectTok (k : TokKind) : List Tok → Except FrontErr (Span × List Tok)
  | [] => .error (.unexpectedEof ⟨0, 0⟩)
  | t :: rest =>
      if t.kind = k then .ok (t.span, rest)
      else .error (.expectedToken t.span)

def expectIdent : List Tok → Except FrontErr (Span × Name × List Tok)
  | [] => .error (.unexpectedEof ⟨0, 0⟩)
  | t :: rest =>
      match t.kind with
      | .ident x => .ok (t.span, x, rest)
      | _ => .error (.expectedIdent t.span)

theorem expectTok_ok {k : TokKind} {ts rest : List Tok} {sp : Span}
    (h : expectTok k ts = .ok (sp, rest)) :
    ∃ t : Tok, ts = t :: rest ∧ t.kind = k ∧ t.span = sp := by
  cases ts with
  | nil => simp [expectTok] at h
  | cons t tl =>
      simp only [expectTok] at h
      split at h
      · next hk =>
          injection h with hp; injection hp with hsp hrest
          subst hsp; subst hrest
          exact ⟨t, rfl, hk, rfl⟩
      · cases h

theorem expectIdent_ok {ts rest : List Tok} {sp : Span} {x : Name}
    (h : expectIdent ts = .ok (sp, x, rest)) :
    ∃ t : Tok, ts = t :: rest ∧ t.kind = .ident x ∧ t.span = sp := by
  cases ts with
  | nil => simp [expectIdent] at h
  | cons t tl =>
      simp only [expectIdent] at h
      cases hk : t.kind with
      | ident y =>
          rw [hk] at h
          injection h with hp; injection hp with hsp hp2; injection hp2 with hx hrest
          subst hsp; subst hx; subst hrest
          exact ⟨t, rfl, hk, rfl⟩
      | _ => rw [hk] at h; cases h

/-! ## 2. Module Names & Dimension Terms -/

def parseDotNames : Nat → List Tok → Except FrontErr (List Name × List Tok)
  | 0, ts => .error (.parseFuelExhausted (tokSpan ts))
  | _ + 1, [] => .ok ([], [])
  | fuel + 1, t :: rest =>
      if t.kind = .dot then do
        let (_, x, rest1) ← expectIdent rest
        let (xs, rem) ← parseDotNames fuel rest1
        .ok (x :: xs, rem)
      else
        .ok ([], t :: rest)

theorem parseDotNames_sound :
    ∀ (fuel : Nat) {ts rem : List Tok} {xs : List Name},
      parseDotNames fuel ts = .ok (xs, rem) → ParsesDotNames ts xs rem
  | 0, _, _, _, h => by simp [parseDotNames] at h
  | _ + 1, [], _, _, h => by
      simp only [parseDotNames, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .nil (Or.inl rfl)
  | fuel + 1, t :: rest, rem, xs, h => by
      simp only [parseDotNames] at h
      split at h
      · next hdot =>
          obtain ⟨⟨_, x, rest1⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨xs', rem'⟩, hRec, h2⟩ := except_bind_ok h1
          injection h2 with hp; injection hp with hxs hrem
          subst hxs; subst hrem
          exact .cons hdot hkId (parseDotNames_sound fuel hRec)
      · next hndot =>
          injection h with hp; injection hp with hxs hrem
          subst hxs; subst hrem
          exact .nil (Or.inr ⟨t, rest, rfl, hndot⟩)

def parseModName (fuel : Nat) (ts : List Tok) : Except FrontErr (ModName × List Tok) := do
  let (_, x0, rest) ← expectIdent ts
  let (xs, rem) ← parseDotNames fuel rest
  .ok (x0 :: xs, rem)

theorem parseModName_sound {fuel : Nat} {ts rem : List Tok} {m : ModName}
    (h : parseModName fuel ts = .ok (m, rem)) : ParsesModName ts m rem := by
  obtain ⟨⟨_, x0, rest⟩, hId, h1⟩ := except_bind_ok h
  obtain ⟨t0, rfl, hk0, _⟩ := expectIdent_ok hId
  obtain ⟨⟨xs, rem'⟩, hDot, h2⟩ := except_bind_ok h1
  injection h2 with hp; injection hp with hm hrem
  subst hm; subst hrem
  exact .mk hk0 (parseDotNames_sound fuel hDot)

def parseDim : List Tok → Except FrontErr (SDim × List Tok)
  | [] => .error (.unexpectedEof ⟨0, 0⟩)
  | t :: rest =>
      match t.kind with
      | .dimZero => .ok (.zero, rest)
      | .dimOne => .ok (.one, rest)
      | .ident x => .ok (.var x, rest)
      | _ => .error (.expectedIdent t.span)

theorem parseDim_sound {ts rem : List Tok} {r : SDim}
    (h : parseDim ts = .ok (r, rem)) : ParsesDim ts r rem := by
  cases ts with
  | nil => simp [parseDim] at h
  | cons t rest =>
      simp only [parseDim] at h
      cases hk : t.kind with
      | dimZero =>
          rw [hk] at h; injection h with hp; injection hp with hr hrem
          subst hr; subst hrem; exact .zero hk
      | dimOne =>
          rw [hk] at h; injection h with hp; injection hp with hr hrem
          subst hr; subst hrem; exact .one hk
      | ident x =>
          rw [hk] at h; injection h with hp; injection hp with hr hrem
          subst hr; subst hrem; exact .var hk
      | _ => rw [hk] at h; cases h

/-! ## 3. Structurally Recursive Expression Parser (`ParseFns` + `parseAll`) -/

/-- Bundled mutually recursive expression parser operations (enables non-mutual
    structural recursion on `Nat`, keeping `rfl` evaluation fast in the Lean kernel). -/
structure ParseFns where
  expr : List Tok → Except FrontErr (SExpr × List Tok)
  app : List Tok → Except FrontErr (SExpr × List Tok)
  appRest : SExpr → List Tok → Except FrontErr (SExpr × List Tok)
  atom : List Tok → Except FrontErr (SExpr × List Tok)

def parseAll : Nat → ParseFns
  | 0 =>
      { expr := fun ts => .error (.parseFuelExhausted (tokSpan ts))
        app := fun ts => .error (.parseFuelExhausted (tokSpan ts))
        appRest := fun _ ts => .error (.parseFuelExhausted (tokSpan ts))
        atom := fun ts => .error (.parseFuelExhausted (tokSpan ts)) }
  | fuel + 1 =>
      { expr := fun ts =>
          match ts with
          | [] => .error (.unexpectedEof ⟨0, 0⟩)
          | t :: rest =>
              match t.kind with
              | .kwSum => do
                  let (A, ts1) ← (parseAll fuel).atom rest
                  let (B, rem) ← (parseAll fuel).atom ts1
                  .ok (.sum A B, rem)
              | .kwPi => do
                  let (_, ts1) ← expectTok .lparen rest
                  let (_, x, ts2) ← expectIdent ts1
                  let (_, ts3) ← expectTok .colon ts2
                  let (A, ts4) ← (parseAll fuel).expr ts3
                  let (_, ts5) ← expectTok .rparen ts4
                  let (_, ts6) ← expectTok .arrow ts5
                  let (B, rem) ← (parseAll fuel).expr ts6
                  .ok (.pi x A B, rem)
              | .kwSigma => do
                  let (_, ts1) ← expectTok .lparen rest
                  let (_, x, ts2) ← expectIdent ts1
                  let (_, ts3) ← expectTok .colon ts2
                  let (A, ts4) ← (parseAll fuel).expr ts3
                  let (_, ts5) ← expectTok .rparen ts4
                  let (_, ts6) ← expectTok .star ts5
                  let (B, rem) ← (parseAll fuel).expr ts6
                  .ok (.sigma x A B, rem)
              | .kwPathP => do
                  let (_, ts1) ← expectTok .lparen rest
                  let (_, i, ts2) ← expectIdent ts1
                  let (_, ts3) ← expectTok .dot ts2
                  let (A, ts4) ← (parseAll fuel).expr ts3
                  let (_, ts5) ← expectTok .rparen ts4
                  let (a0, ts6) ← (parseAll fuel).atom ts5
                  let (a1, rem) ← (parseAll fuel).atom ts6
                  .ok (.pathP i A a0 a1, rem)
              | .kwFun => do
                  let (_, ts1) ← expectTok .lparen rest
                  let (_, x, ts2) ← expectIdent ts1
                  let (_, ts3) ← expectTok .colon ts2
                  let (A, ts4) ← (parseAll fuel).expr ts3
                  let (_, ts5) ← expectTok .rparen ts4
                  let (_, ts6) ← expectTok .fatArrow ts5
                  let (body, rem) ← (parseAll fuel).expr ts6
                  .ok (.lam x A body, rem)
              | .lt => do
                  let (_, i, ts1) ← expectIdent rest
                  let (_, ts2) ← expectTok .gt ts1
                  let (body, rem) ← (parseAll fuel).expr ts2
                  .ok (.plam i body, rem)
              | .kwSucc => do
                  let (e, rem) ← (parseAll fuel).atom rest
                  .ok (.succ e, rem)
              | .kwInl => do
                  let (e, rem) ← (parseAll fuel).atom rest
                  .ok (.inl e, rem)
              | .kwInr => do
                  let (e, rem) ← (parseAll fuel).atom rest
                  .ok (.inr e, rem)
              | .kwFst => do
                  let (e, rem) ← (parseAll fuel).atom rest
                  .ok (.fst e, rem)
              | .kwSnd => do
                  let (e, rem) ← (parseAll fuel).atom rest
                  .ok (.snd e, rem)
              | .kwEmptyRec => do
                  let (_, ts1) ← expectTok .lparen rest
                  let (_, x, ts2) ← expectIdent ts1
                  let (_, ts3) ← expectTok .dot ts2
                  let (C, ts4) ← (parseAll fuel).expr ts3
                  let (_, ts5) ← expectTok .rparen ts4
                  let (e, rem) ← (parseAll fuel).atom ts5
                  .ok (.emptyRec x C e, rem)
              | .kwBoolRec => do
                  let (_, ts1) ← expectTok .lparen rest
                  let (_, x, ts2) ← expectIdent ts1
                  let (_, ts3) ← expectTok .dot ts2
                  let (C, ts4) ← (parseAll fuel).expr ts3
                  let (_, ts5) ← expectTok .rparen ts4
                  let (e, ts6) ← (parseAll fuel).atom ts5
                  let (u0, ts7) ← (parseAll fuel).atom ts6
                  let (u1, rem) ← (parseAll fuel).atom ts7
                  .ok (.boolRec x C e u0 u1, rem)
              | .kwNatRec => do
                  let (_, ts1) ← expectTok .lparen rest
                  let (_, x, ts2) ← expectIdent ts1
                  let (_, ts3) ← expectTok .dot ts2
                  let (C, ts4) ← (parseAll fuel).expr ts3
                  let (_, ts5) ← expectTok .rparen ts4
                  let (z, ts6) ← (parseAll fuel).atom ts5
                  let (_, ts7) ← expectTok .lparen ts6
                  let (_, k, ts8) ← expectIdent ts7
                  let (_, r, ts9) ← expectIdent ts8
                  let (_, ts10) ← expectTok .dot ts9
                  let (s, ts11) ← (parseAll fuel).expr ts10
                  let (_, ts12) ← expectTok .rparen ts11
                  let (e, rem) ← (parseAll fuel).atom ts12
                  .ok (.natRec x C z k r s e, rem)
              | .kwSumRec => do
                  let (_, ts1) ← expectTok .lparen rest
                  let (_, x, ts2) ← expectIdent ts1
                  let (_, ts3) ← expectTok .dot ts2
                  let (C, ts4) ← (parseAll fuel).expr ts3
                  let (_, ts5) ← expectTok .rparen ts4
                  let (_, ts6) ← expectTok .lparen ts5
                  let (_, a, ts7) ← expectIdent ts6
                  let (_, ts8) ← expectTok .dot ts7
                  let (u, ts9) ← (parseAll fuel).expr ts8
                  let (_, ts10) ← expectTok .rparen ts9
                  let (_, ts11) ← expectTok .lparen ts10
                  let (_, b, ts12) ← expectIdent ts11
                  let (_, ts13) ← expectTok .dot ts12
                  let (v, ts14) ← (parseAll fuel).expr ts13
                  let (_, ts15) ← expectTok .rparen ts14
                  let (e, rem) ← (parseAll fuel).atom ts15
                  .ok (.sumRec x C a u b v e, rem)
              | _ => (parseAll fuel).app (t :: rest)
        app := fun ts => do
          let (head, ts1) ← (parseAll fuel).atom ts
          (parseAll fuel).appRest head ts1
        appRest := fun e ts =>
          match ts with
          | [] => .ok (e, [])
          | t :: rest =>
              if t.kind = .atSign then do
                let (r, ts1) ← parseDim rest
                (parseAll fuel).appRest (.papp e r) ts1
              else if isAtomStart t.kind then do
                let (arg, ts1) ← (parseAll fuel).atom (t :: rest)
                (parseAll fuel).appRest (.app e arg) ts1
              else
                .ok (e, t :: rest)
        atom := fun ts =>
          match ts with
          | [] => .error (.unexpectedEof ⟨0, 0⟩)
          | t :: rest =>
              match t.kind with
              | .kwEmpty => .ok (.empty, rest)
              | .kwUnit => .ok (.unit, rest)
              | .kwBool => .ok (.bool, rest)
              | .kwNat => .ok (.nat, rest)
              | .kwTt => .ok (.tt, rest)
              | .kwTrue => .ok (.true, rest)
              | .kwFalse => .ok (.false, rest)
              | .kwZero => .ok (.zero, rest)
              | .ident x0 => do
                  let (xs, rem) ← parseDotNames (fuel + 1) rest
                  .ok (mkQualExpr x0 xs, rem)
              | .lparen => do
                  let (e1, ts1) ← (parseAll fuel).expr rest
                  match ts1 with
                  | [] => .error (.unexpectedEof t.span)
                  | tSep :: ts2 =>
                      match tSep.kind with
                      | .rparen => .ok (e1, ts2)
                      | .comma => do
                          let (e2, ts3) ← (parseAll fuel).expr ts2
                          let (_, rem) ← expectTok .rparen ts3
                          .ok (.pair e1 e2, rem)
                      | .colon => do
                          let (ty, ts3) ← (parseAll fuel).expr ts2
                          let (_, rem) ← expectTok .rparen ts3
                          .ok (.ann e1 ty, rem)
                      | _ => .error (.expectedToken tSep.span)
              | _ => .error (.expectedToken t.span) }

/-- Soundness invariant for `parseAll fuel`. -/
private def ParseFnsSound (fns : ParseFns) : Prop :=
  (∀ {ts rem e}, fns.expr ts = .ok (e, rem) → ParsesExpr ts e rem) ∧
  (∀ {ts rem e}, fns.app ts = .ok (e, rem) → ParsesApp ts e rem) ∧
  (∀ {head ts rem e}, fns.appRest head ts = .ok (e, rem) → ParsesAppRest head ts e rem) ∧
  (∀ {ts rem e}, fns.atom ts = .ok (e, rem) → ParsesAtom ts e rem)

private theorem parseAll_sound : ∀ (fuel : Nat), ParseFnsSound (parseAll fuel)
  | 0 =>
      ⟨fun h => by simp [parseAll] at h,
       fun h => by simp [parseAll] at h,
       fun h => by simp [parseAll] at h,
       fun h => by simp [parseAll] at h⟩
  | fuel + 1 => by
      have ⟨ihExpr, ihApp, ihAppRest, ihAtom⟩ := parseAll_sound fuel
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- expr
        intro ts rem e h
        cases ts with
        | nil => simp [parseAll] at h
        | cons t rest =>
            simp only [parseAll] at h
            cases hk : t.kind with
            | kwSum =>
                rw [hk] at h
                obtain ⟨⟨A, ts1⟩, hA, h1⟩ := except_bind_ok h
                obtain ⟨⟨B, rem'⟩, hB, h2⟩ := except_bind_ok h1
                injection h2 with hp; injection hp with he hrem; subst he; subst hrem
                exact .sum hk (ihAtom hA) (ihAtom hB)
            | kwPi =>
                rw [hk] at h
                obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
                obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
                obtain ⟨⟨_, x, ts2⟩, hId, h2⟩ := except_bind_ok h1
                obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
                obtain ⟨⟨_, ts3⟩, hCol, h3⟩ := except_bind_ok h2
                obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
                obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
                obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
                obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                obtain ⟨⟨_, ts6⟩, hArr, h6⟩ := except_bind_ok h5
                obtain ⟨tArr, rfl, hkArr, _⟩ := expectTok_ok hArr
                obtain ⟨⟨B, rem'⟩, hB, h7⟩ := except_bind_ok h6
                injection h7 with hp; injection hp with he hrem; subst he; subst hrem
                exact .pi hk hkLp hkId hkCol (ihExpr hA) hkRp hkArr (ihExpr hB)
            | kwSigma =>
                rw [hk] at h
                obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
                obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
                obtain ⟨⟨_, x, ts2⟩, hId, h2⟩ := except_bind_ok h1
                obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
                obtain ⟨⟨_, ts3⟩, hCol, h3⟩ := except_bind_ok h2
                obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
                obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
                obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
                obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                obtain ⟨⟨_, ts6⟩, hSt, h6⟩ := except_bind_ok h5
                obtain ⟨tSt, rfl, hkSt, _⟩ := expectTok_ok hSt
                obtain ⟨⟨B, rem'⟩, hB, h7⟩ := except_bind_ok h6
                injection h7 with hp; injection hp with he hrem; subst he; subst hrem
                exact .sigma hk hkLp hkId hkCol (ihExpr hA) hkRp hkSt (ihExpr hB)
            | kwPathP =>
                rw [hk] at h
                obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
                obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
                obtain ⟨⟨_, i, ts2⟩, hId, h2⟩ := except_bind_ok h1
                obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
                obtain ⟨⟨_, ts3⟩, hDot, h3⟩ := except_bind_ok h2
                obtain ⟨tDot, rfl, hkDot, _⟩ := expectTok_ok hDot
                obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
                obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
                obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                obtain ⟨⟨a0, ts6⟩, ha0, h6⟩ := except_bind_ok h5
                obtain ⟨⟨a1, rem'⟩, ha1, h7⟩ := except_bind_ok h6
                injection h7 with hp; injection hp with he hrem; subst he; subst hrem
                exact .pathP hk hkLp hkId hkDot (ihExpr hA) hkRp (ihAtom ha0) (ihAtom ha1)
            | kwFun =>
                rw [hk] at h
                obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
                obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
                obtain ⟨⟨_, x, ts2⟩, hId, h2⟩ := except_bind_ok h1
                obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
                obtain ⟨⟨_, ts3⟩, hCol, h3⟩ := except_bind_ok h2
                obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
                obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
                obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
                obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                obtain ⟨⟨_, ts6⟩, hFat, h6⟩ := except_bind_ok h5
                obtain ⟨tFat, rfl, hkFat, _⟩ := expectTok_ok hFat
                obtain ⟨⟨body, rem'⟩, hB, h7⟩ := except_bind_ok h6
                injection h7 with hp; injection hp with he hrem; subst he; subst hrem
                exact .lam hk hkLp hkId hkCol (ihExpr hA) hkRp hkFat (ihExpr hB)
            | lt =>
                rw [hk] at h
                obtain ⟨⟨_, i, ts1⟩, hId, h1⟩ := except_bind_ok h
                obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
                obtain ⟨⟨_, ts2⟩, hGt, h2⟩ := except_bind_ok h1
                obtain ⟨tGt, rfl, hkGt, _⟩ := expectTok_ok hGt
                obtain ⟨⟨body, rem'⟩, hB, h3⟩ := except_bind_ok h2
                injection h3 with hp; injection hp with he hrem; subst he; subst hrem
                exact .plam hk hkId hkGt (ihExpr hB)
            | kwSucc =>
                rw [hk] at h
                obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
                injection h1 with hp; injection hp with he hrem; subst he; subst hrem
                exact .succ hk (ihAtom hE)
            | kwInl =>
                rw [hk] at h
                obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
                injection h1 with hp; injection hp with he hrem; subst he; subst hrem
                exact .inl hk (ihAtom hE)
            | kwInr =>
                rw [hk] at h
                obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
                injection h1 with hp; injection hp with he hrem; subst he; subst hrem
                exact .inr hk (ihAtom hE)
            | kwFst =>
                rw [hk] at h
                obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
                injection h1 with hp; injection hp with he hrem; subst he; subst hrem
                exact .fst hk (ihAtom hE)
            | kwSnd =>
                rw [hk] at h
                obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
                injection h1 with hp; injection hp with he hrem; subst he; subst hrem
                exact .snd hk (ihAtom hE)
            | kwEmptyRec =>
                rw [hk] at h
                obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
                obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
                obtain ⟨⟨_, x, ts2⟩, hId, h2⟩ := except_bind_ok h1
                obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
                obtain ⟨⟨_, ts3⟩, hDot, h3⟩ := except_bind_ok h2
                obtain ⟨tDot, rfl, hkDot, _⟩ := expectTok_ok hDot
                obtain ⟨⟨C, ts4⟩, hC, h4⟩ := except_bind_ok h3
                obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
                obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                obtain ⟨⟨e0, rem'⟩, hE, h6⟩ := except_bind_ok h5
                injection h6 with hp; injection hp with he hrem; subst he; subst hrem
                exact .emptyRec hk hkLp hkId hkDot (ihExpr hC) hkRp (ihAtom hE)
            | kwBoolRec =>
                rw [hk] at h
                obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
                obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
                obtain ⟨⟨_, x, ts2⟩, hId, h2⟩ := except_bind_ok h1
                obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
                obtain ⟨⟨_, ts3⟩, hDot, h3⟩ := except_bind_ok h2
                obtain ⟨tDot, rfl, hkDot, _⟩ := expectTok_ok hDot
                obtain ⟨⟨C, ts4⟩, hC, h4⟩ := except_bind_ok h3
                obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
                obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                obtain ⟨⟨e0, ts6⟩, hE, h6⟩ := except_bind_ok h5
                obtain ⟨⟨u0, ts7⟩, hU0, h7⟩ := except_bind_ok h6
                obtain ⟨⟨u1, rem'⟩, hU1, h8⟩ := except_bind_ok h7
                injection h8 with hp; injection hp with he hrem; subst he; subst hrem
                exact .boolRec hk hkLp hkId hkDot (ihExpr hC) hkRp (ihAtom hE) (ihAtom hU0) (ihAtom hU1)
            | kwNatRec =>
                rw [hk] at h
                obtain ⟨⟨_, ts1⟩, hLp1, h1⟩ := except_bind_ok h
                obtain ⟨tLp1, rfl, hkLp1, _⟩ := expectTok_ok hLp1
                obtain ⟨⟨_, x, ts2⟩, hId1, h2⟩ := except_bind_ok h1
                obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
                obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
                obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
                obtain ⟨⟨C, ts4⟩, hC, h4⟩ := except_bind_ok h3
                obtain ⟨⟨_, ts5⟩, hRp1, h5⟩ := except_bind_ok h4
                obtain ⟨tRp1, rfl, hkRp1, _⟩ := expectTok_ok hRp1
                obtain ⟨⟨z, ts6⟩, hZ, h6⟩ := except_bind_ok h5
                obtain ⟨⟨_, ts7⟩, hLp2, h7⟩ := except_bind_ok h6
                obtain ⟨tLp2, rfl, hkLp2, _⟩ := expectTok_ok hLp2
                obtain ⟨⟨_, k, ts8⟩, hK, h8⟩ := except_bind_ok h7
                obtain ⟨tK, rfl, hkK, _⟩ := expectIdent_ok hK
                obtain ⟨⟨_, r, ts9⟩, hR, h9⟩ := except_bind_ok h8
                obtain ⟨tR, rfl, hkR, _⟩ := expectIdent_ok hR
                obtain ⟨⟨_, ts10⟩, hDot2, h10⟩ := except_bind_ok h9
                obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
                obtain ⟨⟨s, ts11⟩, hS, h11⟩ := except_bind_ok h10
                obtain ⟨⟨_, ts12⟩, hRp2, h12⟩ := except_bind_ok h11
                obtain ⟨tRp2, rfl, hkRp2, _⟩ := expectTok_ok hRp2
                obtain ⟨⟨e0, rem'⟩, hE, h13⟩ := except_bind_ok h12
                injection h13 with hp; injection hp with he hrem; subst he; subst hrem
                exact .natRec hk hkLp1 hkId1 hkDot1 (ihExpr hC) hkRp1 (ihAtom hZ)
                  hkLp2 hkK hkR hkDot2 (ihExpr hS) hkRp2 (ihAtom hE)
            | kwSumRec =>
                rw [hk] at h
                obtain ⟨⟨_, ts1⟩, hLp1, h1⟩ := except_bind_ok h
                obtain ⟨tLp1, rfl, hkLp1, _⟩ := expectTok_ok hLp1
                obtain ⟨⟨_, x, ts2⟩, hId1, h2⟩ := except_bind_ok h1
                obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
                obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
                obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
                obtain ⟨⟨C, ts4⟩, hC, h4⟩ := except_bind_ok h3
                obtain ⟨⟨_, ts5⟩, hRp1, h5⟩ := except_bind_ok h4
                obtain ⟨tRp1, rfl, hkRp1, _⟩ := expectTok_ok hRp1
                obtain ⟨⟨_, ts6⟩, hLp2, h6⟩ := except_bind_ok h5
                obtain ⟨tLp2, rfl, hkLp2, _⟩ := expectTok_ok hLp2
                obtain ⟨⟨_, a, ts7⟩, hA, h7⟩ := except_bind_ok h6
                obtain ⟨tA, rfl, hkA, _⟩ := expectIdent_ok hA
                obtain ⟨⟨_, ts8⟩, hDot2, h8⟩ := except_bind_ok h7
                obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
                obtain ⟨⟨u, ts9⟩, hU, h9⟩ := except_bind_ok h8
                obtain ⟨⟨_, ts10⟩, hRp2, h10⟩ := except_bind_ok h9
                obtain ⟨tRp2, rfl, hkRp2, _⟩ := expectTok_ok hRp2
                obtain ⟨⟨_, ts11⟩, hLp3, h11⟩ := except_bind_ok h10
                obtain ⟨tLp3, rfl, hkLp3, _⟩ := expectTok_ok hLp3
                obtain ⟨⟨_, b, ts12⟩, hB, h12⟩ := except_bind_ok h11
                obtain ⟨tB, rfl, hkB, _⟩ := expectIdent_ok hB
                obtain ⟨⟨_, ts13⟩, hDot3, h13⟩ := except_bind_ok h12
                obtain ⟨tDot3, rfl, hkDot3, _⟩ := expectTok_ok hDot3
                obtain ⟨⟨v, ts14⟩, hV, h14⟩ := except_bind_ok h13
                obtain ⟨⟨_, ts15⟩, hRp3, h15⟩ := except_bind_ok h14
                obtain ⟨tRp3, rfl, hkRp3, _⟩ := expectTok_ok hRp3
                obtain ⟨⟨e0, rem'⟩, hE, h16⟩ := except_bind_ok h15
                injection h16 with hp; injection hp with he hrem; subst he; subst hrem
                exact .sumRec hk hkLp1 hkId1 hkDot1 (ihExpr hC) hkRp1
                  hkLp2 hkA hkDot2 (ihExpr hU) hkRp2
                  hkLp3 hkB hkDot3 (ihExpr hV) hkRp3 (ihAtom hE)
            | _ =>
                rw [hk] at h
                exact .app (ihApp h)
      · -- app
        intro ts rem e h
        simp only [parseAll] at h
        obtain ⟨⟨head, ts1⟩, hAt, hRest⟩ := except_bind_ok h
        exact .mk (ihAtom hAt) (ihAppRest hRest)
      · -- appRest
        intro head ts rem e h
        cases ts with
        | nil =>
            simp only [parseAll, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .done (Or.inl rfl)
        | cons t rest =>
            simp only [parseAll] at h
            split at h
            · next hAt =>
                obtain ⟨⟨r, ts1⟩, hDim, hRest⟩ := except_bind_ok h
                exact .papp hAt (parseDim_sound hDim) (ihAppRest hRest)
            · next hnAt =>
                split at h
                · obtain ⟨⟨arg, ts1⟩, hArg, hRest⟩ := except_bind_ok h
                  exact .app (ihAtom hArg) (ihAppRest hRest)
                · next hnAtom =>
                    injection h with hp; injection hp with he hrem; subst he; subst hrem
                    have hf : isAtomStart t.kind = false := by
                      cases hst : isAtomStart t.kind
                      · rfl
                      · exact False.elim (hnAtom hst)
                    exact .done (Or.inr ⟨t, rest, rfl, hnAt, hf⟩)
      · -- atom
        intro ts rem e h
        cases ts with
        | nil => simp [parseAll] at h
        | cons t rest =>
            simp only [parseAll] at h
            cases hk : t.kind with
            | kwEmpty =>
                rw [hk] at h; injection h with hp; injection hp with he hrem; subst he; subst hrem
                exact .empty hk
            | kwUnit =>
                rw [hk] at h; injection h with hp; injection hp with he hrem; subst he; subst hrem
                exact .unit hk
            | kwBool =>
                rw [hk] at h; injection h with hp; injection hp with he hrem; subst he; subst hrem
                exact .bool hk
            | kwNat =>
                rw [hk] at h; injection h with hp; injection hp with he hrem; subst he; subst hrem
                exact .nat hk
            | kwTt =>
                rw [hk] at h; injection h with hp; injection hp with he hrem; subst he; subst hrem
                exact .tt hk
            | kwTrue =>
                rw [hk] at h; injection h with hp; injection hp with he hrem; subst he; subst hrem
                exact .true hk
            | kwFalse =>
                rw [hk] at h; injection h with hp; injection hp with he hrem; subst he; subst hrem
                exact .false hk
            | kwZero =>
                rw [hk] at h; injection h with hp; injection hp with he hrem; subst he; subst hrem
                exact .zero hk
            | ident x0 =>
                rw [hk] at h
                obtain ⟨⟨xs, rem'⟩, hDot, h1⟩ := except_bind_ok h
                injection h1 with hp; injection hp with he hrem; subst he; subst hrem
                exact .ident hk (parseDotNames_sound (fuel + 1) hDot)
            | lparen =>
                rw [hk] at h
                obtain ⟨⟨e1, ts1⟩, hE1, h1⟩ := except_bind_ok h
                cases ts1 with
                | nil => cases h1
                | cons tSep ts2 =>
                    dsimp only at h1
                    cases hsep : tSep.kind with
                    | rparen =>
                        rw [hsep] at h1
                        injection h1 with hp; injection hp with he hrem; subst he; subst hrem
                        exact .paren hk (ihExpr hE1) hsep
                    | comma =>
                        rw [hsep] at h1
                        obtain ⟨⟨e2, ts3⟩, hE2, h2⟩ := except_bind_ok h1
                        obtain ⟨⟨_, rem'⟩, hRp, h3⟩ := except_bind_ok h2
                        obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                        injection h3 with hp; injection hp with he hrem; subst he; subst hrem
                        exact .pair hk (ihExpr hE1) hsep (ihExpr hE2) hkRp
                    | colon =>
                        rw [hsep] at h1
                        obtain ⟨⟨ty, ts3⟩, hTy, h2⟩ := except_bind_ok h1
                        obtain ⟨⟨_, rem'⟩, hRp, h3⟩ := except_bind_ok h2
                        obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                        injection h3 with hp; injection hp with he hrem; subst he; subst hrem
                        exact .ann hk (ihExpr hE1) hsep (ihExpr hTy) hkRp
                    | _ => rw [hsep] at h1; cases h1
            | _ => rw [hk] at h; cases h

/-! ## 4. Declarations, Imports & Complete Modules -/

def parseDecl (fuel : Nat) (ts : List Tok) : Except FrontErr (SDecl × List Tok) :=
  let expr := (parseAll fuel).expr
  match ts with
  | [] => .error (.unexpectedEof ⟨0, 0⟩)
  | t :: rest =>
      match t.kind with
      | .kwDef => do
          let (_, x, ts1) ← expectIdent rest
          let (_, ts2) ← expectTok .colon ts1
          let (ty, ts3) ← expr ts2
          let (_, ts4) ← expectTok .colonEq ts3
          let (body, rem) ← expr ts4
          .ok ({ span := t.span, kind := .defDecl, name := x, ty := ty, body := some body }, rem)
      | .kwOpaque => do
          let (_, x, ts1) ← expectIdent rest
          let (_, ts2) ← expectTok .colon ts1
          let (ty, ts3) ← expr ts2
          let (_, ts4) ← expectTok .colonEq ts3
          let (body, rem) ← expr ts4
          .ok ({ span := t.span, kind := .opaqueDecl, name := x, ty := ty, body := some body }, rem)
      | .kwTheorem => do
          let (_, x, ts1) ← expectIdent rest
          let (_, ts2) ← expectTok .colon ts1
          let (ty, ts3) ← expr ts2
          let (_, ts4) ← expectTok .colonEq ts3
          let (body, rem) ← expr ts4
          .ok ({ span := t.span, kind := .theoremDecl, name := x, ty := ty, body := some body }, rem)
      | .kwAxiom => do
          let (_, x, ts1) ← expectIdent rest
          let (_, ts2) ← expectTok .colon ts1
          let (ty, rem) ← expr ts2
          .ok ({ span := t.span, kind := .axiomDecl, name := x, ty := ty, body := none }, rem)
      | _ => .error (.expectedToken t.span)

theorem parseDecl_sound {fuel : Nat} {ts rem : List Tok} {d : SDecl}
    (h : parseDecl fuel ts = .ok (d, rem)) : ParsesDecl ts d rem := by
  have hExpr : ∀ {ts rem : List Tok} {e : SExpr},
      (parseAll fuel).expr ts = .ok (e, rem) → ParsesExpr ts e rem :=
    (parseAll_sound fuel).1
  cases ts with
  | nil => simp [parseDecl] at h
  | cons t rest =>
      simp only [parseDecl] at h
      cases hk : t.kind with
      | kwDef =>
          rw [hk] at h
          obtain ⟨⟨_, x, ts1⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨_, ts2⟩, hCol, h2⟩ := except_bind_ok h1
          obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
          obtain ⟨⟨ty, ts3⟩, hTy, h3⟩ := except_bind_ok h2
          obtain ⟨⟨_, ts4⟩, hCe, h4⟩ := except_bind_ok h3
          obtain ⟨tCe, rfl, hkCe, _⟩ := expectTok_ok hCe
          obtain ⟨⟨body, rem'⟩, hB, h5⟩ := except_bind_ok h4
          injection h5 with hp; injection hp with hd hrem; subst hd; subst hrem
          exact .defDecl hk hkId hkCol (hExpr hTy) hkCe (hExpr hB)
      | kwOpaque =>
          rw [hk] at h
          obtain ⟨⟨_, x, ts1⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨_, ts2⟩, hCol, h2⟩ := except_bind_ok h1
          obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
          obtain ⟨⟨ty, ts3⟩, hTy, h3⟩ := except_bind_ok h2
          obtain ⟨⟨_, ts4⟩, hCe, h4⟩ := except_bind_ok h3
          obtain ⟨tCe, rfl, hkCe, _⟩ := expectTok_ok hCe
          obtain ⟨⟨body, rem'⟩, hB, h5⟩ := except_bind_ok h4
          injection h5 with hp; injection hp with hd hrem; subst hd; subst hrem
          exact .opaqueDecl hk hkId hkCol (hExpr hTy) hkCe (hExpr hB)
      | kwTheorem =>
          rw [hk] at h
          obtain ⟨⟨_, x, ts1⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨_, ts2⟩, hCol, h2⟩ := except_bind_ok h1
          obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
          obtain ⟨⟨ty, ts3⟩, hTy, h3⟩ := except_bind_ok h2
          obtain ⟨⟨_, ts4⟩, hCe, h4⟩ := except_bind_ok h3
          obtain ⟨tCe, rfl, hkCe, _⟩ := expectTok_ok hCe
          obtain ⟨⟨body, rem'⟩, hB, h5⟩ := except_bind_ok h4
          injection h5 with hp; injection hp with hd hrem; subst hd; subst hrem
          exact .theoremDecl hk hkId hkCol (hExpr hTy) hkCe (hExpr hB)
      | kwAxiom =>
          rw [hk] at h
          obtain ⟨⟨_, x, ts1⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨_, ts2⟩, hCol, h2⟩ := except_bind_ok h1
          obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
          obtain ⟨⟨ty, rem'⟩, hTy, h3⟩ := except_bind_ok h2
          injection h3 with hp; injection hp with hd hrem; subst hd; subst hrem
          exact .axiomDecl hk hkId hkCol (hExpr hTy)
      | _ => rw [hk] at h; cases h

def parseImports (nameFuel : Nat) : Nat → List Tok → Except FrontErr (List (Span × ModName) × List Tok)
  | 0, ts => .error (.parseFuelExhausted (tokSpan ts))
  | _ + 1, [] => .ok ([], [])
  | fuel + 1, t :: rest =>
      if t.kind = .kwImport then do
        let (m, ts1) ← parseModName nameFuel rest
        let (ms, rem) ← parseImports nameFuel fuel ts1
        .ok ((t.span, m) :: ms, rem)
      else
        .ok ([], t :: rest)

theorem parseImports_sound {nameFuel : Nat} :
    ∀ (fuel : Nat) {ts rem : List Tok} {ms : List (Span × ModName)},
      parseImports nameFuel fuel ts = .ok (ms, rem) → ParsesImports ts ms rem
  | 0, _, _, _, h => by simp [parseImports] at h
  | _ + 1, [], _, _, h => by
      simp only [parseImports, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .nil (Or.inl rfl)
  | fuel + 1, t :: rest, rem, ms, h => by
      simp only [parseImports] at h
      split at h
      · next hImp =>
          obtain ⟨⟨m, ts1⟩, hM, h1⟩ := except_bind_ok h
          obtain ⟨⟨ms', rem'⟩, hRec, h2⟩ := except_bind_ok h1
          injection h2 with hp; injection hp with hms hrem; subst hms; subst hrem
          exact .cons hImp (parseModName_sound hM) (parseImports_sound fuel hRec)
      · next hnImp =>
          injection h with hp; injection hp with hms hrem; subst hms; subst hrem
          exact .nil (Or.inr ⟨t, rest, rfl, hnImp⟩)

def parseDecls (exprFuel : Nat) : Nat → List Tok → Except FrontErr (List SDecl)
  | 0, [] => .ok []
  | 0, t :: _ => .error (.parseFuelExhausted t.span)
  | _ + 1, [] => .ok []
  | fuel + 1, t :: rest => do
      let (d, ts1) ← parseDecl exprFuel (t :: rest)
      let ds ← parseDecls exprFuel fuel ts1
      .ok (d :: ds)

theorem parseDecls_sound {exprFuel : Nat} :
    ∀ (fuel : Nat) {ts : List Tok} {ds : List SDecl},
      parseDecls exprFuel fuel ts = .ok ds → ParsesDecls ts ds []
  | 0, [], _, h => by
      simp only [parseDecls, Except.ok.injEq] at h; subst h; exact .nil
  | 0, _ :: _, _, h => by simp [parseDecls] at h
  | _ + 1, [], _, h => by
      simp only [parseDecls, Except.ok.injEq] at h; subst h; exact .nil
  | fuel + 1, t :: rest, ds, h => by
      simp only [parseDecls] at h
      obtain ⟨⟨d, ts1⟩, hD, h1⟩ := except_bind_ok h
      obtain ⟨ds', hRec, h2⟩ := except_bind_ok h1
      injection h2 with hds; subst hds
      exact .cons (parseDecl_sound hD) (parseDecls_sound fuel hRec)

/-- Top-level token-stream parser for a complete `V1` module. -/
def parseModuleTokens (toks : List Tok) : Except FrontErr SModule :=
  let fuel := 4 * toks.length + 8
  do
    let (_, ts1) ← expectTok .kwModule toks
    let (modName, ts2) ← parseModName fuel ts1
    let (imps, ts3) ← parseImports fuel fuel ts2
    let decls ← parseDecls fuel fuel ts3
    .ok { name := modName, imports := imps, decls := decls }

/-- **Parser Soundness (strictly `[propext]`):** every token stream accepted by
    `parseModuleTokens` satisfies the independent inductive grammar `ParsesTokens`
    with full token consumption (`rem = []`). -/
theorem parseModuleTokens_sound {toks : List Tok} {m : SModule}
    (h : parseModuleTokens toks = .ok m) : ParsesTokens toks m := by
  unfold parseModuleTokens at h
  obtain ⟨⟨_, ts1⟩, hMod, h1⟩ := except_bind_ok h
  obtain ⟨tMod, rfl, hkMod, _⟩ := expectTok_ok hMod
  obtain ⟨⟨modName, ts2⟩, hName, h2⟩ := except_bind_ok h1
  obtain ⟨⟨imps, ts3⟩, hImps, h3⟩ := except_bind_ok h2
  obtain ⟨decls, hDecls, h4⟩ := except_bind_ok h3
  injection h4 with hm; subst hm
  exact .mk hkMod (parseModName_sound hName) (parseImports_sound _ hImps) (parseDecls_sound _ hDecls)

/-- Lex and parse a raw character stream into a `V1` module. -/
def parseChars (cs : List Char) : Except FrontErr SModule := do
  let toks ← lexChars cs
  parseModuleTokens toks

theorem parseChars_sound {cs : List Char} {m : SModule}
    (h : parseChars cs = .ok m) : ParsesCharSource cs m := by
  obtain ⟨toks, hLex, hParse⟩ := except_bind_ok h
  exact ⟨toks, hLex, parseModuleTokens_sound hParse⟩

end Feijoa.Frontend

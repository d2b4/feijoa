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

def expectNatLit : List Tok → Except FrontErr (Span × Nat × List Tok)
  | [] => .error (.unexpectedEof ⟨0, 0⟩)
  | t :: rest =>
      match t.kind with
      | .natLit n => .ok (t.span, n, rest)
      | _ => .error (.expectedNatLit t.span)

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
      split at h
      · next y hk =>
          injection h with hp; injection hp with hsp hp2; injection hp2 with hx hrest
          subst hsp; subst hx; subst hrest
          exact ⟨t, rfl, hk, rfl⟩
      · cases h

theorem expectNatLit_ok {ts rest : List Tok} {sp : Span} {n : Nat}
    (h : expectNatLit ts = .ok (sp, n, rest)) :
    ∃ t : Tok, ts = t :: rest ∧ t.kind = .natLit n ∧ t.span = sp := by
  cases ts with
  | nil => simp [expectNatLit] at h
  | cons t tl =>
      simp only [expectNatLit] at h
      split at h
      · next m hk =>
          injection h with hp; injection hp with hsp hp2; injection hp2 with hn hrest
          subst hsp; subst hn; subst hrest
          exact ⟨t, rfl, hk, rfl⟩
      · cases h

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
      | .natLit 0 => .ok (.zero, rest)
      | .natLit 1 => .ok (.one, rest)
      | .ident x => .ok (.var x, rest)
      | _ => .error (.expectedIdent t.span)

theorem parseDim_sound {ts rem : List Tok} {r : SDim}
    (h : parseDim ts = .ok (r, rem)) : ParsesDim ts r rem := by
  cases ts with
  | nil => simp [parseDim] at h
  | cons t rest =>
      simp only [parseDim] at h
      split at h
      · next hk =>
          injection h with hp; injection hp with hr hrem
          subst hr; subst hrem; exact .zero hk
      · next hk =>
          injection h with hp; injection hp with hr hrem
          subst hr; subst hrem; exact .one hk
      · next x hk =>
          injection h with hp; injection hp with hr hrem
          subst hr; subst hrem; exact .var hk
      · cases h

/-! ## 2a. Structurally Recursive Universe Level & `.{...}` Parsers -/

def isLvlAtomStart : TokKind → Bool
  | .natLit _ | .ident _ | .lparen => true
  | _ => false

structure LvlFns where
  atom : List Tok → Except FrontErr (SLvl × List Tok)
  expr : List Tok → Except FrontErr (SLvl × List Tok)

def parseLvlAll : Nat → LvlFns
  | 0 =>
      { atom := fun ts => .error (.parseFuelExhausted (tokSpan ts))
        expr := fun ts => .error (.parseFuelExhausted (tokSpan ts)) }
  | fuel + 1 =>
      { atom := fun ts =>
          match ts with
          | [] => .error (.unexpectedEof ⟨0, 0⟩)
          | t :: rest =>
              match t.kind with
              | .natLit n => .ok (.nat n, rest)
              | .ident x => .ok (.var x, rest)
              | .lparen => do
                  let (l, ts1) ← (parseLvlAll fuel).expr rest
                  let (_, rem) ← expectTok .rparen ts1
                  .ok (l, rem)
              | _ => .error (.expectedLevel t.span)
        expr := fun ts =>
          match ts with
          | [] => .error (.unexpectedEof ⟨0, 0⟩)
          | t :: rest =>
              match t.kind with
              | .kwSucc => do
                  let (l, rem) ← (parseLvlAll fuel).atom rest
                  .ok (.succ l, rem)
              | .ident ['m', 'a', 'x'] =>
                  match rest with
                  | tNext :: rest' =>
                      if isLvlAtomStart tNext.kind then do
                        let (a, ts1) ← (parseLvlAll fuel).atom (tNext :: rest')
                        let (b, rem) ← (parseLvlAll fuel).atom ts1
                        .ok (.lmax a b, rem)
                      else
                        (parseLvlAll fuel).atom (t :: rest)
                  | [] => (parseLvlAll fuel).atom (t :: rest)
              | _ => (parseLvlAll fuel).atom (t :: rest) }

theorem parseLvlAll_sound : ∀ (fuel : Nat),
    (∀ {ts rem l}, (parseLvlAll fuel).atom ts = .ok (l, rem) → ParsesLvlAtom ts l rem) ∧
    (∀ {ts rem l}, (parseLvlAll fuel).expr ts = .ok (l, rem) → ParsesLvlExpr ts l rem)
  | 0 => ⟨fun h => by simp [parseLvlAll] at h, fun h => by simp [parseLvlAll] at h⟩
  | fuel + 1 => by
      obtain ⟨ihAtom, ihExpr⟩ := parseLvlAll_sound fuel
      refine ⟨?_, ?_⟩
      · intro ts rem l h
        cases ts with
        | nil => simp [parseLvlAll] at h
        | cons t rest =>
            simp only [parseLvlAll] at h
            split at h
            · next n hk =>
                injection h with hp; injection hp with hl hrem; subst hl; subst hrem
                exact .nat hk
            · next x hk =>
                injection h with hp; injection hp with hl hrem; subst hl; subst hrem
                exact .var hk
            · next hk =>
                obtain ⟨⟨l', ts1⟩, hL, h1⟩ := except_bind_ok h
                obtain ⟨⟨_, rem'⟩, hRp, h2⟩ := except_bind_ok h1
                obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                injection h2 with hp; injection hp with hl hrem; subst hl; subst hrem
                exact .paren hk (ihExpr hL) hkRp
            · cases h
      · intro ts rem l h
        cases ts with
        | nil => simp [parseLvlAll] at h
        | cons t rest =>
            simp only [parseLvlAll] at h
            split at h
            · next hk =>
                obtain ⟨⟨l', rem'⟩, hL, h1⟩ := except_bind_ok h
                injection h1 with hp; injection hp with hl hrem; subst hl; subst hrem
                exact .succ hk (ihAtom hL)
            · next hk =>
                cases rest with
                | nil => exact .atom (ihAtom h)
                | cons tNext rest' =>
                    dsimp only at h
                    split at h
                    · obtain ⟨⟨a, ts1⟩, hA, h1⟩ := except_bind_ok h
                      obtain ⟨⟨b, rem'⟩, hB, h2⟩ := except_bind_ok h1
                      injection h2 with hp; injection hp with hl hrem; subst hl; subst hrem
                      exact .lmax hk (ihAtom hA) (ihAtom hB)
                    · exact .atom (ihAtom h)
            · exact .atom (ihAtom h)

def parseLvlListRest (lvlFuel : Nat) : Nat → List Tok → Except FrontErr (List SLvl × List Tok)
  | 0, ts => .error (.parseFuelExhausted (tokSpan ts))
  | _ + 1, [] => .error (.unexpectedEof ⟨0, 0⟩)
  | fuel + 1, t :: rest =>
      match t.kind with
      | .rbrace => .ok ([], rest)
      | .comma => do
          let (l, ts1) ← (parseLvlAll lvlFuel).expr rest
          let (ls, rem) ← parseLvlListRest lvlFuel fuel ts1
          .ok (l :: ls, rem)
      | _ => .error (.expectedToken t.span)

theorem parseLvlListRest_sound {lvlFuel : Nat} :
    ∀ (fuel : Nat) {ts rem : List Tok} {ls : List SLvl},
      parseLvlListRest lvlFuel fuel ts = .ok (ls, rem) → ParsesLvlListRest ts ls rem
  | 0, _, _, _, h => by simp [parseLvlListRest] at h
  | _ + 1, [], _, _, h => by simp [parseLvlListRest] at h
  | fuel + 1, t :: rest, rem, ls, h => by
      simp only [parseLvlListRest] at h
      split at h
      · next hk =>
          injection h with hp; injection hp with hls hrem; subst hls; subst hrem
          exact .nil hk
      · next hk =>
          obtain ⟨⟨l, ts1⟩, hL, h1⟩ := except_bind_ok h
          obtain ⟨⟨ls', rem'⟩, hRec, h2⟩ := except_bind_ok h1
          injection h2 with hp; injection hp with hls hrem; subst hls; subst hrem
          exact .cons hk ((parseLvlAll_sound lvlFuel).2 hL) (parseLvlListRest_sound fuel hRec)
      · cases h

def parseOptLvlInst (fuel : Nat) : List Tok → Except FrontErr (List SLvl × List Tok)
  | [] => .ok ([], [])
  | t :: rest =>
      if t.kind = .dotLBrace then do
        let (l, ts1) ← (parseLvlAll fuel).expr rest
        let (ls, rem) ← parseLvlListRest fuel fuel ts1
        .ok (l :: ls, rem)
      else
        .ok ([], t :: rest)

theorem parseOptLvlInst_sound {fuel : Nat} {ts rem : List Tok} {ls : List SLvl}
    (h : parseOptLvlInst fuel ts = .ok (ls, rem)) : ParsesOptLvlInst ts ls rem := by
  cases ts with
  | nil =>
      simp only [parseOptLvlInst, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .none (Or.inl rfl)
  | cons t rest =>
      simp only [parseOptLvlInst] at h
      split at h
      · next hk =>
          obtain ⟨⟨l, ts1⟩, hL, h1⟩ := except_bind_ok h
          obtain ⟨⟨ls', rem'⟩, hRest, h2⟩ := except_bind_ok h1
          injection h2 with hp; injection hp with hls hrem; subst hls; subst hrem
          exact .some hk ((parseLvlAll_sound fuel).2 hL) (parseLvlListRest_sound fuel hRest)
      · next hnk =>
          injection h with hp; injection hp with hls hrem; subst hls; subst hrem
          exact .none (Or.inr ⟨t, rest, rfl, hnk⟩)

def parseLvlParamsRest : Nat → List Tok → Except FrontErr (List Name × List Tok)
  | 0, ts => .error (.parseFuelExhausted (tokSpan ts))
  | _ + 1, [] => .error (.unexpectedEof ⟨0, 0⟩)
  | fuel + 1, t :: rest =>
      match t.kind with
      | .rbrace => .ok ([], rest)
      | .comma => do
          let (_, u, ts1) ← expectIdent rest
          let (us, rem) ← parseLvlParamsRest fuel ts1
          .ok (u :: us, rem)
      | _ => .error (.expectedToken t.span)

theorem parseLvlParamsRest_sound :
    ∀ (fuel : Nat) {ts rem : List Tok} {us : List Name},
      parseLvlParamsRest fuel ts = .ok (us, rem) → ParsesLvlParamsRest ts us rem
  | 0, _, _, _, h => by simp [parseLvlParamsRest] at h
  | _ + 1, [], _, _, h => by simp [parseLvlParamsRest] at h
  | fuel + 1, t :: rest, rem, us, h => by
      simp only [parseLvlParamsRest] at h
      split at h
      · next hk =>
          injection h with hp; injection hp with hus hrem; subst hus; subst hrem
          exact .nil hk
      · next hk =>
          obtain ⟨⟨_, u, ts1⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨us', rem'⟩, hRec, h2⟩ := except_bind_ok h1
          injection h2 with hp; injection hp with hus hrem; subst hus; subst hrem
          exact .cons hk hkId (parseLvlParamsRest_sound fuel hRec)
      · cases h

def parseOptLvlParams (fuel : Nat) : List Tok → Except FrontErr (List Name × List Tok)
  | [] => .ok ([], [])
  | t :: rest =>
      if t.kind = .dotLBrace then do
        let (_, u, ts1) ← expectIdent rest
        let (us, rem) ← parseLvlParamsRest fuel ts1
        .ok (u :: us, rem)
      else
        .ok ([], t :: rest)

theorem parseOptLvlParams_sound {fuel : Nat} {ts rem : List Tok} {us : List Name}
    (h : parseOptLvlParams fuel ts = .ok (us, rem)) : ParsesOptLvlParams ts us rem := by
  cases ts with
  | nil =>
      simp only [parseOptLvlParams, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .none (Or.inl rfl)
  | cons t rest =>
      simp only [parseOptLvlParams] at h
      split at h
      · next hk =>
          obtain ⟨⟨_, u, ts1⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨us', rem'⟩, hRest, h2⟩ := except_bind_ok h1
          injection h2 with hp; injection hp with hus hrem; subst hus; subst hrem
          exact .some hk hkId (parseLvlParamsRest_sound fuel hRest)
      · next hnk =>
          injection h with hp; injection hp with hus hrem; subst hus; subst hrem
          exact .none (Or.inr ⟨t, rest, rfl, hnk⟩)

/-! ## 2b. Structurally Recursive Cofibration Parser (`CofFns` + `parseCofAll`) -/

structure CofFns where
  cof : List Tok → Except FrontErr (SCof × List Tok)
  cofOr : List Tok → Except FrontErr (SCof × List Tok)
  cofAnd : List Tok → Except FrontErr (SCof × List Tok)
  cofAtom : List Tok → Except FrontErr (SCof × List Tok)

def parseCofAll : Nat → CofFns
  | 0 =>
      { cof := fun ts => .error (.parseFuelExhausted (tokSpan ts))
        cofOr := fun ts => .error (.parseFuelExhausted (tokSpan ts))
        cofAnd := fun ts => .error (.parseFuelExhausted (tokSpan ts))
        cofAtom := fun ts => .error (.parseFuelExhausted (tokSpan ts)) }
  | fuel + 1 =>
      { cof := fun ts =>
          match ts with
          | [] => .error (.unexpectedEof ⟨0, 0⟩)
          | t :: rest =>
              match t.kind with
              | .kwForall => do
                  let (_, i, ts1) ← expectIdent rest
                  let (_, ts2) ← expectTok .dot ts1
                  let (a, rem) ← (parseCofAll fuel).cof ts2
                  .ok (.all i a, rem)
              | _ => (parseCofAll fuel).cofOr (t :: rest)
        cofOr := fun ts => do
          let (a, ts1) ← (parseCofAll fuel).cofAnd ts
          match ts1 with
          | [] => .ok (a, [])
          | t :: rest =>
              if t.kind = .orOp then do
                let (b, rem) ← (parseCofAll fuel).cofOr rest
                .ok (.or a b, rem)
              else
                .ok (a, t :: rest)
        cofAnd := fun ts => do
          let (a, ts1) ← (parseCofAll fuel).cofAtom ts
          match ts1 with
          | [] => .ok (a, [])
          | t :: rest =>
              if t.kind = .andOp then do
                let (b, rem) ← (parseCofAll fuel).cofAnd rest
                .ok (.and a b, rem)
              else
                .ok (a, t :: rest)
        cofAtom := fun ts =>
          match ts with
          | [] => .error (.unexpectedEof ⟨0, 0⟩)
          | t :: rest =>
              match t.kind with
              | .lparen => do
                  let (a, ts1) ← (parseCofAll fuel).cof rest
                  let (_, rem) ← expectTok .rparen ts1
                  .ok (a, rem)
              | _ => do
                  let (r, ts1) ← parseDim (t :: rest)
                  let (_, ts2) ← expectTok .eqSign ts1
                  let (s, rem) ← parseDim ts2
                  .ok (.eq r s, rem) }

private def CofFnsSound (fns : CofFns) : Prop :=
  (∀ {ts rem c}, fns.cof ts = .ok (c, rem) → ParsesCof ts c rem) ∧
  (∀ {ts rem c}, fns.cofOr ts = .ok (c, rem) → ParsesCofOr ts c rem) ∧
  (∀ {ts rem c}, fns.cofAnd ts = .ok (c, rem) → ParsesCofAnd ts c rem) ∧
  (∀ {ts rem c}, fns.cofAtom ts = .ok (c, rem) → ParsesCofAtom ts c rem)

private theorem parseCofAll_sound : ∀ (fuel : Nat), CofFnsSound (parseCofAll fuel)
  | 0 =>
      ⟨fun h => by simp [parseCofAll] at h,
       fun h => by simp [parseCofAll] at h,
       fun h => by simp [parseCofAll] at h,
       fun h => by simp [parseCofAll] at h⟩
  | fuel + 1 => by
      have ⟨ihCof, ihOr, ihAnd, ihAtom⟩ := parseCofAll_sound fuel
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ts rem c h
        cases ts with
        | nil => simp [parseCofAll] at h
        | cons t rest =>
            simp only [parseCofAll] at h
            split at h
            · next hk =>
                obtain ⟨⟨_, i, ts1⟩, hId, h1⟩ := except_bind_ok h
                obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
                obtain ⟨⟨_, ts2⟩, hDot, h2⟩ := except_bind_ok h1
                obtain ⟨tDot, rfl, hkDot, _⟩ := expectTok_ok hDot
                obtain ⟨⟨a, rem'⟩, hA, h3⟩ := except_bind_ok h2
                injection h3 with hp; injection hp with hc hrem; subst hc; subst hrem
                exact .all hk hkId hkDot (ihCof hA)
            · exact .or (ihOr h)
      · intro ts rem c h
        simp only [parseCofAll] at h
        obtain ⟨⟨a, ts1⟩, hA, h1⟩ := except_bind_ok h
        cases ts1 with
        | nil =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact .single (ihAnd hA) (Or.inl rfl)
        | cons t rest =>
            dsimp only at h1
            split at h1
            · next hOr =>
                obtain ⟨⟨b, rem'⟩, hB, h2⟩ := except_bind_ok h1
                injection h2 with hp; injection hp with hc hrem; subst hc; subst hrem
                exact .cons (ihAnd hA) hOr (ihOr hB)
            · next hnOr =>
                injection h1 with hp; injection hp with hc hrem; subst hc; subst hrem
                exact .single (ihAnd hA) (Or.inr ⟨t, rest, rfl, hnOr⟩)
      · intro ts rem c h
        simp only [parseCofAll] at h
        obtain ⟨⟨a, ts1⟩, hA, h1⟩ := except_bind_ok h
        cases ts1 with
        | nil =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact .single (ihAtom hA) (Or.inl rfl)
        | cons t rest =>
            dsimp only at h1
            split at h1
            · next hAnd =>
                obtain ⟨⟨b, rem'⟩, hB, h2⟩ := except_bind_ok h1
                injection h2 with hp; injection hp with hc hrem; subst hc; subst hrem
                exact .cons (ihAtom hA) hAnd (ihAnd hB)
            · next hnAnd =>
                injection h1 with hp; injection hp with hc hrem; subst hc; subst hrem
                exact .single (ihAtom hA) (Or.inr ⟨t, rest, rfl, hnAnd⟩)
      · intro ts rem c h
        cases ts with
        | nil => simp [parseCofAll] at h
        | cons t rest =>
            simp only [parseCofAll] at h
            split at h
            · next hk =>
                obtain ⟨⟨a, ts1⟩, hA, h1⟩ := except_bind_ok h
                obtain ⟨⟨_, rem'⟩, hRp, h2⟩ := except_bind_ok h1
                obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                injection h2 with hp; injection hp with hc hrem; subst hc; subst hrem
                exact .paren hk (ihCof hA) hkRp
            · obtain ⟨⟨r, ts1⟩, hR, h1⟩ := except_bind_ok h
              obtain ⟨⟨_, ts2⟩, hEq, h2⟩ := except_bind_ok h1
              obtain ⟨tEq, rfl, hkEq, _⟩ := expectTok_ok hEq
              obtain ⟨⟨s, rem'⟩, hS, h3⟩ := except_bind_ok h2
              injection h3 with hp; injection hp with hc hrem; subst hc; subst hrem
              exact .eq (parseDim_sound hR) hkEq (parseDim_sound hS)

/-! ## 3. Structurally Recursive Expression Parser (`ParseFns` + `parseAll`) -/

/-- Bundled mutually recursive expression parser operations (enables non-mutual
    structural recursion on `Nat`, keeping `rfl` evaluation fast in the Lean kernel). -/
structure ParseFns where
  expr : List Tok → Except FrontErr (SExpr × List Tok)
  app : List Tok → Except FrontErr (SExpr × List Tok)
  appRest : SExpr → List Tok → Except FrontErr (SExpr × List Tok)
  atom : List Tok → Except FrontErr (SExpr × List Tok)

/-- Soundness invariant for a `ParseFns` bundle. -/
private def ParseFnsSound (fns : ParseFns) : Prop :=
  (∀ {ts rem e}, fns.expr ts = .ok (e, rem) → ParsesExpr ts e rem) ∧
  (∀ {ts rem e}, fns.app ts = .ok (e, rem) → ParsesApp ts e rem) ∧
  (∀ {head ts rem e}, fns.appRest head ts = .ok (e, rem) → ParsesAppRest head ts e rem) ∧
  (∀ {ts rem e}, fns.atom ts = .ok (e, rem) → ParsesAtom ts e rem)

/-- Single-token dispatch for `F3` surface expression forms (`U`, `El`, `lift`, codes, `Glue`). -/
private def parseF3Expr? (fns : ParseFns) (cof : List Tok → Except FrontErr (SCof × List Tok))
    (lvlAtom : List Tok → Except FrontErr (SLvl × List Tok))
    (t : Tok) (rest : List Tok) : Option (Except FrontErr (SExpr × List Tok)) :=
  match t.kind with
  | .kwU => some do
      let (l, rem) ← lvlAtom rest
      .ok (.u l, rem)
  | .kwEl => some do
      let (a, rem) ← fns.atom rest
      .ok (.el a, rem)
  | .kwLift => some do
      let (a, rem) ← fns.atom rest
      .ok (.lift a, rem)
  | .kwCEmpty => some do
      let (l, rem) ← lvlAtom rest
      .ok (.cEmpty l, rem)
  | .kwCUnit => some do
      let (l, rem) ← lvlAtom rest
      .ok (.cUnit l, rem)
  | .kwCBool => some do
      let (l, rem) ← lvlAtom rest
      .ok (.cBool l, rem)
  | .kwCNat => some do
      let (l, rem) ← lvlAtom rest
      .ok (.cNat l, rem)
  | .kwCU => some do
      let (l, ts1) ← lvlAtom rest
      let (j, rem) ← lvlAtom ts1
      .ok (.cU l j, rem)
  | .kwCSum => some do
      let (a, ts1) ← fns.atom rest
      let (b, rem) ← fns.atom ts1
      .ok (.cSum a b, rem)
  | .kwCPi => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, x, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .colon ts2
      let (a, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (_, ts6) ← expectTok .arrow ts5
      let (b, rem) ← fns.expr ts6
      .ok (.cPi x a b, rem)
  | .kwCSigma => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, x, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .colon ts2
      let (a, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (_, ts6) ← expectTok .star ts5
      let (b, rem) ← fns.expr ts6
      .ok (.cSigma x a b, rem)
  | .kwCPathP => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, i, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (a, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (a0, ts6) ← fns.atom ts5
      let (a1, rem) ← fns.atom ts6
      .ok (.cPathP i a a0 a1, rem)
  | .kwGlue => some do
      let (_, ts1) ← expectTok .lbracket rest
      let (φ, ts2) ← cof ts1
      let (_, ts3) ← expectTok .arrow ts2
      let (_, ts4) ← expectTok .lparen ts3
      let (T, ts5) ← fns.expr ts4
      let (_, ts6) ← expectTok .comma ts5
      let (e, ts7) ← fns.expr ts6
      let (_, ts8) ← expectTok .rparen ts7
      let (_, ts9) ← expectTok .rbracket ts8
      let (B, rem) ← fns.atom ts9
      .ok (.glue φ T e B, rem)
  | .kwCGlue => some do
      let (_, ts1) ← expectTok .lbracket rest
      let (φ, ts2) ← cof ts1
      let (_, ts3) ← expectTok .arrow ts2
      let (_, ts4) ← expectTok .lparen ts3
      let (t1, ts5) ← fns.expr ts4
      let (_, ts6) ← expectTok .comma ts5
      let (e, ts7) ← fns.expr ts6
      let (_, ts8) ← expectTok .rparen ts7
      let (_, ts9) ← expectTok .rbracket ts8
      let (b, rem) ← fns.atom ts9
      .ok (.cGlue φ t1 e b, rem)
  | .kwGlueTm => some do
      let (_, ts1) ← expectTok .lbracket rest
      let (φ, ts2) ← cof ts1
      let (_, ts3) ← expectTok .arrow ts2
      let (_, ts4) ← expectTok .lparen ts3
      let (T, ts5) ← fns.expr ts4
      let (_, ts6) ← expectTok .comma ts5
      let (e, ts7) ← fns.expr ts6
      let (_, ts8) ← expectTok .comma ts7
      let (t1, ts9) ← fns.expr ts8
      let (_, ts10) ← expectTok .rparen ts9
      let (_, ts11) ← expectTok .rbracket ts10
      let (B, ts12) ← fns.atom ts11
      let (a, rem) ← fns.atom ts12
      .ok (.glueTm φ T e t1 B a, rem)
  | .kwUnglue => some do
      let (_, ts1) ← expectTok .lbracket rest
      let (φ, ts2) ← cof ts1
      let (_, ts3) ← expectTok .arrow ts2
      let (e, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rbracket ts4
      let (B, ts6) ← fns.atom ts5
      let (g, rem) ← fns.atom ts6
      .ok (.unglue φ e B g, rem)
  | .kwList => some do
      let (A, rem) ← fns.atom rest
      .ok (.list A, rem)
  | .kwCList => some do
      let (a, rem) ← fns.atom rest
      .ok (.cList a, rem)
  | .kwCons => some do
      let (h, ts1) ← fns.atom rest
      let (t1, rem) ← fns.atom ts1
      .ok (.cons h t1, rem)
  | .kwListRec => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, x, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (C, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (z, ts6) ← fns.atom ts5
      let (_, ts7) ← expectTok .lparen ts6
      let (_, h, ts8) ← expectIdent ts7
      let (_, tl, ts9) ← expectIdent ts8
      let (_, r, ts10) ← expectIdent ts9
      let (_, ts11) ← expectTok .dot ts10
      let (c, ts12) ← fns.expr ts11
      let (_, ts13) ← expectTok .rparen ts12
      let (xs, rem) ← fns.atom ts13
      .ok (.listRec x C z h tl r c xs, rem)
  | .kwCS1 => some do
      let (l, rem) ← lvlAtom rest
      .ok (.cS1 l, rem)
  | .kwLoop => some do
      let (r, rem) ← parseDim rest
      .ok (.loop r, rem)
  | .kwS1Rec => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, x, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (C, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (b, ts6) ← fns.atom ts5
      let (_, ts7) ← expectTok .lparen ts6
      let (_, i, ts8) ← expectIdent ts7
      let (_, ts9) ← expectTok .dot ts8
      let (l, ts10) ← fns.expr ts9
      let (_, ts11) ← expectTok .rparen ts10
      let (scrut, rem) ← fns.atom ts11
      .ok (.s1Rec x C b i l scrut, rem)
  | .kwSusp => some do
      let (A, rem) ← fns.atom rest
      .ok (.susp A, rem)
  | .kwCSusp => some do
      let (a, rem) ← fns.atom rest
      .ok (.cSusp a, rem)
  | .kwMerid => some do
      let (a, ts1) ← fns.atom rest
      let (r, rem) ← parseDim ts1
      .ok (.merid a r, rem)
  | .kwSuspRec => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, x, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (C, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (nTerm, ts6) ← fns.atom ts5
      let (sTerm, ts7) ← fns.atom ts6
      let (_, ts8) ← expectTok .lparen ts7
      let (_, a, ts9) ← expectIdent ts8
      let (_, i, ts10) ← expectIdent ts9
      let (_, ts11) ← expectTok .dot ts10
      let (m, ts12) ← fns.expr ts11
      let (_, ts13) ← expectTok .rparen ts12
      let (scrut, rem) ← fns.atom ts13
      .ok (.suspRec x C nTerm sTerm a i m scrut, rem)
  | .kwCoeSusp => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, i, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (A, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (r, ts6) ← parseDim ts5
      let (r', ts7) ← parseDim ts6
      let (b, rem) ← fns.atom ts7
      .ok (.coeSusp i A r r' b, rem)
  | .kwTrunc => some do
      let (A, rem) ← fns.atom rest
      .ok (.trunc A, rem)
  | .kwCTrunc => some do
      let (a, rem) ← fns.atom rest
      .ok (.cTrunc a, rem)
  | .kwInTrunc => some do
      let (a, rem) ← fns.atom rest
      .ok (.inTrunc a, rem)
  | .kwSquash => some do
      let (x, ts1) ← fns.atom rest
      let (y, ts2) ← fns.atom ts1
      let (r, rem) ← parseDim ts2
      .ok (.squash x y r, rem)
  | .kwTruncRec => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, x, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (C, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (_, ts6) ← expectTok .lparen ts5
      let (_, a, ts7) ← expectIdent ts6
      let (_, ts8) ← expectTok .dot ts7
      let (f, ts9) ← fns.expr ts8
      let (_, ts10) ← expectTok .rparen ts9
      let (sq, ts11) ← fns.atom ts10
      let (scrut, rem) ← fns.atom ts11
      .ok (.truncRec x C a f sq scrut, rem)
  | .kwCoeTrunc => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, i, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (A, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (r, ts6) ← parseDim ts5
      let (r', ts7) ← parseDim ts6
      let (b, rem) ← fns.atom ts7
      .ok (.coeTrunc i A r r' b, rem)
  | .kwId => some do
      let (A, ts1) ← fns.atom rest
      let (a0, ts2) ← fns.atom ts1
      let (a1, rem) ← fns.atom ts2
      .ok (.id A a0 a1, rem)
  | .kwCId => some do
      let (a, ts1) ← fns.atom rest
      let (a0, ts2) ← fns.atom ts1
      let (a1, rem) ← fns.atom ts2
      .ok (.cId a a0 a1, rem)
  | .kwIdIn => some do
      let (_, ts1) ← expectTok .lbracket rest
      let (φ, ts2) ← cof ts1
      let (_, ts3) ← expectTok .rbracket ts2
      let (p, rem) ← fns.atom ts3
      .ok (.idIn φ p, rem)
  | .kwIdRec => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, y, ts2) ← expectIdent ts1
      let (_, p, ts3) ← expectIdent ts2
      let (_, ts4) ← expectTok .dot ts3
      let (C, ts5) ← fns.expr ts4
      let (_, ts6) ← expectTok .rparen ts5
      let (A, ts7) ← fns.atom ts6
      let (a0, ts8) ← fns.atom ts7
      let (d, ts9) ← fns.atom ts8
      let (e, rem) ← fns.atom ts9
      .ok (.idRec y p C A a0 d e, rem)
  | .kwCoeId => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, i, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (A, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .comma ts4
      let (a0, ts6) ← fns.expr ts5
      let (_, ts7) ← expectTok .comma ts6
      let (a1, ts8) ← fns.expr ts7
      let (_, ts9) ← expectTok .rparen ts8
      let (r, ts10) ← parseDim ts9
      let (r', ts11) ← parseDim ts10
      let (b, rem) ← fns.atom ts11
      .ok (.coeId i A a0 a1 r r' b, rem)
  | .kwQuot => some do
      let (A, ts1) ← fns.atom rest
      let (_, ts2) ← expectTok .lparen ts1
      let (_, x, ts3) ← expectIdent ts2
      let (_, y, ts4) ← expectIdent ts3
      let (_, ts5) ← expectTok .dot ts4
      let (R, ts6) ← fns.expr ts5
      let (_, rem) ← expectTok .rparen ts6
      .ok (.quot A x y R, rem)
  | .kwCQuot => some do
      let (a, ts1) ← fns.atom rest
      let (_, ts2) ← expectTok .lparen ts1
      let (_, x, ts3) ← expectIdent ts2
      let (_, y, ts4) ← expectIdent ts3
      let (_, ts5) ← expectTok .dot ts4
      let (r, ts6) ← fns.expr ts5
      let (_, rem) ← expectTok .rparen ts6
      .ok (.cQuot a x y r, rem)
  | .kwQuotIn => some do
      let (a, rem) ← fns.atom rest
      .ok (.quotIn a, rem)
  | .kwQuotEq => some do
      let (a0, ts1) ← fns.atom rest
      let (a1, ts2) ← fns.atom ts1
      let (rel, ts3) ← fns.atom ts2
      let (r, rem) ← parseDim ts3
      .ok (.quotEq a0 a1 rel r, rem)
  | .kwQuotTrunc => some do
      let (x, ts1) ← fns.atom rest
      let (y, ts2) ← fns.atom ts1
      let (p, ts3) ← fns.atom ts2
      let (q, ts4) ← fns.atom ts3
      let (r, ts5) ← parseDim ts4
      let (s, rem) ← parseDim ts5
      .ok (.quotTrunc x y p q r s, rem)
  | .kwQuotRec => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, x, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (C, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (_, ts6) ← expectTok .lparen ts5
      let (_, a, ts7) ← expectIdent ts6
      let (_, ts8) ← expectTok .dot ts7
      let (f, ts9) ← fns.expr ts8
      let (_, ts10) ← expectTok .rparen ts9
      let (eq, ts11) ← fns.atom ts10
      let (tr, ts12) ← fns.atom ts11
      let (scrut, rem) ← fns.atom ts12
      .ok (.quotRec x C a f eq tr scrut, rem)
  | .kwCoeQuot => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, i, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (A, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .comma ts4
      let (_, ts6) ← expectTok .lparen ts5
      let (_, x, ts7) ← expectIdent ts6
      let (_, y, ts8) ← expectIdent ts7
      let (_, ts9) ← expectTok .dot ts8
      let (R, ts10) ← fns.expr ts9
      let (_, ts11) ← expectTok .rparen ts10
      let (_, ts12) ← expectTok .rparen ts11
      let (r, ts13) ← parseDim ts12
      let (r', ts14) ← parseDim ts13
      let (b, rem) ← fns.atom ts14
      .ok (.coeQuot i A x y R r r' b, rem)
  | .kwPushout => some do
      let (A, ts1) ← fns.atom rest
      let (B, ts2) ← fns.atom ts1
      let (C, ts3) ← fns.atom ts2
      let (f, ts4) ← fns.atom ts3
      let (g, rem) ← fns.atom ts4
      .ok (.pushout A B C f g, rem)
  | .kwCPushout => some do
      let (a, ts1) ← fns.atom rest
      let (b, ts2) ← fns.atom ts1
      let (c, ts3) ← fns.atom ts2
      let (f, ts4) ← fns.atom ts3
      let (g, rem) ← fns.atom ts4
      .ok (.cPushout a b c f g, rem)
  | .kwInlP => some do
      let (a, rem) ← fns.atom rest
      .ok (.inlP a, rem)
  | .kwInrP => some do
      let (b, rem) ← fns.atom rest
      .ok (.inrP b, rem)
  | .kwGlueP => some do
      let (f, ts1) ← fns.atom rest
      let (g, ts2) ← fns.atom ts1
      let (c, ts3) ← fns.atom ts2
      let (r, rem) ← parseDim ts3
      .ok (.glueP f g c r, rem)
  | .kwPushoutRec => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, x, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (M, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .rparen ts4
      let (_, ts6) ← expectTok .lparen ts5
      let (_, a, ts7) ← expectIdent ts6
      let (_, ts8) ← expectTok .dot ts7
      let (fl, ts9) ← fns.expr ts8
      let (_, ts10) ← expectTok .rparen ts9
      let (_, ts11) ← expectTok .lparen ts10
      let (_, b, ts12) ← expectIdent ts11
      let (_, ts13) ← expectTok .dot ts12
      let (fr, ts14) ← fns.expr ts13
      let (_, ts15) ← expectTok .rparen ts14
      let (_, ts16) ← expectTok .lparen ts15
      let (_, c, ts17) ← expectIdent ts16
      let (_, i, ts18) ← expectIdent ts17
      let (_, ts19) ← expectTok .dot ts18
      let (fg, ts20) ← fns.expr ts19
      let (_, ts21) ← expectTok .rparen ts20
      let (scrut, rem) ← fns.atom ts21
      .ok (.pushoutRec x M a fl b fr c i fg scrut, rem)
  | .kwCoePushout => some do
      let (_, ts1) ← expectTok .lparen rest
      let (_, i, ts2) ← expectIdent ts1
      let (_, ts3) ← expectTok .dot ts2
      let (A, ts4) ← fns.expr ts3
      let (_, ts5) ← expectTok .comma ts4
      let (B, ts6) ← fns.expr ts5
      let (_, ts7) ← expectTok .comma ts6
      let (C, ts8) ← fns.expr ts7
      let (_, ts9) ← expectTok .comma ts8
      let (f, ts10) ← fns.expr ts9
      let (_, ts11) ← expectTok .comma ts10
      let (g, ts12) ← fns.expr ts11
      let (_, ts13) ← expectTok .rparen ts12
      let (r, ts14) ← parseDim ts13
      let (r', ts15) ← parseDim ts14
      let (b, rem) ← fns.atom ts15
      .ok (.coePushout i A B C f g r r' b, rem)
  | _ => none

private theorem parseF3Expr?_sound {fns : ParseFns}
    {cof : List Tok → Except FrontErr (SCof × List Tok)}
    {lvlAtom : List Tok → Except FrontErr (SLvl × List Tok)}
    (hfns : ParseFnsSound fns)
    (hcof : ∀ {ts rem c}, cof ts = .ok (c, rem) → ParsesCof ts c rem)
    (hlvl : ∀ {ts rem l}, lvlAtom ts = .ok (l, rem) → ParsesLvlAtom ts l rem)
    {t : Tok} {rest rem : List Tok} {e : SExpr}
    (h : parseF3Expr? fns cof lvlAtom t rest = some (.ok (e, rem))) :
    ParsesExpr (t :: rest) e rem := by
  have ⟨ihExpr, _, _, ihAtom⟩ := hfns
  unfold parseF3Expr? at h
  split at h
  · next hk =>
      injection h with h
      obtain ⟨⟨l, rem'⟩, hL, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .u hk (hlvl hL)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .el hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .lift hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨l, rem'⟩, hL, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cEmpty hk (hlvl hL)
  · next hk =>
      injection h with h
      obtain ⟨⟨l, rem'⟩, hL, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cUnit hk (hlvl hL)
  · next hk =>
      injection h with h
      obtain ⟨⟨l, rem'⟩, hL, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cBool hk (hlvl hL)
  · next hk =>
      injection h with h
      obtain ⟨⟨l, rem'⟩, hL, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cNat hk (hlvl hL)
  · next hk =>
      injection h with h
      obtain ⟨⟨l, ts1⟩, hL, h1⟩ := except_bind_ok h
      obtain ⟨⟨j, rem'⟩, hJ, h2⟩ := except_bind_ok h1
      injection h2 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cU hk (hlvl hL) (hlvl hJ)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, ts1⟩, hA, h1⟩ := except_bind_ok h
      obtain ⟨⟨b, rem'⟩, hB, h2⟩ := except_bind_ok h1
      injection h2 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cSum hk (ihAtom hA) (ihAtom hB)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, x, ts2⟩, hId, h2⟩ := except_bind_ok h1
      obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
      obtain ⟨⟨_, ts3⟩, hCol, h3⟩ := except_bind_ok h2
      obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
      obtain ⟨⟨a, ts4⟩, hA, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨_, ts6⟩, hArr, h6⟩ := except_bind_ok h5
      obtain ⟨tArr, rfl, hkArr, _⟩ := expectTok_ok hArr
      obtain ⟨⟨b, rem'⟩, hB, h7⟩ := except_bind_ok h6
      injection h7 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cPi hk hkLp hkId hkCol (ihExpr hA) hkRp hkArr (ihExpr hB)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, x, ts2⟩, hId, h2⟩ := except_bind_ok h1
      obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
      obtain ⟨⟨_, ts3⟩, hCol, h3⟩ := except_bind_ok h2
      obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
      obtain ⟨⟨a, ts4⟩, hA, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨_, ts6⟩, hSt, h6⟩ := except_bind_ok h5
      obtain ⟨tSt, rfl, hkSt, _⟩ := expectTok_ok hSt
      obtain ⟨⟨b, rem'⟩, hB, h7⟩ := except_bind_ok h6
      injection h7 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cSigma hk hkLp hkId hkCol (ihExpr hA) hkRp hkSt (ihExpr hB)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, i, ts2⟩, hId, h2⟩ := except_bind_ok h1
      obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
      obtain ⟨⟨_, ts3⟩, hDot, h3⟩ := except_bind_ok h2
      obtain ⟨tDot, rfl, hkDot, _⟩ := expectTok_ok hDot
      obtain ⟨⟨a, ts4⟩, hA, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨a0, ts6⟩, ha0, h6⟩ := except_bind_ok h5
      obtain ⟨⟨a1, rem'⟩, ha1, h7⟩ := except_bind_ok h6
      injection h7 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cPathP hk hkLp hkId hkDot (ihExpr hA) hkRp (ihAtom ha0) (ihAtom ha1)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLb, h1⟩ := except_bind_ok h
      obtain ⟨tLb, rfl, hkLb, _⟩ := expectTok_ok hLb
      obtain ⟨⟨φ, ts2⟩, hφ, h2⟩ := except_bind_ok h1
      obtain ⟨⟨_, ts3⟩, hArr, h3⟩ := except_bind_ok h2
      obtain ⟨tArr, rfl, hkArr, _⟩ := expectTok_ok hArr
      obtain ⟨⟨_, ts4⟩, hLp, h4⟩ := except_bind_ok h3
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨T, ts5⟩, hT, h5⟩ := except_bind_ok h4
      obtain ⟨⟨_, ts6⟩, hCom, h6⟩ := except_bind_ok h5
      obtain ⟨tCom, rfl, hkCom, _⟩ := expectTok_ok hCom
      obtain ⟨⟨e0, ts7⟩, hE0, h7⟩ := except_bind_ok h6
      obtain ⟨⟨_, ts8⟩, hRp, h8⟩ := except_bind_ok h7
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨_, ts9⟩, hRb, h9⟩ := except_bind_ok h8
      obtain ⟨tRb, rfl, hkRb, _⟩ := expectTok_ok hRb
      obtain ⟨⟨B, rem'⟩, hB, h10⟩ := except_bind_ok h9
      injection h10 with hp; injection hp with he hrem; subst he; subst hrem
      exact .glue hk hkLb (hcof hφ) hkArr hkLp (ihExpr hT) hkCom (ihExpr hE0) hkRp hkRb (ihAtom hB)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLb, h1⟩ := except_bind_ok h
      obtain ⟨tLb, rfl, hkLb, _⟩ := expectTok_ok hLb
      obtain ⟨⟨φ, ts2⟩, hφ, h2⟩ := except_bind_ok h1
      obtain ⟨⟨_, ts3⟩, hArr, h3⟩ := except_bind_ok h2
      obtain ⟨tArr, rfl, hkArr, _⟩ := expectTok_ok hArr
      obtain ⟨⟨_, ts4⟩, hLp, h4⟩ := except_bind_ok h3
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨t1, ts5⟩, ht1, h5⟩ := except_bind_ok h4
      obtain ⟨⟨_, ts6⟩, hCom, h6⟩ := except_bind_ok h5
      obtain ⟨tCom, rfl, hkCom, _⟩ := expectTok_ok hCom
      obtain ⟨⟨e0, ts7⟩, hE0, h7⟩ := except_bind_ok h6
      obtain ⟨⟨_, ts8⟩, hRp, h8⟩ := except_bind_ok h7
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨_, ts9⟩, hRb, h9⟩ := except_bind_ok h8
      obtain ⟨tRb, rfl, hkRb, _⟩ := expectTok_ok hRb
      obtain ⟨⟨b, rem'⟩, hb, h10⟩ := except_bind_ok h9
      injection h10 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cGlue hk hkLb (hcof hφ) hkArr hkLp (ihExpr ht1) hkCom (ihExpr hE0) hkRp hkRb (ihAtom hb)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLb, h1⟩ := except_bind_ok h
      obtain ⟨tLb, rfl, hkLb, _⟩ := expectTok_ok hLb
      obtain ⟨⟨φ, ts2⟩, hφ, h2⟩ := except_bind_ok h1
      obtain ⟨⟨_, ts3⟩, hArr, h3⟩ := except_bind_ok h2
      obtain ⟨tArr, rfl, hkArr, _⟩ := expectTok_ok hArr
      obtain ⟨⟨_, ts4⟩, hLp, h4⟩ := except_bind_ok h3
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨T, ts5⟩, hT, h5⟩ := except_bind_ok h4
      obtain ⟨⟨_, ts6⟩, hCom1, h6⟩ := except_bind_ok h5
      obtain ⟨tCom1, rfl, hkCom1, _⟩ := expectTok_ok hCom1
      obtain ⟨⟨e0, ts7⟩, hE0, h7⟩ := except_bind_ok h6
      obtain ⟨⟨_, ts8⟩, hCom2, h8⟩ := except_bind_ok h7
      obtain ⟨tCom2, rfl, hkCom2, _⟩ := expectTok_ok hCom2
      obtain ⟨⟨t1, ts9⟩, ht1, h9⟩ := except_bind_ok h8
      obtain ⟨⟨_, ts10⟩, hRp, h10⟩ := except_bind_ok h9
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨_, ts11⟩, hRb, h11⟩ := except_bind_ok h10
      obtain ⟨tRb, rfl, hkRb, _⟩ := expectTok_ok hRb
      obtain ⟨⟨B, ts12⟩, hB, h12⟩ := except_bind_ok h11
      obtain ⟨⟨a, rem'⟩, hA, h13⟩ := except_bind_ok h12
      injection h13 with hp; injection hp with he hrem; subst he; subst hrem
      exact .glueTm hk hkLb (hcof hφ) hkArr hkLp (ihExpr hT) hkCom1 (ihExpr hE0) hkCom2
        (ihExpr ht1) hkRp hkRb (ihAtom hB) (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLb, h1⟩ := except_bind_ok h
      obtain ⟨tLb, rfl, hkLb, _⟩ := expectTok_ok hLb
      obtain ⟨⟨φ, ts2⟩, hφ, h2⟩ := except_bind_ok h1
      obtain ⟨⟨_, ts3⟩, hArr, h3⟩ := except_bind_ok h2
      obtain ⟨tArr, rfl, hkArr, _⟩ := expectTok_ok hArr
      obtain ⟨⟨e0, ts4⟩, hE0, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hRb, h5⟩ := except_bind_ok h4
      obtain ⟨tRb, rfl, hkRb, _⟩ := expectTok_ok hRb
      obtain ⟨⟨B, ts6⟩, hB, h6⟩ := except_bind_ok h5
      obtain ⟨⟨g, rem'⟩, hG, h7⟩ := except_bind_ok h6
      injection h7 with hp; injection hp with he hrem; subst he; subst hrem
      exact .unglue hk hkLb (hcof hφ) hkArr (ihExpr hE0) hkRb (ihAtom hB) (ihAtom hG)
  · next hk =>
      injection h with h
      obtain ⟨⟨A, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .list hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cList hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨hd, ts1⟩, hH, h1⟩ := except_bind_ok h
      obtain ⟨⟨tl, rem'⟩, hT, h2⟩ := except_bind_ok h1
      injection h2 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cons hk (ihAtom hH) (ihAtom hT)
  · next hk =>
      injection h with h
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
      obtain ⟨⟨_, hd, ts8⟩, hH, h8⟩ := except_bind_ok h7
      obtain ⟨tH, rfl, hkH, _⟩ := expectIdent_ok hH
      obtain ⟨⟨_, tl, ts9⟩, hT, h9⟩ := except_bind_ok h8
      obtain ⟨tT, rfl, hkT, _⟩ := expectIdent_ok hT
      obtain ⟨⟨_, r, ts10⟩, hR, h10⟩ := except_bind_ok h9
      obtain ⟨tR, rfl, hkR, _⟩ := expectIdent_ok hR
      obtain ⟨⟨_, ts11⟩, hDot2, h11⟩ := except_bind_ok h10
      obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
      obtain ⟨⟨c, ts12⟩, hSc, h12⟩ := except_bind_ok h11
      obtain ⟨⟨_, ts13⟩, hRp2, h13⟩ := except_bind_ok h12
      obtain ⟨tRp2, rfl, hkRp2, _⟩ := expectTok_ok hRp2
      obtain ⟨⟨xs, rem'⟩, hXs, h14⟩ := except_bind_ok h13
      injection h14 with hp; injection hp with he hrem; subst he; subst hrem
      exact .listRec hk hkLp1 hkId1 hkDot1 (ihExpr hC) hkRp1 (ihAtom hZ)
        hkLp2 hkH hkT hkR hkDot2 (ihExpr hSc) hkRp2 (ihAtom hXs)
  · next hk =>
      injection h with h
      obtain ⟨⟨l, rem'⟩, hL, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cS1 hk (hlvl hL)
  · next hk =>
      injection h with h
      obtain ⟨⟨r, rem'⟩, hR, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .loop hk (parseDim_sound hR)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp1, h1⟩ := except_bind_ok h
      obtain ⟨tLp1, rfl, hkLp1, _⟩ := expectTok_ok hLp1
      obtain ⟨⟨_, x, ts2⟩, hId1, h2⟩ := except_bind_ok h1
      obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
      obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
      obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
      obtain ⟨⟨C, ts4⟩, hC, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hRp1, h5⟩ := except_bind_ok h4
      obtain ⟨tRp1, rfl, hkRp1, _⟩ := expectTok_ok hRp1
      obtain ⟨⟨b, ts6⟩, hB, h6⟩ := except_bind_ok h5
      obtain ⟨⟨_, ts7⟩, hLp2, h7⟩ := except_bind_ok h6
      obtain ⟨tLp2, rfl, hkLp2, _⟩ := expectTok_ok hLp2
      obtain ⟨⟨_, i, ts8⟩, hI, h8⟩ := except_bind_ok h7
      obtain ⟨tI, rfl, hkI, _⟩ := expectIdent_ok hI
      obtain ⟨⟨_, ts9⟩, hDot2, h9⟩ := except_bind_ok h8
      obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
      obtain ⟨⟨l, ts10⟩, hL, h10⟩ := except_bind_ok h9
      obtain ⟨⟨_, ts11⟩, hRp2, h11⟩ := except_bind_ok h10
      obtain ⟨tRp2, rfl, hkRp2, _⟩ := expectTok_ok hRp2
      obtain ⟨⟨scrut, rem'⟩, hSc, h12⟩ := except_bind_ok h11
      injection h12 with hp; injection hp with he hrem; subst he; subst hrem
      exact .s1Rec hk hkLp1 hkId1 hkDot1 (ihExpr hC) hkRp1 (ihAtom hB)
        hkLp2 hkI hkDot2 (ihExpr hL) hkRp2 (ihAtom hSc)
  · next hk =>
      injection h with h
      obtain ⟨⟨A, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .susp hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cSusp hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, ts1⟩, hA, h1⟩ := except_bind_ok h
      obtain ⟨⟨r, rem'⟩, hR, h2⟩ := except_bind_ok h1
      injection h2 with hp; injection hp with he hrem; subst he; subst hrem
      exact .merid hk (ihAtom hA) (parseDim_sound hR)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp1, h1⟩ := except_bind_ok h
      obtain ⟨tLp1, rfl, hkLp1, _⟩ := expectTok_ok hLp1
      obtain ⟨⟨_, x, ts2⟩, hId1, h2⟩ := except_bind_ok h1
      obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
      obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
      obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
      obtain ⟨⟨C, ts4⟩, hC, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hRp1, h5⟩ := except_bind_ok h4
      obtain ⟨tRp1, rfl, hkRp1, _⟩ := expectTok_ok hRp1
      obtain ⟨⟨nTerm, ts6⟩, hN, h6⟩ := except_bind_ok h5
      obtain ⟨⟨sTerm, ts7⟩, hS, h7⟩ := except_bind_ok h6
      obtain ⟨⟨_, ts8⟩, hLp2, h8⟩ := except_bind_ok h7
      obtain ⟨tLp2, rfl, hkLp2, _⟩ := expectTok_ok hLp2
      obtain ⟨⟨_, a, ts9⟩, hA, h9⟩ := except_bind_ok h8
      obtain ⟨tA, rfl, hkA, _⟩ := expectIdent_ok hA
      obtain ⟨⟨_, i, ts10⟩, hI, h10⟩ := except_bind_ok h9
      obtain ⟨tI, rfl, hkI, _⟩ := expectIdent_ok hI
      obtain ⟨⟨_, ts11⟩, hDot2, h11⟩ := except_bind_ok h10
      obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
      obtain ⟨⟨m, ts12⟩, hM, h12⟩ := except_bind_ok h11
      obtain ⟨⟨_, ts13⟩, hRp2, h13⟩ := except_bind_ok h12
      obtain ⟨tRp2, rfl, hkRp2, _⟩ := expectTok_ok hRp2
      obtain ⟨⟨scrut, rem'⟩, hSc, h14⟩ := except_bind_ok h13
      injection h14 with hp; injection hp with he hrem; subst he; subst hrem
      exact .suspRec hk hkLp1 hkId1 hkDot1 (ihExpr hC) hkRp1 (ihAtom hN) (ihAtom hS)
        hkLp2 hkA hkI hkDot2 (ihExpr hM) hkRp2 (ihAtom hSc)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, i, ts2⟩, hId1, h2⟩ := except_bind_ok h1
      obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
      obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
      obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
      obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨r, ts6⟩, hR, h6⟩ := except_bind_ok h5
      obtain ⟨⟨r', ts7⟩, hR', h7⟩ := except_bind_ok h6
      obtain ⟨⟨b, rem'⟩, hB, h8⟩ := except_bind_ok h7
      injection h8 with hp; injection hp with he hrem; subst he; subst hrem
      exact .coeSusp hk hkLp hkId1 hkDot1 (ihExpr hA) hkRp
        (parseDim_sound hR) (parseDim_sound hR') (ihAtom hB)
  · next hk =>
      injection h with h
      obtain ⟨⟨A, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .trunc hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cTrunc hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .inTrunc hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨x, ts1⟩, hX, h1⟩ := except_bind_ok h
      obtain ⟨⟨y, ts2⟩, hY, h2⟩ := except_bind_ok h1
      obtain ⟨⟨r, rem'⟩, hR, h3⟩ := except_bind_ok h2
      injection h3 with hp; injection hp with he hrem; subst he; subst hrem
      exact .squash hk (ihAtom hX) (ihAtom hY) (parseDim_sound hR)
  · next hk =>
      injection h with h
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
      obtain ⟨⟨f, ts9⟩, hF, h9⟩ := except_bind_ok h8
      obtain ⟨⟨_, ts10⟩, hRp2, h10⟩ := except_bind_ok h9
      obtain ⟨tRp2, rfl, hkRp2, _⟩ := expectTok_ok hRp2
      obtain ⟨⟨sq, ts11⟩, hSq, h11⟩ := except_bind_ok h10
      obtain ⟨⟨scrut, rem'⟩, hSc, h12⟩ := except_bind_ok h11
      injection h12 with hp; injection hp with he hrem; subst he; subst hrem
      exact .truncRec hk hkLp1 hkId1 hkDot1 (ihExpr hC) hkRp1
        hkLp2 hkA hkDot2 (ihExpr hF) hkRp2 (ihAtom hSq) (ihAtom hSc)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, i, ts2⟩, hId1, h2⟩ := except_bind_ok h1
      obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
      obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
      obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
      obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨r, ts6⟩, hR, h6⟩ := except_bind_ok h5
      obtain ⟨⟨r', ts7⟩, hR', h7⟩ := except_bind_ok h6
      obtain ⟨⟨b, rem'⟩, hB, h8⟩ := except_bind_ok h7
      injection h8 with hp; injection hp with he hrem; subst he; subst hrem
      exact .coeTrunc hk hkLp hkId1 hkDot1 (ihExpr hA) hkRp
        (parseDim_sound hR) (parseDim_sound hR') (ihAtom hB)
  · next hk =>
      injection h with h
      obtain ⟨⟨A, ts1⟩, hA, h1⟩ := except_bind_ok h
      obtain ⟨⟨a0, ts2⟩, h0, h2⟩ := except_bind_ok h1
      obtain ⟨⟨a1, rem'⟩, h1', h3⟩ := except_bind_ok h2
      injection h3 with hp; injection hp with he hrem; subst he; subst hrem
      exact .id hk (ihAtom hA) (ihAtom h0) (ihAtom h1')
  · next hk =>
      injection h with h
      obtain ⟨⟨a, ts1⟩, hA, h1⟩ := except_bind_ok h
      obtain ⟨⟨a0, ts2⟩, h0, h2⟩ := except_bind_ok h1
      obtain ⟨⟨a1, rem'⟩, h1', h3⟩ := except_bind_ok h2
      injection h3 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cId hk (ihAtom hA) (ihAtom h0) (ihAtom h1')
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLb, h1⟩ := except_bind_ok h
      obtain ⟨tLb, rfl, hkLb, _⟩ := expectTok_ok hLb
      obtain ⟨⟨φ, ts2⟩, hφ, h2⟩ := except_bind_ok h1
      obtain ⟨⟨_, ts3⟩, hRb, h3⟩ := except_bind_ok h2
      obtain ⟨tRb, rfl, hkRb, _⟩ := expectTok_ok hRb
      obtain ⟨⟨p, rem'⟩, hP, h4⟩ := except_bind_ok h3
      injection h4 with hp; injection hp with he hrem; subst he; subst hrem
      exact .idIn hk hkLb (hcof hφ) hkRb (ihAtom hP)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, y, ts2⟩, hY, h2⟩ := except_bind_ok h1
      obtain ⟨tY, rfl, hkY, _⟩ := expectIdent_ok hY
      obtain ⟨⟨_, p, ts3⟩, hP, h3⟩ := except_bind_ok h2
      obtain ⟨tP, rfl, hkP, _⟩ := expectIdent_ok hP
      obtain ⟨⟨_, ts4⟩, hDot, h4⟩ := except_bind_ok h3
      obtain ⟨tDot, rfl, hkDot, _⟩ := expectTok_ok hDot
      obtain ⟨⟨C, ts5⟩, hC, h5⟩ := except_bind_ok h4
      obtain ⟨⟨_, ts6⟩, hRp, h6⟩ := except_bind_ok h5
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨A, ts7⟩, hA, h7⟩ := except_bind_ok h6
      obtain ⟨⟨a0, ts8⟩, h0, h8⟩ := except_bind_ok h7
      obtain ⟨⟨d, ts9⟩, hD, h9⟩ := except_bind_ok h8
      obtain ⟨⟨e', rem'⟩, hE, h10⟩ := except_bind_ok h9
      injection h10 with hp; injection hp with he hrem; subst he; subst hrem
      exact .idRec hk hkLp hkY hkP hkDot (ihExpr hC) hkRp
        (ihAtom hA) (ihAtom h0) (ihAtom hD) (ihAtom hE)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, i, ts2⟩, hId1, h2⟩ := except_bind_ok h1
      obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
      obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
      obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
      obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hC1, h5⟩ := except_bind_ok h4
      obtain ⟨tC1, rfl, hkC1, _⟩ := expectTok_ok hC1
      obtain ⟨⟨a0, ts6⟩, h0, h6⟩ := except_bind_ok h5
      obtain ⟨⟨_, ts7⟩, hC2, h7⟩ := except_bind_ok h6
      obtain ⟨tC2, rfl, hkC2, _⟩ := expectTok_ok hC2
      obtain ⟨⟨a1, ts8⟩, h1', h8⟩ := except_bind_ok h7
      obtain ⟨⟨_, ts9⟩, hRp, h9⟩ := except_bind_ok h8
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨r, ts10⟩, hR, h10⟩ := except_bind_ok h9
      obtain ⟨⟨r', ts11⟩, hR', h11⟩ := except_bind_ok h10
      obtain ⟨⟨b, rem'⟩, hB, h12⟩ := except_bind_ok h11
      injection h12 with hp; injection hp with he hrem; subst he; subst hrem
      exact .coeId hk hkLp hkId1 hkDot1 (ihExpr hA) hkC1 (ihExpr h0) hkC2 (ihExpr h1') hkRp
        (parseDim_sound hR) (parseDim_sound hR') (ihAtom hB)
  · next hk =>
      injection h with h
      obtain ⟨⟨A, ts1⟩, hA, h1⟩ := except_bind_ok h
      obtain ⟨⟨_, ts2⟩, hLp, h2⟩ := except_bind_ok h1
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, x, ts3⟩, hX, h3⟩ := except_bind_ok h2
      obtain ⟨tX, rfl, hkX, _⟩ := expectIdent_ok hX
      obtain ⟨⟨_, y, ts4⟩, hY, h4⟩ := except_bind_ok h3
      obtain ⟨tY, rfl, hkY, _⟩ := expectIdent_ok hY
      obtain ⟨⟨_, ts5⟩, hDot, h5⟩ := except_bind_ok h4
      obtain ⟨tDot, rfl, hkDot, _⟩ := expectTok_ok hDot
      obtain ⟨⟨R, ts6⟩, hR, h6⟩ := except_bind_ok h5
      obtain ⟨⟨_, rem'⟩, hRp, h7⟩ := except_bind_ok h6
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      injection h7 with hp; injection hp with he hrem; subst he; subst hrem
      exact .quot hk (ihAtom hA) hkLp hkX hkY hkDot (ihExpr hR) hkRp
  · next hk =>
      injection h with h
      obtain ⟨⟨a, ts1⟩, hA, h1⟩ := except_bind_ok h
      obtain ⟨⟨_, ts2⟩, hLp, h2⟩ := except_bind_ok h1
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, x, ts3⟩, hX, h3⟩ := except_bind_ok h2
      obtain ⟨tX, rfl, hkX, _⟩ := expectIdent_ok hX
      obtain ⟨⟨_, y, ts4⟩, hY, h4⟩ := except_bind_ok h3
      obtain ⟨tY, rfl, hkY, _⟩ := expectIdent_ok hY
      obtain ⟨⟨_, ts5⟩, hDot, h5⟩ := except_bind_ok h4
      obtain ⟨tDot, rfl, hkDot, _⟩ := expectTok_ok hDot
      obtain ⟨⟨r, ts6⟩, hR, h6⟩ := except_bind_ok h5
      obtain ⟨⟨_, rem'⟩, hRp, h7⟩ := except_bind_ok h6
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      injection h7 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cQuot hk (ihAtom hA) hkLp hkX hkY hkDot (ihExpr hR) hkRp
  · next hk =>
      injection h with h
      obtain ⟨⟨a, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .quotIn hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨a0, ts1⟩, h0, h1⟩ := except_bind_ok h
      obtain ⟨⟨a1, ts2⟩, h1', h2⟩ := except_bind_ok h1
      obtain ⟨⟨rel, ts3⟩, hRel, h3⟩ := except_bind_ok h2
      obtain ⟨⟨r, rem'⟩, hR, h4⟩ := except_bind_ok h3
      injection h4 with hp; injection hp with he hrem; subst he; subst hrem
      exact .quotEq hk (ihAtom h0) (ihAtom h1') (ihAtom hRel) (parseDim_sound hR)
  · next hk =>
      injection h with h
      obtain ⟨⟨x, ts1⟩, hX, h1⟩ := except_bind_ok h
      obtain ⟨⟨y, ts2⟩, hY, h2⟩ := except_bind_ok h1
      obtain ⟨⟨p, ts3⟩, hP, h3⟩ := except_bind_ok h2
      obtain ⟨⟨q, ts4⟩, hQ, h4⟩ := except_bind_ok h3
      obtain ⟨⟨r, ts5⟩, hR, h5⟩ := except_bind_ok h4
      obtain ⟨⟨s, rem'⟩, hS, h6⟩ := except_bind_ok h5
      injection h6 with hp; injection hp with he hrem; subst he; subst hrem
      exact .quotTrunc hk (ihAtom hX) (ihAtom hY) (ihAtom hP) (ihAtom hQ)
        (parseDim_sound hR) (parseDim_sound hS)
  · next hk =>
      injection h with h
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
      obtain ⟨⟨f, ts9⟩, hF, h9⟩ := except_bind_ok h8
      obtain ⟨⟨_, ts10⟩, hRp2, h10⟩ := except_bind_ok h9
      obtain ⟨tRp2, rfl, hkRp2, _⟩ := expectTok_ok hRp2
      obtain ⟨⟨eq, ts11⟩, hEq, h11⟩ := except_bind_ok h10
      obtain ⟨⟨tr, ts12⟩, hTr, h12⟩ := except_bind_ok h11
      obtain ⟨⟨scrut, rem'⟩, hSc, h13⟩ := except_bind_ok h12
      injection h13 with hp; injection hp with he hrem; subst he; subst hrem
      exact .quotRec hk hkLp1 hkId1 hkDot1 (ihExpr hC) hkRp1
        hkLp2 hkA hkDot2 (ihExpr hF) hkRp2 (ihAtom hEq) (ihAtom hTr) (ihAtom hSc)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp1, h1⟩ := except_bind_ok h
      obtain ⟨tLp1, rfl, hkLp1, _⟩ := expectTok_ok hLp1
      obtain ⟨⟨_, i, ts2⟩, hId1, h2⟩ := except_bind_ok h1
      obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
      obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
      obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
      obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hC1, h5⟩ := except_bind_ok h4
      obtain ⟨tC1, rfl, hkC1, _⟩ := expectTok_ok hC1
      obtain ⟨⟨_, ts6⟩, hLp2, h6⟩ := except_bind_ok h5
      obtain ⟨tLp2, rfl, hkLp2, _⟩ := expectTok_ok hLp2
      obtain ⟨⟨_, x, ts7⟩, hX, h7⟩ := except_bind_ok h6
      obtain ⟨tX, rfl, hkX, _⟩ := expectIdent_ok hX
      obtain ⟨⟨_, y, ts8⟩, hY, h8⟩ := except_bind_ok h7
      obtain ⟨tY, rfl, hkY, _⟩ := expectIdent_ok hY
      obtain ⟨⟨_, ts9⟩, hDot2, h9⟩ := except_bind_ok h8
      obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
      obtain ⟨⟨R, ts10⟩, hR, h10⟩ := except_bind_ok h9
      obtain ⟨⟨_, ts11⟩, hRp2, h11⟩ := except_bind_ok h10
      obtain ⟨tRp2, rfl, hkRp2, _⟩ := expectTok_ok hRp2
      obtain ⟨⟨_, ts12⟩, hRp1, h12⟩ := except_bind_ok h11
      obtain ⟨tRp1, rfl, hkRp1, _⟩ := expectTok_ok hRp1
      obtain ⟨⟨r, ts13⟩, hDimR, h13⟩ := except_bind_ok h12
      obtain ⟨⟨r', ts14⟩, hDimR', h14⟩ := except_bind_ok h13
      obtain ⟨⟨b, rem'⟩, hB, h15⟩ := except_bind_ok h14
      injection h15 with hp; injection hp with he hrem; subst he; subst hrem
      exact .coeQuot hk hkLp1 hkId1 hkDot1 (ihExpr hA) hkC1 hkLp2 hkX hkY hkDot2
        (ihExpr hR) hkRp2 hkRp1 (parseDim_sound hDimR) (parseDim_sound hDimR') (ihAtom hB)
  · next hk =>
      injection h with h
      obtain ⟨⟨A, ts1⟩, hA, h1⟩ := except_bind_ok h
      obtain ⟨⟨B, ts2⟩, hB, h2⟩ := except_bind_ok h1
      obtain ⟨⟨C, ts3⟩, hC, h3⟩ := except_bind_ok h2
      obtain ⟨⟨f, ts4⟩, hF, h4⟩ := except_bind_ok h3
      obtain ⟨⟨g, rem'⟩, hG, h5⟩ := except_bind_ok h4
      injection h5 with hp; injection hp with he hrem; subst he; subst hrem
      exact .pushout hk (ihAtom hA) (ihAtom hB) (ihAtom hC) (ihAtom hF) (ihAtom hG)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, ts1⟩, hA, h1⟩ := except_bind_ok h
      obtain ⟨⟨b, ts2⟩, hB, h2⟩ := except_bind_ok h1
      obtain ⟨⟨c, ts3⟩, hC, h3⟩ := except_bind_ok h2
      obtain ⟨⟨f, ts4⟩, hF, h4⟩ := except_bind_ok h3
      obtain ⟨⟨g, rem'⟩, hG, h5⟩ := except_bind_ok h4
      injection h5 with hp; injection hp with he hrem; subst he; subst hrem
      exact .cPushout hk (ihAtom hA) (ihAtom hB) (ihAtom hC) (ihAtom hF) (ihAtom hG)
  · next hk =>
      injection h with h
      obtain ⟨⟨a, rem'⟩, hA, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .inlP hk (ihAtom hA)
  · next hk =>
      injection h with h
      obtain ⟨⟨b, rem'⟩, hB, h1⟩ := except_bind_ok h
      injection h1 with hp; injection hp with he hrem; subst he; subst hrem
      exact .inrP hk (ihAtom hB)
  · next hk =>
      injection h with h
      obtain ⟨⟨f, ts1⟩, hF, h1⟩ := except_bind_ok h
      obtain ⟨⟨g, ts2⟩, hG, h2⟩ := except_bind_ok h1
      obtain ⟨⟨c, ts3⟩, hC, h3⟩ := except_bind_ok h2
      obtain ⟨⟨r, rem'⟩, hR, h4⟩ := except_bind_ok h3
      injection h4 with hp; injection hp with he hrem; subst he; subst hrem
      exact .glueP hk (ihAtom hF) (ihAtom hG) (ihAtom hC) (parseDim_sound hR)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp1, h1⟩ := except_bind_ok h
      obtain ⟨tLp1, rfl, hkLp1, _⟩ := expectTok_ok hLp1
      obtain ⟨⟨_, x, ts2⟩, hX, h2⟩ := except_bind_ok h1
      obtain ⟨tX, rfl, hkX, _⟩ := expectIdent_ok hX
      obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
      obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
      obtain ⟨⟨M, ts4⟩, hM, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hRp1, h5⟩ := except_bind_ok h4
      obtain ⟨tRp1, rfl, hkRp1, _⟩ := expectTok_ok hRp1
      obtain ⟨⟨_, ts6⟩, hLp2, h6⟩ := except_bind_ok h5
      obtain ⟨tLp2, rfl, hkLp2, _⟩ := expectTok_ok hLp2
      obtain ⟨⟨_, a, ts7⟩, hA, h7⟩ := except_bind_ok h6
      obtain ⟨tA, rfl, hkA, _⟩ := expectIdent_ok hA
      obtain ⟨⟨_, ts8⟩, hDot2, h8⟩ := except_bind_ok h7
      obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
      obtain ⟨⟨fl, ts9⟩, hFl, h9⟩ := except_bind_ok h8
      obtain ⟨⟨_, ts10⟩, hRp2, h10⟩ := except_bind_ok h9
      obtain ⟨tRp2, rfl, hkRp2, _⟩ := expectTok_ok hRp2
      obtain ⟨⟨_, ts11⟩, hLp3, h11⟩ := except_bind_ok h10
      obtain ⟨tLp3, rfl, hkLp3, _⟩ := expectTok_ok hLp3
      obtain ⟨⟨_, b, ts12⟩, hB, h12⟩ := except_bind_ok h11
      obtain ⟨tB, rfl, hkB, _⟩ := expectIdent_ok hB
      obtain ⟨⟨_, ts13⟩, hDot3, h13⟩ := except_bind_ok h12
      obtain ⟨tDot3, rfl, hkDot3, _⟩ := expectTok_ok hDot3
      obtain ⟨⟨fr, ts14⟩, hFr, h14⟩ := except_bind_ok h13
      obtain ⟨⟨_, ts15⟩, hRp3, h15⟩ := except_bind_ok h14
      obtain ⟨tRp3, rfl, hkRp3, _⟩ := expectTok_ok hRp3
      obtain ⟨⟨_, ts16⟩, hLp4, h16⟩ := except_bind_ok h15
      obtain ⟨tLp4, rfl, hkLp4, _⟩ := expectTok_ok hLp4
      obtain ⟨⟨_, c, ts17⟩, hC, h17⟩ := except_bind_ok h16
      obtain ⟨tC, rfl, hkC, _⟩ := expectIdent_ok hC
      obtain ⟨⟨_, i, ts18⟩, hI, h18⟩ := except_bind_ok h17
      obtain ⟨tI, rfl, hkI, _⟩ := expectIdent_ok hI
      obtain ⟨⟨_, ts19⟩, hDot4, h19⟩ := except_bind_ok h18
      obtain ⟨tDot4, rfl, hkDot4, _⟩ := expectTok_ok hDot4
      obtain ⟨⟨fg, ts20⟩, hFg, h20⟩ := except_bind_ok h19
      obtain ⟨⟨_, ts21⟩, hRp4, h21⟩ := except_bind_ok h20
      obtain ⟨tRp4, rfl, hkRp4, _⟩ := expectTok_ok hRp4
      obtain ⟨⟨scrut, rem'⟩, hSc, h22⟩ := except_bind_ok h21
      injection h22 with hp; injection hp with he hrem; subst he; subst hrem
      exact .pushoutRec hk hkLp1 hkX hkDot1 (ihExpr hM) hkRp1
        hkLp2 hkA hkDot2 (ihExpr hFl) hkRp2
        hkLp3 hkB hkDot3 (ihExpr hFr) hkRp3
        hkLp4 hkC hkI hkDot4 (ihExpr hFg) hkRp4 (ihAtom hSc)
  · next hk =>
      injection h with h
      obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
      obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
      obtain ⟨⟨_, i, ts2⟩, hId1, h2⟩ := except_bind_ok h1
      obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
      obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
      obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
      obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
      obtain ⟨⟨_, ts5⟩, hC1, h5⟩ := except_bind_ok h4
      obtain ⟨tC1, rfl, hkC1, _⟩ := expectTok_ok hC1
      obtain ⟨⟨B, ts6⟩, hB, h6⟩ := except_bind_ok h5
      obtain ⟨⟨_, ts7⟩, hC2, h7⟩ := except_bind_ok h6
      obtain ⟨tC2, rfl, hkC2, _⟩ := expectTok_ok hC2
      obtain ⟨⟨C, ts8⟩, hC, h8⟩ := except_bind_ok h7
      obtain ⟨⟨_, ts9⟩, hC3, h9⟩ := except_bind_ok h8
      obtain ⟨tC3, rfl, hkC3, _⟩ := expectTok_ok hC3
      obtain ⟨⟨f, ts10⟩, hF, h10⟩ := except_bind_ok h9
      obtain ⟨⟨_, ts11⟩, hC4, h11⟩ := except_bind_ok h10
      obtain ⟨tC4, rfl, hkC4, _⟩ := expectTok_ok hC4
      obtain ⟨⟨g, ts12⟩, hG, h12⟩ := except_bind_ok h11
      obtain ⟨⟨_, ts13⟩, hRp, h13⟩ := except_bind_ok h12
      obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
      obtain ⟨⟨r, ts14⟩, hDimR, h14⟩ := except_bind_ok h13
      obtain ⟨⟨r', ts15⟩, hDimR', h15⟩ := except_bind_ok h14
      obtain ⟨⟨b, rem'⟩, hBb, h16⟩ := except_bind_ok h15
      injection h16 with hp; injection hp with he hrem; subst he; subst hrem
      exact .coePushout hk hkLp hkId1 hkDot1 (ihExpr hA) hkC1 (ihExpr hB) hkC2
        (ihExpr hC) hkC3 (ihExpr hF) hkC4 (ihExpr hG) hkRp
        (parseDim_sound hDimR) (parseDim_sound hDimR') (ihAtom hBb)
  · cases h

/-- Single-token dispatch for `F1`/`F2` expression forms, falling back to `parseF3Expr?` and `fns.app`. -/
private def parseExprStep (fns : ParseFns) (cof : List Tok → Except FrontErr (SCof × List Tok))
    (lvlAtom : List Tok → Except FrontErr (SLvl × List Tok))
    (ts : List Tok) : Except FrontErr (SExpr × List Tok) :=
  match ts with
  | [] => .error (.unexpectedEof ⟨0, 0⟩)
  | t :: rest =>
      match t.kind with
      | .kwSum => do
          let (A, ts1) ← fns.atom rest
          let (B, rem) ← fns.atom ts1
          .ok (.sum A B, rem)
      | .kwPi => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, x, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .colon ts2
          let (A, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (_, ts6) ← expectTok .arrow ts5
          let (B, rem) ← fns.expr ts6
          .ok (.pi x A B, rem)
      | .kwSigma => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, x, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .colon ts2
          let (A, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (_, ts6) ← expectTok .star ts5
          let (B, rem) ← fns.expr ts6
          .ok (.sigma x A B, rem)
      | .kwPathP => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, i, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .dot ts2
          let (A, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (a0, ts6) ← fns.atom ts5
          let (a1, rem) ← fns.atom ts6
          .ok (.pathP i A a0 a1, rem)
      | .kwFun => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, x, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .colon ts2
          let (A, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (_, ts6) ← expectTok .fatArrow ts5
          let (body, rem) ← fns.expr ts6
          .ok (.lam x A body, rem)
      | .lt => do
          let (_, i, ts1) ← expectIdent rest
          let (_, ts2) ← expectTok .gt ts1
          let (body, rem) ← fns.expr ts2
          .ok (.plam i body, rem)
      | .kwSucc => do
          let (e, rem) ← fns.atom rest
          .ok (.succ e, rem)
      | .kwInl => do
          let (e, rem) ← fns.atom rest
          .ok (.inl e, rem)
      | .kwInr => do
          let (e, rem) ← fns.atom rest
          .ok (.inr e, rem)
      | .kwFst => do
          let (e, rem) ← fns.atom rest
          .ok (.fst e, rem)
      | .kwSnd => do
          let (e, rem) ← fns.atom rest
          .ok (.snd e, rem)
      | .kwEmptyRec => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, x, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .dot ts2
          let (C, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (e, rem) ← fns.atom ts5
          .ok (.emptyRec x C e, rem)
      | .kwBoolRec => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, x, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .dot ts2
          let (C, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (e, ts6) ← fns.atom ts5
          let (u0, ts7) ← fns.atom ts6
          let (u1, rem) ← fns.atom ts7
          .ok (.boolRec x C e u0 u1, rem)
      | .kwNatRec => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, x, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .dot ts2
          let (C, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (z, ts6) ← fns.atom ts5
          let (_, ts7) ← expectTok .lparen ts6
          let (_, k, ts8) ← expectIdent ts7
          let (_, r, ts9) ← expectIdent ts8
          let (_, ts10) ← expectTok .dot ts9
          let (s, ts11) ← fns.expr ts10
          let (_, ts12) ← expectTok .rparen ts11
          let (e, rem) ← fns.atom ts12
          .ok (.natRec x C z k r s e, rem)
      | .kwSumRec => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, x, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .dot ts2
          let (C, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (_, ts6) ← expectTok .lparen ts5
          let (_, a, ts7) ← expectIdent ts6
          let (_, ts8) ← expectTok .dot ts7
          let (u, ts9) ← fns.expr ts8
          let (_, ts10) ← expectTok .rparen ts9
          let (_, ts11) ← expectTok .lparen ts10
          let (_, b, ts12) ← expectIdent ts11
          let (_, ts13) ← expectTok .dot ts12
          let (v, ts14) ← fns.expr ts13
          let (_, ts15) ← expectTok .rparen ts14
          let (e, rem) ← fns.atom ts15
          .ok (.sumRec x C a u b v e, rem)
      | .kwSplit => do
          let (_, ts1) ← expectTok .lbracket rest
          let (φ, ts2) ← cof ts1
          let (_, ts3) ← expectTok .arrow ts2
          let (t1, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .pipe ts4
          let (ψ, ts6) ← cof ts5
          let (_, ts7) ← expectTok .arrow ts6
          let (u1, ts8) ← fns.expr ts7
          let (_, rem) ← expectTok .rbracket ts8
          .ok (.split φ t1 ψ u1, rem)
      | .kwCom => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, i, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .dot ts2
          let (A, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (r, ts6) ← parseDim ts5
          let (r', ts7) ← parseDim ts6
          let (_, ts8) ← expectTok .lbracket ts7
          let (φ, ts9) ← cof ts8
          let (_, ts10) ← expectTok .arrow ts9
          let (_, j, ts11) ← expectIdent ts10
          let (_, ts12) ← expectTok .dot ts11
          let (t1, ts13) ← fns.expr ts12
          let (_, ts14) ← expectTok .rbracket ts13
          let (b, rem) ← fns.atom ts14
          .ok (.com i A r r' φ j t1 b, rem)
      | .kwFhcom => do
          let (A, ts1) ← fns.atom rest
          let (r, ts2) ← parseDim ts1
          let (r', ts3) ← parseDim ts2
          let (_, ts4) ← expectTok .lbracket ts3
          let (φ, ts5) ← cof ts4
          let (_, ts6) ← expectTok .arrow ts5
          let (_, j, ts7) ← expectIdent ts6
          let (_, ts8) ← expectTok .dot ts7
          let (t1, ts9) ← fns.expr ts8
          let (_, ts10) ← expectTok .rbracket ts9
          let (b, rem) ← fns.atom ts10
          .ok (.fhcom A r r' φ j t1 b, rem)
      | .kwCoe => do
          let (_, ts1) ← expectTok .lparen rest
          let (_, i, ts2) ← expectIdent ts1
          let (_, ts3) ← expectTok .dot ts2
          let (A, ts4) ← fns.expr ts3
          let (_, ts5) ← expectTok .rparen ts4
          let (r, ts6) ← parseDim ts5
          let (r', ts7) ← parseDim ts6
          let (b, rem) ← fns.atom ts7
          .ok (.coe i A r r' b, rem)
      | .kwHcom => do
          let (A, ts1) ← fns.atom rest
          let (r, ts2) ← parseDim ts1
          let (r', ts3) ← parseDim ts2
          let (_, ts4) ← expectTok .lbracket ts3
          let (φ, ts5) ← cof ts4
          let (_, ts6) ← expectTok .arrow ts5
          let (_, j, ts7) ← expectIdent ts6
          let (_, ts8) ← expectTok .dot ts7
          let (t1, ts9) ← fns.expr ts8
          let (_, ts10) ← expectTok .rbracket ts9
          let (b, rem) ← fns.atom ts10
          .ok (.hcom A r r' φ j t1 b, rem)
      | _ =>
          match parseF3Expr? fns cof lvlAtom t rest with
          | some res => res
          | none => fns.app (t :: rest)

private theorem parseExprStep_sound {fns : ParseFns}
    {cof : List Tok → Except FrontErr (SCof × List Tok)}
    {lvlAtom : List Tok → Except FrontErr (SLvl × List Tok)}
    (hfns : ParseFnsSound fns)
    (hcof : ∀ {ts rem c}, cof ts = .ok (c, rem) → ParsesCof ts c rem)
    (hlvl : ∀ {ts rem l}, lvlAtom ts = .ok (l, rem) → ParsesLvlAtom ts l rem)
    {ts rem : List Tok} {e : SExpr}
    (h : parseExprStep fns cof lvlAtom ts = .ok (e, rem)) : ParsesExpr ts e rem := by
  have ⟨ihExpr, ihApp, _, ihAtom⟩ := hfns
  cases ts with
  | nil => simp [parseExprStep] at h
  | cons t rest =>
      simp only [parseExprStep] at h
      split at h
      · next hk =>
          obtain ⟨⟨A, ts1⟩, hA, h1⟩ := except_bind_ok h
          obtain ⟨⟨B, rem'⟩, hB, h2⟩ := except_bind_ok h1
          injection h2 with hp; injection hp with he hrem; subst he; subst hrem
          exact .sum hk (ihAtom hA) (ihAtom hB)
      · next hk =>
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
      · next hk =>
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
      · next hk =>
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
      · next hk =>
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
      · next hk =>
          obtain ⟨⟨_, i, ts1⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨_, ts2⟩, hGt, h2⟩ := except_bind_ok h1
          obtain ⟨tGt, rfl, hkGt, _⟩ := expectTok_ok hGt
          obtain ⟨⟨body, rem'⟩, hB, h3⟩ := except_bind_ok h2
          injection h3 with hp; injection hp with he hrem; subst he; subst hrem
          exact .plam hk hkId hkGt (ihExpr hB)
      · next hk =>
          obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
          injection h1 with hp; injection hp with he hrem; subst he; subst hrem
          exact .succ hk (ihAtom hE)
      · next hk =>
          obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
          injection h1 with hp; injection hp with he hrem; subst he; subst hrem
          exact .inl hk (ihAtom hE)
      · next hk =>
          obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
          injection h1 with hp; injection hp with he hrem; subst he; subst hrem
          exact .inr hk (ihAtom hE)
      · next hk =>
          obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
          injection h1 with hp; injection hp with he hrem; subst he; subst hrem
          exact .fst hk (ihAtom hE)
      · next hk =>
          obtain ⟨⟨e0, rem'⟩, hE, h1⟩ := except_bind_ok h
          injection h1 with hp; injection hp with he hrem; subst he; subst hrem
          exact .snd hk (ihAtom hE)
      · next hk =>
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
      · next hk =>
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
      · next hk =>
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
      · next hk =>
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
      · next hk =>
          obtain ⟨⟨_, ts1⟩, hLb, h1⟩ := except_bind_ok h
          obtain ⟨tLb, rfl, hkLb, _⟩ := expectTok_ok hLb
          obtain ⟨⟨φ, ts2⟩, hφ, h2⟩ := except_bind_ok h1
          obtain ⟨⟨_, ts3⟩, hArr1, h3⟩ := except_bind_ok h2
          obtain ⟨tArr1, rfl, hkArr1, _⟩ := expectTok_ok hArr1
          obtain ⟨⟨t1, ts4⟩, ht1, h4⟩ := except_bind_ok h3
          obtain ⟨⟨_, ts5⟩, hPipe, h5⟩ := except_bind_ok h4
          obtain ⟨tPipe, rfl, hkPipe, _⟩ := expectTok_ok hPipe
          obtain ⟨⟨ψ, ts6⟩, hψ, h6⟩ := except_bind_ok h5
          obtain ⟨⟨_, ts7⟩, hArr2, h7⟩ := except_bind_ok h6
          obtain ⟨tArr2, rfl, hkArr2, _⟩ := expectTok_ok hArr2
          obtain ⟨⟨u1, ts8⟩, hu1, h8⟩ := except_bind_ok h7
          obtain ⟨⟨_, rem'⟩, hRb, h9⟩ := except_bind_ok h8
          obtain ⟨tRb, rfl, hkRb, _⟩ := expectTok_ok hRb
          injection h9 with hp; injection hp with he hrem; subst he; subst hrem
          exact .split hk hkLb (hcof hφ) hkArr1 (ihExpr ht1) hkPipe (hcof hψ) hkArr2 (ihExpr hu1) hkRb
      · next hk =>
          obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
          obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
          obtain ⟨⟨_, i, ts2⟩, hId1, h2⟩ := except_bind_ok h1
          obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
          obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
          obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
          obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
          obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
          obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
          obtain ⟨⟨r, ts6⟩, hr, h6⟩ := except_bind_ok h5
          obtain ⟨⟨r', ts7⟩, hr', h7⟩ := except_bind_ok h6
          obtain ⟨⟨_, ts8⟩, hLb, h8⟩ := except_bind_ok h7
          obtain ⟨tLb, rfl, hkLb, _⟩ := expectTok_ok hLb
          obtain ⟨⟨φ, ts9⟩, hφ, h9⟩ := except_bind_ok h8
          obtain ⟨⟨_, ts10⟩, hArr, h10⟩ := except_bind_ok h9
          obtain ⟨tArr, rfl, hkArr, _⟩ := expectTok_ok hArr
          obtain ⟨⟨_, j, ts11⟩, hId2, h11⟩ := except_bind_ok h10
          obtain ⟨tId2, rfl, hkId2, _⟩ := expectIdent_ok hId2
          obtain ⟨⟨_, ts12⟩, hDot2, h12⟩ := except_bind_ok h11
          obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
          obtain ⟨⟨t1, ts13⟩, ht1, h13⟩ := except_bind_ok h12
          obtain ⟨⟨_, ts14⟩, hRb, h14⟩ := except_bind_ok h13
          obtain ⟨tRb, rfl, hkRb, _⟩ := expectTok_ok hRb
          obtain ⟨⟨b, rem'⟩, hb, h15⟩ := except_bind_ok h14
          injection h15 with hp; injection hp with he hrem; subst he; subst hrem
          exact .com hk hkLp hkId1 hkDot1 (ihExpr hA) hkRp
            (parseDim_sound hr) (parseDim_sound hr') hkLb
            (hcof hφ) hkArr hkId2 hkDot2 (ihExpr ht1) hkRb (ihAtom hb)
      · next hk =>
          obtain ⟨⟨A, ts1⟩, hA, h1⟩ := except_bind_ok h
          obtain ⟨⟨r, ts2⟩, hr, h2⟩ := except_bind_ok h1
          obtain ⟨⟨r', ts3⟩, hr', h3⟩ := except_bind_ok h2
          obtain ⟨⟨_, ts4⟩, hLb, h4⟩ := except_bind_ok h3
          obtain ⟨tLb, rfl, hkLb, _⟩ := expectTok_ok hLb
          obtain ⟨⟨φ, ts5⟩, hφ, h5⟩ := except_bind_ok h4
          obtain ⟨⟨_, ts6⟩, hArr, h6⟩ := except_bind_ok h5
          obtain ⟨tArr, rfl, hkArr, _⟩ := expectTok_ok hArr
          obtain ⟨⟨_, j, ts7⟩, hId2, h7⟩ := except_bind_ok h6
          obtain ⟨tId2, rfl, hkId2, _⟩ := expectIdent_ok hId2
          obtain ⟨⟨_, ts8⟩, hDot2, h8⟩ := except_bind_ok h7
          obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
          obtain ⟨⟨t1, ts9⟩, ht1, h9⟩ := except_bind_ok h8
          obtain ⟨⟨_, ts10⟩, hRb, h10⟩ := except_bind_ok h9
          obtain ⟨tRb, rfl, hkRb, _⟩ := expectTok_ok hRb
          obtain ⟨⟨b, rem'⟩, hb, h11⟩ := except_bind_ok h10
          injection h11 with hp; injection hp with he hrem; subst he; subst hrem
          exact .fhcom hk (ihAtom hA) (parseDim_sound hr) (parseDim_sound hr') hkLb
            (hcof hφ) hkArr hkId2 hkDot2 (ihExpr ht1) hkRb (ihAtom hb)
      · next hk =>
          obtain ⟨⟨_, ts1⟩, hLp, h1⟩ := except_bind_ok h
          obtain ⟨tLp, rfl, hkLp, _⟩ := expectTok_ok hLp
          obtain ⟨⟨_, i, ts2⟩, hId1, h2⟩ := except_bind_ok h1
          obtain ⟨tId1, rfl, hkId1, _⟩ := expectIdent_ok hId1
          obtain ⟨⟨_, ts3⟩, hDot1, h3⟩ := except_bind_ok h2
          obtain ⟨tDot1, rfl, hkDot1, _⟩ := expectTok_ok hDot1
          obtain ⟨⟨A, ts4⟩, hA, h4⟩ := except_bind_ok h3
          obtain ⟨⟨_, ts5⟩, hRp, h5⟩ := except_bind_ok h4
          obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
          obtain ⟨⟨r, ts6⟩, hr, h6⟩ := except_bind_ok h5
          obtain ⟨⟨r', ts7⟩, hr', h7⟩ := except_bind_ok h6
          obtain ⟨⟨b, rem'⟩, hb, h8⟩ := except_bind_ok h7
          injection h8 with hp; injection hp with he hrem; subst he; subst hrem
          exact .coe hk hkLp hkId1 hkDot1 (ihExpr hA) hkRp
            (parseDim_sound hr) (parseDim_sound hr') (ihAtom hb)
      · next hk =>
          obtain ⟨⟨A, ts1⟩, hA, h1⟩ := except_bind_ok h
          obtain ⟨⟨r, ts2⟩, hr, h2⟩ := except_bind_ok h1
          obtain ⟨⟨r', ts3⟩, hr', h3⟩ := except_bind_ok h2
          obtain ⟨⟨_, ts4⟩, hLb, h4⟩ := except_bind_ok h3
          obtain ⟨tLb, rfl, hkLb, _⟩ := expectTok_ok hLb
          obtain ⟨⟨φ, ts5⟩, hφ, h5⟩ := except_bind_ok h4
          obtain ⟨⟨_, ts6⟩, hArr, h6⟩ := except_bind_ok h5
          obtain ⟨tArr, rfl, hkArr, _⟩ := expectTok_ok hArr
          obtain ⟨⟨_, j, ts7⟩, hId2, h7⟩ := except_bind_ok h6
          obtain ⟨tId2, rfl, hkId2, _⟩ := expectIdent_ok hId2
          obtain ⟨⟨_, ts8⟩, hDot2, h8⟩ := except_bind_ok h7
          obtain ⟨tDot2, rfl, hkDot2, _⟩ := expectTok_ok hDot2
          obtain ⟨⟨t1, ts9⟩, ht1, h9⟩ := except_bind_ok h8
          obtain ⟨⟨_, ts10⟩, hRb, h10⟩ := except_bind_ok h9
          obtain ⟨tRb, rfl, hkRb, _⟩ := expectTok_ok hRb
          obtain ⟨⟨b, rem'⟩, hb, h11⟩ := except_bind_ok h10
          injection h11 with hp; injection hp with he hrem; subst he; subst hrem
          exact .hcom hk (ihAtom hA) (parseDim_sound hr) (parseDim_sound hr') hkLb
            (hcof hφ) hkArr hkId2 hkDot2 (ihExpr ht1) hkRb (ihAtom hb)
      · cases h3 : parseF3Expr? fns cof lvlAtom t rest with
        | some res =>
            rw [h3] at h
            dsimp only at h
            rw [h] at h3
            exact parseF3Expr?_sound hfns hcof hlvl h3
        | none =>
            rw [h3] at h
            exact .app (ihApp h)

/-- Single-token dispatch for atomic surface expressions. -/
private def parseAtomStep (fns : ParseFns) (dotFuel : Nat) (ts : List Tok) :
    Except FrontErr (SExpr × List Tok) :=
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
      | .natLit k => .ok (.natLit k, rest)
      | .kwAbort => .ok (.abort, rest)
      | .kwNil => .ok (.nil, rest)
      | .kwS1 => .ok (.s1, rest)
      | .kwBase => .ok (.base, rest)
      | .kwNorth => .ok (.north, rest)
      | .kwSouth => .ok (.south, rest)
      | .ident x0 => do
          let (xs, ts1) ← parseDotNames dotFuel rest
          let (ls, rem) ← parseOptLvlInst dotFuel ts1
          .ok (mkQualExpr x0 xs ls, rem)
      | .lparen => do
          let (e1, ts1) ← fns.expr rest
          match ts1 with
          | [] => .error (.unexpectedEof t.span)
          | tSep :: ts2 =>
              match tSep.kind with
              | .rparen => .ok (e1, ts2)
              | .comma => do
                  let (e2, ts3) ← fns.expr ts2
                  let (_, rem) ← expectTok .rparen ts3
                  .ok (.pair e1 e2, rem)
              | .colon => do
                  let (ty, ts3) ← fns.expr ts2
                  let (_, rem) ← expectTok .rparen ts3
                  .ok (.ann e1 ty, rem)
              | _ => .error (.expectedToken tSep.span)
      | _ => .error (.expectedToken t.span)

private theorem parseAtomStep_sound {fns : ParseFns} {dotFuel : Nat}
    (hfns : ParseFnsSound fns) {ts rem : List Tok} {e : SExpr}
    (h : parseAtomStep fns dotFuel ts = .ok (e, rem)) : ParsesAtom ts e rem := by
  have ⟨ihExpr, _, _, _⟩ := hfns
  cases ts with
  | nil => simp [parseAtomStep] at h
  | cons t rest =>
      simp only [parseAtomStep] at h
      split at h
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .empty hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .unit hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .bool hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .nat hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .tt hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .true hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .false hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .zero hk
      · next k hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .natLit hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .abort hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .nil hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .s1 hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .base hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .north hk
      · next hk => injection h with hp; injection hp with he hrem; subst he; subst hrem; exact .south hk
      · next x0 hk =>
          obtain ⟨⟨xs, ts1⟩, hDot, h1⟩ := except_bind_ok h
          obtain ⟨⟨ls, rem'⟩, hInst, h2⟩ := except_bind_ok h1
          injection h2 with hp; injection hp with he hrem; subst he; subst hrem
          exact .ident hk (parseDotNames_sound dotFuel hDot) (parseOptLvlInst_sound hInst)
      · next hk =>
          obtain ⟨⟨e1, ts1⟩, hE1, h1⟩ := except_bind_ok h
          cases ts1 with
          | nil => cases h1
          | cons tSep ts2 =>
              dsimp only at h1
              split at h1
              · next hsep =>
                  injection h1 with hp; injection hp with he hrem; subst he; subst hrem
                  exact .paren hk (ihExpr hE1) hsep
              · next hsep =>
                  obtain ⟨⟨e2, ts3⟩, hE2, h2⟩ := except_bind_ok h1
                  obtain ⟨⟨_, rem'⟩, hRp, h3⟩ := except_bind_ok h2
                  obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                  injection h3 with hp; injection hp with he hrem; subst he; subst hrem
                  exact .pair hk (ihExpr hE1) hsep (ihExpr hE2) hkRp
              · next hsep =>
                  obtain ⟨⟨ty, ts3⟩, hTy, h2⟩ := except_bind_ok h1
                  obtain ⟨⟨_, rem'⟩, hRp, h3⟩ := except_bind_ok h2
                  obtain ⟨tRp, rfl, hkRp, _⟩ := expectTok_ok hRp
                  injection h3 with hp; injection hp with he hrem; subst he; subst hrem
                  exact .ann hk (ihExpr hE1) hsep (ihExpr hTy) hkRp
              · cases h1
      · cases h

def parseAll : Nat → ParseFns
  | 0 =>
      { expr := fun ts => .error (.parseFuelExhausted (tokSpan ts))
        app := fun ts => .error (.parseFuelExhausted (tokSpan ts))
        appRest := fun _ ts => .error (.parseFuelExhausted (tokSpan ts))
        atom := fun ts => .error (.parseFuelExhausted (tokSpan ts)) }
  | fuel + 1 =>
      { expr := fun ts =>
          parseExprStep (parseAll fuel) (parseCofAll (fuel + 1)).cof (parseLvlAll (fuel + 1)).atom ts
        app := fun ts => do
          let prev := parseAll fuel
          let (head, ts1) ← prev.atom ts
          prev.appRest head ts1
        appRest := fun e ts =>
          match ts with
          | [] => .ok (e, [])
          | t :: rest =>
              if t.kind = .atSign then do
                let (r, ts1) ← parseDim rest
                (parseAll fuel).appRest (.papp e r) ts1
              else if isAtomStart t.kind then do
                let prev := parseAll fuel
                let (arg, ts1) ← prev.atom (t :: rest)
                prev.appRest (.app e arg) ts1
              else
                .ok (e, t :: rest)
        atom := fun ts => parseAtomStep (parseAll fuel) (fuel + 1) ts }

private theorem parseAll_sound : ∀ (fuel : Nat), ParseFnsSound (parseAll fuel)
  | 0 =>
      ⟨fun h => by simp [parseAll] at h,
       fun h => by simp [parseAll] at h,
       fun h => by simp [parseAll] at h,
       fun h => by simp [parseAll] at h⟩
  | fuel + 1 => by
      have hPrev := parseAll_sound fuel
      have ⟨_, _, ihAppRest, ihAtom⟩ := hPrev
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ts rem e h
        exact parseExprStep_sound hPrev (parseCofAll_sound (fuel + 1)).1 (parseLvlAll_sound (fuel + 1)).1 h
      · intro ts rem e h
        simp only [parseAll] at h
        obtain ⟨⟨head, ts1⟩, hAt, hRest⟩ := except_bind_ok h
        exact .mk (ihAtom hAt) (ihAppRest hRest)
      · intro head ts rem e h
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
      · intro ts rem e h
        exact parseAtomStep_sound hPrev h

/-! ## 4. Declarations, Imports & Complete Modules -/

def parseDecl (fuel : Nat) (ts : List Tok) : Except FrontErr (SDecl × List Tok) :=
  let expr := (parseAll fuel).expr
  match ts with
  | [] => .error (.unexpectedEof ⟨0, 0⟩)
  | t :: rest =>
      match t.kind with
      | .kwDef => do
          let (_, x, ts0) ← expectIdent rest
          let (us, ts1) ← parseOptLvlParams fuel ts0
          let (_, ts2) ← expectTok .colon ts1
          let (ty, ts3) ← expr ts2
          let (_, ts4) ← expectTok .colonEq ts3
          let (body, rem) ← expr ts4
          .ok ({ span := t.span, kind := .defDecl, name := x, levelParams := us, ty := ty, body := some body }, rem)
      | .kwOpaque => do
          let (_, x, ts0) ← expectIdent rest
          let (us, ts1) ← parseOptLvlParams fuel ts0
          let (_, ts2) ← expectTok .colon ts1
          let (ty, ts3) ← expr ts2
          let (_, ts4) ← expectTok .colonEq ts3
          let (body, rem) ← expr ts4
          .ok ({ span := t.span, kind := .opaqueDecl, name := x, levelParams := us, ty := ty, body := some body }, rem)
      | .kwTheorem => do
          let (_, x, ts0) ← expectIdent rest
          let (us, ts1) ← parseOptLvlParams fuel ts0
          let (_, ts2) ← expectTok .colon ts1
          let (ty, ts3) ← expr ts2
          let (_, ts4) ← expectTok .colonEq ts3
          let (body, rem) ← expr ts4
          .ok ({ span := t.span, kind := .theoremDecl, name := x, levelParams := us, ty := ty, body := some body }, rem)
      | .kwAxiom => do
          let (_, x, ts0) ← expectIdent rest
          let (us, ts1) ← parseOptLvlParams fuel ts0
          let (_, ts2) ← expectTok .colon ts1
          let (ty, rem) ← expr ts2
          .ok ({ span := t.span, kind := .axiomDecl, name := x, levelParams := us, ty := ty, body := none }, rem)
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
      split at h
      · next hk =>
          obtain ⟨⟨_, x, ts0⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨us, ts1⟩, hUs, h1'⟩ := except_bind_ok h1
          obtain ⟨⟨_, ts2⟩, hCol, h2⟩ := except_bind_ok h1'
          obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
          obtain ⟨⟨ty, ts3⟩, hTy, h3⟩ := except_bind_ok h2
          obtain ⟨⟨_, ts4⟩, hCe, h4⟩ := except_bind_ok h3
          obtain ⟨tCe, rfl, hkCe, _⟩ := expectTok_ok hCe
          obtain ⟨⟨body, rem'⟩, hB, h5⟩ := except_bind_ok h4
          injection h5 with hp; injection hp with hd hrem; subst hd; subst hrem
          exact .defDecl hk hkId (parseOptLvlParams_sound hUs) hkCol (hExpr hTy) hkCe (hExpr hB)
      · next hk =>
          obtain ⟨⟨_, x, ts0⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨us, ts1⟩, hUs, h1'⟩ := except_bind_ok h1
          obtain ⟨⟨_, ts2⟩, hCol, h2⟩ := except_bind_ok h1'
          obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
          obtain ⟨⟨ty, ts3⟩, hTy, h3⟩ := except_bind_ok h2
          obtain ⟨⟨_, ts4⟩, hCe, h4⟩ := except_bind_ok h3
          obtain ⟨tCe, rfl, hkCe, _⟩ := expectTok_ok hCe
          obtain ⟨⟨body, rem'⟩, hB, h5⟩ := except_bind_ok h4
          injection h5 with hp; injection hp with hd hrem; subst hd; subst hrem
          exact .opaqueDecl hk hkId (parseOptLvlParams_sound hUs) hkCol (hExpr hTy) hkCe (hExpr hB)
      · next hk =>
          obtain ⟨⟨_, x, ts0⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨us, ts1⟩, hUs, h1'⟩ := except_bind_ok h1
          obtain ⟨⟨_, ts2⟩, hCol, h2⟩ := except_bind_ok h1'
          obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
          obtain ⟨⟨ty, ts3⟩, hTy, h3⟩ := except_bind_ok h2
          obtain ⟨⟨_, ts4⟩, hCe, h4⟩ := except_bind_ok h3
          obtain ⟨tCe, rfl, hkCe, _⟩ := expectTok_ok hCe
          obtain ⟨⟨body, rem'⟩, hB, h5⟩ := except_bind_ok h4
          injection h5 with hp; injection hp with hd hrem; subst hd; subst hrem
          exact .theoremDecl hk hkId (parseOptLvlParams_sound hUs) hkCol (hExpr hTy) hkCe (hExpr hB)
      · next hk =>
          obtain ⟨⟨_, x, ts0⟩, hId, h1⟩ := except_bind_ok h
          obtain ⟨tId, rfl, hkId, _⟩ := expectIdent_ok hId
          obtain ⟨⟨us, ts1⟩, hUs, h1'⟩ := except_bind_ok h1
          obtain ⟨⟨_, ts2⟩, hCol, h2⟩ := except_bind_ok h1'
          obtain ⟨tCol, rfl, hkCol, _⟩ := expectTok_ok hCol
          obtain ⟨⟨ty, rem'⟩, hTy, h3⟩ := except_bind_ok h2
          injection h3 with hp; injection hp with hd hrem; subst hd; subst hrem
          exact .axiomDecl hk hkId (parseOptLvlParams_sound hUs) hkCol (hExpr hTy)
      · cases h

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

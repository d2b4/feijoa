import Feijoa.Frontend.V2.PrettyV1.ParseBase

/-!
# `PrettyV1` Expression Parser Round-Trip (`Feijoa.Frontend.V2.PrettyV1.ParseSound`)

Proves `sexprParses_of_wf` across all 74 `SExpr` constructors (`#150`, strictly `[propext]`,
zero `Classical.choice`).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

local macro "by_fuel" : term =>
  `(by (try simp only [List.length_cons, List.length_append, List.length_nil] at *); omega)

local macro "step_tok" : tactic =>
  `(tactic| (try dsimp only [parseExprStep, parseF3Expr?, expectTok, expectIdent, Bind.bind, Except.bind];
             try simp only [↓reduceIte];
             try dsimp only [expectTok, expectIdent, Bind.bind, Except.bind];
             try simp only [↓reduceIte];
             try dsimp only [Bind.bind, Except.bind]))

local macro "by_toks_eq" : tactic =>
  `(tactic| (
      dsimp only [toksAtom, toksExpr, ppSExprItemsAux, isBareV1Atom]
      simp [ppSExprItemsAux_cons, ppSCofItemsAux_cons, ppSLvlItemsAux_cons,
            ppSLvlInstItemsAux_cons, ppModNameItemsAux_cons]
      try exact ⟨rfl, rfl⟩
      try exact rfl))

private theorem NonDotBraceCont.toLvlInstRem : ∀ {rem : List Tok}, NonDotBraceCont rem →
    (match rem with | [] => True | t :: _ => t.kind ≠ .dotLBrace)
  | [], _ => trivial
  | _ :: _, h => h.2

private theorem sexprParses_bare_tok {e : SExpr} {kw : TokKind}
    (hBare : isBareV1Atom e = true)
    (hStart : isAtomStart kw = true)
    (hToks : toksAtom e = [kw])
    (hStep : ∀ fns dotFuel sp rem, parseAtomStep fns dotFuel ({ kind := kw, span := sp } :: rem) = .ok (e, rem)) :
    SExprParses e := by
  refine sexprParses_of_bare hBare ⟨⟨kw, [], hToks, hStart⟩, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  obtain ⟨sp, s1, rfl, hNil⟩ := HasKinds_cons hK
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  exact hStep (parseAll f) (f + 1) sp rem

private theorem sexprParses_var (x : Name) (ls : List SLvl) :
    SExprParses (.var x ls) := by
  have hToks : toksAtom (.var x ls) = .ident x :: toksOfItems (ppSLvlInstItemsAux ls []) := by
    by_toks_eq
  refine sexprParses_of_bare rfl ⟨⟨.ident x, _, hToks, rfl⟩, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  obtain ⟨spX, tsLs, rfl, hKLs⟩ := HasKinds_cons hK
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  have hNonDot : NonDotCont (tsLs ++ rem) := by
    cases ls with
    | nil => rw [HasKinds_nil hKLs, List.nil_append]; exact hRem.toNonDotCont
    | cons l rest =>
        have hEq : toksOfItems (ppSLvlInstItemsAux (l :: rest) []) =
            .dotLBrace :: toksOfItems (ppSLvlItemsAux false l (ppSLvlListRestItemsAux rest [])) := rfl
        rw [hEq] at hKLs
        obtain ⟨_, _, rfl, _⟩ := HasKinds_cons hKLs
        exact nofun
  have hDotOk := parseDotNames_dotTailItems [] (f + 1) (ts := []) (rem := tsLs ++ rem) rfl hNonDot (by simp)
  simp only [List.nil_append] at hDotOk
  have hInstOk := parseOptLvlInst_ppSLvlInstItemsAux ls (f + 1) (rem := rem) hKLs (fun _ => hRem.toLvlInstRem) (by_fuel)
  simp only [List.cons_append]
  rw [parseAll_atom_succ]
  dsimp only [parseAtomStep, Bind.bind, Except.bind]
  rw [hDotOk]
  dsimp only [Bind.bind, Except.bind]
  rw [hInstOk]
  rfl

private theorem sexprParses_qvar {m : ModName} (x : Name) (ls : List SLvl)
    (hm : validV1ModName m = true) :
    SExprParses (.qvar m x ls) := by
  cases m with
  | nil => simp [validV1ModName] at hm
  | cons m0 ms =>
      have hToks : toksAtom (.qvar (m0 :: ms) x ls) =
          .ident m0 :: (toksOfItems (dotTailItems (ms ++ [x])) ++ toksOfItems (ppSLvlInstItemsAux ls [])) := by
        dsimp only [toksAtom, ppSExprItemsAux, isBareV1Atom]
        rw [ppModNameItemsAux_eq_dotTail m0 ms _, dotTailItems_snoc]
        simp [List.append_assoc]
      refine sexprParses_of_bare rfl ⟨⟨.ident m0, _, hToks, rfl⟩, ?_⟩
      intro fuel ts rem hK hRem hF
      rw [hToks] at hK
      obtain ⟨sp0, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨tsDots, tsLs, rfl, hKDots, hKLs⟩ := HasKinds_append h1
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
      have hDotLen : 2 * (ms ++ [x]).length ≤ tsDots.length := by
        rw [HasKinds_length hKDots]
        have hGen : ∀ xs, 2 * xs.length ≤ (toksOfItems (dotTailItems xs)).length := by
          intro xs; induction xs with
          | nil => decide
          | cons _ rest ih =>
              simp only [dotTailItems, toksOfItems_tok, List.length_cons]
              omega
        exact hGen (ms ++ [x])
      have hNonDot : NonDotCont (tsLs ++ rem) := by
        cases ls with
        | nil => rw [HasKinds_nil hKLs, List.nil_append]; exact hRem.toNonDotCont
        | cons l rest =>
            have hEq : toksOfItems (ppSLvlInstItemsAux (l :: rest) []) =
                .dotLBrace :: toksOfItems (ppSLvlItemsAux false l (ppSLvlListRestItemsAux rest [])) := rfl
            rw [hEq] at hKLs
            obtain ⟨_, _, rfl, _⟩ := HasKinds_cons hKLs
            exact nofun
      have hDotOk := parseDotNames_dotTailItems (ms ++ [x]) (f + 1) (rem := tsLs ++ rem) hKDots hNonDot (by_fuel)
      have hInstOk := parseOptLvlInst_ppSLvlInstItemsAux ls (f + 1) (rem := rem) hKLs (fun _ => hRem.toLvlInstRem) (by_fuel)
      simp only [List.cons_append, List.append_assoc]
      rw [parseAll_atom_succ]
      dsimp only [parseAtomStep, Bind.bind, Except.bind]
      rw [hDotOk]
      dsimp only [Bind.bind, Except.bind]
      rw [hInstOk]
      dsimp only
      rw [mkQualExpr_snoc]

private theorem sexprParses_bare_paren2 {mk : SExpr → SExpr → SExpr} {sep : TokKind} {a b : SExpr}
    (hBare : isBareV1Atom (mk a b) = true)
    (hSep : ∀ sp rest, NonExprCont ({ kind := sep, span := sp } :: rest))
    (hToks : toksAtom (mk a b) = [.lparen] ++ toksExpr a ++ [sep] ++ toksExpr b ++ [.rparen])
    (hCase : (sep = .comma ∧ mk = SExpr.pair) ∨ (sep = .colon ∧ mk = SExpr.ann))
    (ihA : SExprParses a) (ihB : SExprParses b) :
    SExprParses (mk a b) := by
  have hHeadToks : toksAtom (mk a b) = .lparen :: (toksExpr a ++ (sep :: (toksExpr b ++ [.rparen]))) := by
    rw [hToks]; simp [List.append_assoc]
  refine sexprParses_of_bare hBare ⟨⟨.lparen, _, hHeadToks, rfl⟩, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hHeadToks] at hK
  obtain ⟨spLp, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsA, s2, rfl, hKA, h2⟩ := HasKinds_append h1
  obtain ⟨spSep, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨tsB, s4, rfl, hKB, h4⟩ := HasKinds_append h3
  obtain ⟨spRp, s5, rfl, hNil⟩ := HasKinds_cons h4
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseAll_atom_succ]
  dsimp only [parseAtomStep, Bind.bind, Except.bind]
  rw [ihA.2.2 f hKA (hSep spSep _) (by_fuel)]
  rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only
    rw [ihB.2.2 f hKB (nonExprCont_rparen spRp rem) (by_fuel)]
    step_tok
  · dsimp only
    rw [ihB.2.2 f hKB (nonExprCont_rparen spRp rem) (by_fuel)]
    step_tok

private theorem sexprParses_kw_lvl1 {mk : SLvl → SExpr} {kw : TokKind} {l : SLvl}
    (hNB : isBareV1Atom (mk l) = false)
    (hToks : toksExpr (mk l) = kw :: toksLvlAtom l)
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) =
        do let (l', rem) ← lvlAtom rest; .ok (mk l', rem)) :
    SExprParses (mk l) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  obtain ⟨spKw, tsL, rfl, hKL⟩ := HasKinds_cons hK
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append]
  rw [parseAll_expr_succ, hStep]
  dsimp only [Bind.bind, Except.bind]
  rw [(parseLvlAll_ppSLvlItemsAux l).2.2.1 (f + 1) hKL (by_fuel)]

private theorem sexprParses_cU (l j : SLvl) : SExprParses (.cU l j) := by
  have hToks : toksExpr (.cU l j) = .kwCU :: (toksLvlAtom l ++ toksLvlAtom j) := by by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsL, tsJ, rfl, hKL, hKJ⟩ := HasKinds_append h1
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?, Bind.bind, Except.bind]
  rw [(parseLvlAll_ppSLvlItemsAux l).2.2.1 (f + 1) hKL (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [(parseLvlAll_ppSLvlItemsAux j).2.2.1 (f + 1) hKJ (by_fuel)]

private theorem sexprParses_kw_atom1 {mk : SExpr → SExpr} {kw : TokKind} {a : SExpr}
    (hNB : isBareV1Atom (mk a) = false)
    (hToks : toksExpr (mk a) = kw :: toksAtom a)
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) =
        do let (x, rem) ← fns.atom rest; .ok (mk x, rem))
    (ihA : SExprParses a) :
    SExprParses (mk a) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  obtain ⟨spKw, tsA, rfl, hKA⟩ := HasKinds_cons hK
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append]
  rw [parseAll_expr_succ, hStep]
  dsimp only [Bind.bind, Except.bind]
  rw [ihA.1.2 f hKA hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_kw_atom2 {mk : SExpr → SExpr → SExpr} {kw : TokKind} {a b : SExpr}
    (hNB : isBareV1Atom (mk a b) = false)
    (hToks : toksExpr (mk a b) = kw :: (toksAtom a ++ toksAtom b))
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) =
        do let (x, ts1) ← fns.atom rest; let (y, rem) ← fns.atom ts1; .ok (mk x y, rem))
    (ihA : SExprParses a) (ihB : SExprParses b) :
    SExprParses (mk a b) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsA, tsB, rfl, hKA, hKB⟩ := HasKinds_append h1
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  dsimp only [Bind.bind, Except.bind]
  rw [ihA.1.2 f hKA (ihB.1.nonDotBrace hKB) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihB.1.2 f hKB hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_kw_atom3 {mk : SExpr → SExpr → SExpr → SExpr} {kw : TokKind} {a b c : SExpr}
    (hNB : isBareV1Atom (mk a b c) = false)
    (hToks : toksExpr (mk a b c) = kw :: (toksAtom a ++ (toksAtom b ++ toksAtom c)))
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) =
        do let (x, ts1) ← fns.atom rest; let (y, ts2) ← fns.atom ts1; let (z, rem) ← fns.atom ts2; .ok (mk x y z, rem))
    (ihA : SExprParses a) (ihB : SExprParses b) (ihC : SExprParses c) :
    SExprParses (mk a b c) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsA, s2, rfl, hKA, h2⟩ := HasKinds_append h1
  obtain ⟨tsB, tsC, rfl, hKB, hKC⟩ := HasKinds_append h2
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  dsimp only [Bind.bind, Except.bind]
  rw [ihA.1.2 f hKA (ihB.1.nonDotBrace hKB) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihB.1.2 f hKB (ihC.1.nonDotBrace hKC) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihC.1.2 f hKC hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_kw_atom5 {mk : SExpr → SExpr → SExpr → SExpr → SExpr → SExpr}
    {kw : TokKind} {a b c d e : SExpr}
    (hNB : isBareV1Atom (mk a b c d e) = false)
    (hToks : toksExpr (mk a b c d e) = kw :: (toksAtom a ++ (toksAtom b ++ (toksAtom c ++ (toksAtom d ++ toksAtom e)))))
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) = do
        let (v1, ts1) ← fns.atom rest
        let (v2, ts2) ← fns.atom ts1
        let (v3, ts3) ← fns.atom ts2
        let (v4, ts4) ← fns.atom ts3
        let (v5, rem) ← fns.atom ts4
        .ok (mk v1 v2 v3 v4 v5, rem))
    (ihA : SExprParses a) (ihB : SExprParses b) (ihC : SExprParses c)
    (ihD : SExprParses d) (ihE : SExprParses e) :
    SExprParses (mk a b c d e) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsA, s2, rfl, hKA, h2⟩ := HasKinds_append h1
  obtain ⟨tsB, s3, rfl, hKB, h3⟩ := HasKinds_append h2
  obtain ⟨tsC, s4, rfl, hKC, h4⟩ := HasKinds_append h3
  obtain ⟨tsD, tsE, rfl, hKD, hKE⟩ := HasKinds_append h4
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  dsimp only [Bind.bind, Except.bind]
  rw [ihA.1.2 f hKA (ihB.1.nonDotBrace hKB) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihB.1.2 f hKB (ihC.1.nonDotBrace hKC) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihC.1.2 f hKC (ihD.1.nonDotBrace hKD) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihD.1.2 f hKD (ihE.1.nonDotBrace hKE) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihE.1.2 f hKE hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_loop (r : SDim) : SExprParses (.loop r) := by
  have hToks : toksExpr (.loop r) = [.kwLoop, ppSDimItem r] := by by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spR, s2, rfl, hNil⟩ := HasKinds_cons h1
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.nil_append]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?, Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]

private theorem sexprParses_merid {a : SExpr} (r : SDim) (ihA : SExprParses a) :
    SExprParses (.merid a r) := by
  have hToks : toksExpr (.merid a r) = .kwMerid :: (toksAtom a ++ [ppSDimItem r]) := by by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsA, s2, rfl, hKA, h2⟩ := HasKinds_append h1
  obtain ⟨spR, s3, rfl, hNil⟩ := HasKinds_cons h2
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?, Bind.bind, Except.bind]
  rw [ihA.1.2 f hKA (nonDotBraceCont_dim r spR rem) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]

private theorem sexprParses_squash {x y : SExpr} (r : SDim)
    (ihX : SExprParses x) (ihY : SExprParses y) : SExprParses (.squash x y r) := by
  have hToks : toksExpr (.squash x y r) = .kwSquash :: (toksAtom x ++ (toksAtom y ++ [ppSDimItem r])) := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsX, s2, rfl, hKX, h2⟩ := HasKinds_append h1
  obtain ⟨tsY, s3, rfl, hKY, h3⟩ := HasKinds_append h2
  obtain ⟨spR, s4, rfl, hNil⟩ := HasKinds_cons h3
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?, Bind.bind, Except.bind]
  rw [ihX.1.2 f hKX (ihY.1.nonDotBrace hKY) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihY.1.2 f hKY (nonDotBraceCont_dim r spR rem) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]

private theorem sexprParses_kw_atom3_dim1 {mk : SExpr → SExpr → SExpr → SDim → SExpr}
    {kw : TokKind} {a b c : SExpr} {r : SDim}
    (hNB : isBareV1Atom (mk a b c r) = false)
    (hToks : toksExpr (mk a b c r) = kw :: (toksAtom a ++ (toksAtom b ++ (toksAtom c ++ [ppSDimItem r]))))
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) = do
        let (v1, ts1) ← fns.atom rest
        let (v2, ts2) ← fns.atom ts1
        let (v3, ts3) ← fns.atom ts2
        let (d, rem) ← parseDim ts3
        .ok (mk v1 v2 v3 d, rem))
    (ihA : SExprParses a) (ihB : SExprParses b) (ihC : SExprParses c) :
    SExprParses (mk a b c r) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsA, s2, rfl, hKA, h2⟩ := HasKinds_append h1
  obtain ⟨tsB, s3, rfl, hKB, h3⟩ := HasKinds_append h2
  obtain ⟨tsC, s4, rfl, hKC, h4⟩ := HasKinds_append h3
  obtain ⟨spR, s5, rfl, hNil⟩ := HasKinds_cons h4
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  dsimp only [Bind.bind, Except.bind]
  rw [ihA.1.2 f hKA (ihB.1.nonDotBrace hKB) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihB.1.2 f hKB (ihC.1.nonDotBrace hKC) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihC.1.2 f hKC (nonDotBraceCont_dim r spR rem) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]

private theorem sexprParses_quotTrunc {x y p q : SExpr} (r s : SDim)
    (ihX : SExprParses x) (ihY : SExprParses y) (ihP : SExprParses p) (ihQ : SExprParses q) :
    SExprParses (.quotTrunc x y p q r s) := by
  have hToks : toksExpr (.quotTrunc x y p q r s) =
      .kwQuotTrunc :: (toksAtom x ++ (toksAtom y ++ (toksAtom p ++ (toksAtom q ++ [ppSDimItem r, ppSDimItem s])))) := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsX, s2, rfl, hKX, h2⟩ := HasKinds_append h1
  obtain ⟨tsY, s3, rfl, hKY, h3⟩ := HasKinds_append h2
  obtain ⟨tsP, s4, rfl, hKP, h4⟩ := HasKinds_append h3
  obtain ⟨tsQ, s5, rfl, hKQ, h5⟩ := HasKinds_append h4
  obtain ⟨spR, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨spS, s7, rfl, hNil⟩ := HasKinds_cons h6
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?, Bind.bind, Except.bind]
  rw [ihX.1.2 f hKX (ihY.1.nonDotBrace hKY) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihY.1.2 f hKY (ihP.1.nonDotBrace hKP) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihP.1.2 f hKP (ihQ.1.nonDotBrace hKQ) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihQ.1.2 f hKQ (nonDotBraceCont_dim r spR _) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]

private theorem sexprParses_app {f u : SExpr} (ihF : SExprParses f) (ihU : SExprParses u) :
    SExprParses (.app f u) := by
  have hToks : toksExpr (.app f u) = toksAtom f ++ toksAtom u := by by_toks_eq
  have hFLen := ihF.1.len_pos
  have hULen := ihU.1.len_pos
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks, List.length_append]; omega, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  obtain ⟨tsF, tsU, rfl, hKF, hKU⟩ := HasKinds_append hK
  have hTsFLen := HasKinds_length hKF
  have hTsULen := HasKinds_length hKU
  obtain ⟨⟨kF, ksF, hHeadF, hStartF⟩, fnF⟩ := ihF.1
  obtain ⟨⟨kU, ksU, hHeadU, hStartU⟩, fnU⟩ := ihU.1
  have hKF' := hKF; rw [hHeadF] at hKF'
  obtain ⟨spF0, tsF', rfl, _⟩ := HasKinds_cons hKF'
  have hKU' := hKU; rw [hHeadU] at hKU'
  obtain ⟨spU0, tsU', rfl, _⟩ := HasKinds_cons hKU'
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 3 := ⟨fuel - 3, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ, parseExprStep_of_atomStart hStartF, parseAll_app_succ]
  dsimp only [Bind.bind, Except.bind]
  have hNBC : NonDotBraceCont ({ kind := kU, span := spU0 } :: (tsU' ++ rem)) :=
    nonDotBraceCont_of_atomStart hStartU
  rw [← List.cons_append, fnF (f0 + 1) hKF hNBC (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  have hUAtNe : (kU = .atSign) = False := by
    cases kU <;> first | contradiction | simp
  conv => lhs; unfold parseAll
  dsimp only [Bind.bind, Except.bind]
  simp only [hUAtNe, hStartU, ↓reduceIte]
  rw [← List.cons_append, fnU f0 hKU hRem.toNonDotBraceCont (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  exact parseAppRest_stop f0 (by_fuel) hRem

private theorem sexprParses_papp {p : SExpr} (r : SDim) (ihP : SExprParses p) :
    SExprParses (.papp p r) := by
  have hToks : toksExpr (.papp p r) = toksAtom p ++ [.atSign, ppSDimItem r] := by by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  obtain ⟨tsP, s1, rfl, hKP, h1⟩ := HasKinds_append hK
  obtain ⟨spAt, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spR, s3, rfl, hNil⟩ := HasKinds_cons h2
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨⟨kP, ksP, hHeadP, hStartP⟩, fnP⟩ := ihP.1
  have hKP' := hKP; rw [hHeadP] at hKP'
  obtain ⟨spP0, tsP', rfl, _⟩ := HasKinds_cons hKP'
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 3 := ⟨fuel - 3, by_fuel⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseAll_expr_succ, parseExprStep_of_atomStart hStartP, parseAll_app_succ]
  dsimp only [Bind.bind, Except.bind]
  rw [← List.cons_append, fnP (f0 + 1) hKP (nonDotBraceCont_atSign spAt _) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  conv => lhs; unfold parseAll
  dsimp only [Bind.bind, Except.bind]
  simp only [↓reduceIte]
  rw [parseDim_ppSDimItem]
  dsimp only [Bind.bind, Except.bind]
  exact parseAppRest_stop f0 (by_fuel) hRem

private theorem sexprParses_binder_ty_body {mk : Name → SExpr → SExpr → SExpr}
    {kw sep : TokKind} {x : Name} {A B : SExpr}
    (hNB : isBareV1Atom (mk x A B) = false)
    (hToks : toksExpr (mk x A B) = [kw, .lparen, .ident x, .colon] ++ toksExpr A ++ [.rparen, sep] ++ toksExpr B)
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) = do
        let (_, ts1) ← expectTok .lparen rest
        let (_, x', ts2) ← expectIdent ts1
        let (_, ts3) ← expectTok .colon ts2
        let (a, ts4) ← fns.expr ts3
        let (_, ts5) ← expectTok .rparen ts4
        let (_, ts6) ← expectTok sep ts5
        let (b, rem) ← fns.expr ts6
        .ok (mk x' a b, rem))
    (ihA : SExprParses A) (ihB : SExprParses B) :
    SExprParses (mk x A B) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spCol, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsA, s5, rfl, hKA, h5⟩ := HasKinds_append h4
  obtain ⟨spRp, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨spSep, tsB, rfl, hKB⟩ := HasKinds_cons h6
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  step_tok
  rw [ihA.2.2 f hKA (nonExprCont_rparen spRp _) (by_fuel)]
  step_tok
  rw [ihB.2.2 f hKB hRem (by_fuel)]

private theorem sexprParses_plam (i : Name) {t : SExpr} (ihT : SExprParses t) :
    SExprParses (.plam i t) := by
  have hToks : toksExpr (.plam i t) = [.lt, .ident i, .gt] ++ toksExpr t := by by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append] at hK
  obtain ⟨spLt, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spI, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spGt, tsT, rfl, hKT⟩ := HasKinds_cons h2
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep]; step_tok
  rw [ihT.2.2 f hKT hRem (by_fuel)]

private theorem sexprParses_pathP {mk : Name → SExpr → SExpr → SExpr → SExpr}
    {kw : TokKind} {i : Name} {A a0 a1 : SExpr}
    (hNB : isBareV1Atom (mk i A a0 a1) = false)
    (hToks : toksExpr (mk i A a0 a1) = [kw, .lparen, .ident i, .dot] ++ toksExpr A ++ [.rparen] ++ toksAtom a0 ++ toksAtom a1)
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) = do
        let (_, ts1) ← expectTok .lparen rest
        let (_, i', ts2) ← expectIdent ts1
        let (_, ts3) ← expectTok .dot ts2
        let (a, ts4) ← fns.expr ts3
        let (_, ts5) ← expectTok .rparen ts4
        let (v0, ts6) ← fns.atom ts5
        let (v1, rem) ← fns.atom ts6
        .ok (mk i' a v0 v1, rem))
    (ihA : SExprParses A) (ih0 : SExprParses a0) (ih1 : SExprParses a1) :
    SExprParses (mk i A a0 a1) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spI, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spDot, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsA, s5, rfl, hKA, h5⟩ := HasKinds_append h4
  obtain ⟨spRp, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨ts0, ts1, rfl, hK0, hK1⟩ := HasKinds_append h6
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  step_tok
  rw [ihA.2.2 f hKA (nonExprCont_rparen spRp _) (by_fuel)]
  step_tok
  rw [ih0.1.2 f hK0 (ih1.1.nonDotBrace hK1) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ih1.1.2 f hK1 hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_idIn (φ : SCof) {p : SExpr} (ihP : SExprParses p) :
    SExprParses (.idIn φ p) := by
  have hToks : toksExpr (.idIn φ p) = [.kwIdIn, .lbracket] ++ toksCof φ ++ [.rbracket] ++ toksAtom p := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLb, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨tsCof, s3, rfl, hKCof, h3⟩ := HasKinds_append h2
  obtain ⟨spRb, tsP, rfl, hKP⟩ := HasKinds_cons h3
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [parseCof_ppSCofItemsAux φ (f + 1) hKCof (nonCofCont_rbracket spRb _) (by_fuel)]
  step_tok
  rw [ihP.1.2 f hKP hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_glue {mk : SCof → SExpr → SExpr → SExpr → SExpr}
    {kw : TokKind} {φ : SCof} {T e B : SExpr}
    (hNB : isBareV1Atom (mk φ T e B) = false)
    (hToks : toksExpr (mk φ T e B) = [kw, .lbracket] ++ toksCof φ ++ [.arrow, .lparen] ++ toksExpr T ++ [.comma] ++ toksExpr e ++ [.rparen, .rbracket] ++ toksAtom B)
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) = do
        let (_, ts1) ← expectTok .lbracket rest
        let (c, ts2) ← cof ts1
        let (_, ts3) ← expectTok .arrow ts2
        let (_, ts4) ← expectTok .lparen ts3
        let (t1, ts5) ← fns.expr ts4
        let (_, ts6) ← expectTok .comma ts5
        let (e1, ts7) ← fns.expr ts6
        let (_, ts8) ← expectTok .rparen ts7
        let (_, ts9) ← expectTok .rbracket ts8
        let (b1, rem) ← fns.atom ts9
        .ok (mk c t1 e1 b1, rem))
    (ihT : SExprParses T) (ihE : SExprParses e) (ihB : SExprParses B) :
    SExprParses (mk φ T e B) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLb, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨tsCof, s3, rfl, hKCof, h3⟩ := HasKinds_append h2
  obtain ⟨spArr, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨spLp, s5, rfl, h5⟩ := HasKinds_cons h4
  obtain ⟨tsT, s6, rfl, hKT, h6⟩ := HasKinds_append h5
  obtain ⟨spCom, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨tsE, s8, rfl, hKE, h8⟩ := HasKinds_append h7
  obtain ⟨spRp, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨spRb, tsB, rfl, hKB⟩ := HasKinds_cons h9
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  step_tok
  rw [parseCof_ppSCofItemsAux φ (f + 1) hKCof (nonCofCont_arrow spArr _) (by_fuel)]
  step_tok
  rw [ihT.2.2 f hKT (nonExprCont_comma spCom _) (by_fuel)]
  step_tok
  rw [ihE.2.2 f hKE (nonExprCont_rparen spRp _) (by_fuel)]
  step_tok
  rw [ihB.1.2 f hKB hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_glueTm (φ : SCof) {T e t B a : SExpr}
    (ihT : SExprParses T) (ihE : SExprParses e) (ihTm : SExprParses t)
    (ihB : SExprParses B) (ihA : SExprParses a) :
    SExprParses (.glueTm φ T e t B a) := by
  have hToks : toksExpr (.glueTm φ T e t B a) =
      [.kwGlueTm, .lbracket] ++ toksCof φ ++ [.arrow, .lparen] ++ toksExpr T ++ [.comma] ++
      toksExpr e ++ [.comma] ++ toksExpr t ++ [.rparen, .rbracket] ++ toksAtom B ++ toksAtom a := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLb, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨tsCof, s3, rfl, hKCof, h3⟩ := HasKinds_append h2
  obtain ⟨spArr, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨spLp, s5, rfl, h5⟩ := HasKinds_cons h4
  obtain ⟨tsT, s6, rfl, hKT, h6⟩ := HasKinds_append h5
  obtain ⟨spC1, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨tsE, s8, rfl, hKE, h8⟩ := HasKinds_append h7
  obtain ⟨spC2, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨tsTm, s10, rfl, hKTm, h10⟩ := HasKinds_append h9
  obtain ⟨spRp, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨spRb, s12, rfl, h12⟩ := HasKinds_cons h11
  obtain ⟨tsB, tsA, rfl, hKB, hKA⟩ := HasKinds_append h12
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [parseCof_ppSCofItemsAux φ (f + 1) hKCof (nonCofCont_arrow spArr _) (by_fuel)]
  step_tok
  rw [ihT.2.2 f hKT (nonExprCont_comma spC1 _) (by_fuel)]
  step_tok
  rw [ihE.2.2 f hKE (nonExprCont_comma spC2 _) (by_fuel)]
  step_tok
  rw [ihTm.2.2 f hKTm (nonExprCont_rparen spRp _) (by_fuel)]
  step_tok
  rw [ihB.1.2 f hKB (ihA.1.nonDotBrace hKA) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihA.1.2 f hKA hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_unglue (φ : SCof) {e B g : SExpr}
    (ihE : SExprParses e) (ihB : SExprParses B) (ihG : SExprParses g) :
    SExprParses (.unglue φ e B g) := by
  have hToks : toksExpr (.unglue φ e B g) =
      [.kwUnglue, .lbracket] ++ toksCof φ ++ [.arrow] ++ toksExpr e ++ [.rbracket] ++ toksAtom B ++ toksAtom g := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLb, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨tsCof, s3, rfl, hKCof, h3⟩ := HasKinds_append h2
  obtain ⟨spArr, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsE, s5, rfl, hKE, h5⟩ := HasKinds_append h4
  obtain ⟨spRb, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨tsB, tsG, rfl, hKB, hKG⟩ := HasKinds_append h6
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [parseCof_ppSCofItemsAux φ (f + 1) hKCof (nonCofCont_arrow spArr _) (by_fuel)]
  step_tok
  rw [ihE.2.2 f hKE (nonExprCont_rbracket spRb _) (by_fuel)]
  step_tok
  rw [ihB.1.2 f hKB (ihG.1.nonDotBrace hKG) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [ihG.1.2 f hKG hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_split (φ ψ : SCof) {t u : SExpr}
    (ihT : SExprParses t) (ihU : SExprParses u) :
    SExprParses (.split φ t ψ u) := by
  have hToks : toksExpr (.split φ t ψ u) =
      [.kwSplit, .lbracket] ++ toksCof φ ++ [.arrow] ++ toksExpr t ++ [.pipe] ++
      toksCof ψ ++ [.arrow] ++ toksExpr u ++ [.rbracket] := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLb, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨tsC1, s3, rfl, hKC1, h3⟩ := HasKinds_append h2
  obtain ⟨spA1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsT, s5, rfl, hKT, h5⟩ := HasKinds_append h4
  obtain ⟨spP, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨tsC2, s7, rfl, hKC2, h7⟩ := HasKinds_append h6
  obtain ⟨spA2, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨tsU, s9, rfl, hKU, h9⟩ := HasKinds_append h8
  obtain ⟨spRb, s10, rfl, hNil⟩ := HasKinds_cons h9
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep]; step_tok
  rw [parseCof_ppSCofItemsAux φ (f + 1) hKC1 (nonCofCont_arrow spA1 _) (by_fuel)]
  step_tok
  rw [ihT.2.2 f hKT (nonExprCont_pipe spP _) (by_fuel)]
  step_tok
  rw [parseCof_ppSCofItemsAux ψ (f + 1) hKC2 (nonCofCont_arrow spA2 _) (by_fuel)]
  step_tok
  rw [ihU.2.2 f hKU (nonExprCont_rbracket spRb rem) (by_fuel)]
  step_tok

private theorem sexprParses_com (i : Name) {A t b : SExpr} (r r' : SDim) (φ : SCof) (j : Name)
    (ihA : SExprParses A) (ihT : SExprParses t) (ihB : SExprParses b) :
    SExprParses (.com i A r r' φ j t b) := by
  have hToks : toksExpr (.com i A r r' φ j t b) =
      [.kwCom, .lparen, .ident i, .dot] ++ toksExpr A ++
      [.rparen, ppSDimItem r, ppSDimItem r', .lbracket] ++ toksCof φ ++
      [.arrow, .ident j, .dot] ++ toksExpr t ++ [.rbracket] ++ toksAtom b := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spI, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsA, s5, rfl, hKA, h5⟩ := HasKinds_append h4
  obtain ⟨spRp, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨spR, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨spR', s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spLb, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨tsCof, s10, rfl, hKCof, h10⟩ := HasKinds_append h9
  obtain ⟨spArr, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨spJ, s12, rfl, h12⟩ := HasKinds_cons h11
  obtain ⟨spD2, s13, rfl, h13⟩ := HasKinds_cons h12
  obtain ⟨tsT, s14, rfl, hKT, h14⟩ := HasKinds_append h13
  obtain ⟨spRb, tsB, rfl, hKB⟩ := HasKinds_cons h14
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep]; step_tok
  rw [ihA.2.2 f hKA (nonExprCont_rparen spRp _) (by_fuel)]
  step_tok
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]; step_tok
  rw [parseCof_ppSCofItemsAux φ (f + 1) hKCof (nonCofCont_arrow spArr _) (by_fuel)]
  step_tok
  rw [ihT.2.2 f hKT (nonExprCont_rbracket spRb _) (by_fuel)]
  step_tok
  rw [ihB.1.2 f hKB hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_hcom {mk : SExpr → SDim → SDim → SCof → Name → SExpr → SExpr → SExpr}
    {kw : TokKind} {A t b : SExpr} {r r' : SDim} {φ : SCof} {j : Name}
    (hNB : isBareV1Atom (mk A r r' φ j t b) = false)
    (hToks : toksExpr (mk A r r' φ j t b) =
      kw :: (toksAtom A ++ ([ppSDimItem r, ppSDimItem r', .lbracket] ++ toksCof φ ++
        [.arrow, .ident j, .dot] ++ toksExpr t ++ [.rbracket] ++ toksAtom b)))
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) = do
        let (a1, ts1) ← fns.atom rest
        let (d1, ts2) ← parseDim ts1
        let (d2, ts3) ← parseDim ts2
        let (_, ts4) ← expectTok .lbracket ts3
        let (c, ts5) ← cof ts4
        let (_, ts6) ← expectTok .arrow ts5
        let (_, j', ts7) ← expectIdent ts6
        let (_, ts8) ← expectTok .dot ts7
        let (t1, ts9) ← fns.expr ts8
        let (_, ts10) ← expectTok .rbracket ts9
        let (b1, rem) ← fns.atom ts10
        .ok (mk a1 d1 d2 c j' t1 b1, rem))
    (ihA : SExprParses A) (ihT : SExprParses t) (ihB : SExprParses b) :
    SExprParses (mk A r r' φ j t b) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsA, s2, rfl, hKA, h2⟩ := HasKinds_append h1
  obtain ⟨spR, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spR', s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨spLb, s5, rfl, h5⟩ := HasKinds_cons h4
  obtain ⟨tsCof, s6, rfl, hKCof, h6⟩ := HasKinds_append h5
  obtain ⟨spArr, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨spJ, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spDot, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨tsT, s10, rfl, hKT, h10⟩ := HasKinds_append h9
  obtain ⟨spRb, tsB, rfl, hKB⟩ := HasKinds_cons h10
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  dsimp only [Bind.bind, Except.bind]
  rw [ihA.1.2 f hKA (nonDotBraceCont_dim r spR _) (by_fuel)]
  dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]; step_tok
  rw [parseCof_ppSCofItemsAux φ (f + 1) hKCof (nonCofCont_arrow spArr _) (by_fuel)]
  step_tok
  rw [ihT.2.2 f hKT (nonExprCont_rbracket spRb _) (by_fuel)]
  step_tok
  rw [ihB.1.2 f hKB hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_coe1 {mk : Name → SExpr → SDim → SDim → SExpr → SExpr}
    {kw : TokKind} {i : Name} {A b : SExpr} {r r' : SDim}
    (hNB : isBareV1Atom (mk i A r r' b) = false)
    (hToks : toksExpr (mk i A r r' b) = [kw, .lparen, .ident i, .dot] ++ toksExpr A ++ [.rparen, ppSDimItem r, ppSDimItem r'] ++ toksAtom b)
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) = do
        let (_, ts1) ← expectTok .lparen rest
        let (_, i', ts2) ← expectIdent ts1
        let (_, ts3) ← expectTok .dot ts2
        let (a1, ts4) ← fns.expr ts3
        let (_, ts5) ← expectTok .rparen ts4
        let (d1, ts6) ← parseDim ts5
        let (d2, ts7) ← parseDim ts6
        let (b1, rem) ← fns.atom ts7
        .ok (mk i' a1 d1 d2 b1, rem))
    (ihA : SExprParses A) (ihB : SExprParses b) :
    SExprParses (mk i A r r' b) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spI, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spDot, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsA, s5, rfl, hKA, h5⟩ := HasKinds_append h4
  obtain ⟨spRp, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨spR, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨spR', tsB, rfl, hKB⟩ := HasKinds_cons h7
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  step_tok
  rw [ihA.2.2 f hKA (nonExprCont_rparen spRp _) (by_fuel)]
  step_tok
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [ihB.1.2 f hKB hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_coeId (i : Name) {A a0 a1 b : SExpr} (r r' : SDim)
    (ihA : SExprParses A) (ih0 : SExprParses a0) (ih1 : SExprParses a1) (ihB : SExprParses b) :
    SExprParses (.coeId i A a0 a1 r r' b) := by
  have hToks : toksExpr (.coeId i A a0 a1 r r' b) =
      [.kwCoeId, .lparen, .ident i, .dot] ++ toksExpr A ++ [.comma] ++
      toksExpr a0 ++ [.comma] ++ toksExpr a1 ++ [.rparen, ppSDimItem r, ppSDimItem r'] ++ toksAtom b := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spI, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spDot, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsA, s5, rfl, hKA, h5⟩ := HasKinds_append h4
  obtain ⟨spC1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨ts0, s7, rfl, hK0, h7⟩ := HasKinds_append h6
  obtain ⟨spC2, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨ts1, s9, rfl, hK1, h9⟩ := HasKinds_append h8
  obtain ⟨spRp, s10, rfl, h10⟩ := HasKinds_cons h9
  obtain ⟨spR, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨spR', tsB, rfl, hKB⟩ := HasKinds_cons h11
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihA.2.2 f hKA (nonExprCont_comma spC1 _) (by_fuel)]
  step_tok
  rw [ih0.2.2 f hK0 (nonExprCont_comma spC2 _) (by_fuel)]
  step_tok
  rw [ih1.2.2 f hK1 (nonExprCont_rparen spRp _) (by_fuel)]
  step_tok
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [ihB.1.2 f hKB hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_quot {mk : SExpr → Name → Name → SExpr → SExpr}
    {kw : TokKind} {A R : SExpr} {x y : Name}
    (hNB : isBareV1Atom (mk A x y R) = false)
    (hToks : toksExpr (mk A x y R) = kw :: (toksAtom A ++ ([.lparen, .ident x, .ident y, .dot] ++ toksExpr R ++ [.rparen])))
    (hStep : ∀ fns cof lvlAtom sp rest,
      parseExprStep fns cof lvlAtom ({ kind := kw, span := sp } :: rest) = do
        let (a1, ts1) ← fns.atom rest
        let (_, ts2) ← expectTok .lparen ts1
        let (_, x', ts3) ← expectIdent ts2
        let (_, y', ts4) ← expectIdent ts3
        let (_, ts5) ← expectTok .dot ts4
        let (r1, ts6) ← fns.expr ts5
        let (_, rem) ← expectTok .rparen ts6
        .ok (mk a1 x' y' r1, rem))
    (ihA : SExprParses A) (ihR : SExprParses R) :
    SExprParses (mk A x y R) := by
  refine sexprParses_of_nonbare hNB ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK _ hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsA, s2, rfl, hKA, h2⟩ := HasKinds_append h1
  obtain ⟨spLp, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spX, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨spY, s5, rfl, h5⟩ := HasKinds_cons h4
  obtain ⟨spDot, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨tsR, s7, rfl, hKR, h7⟩ := HasKinds_append h6
  obtain ⟨spRp, s8, rfl, hNil⟩ := HasKinds_cons h7
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseAll_expr_succ, hStep]
  dsimp only [Bind.bind, Except.bind]
  rw [ihA.1.2 f hKA (nonDotBraceCont_lparen spLp _) (by_fuel)]
  step_tok
  rw [ihR.2.2 f hKR (nonExprCont_rparen spRp rem) (by_fuel)]
  step_tok

private theorem sexprParses_coeQuot (i : Name) {A R b : SExpr} (x y : Name) (r r' : SDim)
    (ihA : SExprParses A) (ihR : SExprParses R) (ihB : SExprParses b) :
    SExprParses (.coeQuot i A x y R r r' b) := by
  have hToks : toksExpr (.coeQuot i A x y R r r' b) =
      [.kwCoeQuot, .lparen, .ident i, .dot] ++ toksExpr A ++
      [.comma, .lparen, .ident x, .ident y, .dot] ++ toksExpr R ++
      [.rparen, .rparen, ppSDimItem r, ppSDimItem r'] ++ toksAtom b := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp1, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spI, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsA, s5, rfl, hKA, h5⟩ := HasKinds_append h4
  obtain ⟨spCom, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨spLp2, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨spX, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spY, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨spD2, s10, rfl, h10⟩ := HasKinds_cons h9
  obtain ⟨tsR, s11, rfl, hKR, h11⟩ := HasKinds_append h10
  obtain ⟨spRp1, s12, rfl, h12⟩ := HasKinds_cons h11
  obtain ⟨spRp2, s13, rfl, h13⟩ := HasKinds_cons h12
  obtain ⟨spR, s14, rfl, h14⟩ := HasKinds_cons h13
  obtain ⟨spR', tsB, rfl, hKB⟩ := HasKinds_cons h14
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihA.2.2 f hKA (nonExprCont_comma spCom _) (by_fuel)]
  step_tok
  rw [ihR.2.2 f hKR (nonExprCont_rparen spRp1 _) (by_fuel)]
  step_tok
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [ihB.1.2 f hKB hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_coePushout (i : Name) {A B C f g b : SExpr} (r r' : SDim)
    (ihA : SExprParses A) (ihB : SExprParses B) (ihC : SExprParses C)
    (ihF : SExprParses f) (ihG : SExprParses g) (ihBb : SExprParses b) :
    SExprParses (.coePushout i A B C f g r r' b) := by
  have hToks : toksExpr (.coePushout i A B C f g r r' b) =
      [.kwCoePushout, .lparen, .ident i, .dot] ++ toksExpr A ++ [.comma] ++
      toksExpr B ++ [.comma] ++ toksExpr C ++ [.comma] ++ toksExpr f ++ [.comma] ++
      toksExpr g ++ [.rparen, ppSDimItem r, ppSDimItem r'] ++ toksAtom b := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spI, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spDot, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsA, s5, rfl, hKA, h5⟩ := HasKinds_append h4
  obtain ⟨spC1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨tsB, s7, rfl, hKB, h7⟩ := HasKinds_append h6
  obtain ⟨spC2, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨tsC, s9, rfl, hKC, h9⟩ := HasKinds_append h8
  obtain ⟨spC3, s10, rfl, h10⟩ := HasKinds_cons h9
  obtain ⟨tsF, s11, rfl, hKF, h11⟩ := HasKinds_append h10
  obtain ⟨spC4, s12, rfl, h12⟩ := HasKinds_cons h11
  obtain ⟨tsG, s13, rfl, hKG, h13⟩ := HasKinds_append h12
  obtain ⟨spRp, s14, rfl, h14⟩ := HasKinds_cons h13
  obtain ⟨spR, s15, rfl, h15⟩ := HasKinds_cons h14
  obtain ⟨spR', tsBb, rfl, hKBb⟩ := HasKinds_cons h15
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihA.2.2 f0 hKA (nonExprCont_comma spC1 _) (by_fuel)]; step_tok
  rw [ihB.2.2 f0 hKB (nonExprCont_comma spC2 _) (by_fuel)]; step_tok
  rw [ihC.2.2 f0 hKC (nonExprCont_comma spC3 _) (by_fuel)]; step_tok
  rw [ihF.2.2 f0 hKF (nonExprCont_comma spC4 _) (by_fuel)]; step_tok
  rw [ihG.2.2 f0 hKG (nonExprCont_rparen spRp _) (by_fuel)]; step_tok
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [parseDim_ppSDimItem]; dsimp only [Bind.bind, Except.bind]
  rw [ihBb.1.2 f0 hKBb hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_emptyRec (x : Name) {C t : SExpr}
    (ihC : SExprParses C) (ihT : SExprParses t) :
    SExprParses (.emptyRec x C t) := by
  have hToks : toksExpr (.emptyRec x C t) =
      [.kwEmptyRec, .lparen, .ident x, .dot] ++ toksExpr C ++ [.rparen] ++ toksAtom t := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spDot, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsC, s5, rfl, hKC, h5⟩ := HasKinds_append h4
  obtain ⟨spRp, tsT, rfl, hKT⟩ := HasKinds_cons h5
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep]; step_tok
  rw [ihC.2.2 f hKC (nonExprCont_rparen spRp _) (by_fuel)]; step_tok
  rw [ihT.1.2 f hKT hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_boolRec (x : Name) {C t u0 u1 : SExpr}
    (ihC : SExprParses C) (ihT : SExprParses t) (ih0 : SExprParses u0) (ih1 : SExprParses u1) :
    SExprParses (.boolRec x C t u0 u1) := by
  have hToks : toksExpr (.boolRec x C t u0 u1) =
      [.kwBoolRec, .lparen, .ident x, .dot] ++ toksExpr C ++ [.rparen] ++
      toksAtom t ++ toksAtom u0 ++ toksAtom u1 := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spDot, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsC, s5, rfl, hKC, h5⟩ := HasKinds_append h4
  obtain ⟨spRp, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨tsT, s7, rfl, hKT, h7⟩ := HasKinds_append h6
  obtain ⟨ts0, ts1, rfl, hK0, hK1⟩ := HasKinds_append h7
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep]; step_tok
  rw [ihC.2.2 f hKC (nonExprCont_rparen spRp _) (by_fuel)]; step_tok
  rw [ihT.1.2 f hKT (ih0.1.nonDotBrace hK0) (by_fuel)]; dsimp only [Bind.bind, Except.bind]
  rw [ih0.1.2 f hK0 (ih1.1.nonDotBrace hK1) (by_fuel)]; dsimp only [Bind.bind, Except.bind]
  rw [ih1.1.2 f hK1 hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_natRec (x : Name) {C z s t : SExpr} (k r : Name)
    (ihC : SExprParses C) (ihZ : SExprParses z) (ihS : SExprParses s) (ihT : SExprParses t) :
    SExprParses (.natRec x C z k r s t) := by
  have hToks : toksExpr (.natRec x C z k r s t) =
      [.kwNatRec, .lparen, .ident x, .dot] ++ toksExpr C ++ [.rparen] ++
      toksAtom z ++ [.lparen, .ident k, .ident r, .dot] ++ toksExpr s ++ [.rparen] ++ toksAtom t := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp1, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsC, s5, rfl, hKC, h5⟩ := HasKinds_append h4
  obtain ⟨spRp1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨tsZ, s7, rfl, hKZ, h7⟩ := HasKinds_append h6
  obtain ⟨spLp2, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spK, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨spR, s10, rfl, h10⟩ := HasKinds_cons h9
  obtain ⟨spD2, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨tsS, s12, rfl, hKS, h12⟩ := HasKinds_append h11
  obtain ⟨spRp2, tsT, rfl, hKT⟩ := HasKinds_cons h12
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep]; step_tok
  rw [ihC.2.2 f hKC (nonExprCont_rparen spRp1 _) (by_fuel)]; step_tok
  rw [ihZ.1.2 f hKZ (nonDotBraceCont_lparen spLp2 _) (by_fuel)]; step_tok
  rw [ihS.2.2 f hKS (nonExprCont_rparen spRp2 _) (by_fuel)]; step_tok
  rw [ihT.1.2 f hKT hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_sumRec (x : Name) {C u v t : SExpr} (a b : Name)
    (ihC : SExprParses C) (ihU : SExprParses u) (ihV : SExprParses v) (ihT : SExprParses t) :
    SExprParses (.sumRec x C a u b v t) := by
  have hToks : toksExpr (.sumRec x C a u b v t) =
      [.kwSumRec, .lparen, .ident x, .dot] ++ toksExpr C ++
      [.rparen, .lparen, .ident a, .dot] ++ toksExpr u ++
      [.rparen, .lparen, .ident b, .dot] ++ toksExpr v ++ [.rparen] ++ toksAtom t := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp1, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsC, s5, rfl, hKC, h5⟩ := HasKinds_append h4
  obtain ⟨spRp1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨spLp2, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨spA, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spD2, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨tsU, s10, rfl, hKU, h10⟩ := HasKinds_append h9
  obtain ⟨spRp2, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨spLp3, s12, rfl, h12⟩ := HasKinds_cons h11
  obtain ⟨spB, s13, rfl, h13⟩ := HasKinds_cons h12
  obtain ⟨spD3, s14, rfl, h14⟩ := HasKinds_cons h13
  obtain ⟨tsV, s15, rfl, hKV, h15⟩ := HasKinds_append h14
  obtain ⟨spRp3, tsT, rfl, hKT⟩ := HasKinds_cons h15
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep]; step_tok
  rw [ihC.2.2 f hKC (nonExprCont_rparen spRp1 _) (by_fuel)]; step_tok
  rw [ihU.2.2 f hKU (nonExprCont_rparen spRp2 _) (by_fuel)]; step_tok
  rw [ihV.2.2 f hKV (nonExprCont_rparen spRp3 _) (by_fuel)]; step_tok
  rw [ihT.1.2 f hKT hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_listRec (x : Name) {C z c xs : SExpr} (h t r : Name)
    (ihC : SExprParses C) (ihZ : SExprParses z) (ihCons : SExprParses c) (ihXs : SExprParses xs) :
    SExprParses (.listRec x C z h t r c xs) := by
  have hToks : toksExpr (.listRec x C z h t r c xs) =
      [.kwListRec, .lparen, .ident x, .dot] ++ toksExpr C ++ [.rparen] ++
      toksAtom z ++ [.lparen, .ident h, .ident t, .ident r, .dot] ++ toksExpr c ++ [.rparen] ++ toksAtom xs := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp1, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsC, s5, rfl, hKC, h5⟩ := HasKinds_append h4
  obtain ⟨spRp1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨tsZ, s7, rfl, hKZ, h7⟩ := HasKinds_append h6
  obtain ⟨spLp2, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spH, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨spT, s10, rfl, h10⟩ := HasKinds_cons h9
  obtain ⟨spR, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨spD2, s12, rfl, h12⟩ := HasKinds_cons h11
  obtain ⟨tsCons, s13, rfl, hKCons, h13⟩ := HasKinds_append h12
  obtain ⟨spRp2, tsXs, rfl, hKXs⟩ := HasKinds_cons h13
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihC.2.2 f hKC (nonExprCont_rparen spRp1 _) (by_fuel)]; step_tok
  rw [ihZ.1.2 f hKZ (nonDotBraceCont_lparen spLp2 _) (by_fuel)]; step_tok
  rw [ihCons.2.2 f hKCons (nonExprCont_rparen spRp2 _) (by_fuel)]; step_tok
  rw [ihXs.1.2 f hKXs hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_s1Rec (x : Name) {C b l sc : SExpr} (i : Name)
    (ihC : SExprParses C) (ihB : SExprParses b) (ihL : SExprParses l) (ihSc : SExprParses sc) :
    SExprParses (.s1Rec x C b i l sc) := by
  have hToks : toksExpr (.s1Rec x C b i l sc) =
      [.kwS1Rec, .lparen, .ident x, .dot] ++ toksExpr C ++ [.rparen] ++
      toksAtom b ++ [.lparen, .ident i, .dot] ++ toksExpr l ++ [.rparen] ++ toksAtom sc := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp1, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsC, s5, rfl, hKC, h5⟩ := HasKinds_append h4
  obtain ⟨spRp1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨tsB, s7, rfl, hKB, h7⟩ := HasKinds_append h6
  obtain ⟨spLp2, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spI, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨spD2, s10, rfl, h10⟩ := HasKinds_cons h9
  obtain ⟨tsL, s11, rfl, hKL, h11⟩ := HasKinds_append h10
  obtain ⟨spRp2, tsSc, rfl, hKSc⟩ := HasKinds_cons h11
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihC.2.2 f hKC (nonExprCont_rparen spRp1 _) (by_fuel)]; step_tok
  rw [ihB.1.2 f hKB (nonDotBraceCont_lparen spLp2 _) (by_fuel)]; step_tok
  rw [ihL.2.2 f hKL (nonExprCont_rparen spRp2 _) (by_fuel)]; step_tok
  rw [ihSc.1.2 f hKSc hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_suspRec (x : Name) {C nT sT m sc : SExpr} (a i : Name)
    (ihC : SExprParses C) (ihN : SExprParses nT) (ihS : SExprParses sT)
    (ihM : SExprParses m) (ihSc : SExprParses sc) :
    SExprParses (.suspRec x C nT sT a i m sc) := by
  have hToks : toksExpr (.suspRec x C nT sT a i m sc) =
      [.kwSuspRec, .lparen, .ident x, .dot] ++ toksExpr C ++ [.rparen] ++
      toksAtom nT ++ toksAtom sT ++ [.lparen, .ident a, .ident i, .dot] ++ toksExpr m ++ [.rparen] ++ toksAtom sc := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp1, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsC, s5, rfl, hKC, h5⟩ := HasKinds_append h4
  obtain ⟨spRp1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨tsN, s7, rfl, hKN, h7⟩ := HasKinds_append h6
  obtain ⟨tsS, s8, rfl, hKS, h8⟩ := HasKinds_append h7
  obtain ⟨spLp2, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨spA, s10, rfl, h10⟩ := HasKinds_cons h9
  obtain ⟨spI, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨spD2, s12, rfl, h12⟩ := HasKinds_cons h11
  obtain ⟨tsM, s13, rfl, hKM, h13⟩ := HasKinds_append h12
  obtain ⟨spRp2, tsSc, rfl, hKSc⟩ := HasKinds_cons h13
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihC.2.2 f hKC (nonExprCont_rparen spRp1 _) (by_fuel)]; step_tok
  rw [ihN.1.2 f hKN (ihS.1.nonDotBrace hKS) (by_fuel)]; dsimp only [Bind.bind, Except.bind]
  rw [ihS.1.2 f hKS (nonDotBraceCont_lparen spLp2 _) (by_fuel)]; step_tok
  rw [ihM.2.2 f hKM (nonExprCont_rparen spRp2 _) (by_fuel)]; step_tok
  rw [ihSc.1.2 f hKSc hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_truncRec (x : Name) {C f sq sc : SExpr} (a : Name)
    (ihC : SExprParses C) (ihF : SExprParses f) (ihSq : SExprParses sq) (ihSc : SExprParses sc) :
    SExprParses (.truncRec x C a f sq sc) := by
  have hToks : toksExpr (.truncRec x C a f sq sc) =
      [.kwTruncRec, .lparen, .ident x, .dot] ++ toksExpr C ++
      [.rparen, .lparen, .ident a, .dot] ++ toksExpr f ++ [.rparen] ++
      toksAtom sq ++ toksAtom sc := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp1, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsC, s5, rfl, hKC, h5⟩ := HasKinds_append h4
  obtain ⟨spRp1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨spLp2, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨spA, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spD2, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨tsF, s10, rfl, hKF, h10⟩ := HasKinds_append h9
  obtain ⟨spRp2, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨tsSq, tsSc, rfl, hKSq, hKSc⟩ := HasKinds_append h11
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihC.2.2 f0 hKC (nonExprCont_rparen spRp1 _) (by_fuel)]; step_tok
  rw [ihF.2.2 f0 hKF (nonExprCont_rparen spRp2 _) (by_fuel)]; step_tok
  rw [ihSq.1.2 f0 hKSq (ihSc.1.nonDotBrace hKSc) (by_fuel)]; dsimp only [Bind.bind, Except.bind]
  rw [ihSc.1.2 f0 hKSc hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_idRec (y p : Name) {C A a0 d e : SExpr}
    (ihC : SExprParses C) (ihA : SExprParses A) (ih0 : SExprParses a0)
    (ihD : SExprParses d) (ihE : SExprParses e) :
    SExprParses (.idRec y p C A a0 d e) := by
  have hToks : toksExpr (.idRec y p C A a0 d e) =
      [.kwIdRec, .lparen, .ident y, .ident p, .dot] ++ toksExpr C ++ [.rparen] ++
      toksAtom A ++ toksAtom a0 ++ toksAtom d ++ toksAtom e := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spY, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spP, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨spDot, s5, rfl, h5⟩ := HasKinds_cons h4
  obtain ⟨tsC, s6, rfl, hKC, h6⟩ := HasKinds_append h5
  obtain ⟨spRp, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨tsA, s8, rfl, hKA, h8⟩ := HasKinds_append h7
  obtain ⟨ts0, s9, rfl, hK0, h9⟩ := HasKinds_append h8
  obtain ⟨tsD, tsE, rfl, hKD, hKE⟩ := HasKinds_append h9
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihC.2.2 f0 hKC (nonExprCont_rparen spRp _) (by_fuel)]; step_tok
  rw [ihA.1.2 f0 hKA (ih0.1.nonDotBrace hK0) (by_fuel)]; dsimp only [Bind.bind, Except.bind]
  rw [ih0.1.2 f0 hK0 (ihD.1.nonDotBrace hKD) (by_fuel)]; dsimp only [Bind.bind, Except.bind]
  rw [ihD.1.2 f0 hKD (ihE.1.nonDotBrace hKE) (by_fuel)]; dsimp only [Bind.bind, Except.bind]
  rw [ihE.1.2 f0 hKE hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_quotRec (x : Name) {C f eq tr sc : SExpr} (a : Name)
    (ihC : SExprParses C) (ihF : SExprParses f) (ihEq : SExprParses eq)
    (ihTr : SExprParses tr) (ihSc : SExprParses sc) :
    SExprParses (.quotRec x C a f eq tr sc) := by
  have hToks : toksExpr (.quotRec x C a f eq tr sc) =
      [.kwQuotRec, .lparen, .ident x, .dot] ++ toksExpr C ++
      [.rparen, .lparen, .ident a, .dot] ++ toksExpr f ++ [.rparen] ++
      toksAtom eq ++ toksAtom tr ++ toksAtom sc := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp1, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsC, s5, rfl, hKC, h5⟩ := HasKinds_append h4
  obtain ⟨spRp1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨spLp2, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨spA, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spD2, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨tsF, s10, rfl, hKF, h10⟩ := HasKinds_append h9
  obtain ⟨spRp2, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨tsEq, s12, rfl, hKEq, h12⟩ := HasKinds_append h11
  obtain ⟨tsTr, tsSc, rfl, hKTr, hKSc⟩ := HasKinds_append h12
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihC.2.2 f0 hKC (nonExprCont_rparen spRp1 _) (by_fuel)]; step_tok
  rw [ihF.2.2 f0 hKF (nonExprCont_rparen spRp2 _) (by_fuel)]; step_tok
  rw [ihEq.1.2 f0 hKEq (ihTr.1.nonDotBrace hKTr) (by_fuel)]; dsimp only [Bind.bind, Except.bind]
  rw [ihTr.1.2 f0 hKTr (ihSc.1.nonDotBrace hKSc) (by_fuel)]; dsimp only [Bind.bind, Except.bind]
  rw [ihSc.1.2 f0 hKSc hRem.toNonDotBraceCont (by_fuel)]

private theorem sexprParses_pushoutRec (x : Name) {M fl fr fg sc : SExpr} (a b c i : Name)
    (ihM : SExprParses M) (ihFl : SExprParses fl) (ihFr : SExprParses fr)
    (ihFg : SExprParses fg) (ihSc : SExprParses sc) :
    SExprParses (.pushoutRec x M a fl b fr c i fg sc) := by
  have hToks : toksExpr (.pushoutRec x M a fl b fr c i fg sc) =
      [.kwPushoutRec, .lparen, .ident x, .dot] ++ toksExpr M ++
      [.rparen, .lparen, .ident a, .dot] ++ toksExpr fl ++
      [.rparen, .lparen, .ident b, .dot] ++ toksExpr fr ++
      [.rparen, .lparen, .ident c, .ident i, .dot] ++ toksExpr fg ++ [.rparen] ++ toksAtom sc := by
    by_toks_eq
  refine sexprParses_of_nonbare rfl ⟨by rw [hToks]; simp, ?_⟩
  intro fuel ts rem hK hRem hF
  rw [hToks] at hK
  simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
  obtain ⟨spKw, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨spLp1, s2, rfl, h2⟩ := HasKinds_cons h1
  obtain ⟨spX, s3, rfl, h3⟩ := HasKinds_cons h2
  obtain ⟨spD1, s4, rfl, h4⟩ := HasKinds_cons h3
  obtain ⟨tsM, s5, rfl, hKM, h5⟩ := HasKinds_append h4
  obtain ⟨spRp1, s6, rfl, h6⟩ := HasKinds_cons h5
  obtain ⟨spLp2, s7, rfl, h7⟩ := HasKinds_cons h6
  obtain ⟨spA, s8, rfl, h8⟩ := HasKinds_cons h7
  obtain ⟨spD2, s9, rfl, h9⟩ := HasKinds_cons h8
  obtain ⟨tsFl, s10, rfl, hKFl, h10⟩ := HasKinds_append h9
  obtain ⟨spRp2, s11, rfl, h11⟩ := HasKinds_cons h10
  obtain ⟨spLp3, s12, rfl, h12⟩ := HasKinds_cons h11
  obtain ⟨spB, s13, rfl, h13⟩ := HasKinds_cons h12
  obtain ⟨spD3, s14, rfl, h14⟩ := HasKinds_cons h13
  obtain ⟨tsFr, s15, rfl, hKFr, h15⟩ := HasKinds_append h14
  obtain ⟨spRp3, s16, rfl, h16⟩ := HasKinds_cons h15
  obtain ⟨spLp4, s17, rfl, h17⟩ := HasKinds_cons h16
  obtain ⟨spC, s18, rfl, h18⟩ := HasKinds_cons h17
  obtain ⟨spI, s19, rfl, h19⟩ := HasKinds_cons h18
  obtain ⟨spD4, s20, rfl, h20⟩ := HasKinds_cons h19
  obtain ⟨tsFg, s21, rfl, hKFg, h21⟩ := HasKinds_append h20
  obtain ⟨spRp4, tsSc, rfl, hKSc⟩ := HasKinds_cons h21
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.append_assoc]
  rw [parseAll_expr_succ]
  dsimp only [parseExprStep, parseF3Expr?]; step_tok
  rw [ihM.2.2 f0 hKM (nonExprCont_rparen spRp1 _) (by_fuel)]; step_tok
  rw [ihFl.2.2 f0 hKFl (nonExprCont_rparen spRp2 _) (by_fuel)]; step_tok
  rw [ihFr.2.2 f0 hKFr (nonExprCont_rparen spRp3 _) (by_fuel)]; step_tok
  rw [ihFg.2.2 f0 hKFg (nonExprCont_rparen spRp4 _) (by_fuel)]; step_tok
  rw [ihSc.1.2 f0 hKSc hRem.toNonDotBraceCont (by_fuel)]

theorem sexprParses_of_wf (e : SExpr) (hWf : prettySExprWf e = true) : SExprParses e := by
  induction e with
  | empty | unit | bool | nat | s1 | tt | true | false | zero | natLit _
  | nil | base | north | south | abort =>
      exact sexprParses_bare_tok rfl rfl rfl (fun _ _ _ _ => rfl)
  | var x ls =>
      exact sexprParses_var x ls
  | qvar m x ls =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_qvar x ls hWf.1.1
  | pair a b ihA ihB =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_bare_paren2 rfl nonExprCont_comma (by by_toks_eq) (Or.inl ⟨rfl, rfl⟩) (ihA hWf.1) (ihB hWf.2)
  | ann t A ihT ihA =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_bare_paren2 rfl nonExprCont_colon (by by_toks_eq) (Or.inr ⟨rfl, rfl⟩) (ihT hWf.1) (ihA hWf.2)
  | u l | cEmpty l | cUnit l | cBool l | cNat l | cS1 l =>
      exact sexprParses_kw_lvl1 rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl)
  | cU l j =>
      exact sexprParses_cU l j
  | el a ih | lift a ih | list a ih | cList a ih | succ a ih | inl a ih | inr a ih
  | fst a ih | snd a ih | susp a ih | cSusp a ih | trunc a ih | cTrunc a ih
  | inTrunc a ih | quotIn a ih | inlP a ih | inrP a ih =>
      dsimp only [prettySExprWf] at hWf
      exact sexprParses_kw_atom1 rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl) (ih hWf)
  | sum a b ihA ihB | cSum a b ihA ihB | cons a b ihA ihB =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_kw_atom2 rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl) (ihA hWf.1) (ihB hWf.2)
  | id A a0 a1 ihA ih0 ih1 | cId A a0 a1 ihA ih0 ih1 =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_kw_atom3 rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl) (ihA hWf.1.1) (ih0 hWf.1.2) (ih1 hWf.2)
  | pushout A B C f g ihA ihB ihC ihF ihG | cPushout A B C f g ihA ihB ihC ihF ihG =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_kw_atom5 rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl)
        (ihA hWf.1.1.1.1) (ihB hWf.1.1.1.2) (ihC hWf.1.1.2) (ihF hWf.1.2) (ihG hWf.2)
  | loop r =>
      exact sexprParses_loop r
  | merid a r ihA =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_merid r (ihA hWf.1)
  | squash x y r ihX ihY =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_squash r (ihX hWf.1.1) (ihY hWf.1.2)
  | quotEq a0 a1 rel r ih0 ih1 ihRel | glueP a0 a1 rel r ih0 ih1 ihRel =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_kw_atom3_dim1 rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl)
        (ih0 hWf.1.1.1) (ih1 hWf.1.1.2) (ihRel hWf.1.2)
  | quotTrunc x y p q r s ihX ihY ihP ihQ =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_quotTrunc r s (ihX hWf.1.1.1.1.1) (ihY hWf.1.1.1.1.2) (ihP hWf.1.1.1.2) (ihQ hWf.1.1.2)
  | app f u ihF ihU =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_app (ihF hWf.1) (ihU hWf.2)
  | papp p r ihP =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_papp r (ihP hWf.1)
  | pi x A B ihA ihB | cPi x A B ihA ihB | sigma x A B ihA ihB | cSigma x A B ihA ihB | lam x A B ihA ihB =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_binder_ty_body rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl) (ihA hWf.1.2) (ihB hWf.2)
  | plam i t ihT =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_plam i (ihT hWf.2)
  | pathP i A a0 a1 ihA ih0 ih1 | cPathP i A a0 a1 ihA ih0 ih1 =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_pathP rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl) (ihA hWf.1.1.2) (ih0 hWf.1.2) (ih1 hWf.2)
  | idIn φ p ihP =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_idIn φ (ihP hWf.2)
  | glue φ T e B ihT ihE ihB | cGlue φ T e B ihT ihE ihB =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_glue rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl) (ihT hWf.1.1.2) (ihE hWf.1.2) (ihB hWf.2)
  | glueTm φ T e t B a ihT ihE ihTm ihB ihA =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_glueTm φ (ihT hWf.1.1.1.1.2) (ihE hWf.1.1.1.2) (ihTm hWf.1.1.2) (ihB hWf.1.2) (ihA hWf.2)
  | unglue φ e B g ihE ihB ihG =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_unglue φ (ihE hWf.1.1.2) (ihB hWf.1.2) (ihG hWf.2)
  | split φ t ψ u ihT ihU =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_split φ ψ (ihT hWf.1.1.2) (ihU hWf.2)
  | com i A r r' φ j t b ihA ihT ihB =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_com i r r' φ j (ihA hWf.1.1.1.1.1.1.2) (ihT hWf.1.2) (ihB hWf.2)
  | fhcom A r r' φ j t b ihA ihT ihB | hcom A r r' φ j t b ihA ihT ihB =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_hcom rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl)
        (ihA hWf.1.1.1.1.1.1) (ihT hWf.1.2) (ihB hWf.2)
  | coe i A r r' b ihA ihB | coeSusp i A r r' b ihA ihB | coeTrunc i A r r' b ihA ihB =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_coe1 rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl) (ihA hWf.1.1.1.2) (ihB hWf.2)
  | coeId i A a0 a1 r r' b ihA ih0 ih1 ihB =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_coeId i r r' (ihA hWf.1.1.1.1.1.2) (ih0 hWf.1.1.1.1.2) (ih1 hWf.1.1.1.2) (ihB hWf.2)
  | quot A x y R ihA ihR | cQuot A x y R ihA ihR =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_quot rfl (by by_toks_eq) (by intro _ _ _ _ _; rfl) (ihA hWf.1.1.1) (ihR hWf.2)
  | coeQuot i A x y R r r' b ihA ihR ihB =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_coeQuot i x y r r' (ihA hWf.1.1.1.1.1.1.2) (ihR hWf.1.1.1.2) (ihB hWf.2)
  | coePushout i A B C f g r r' b ihA ihB ihC ihF ihG ihBb =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_coePushout i r r'
        (ihA hWf.1.1.1.1.1.1.1.2) (ihB hWf.1.1.1.1.1.1.2) (ihC hWf.1.1.1.1.1.2)
        (ihF hWf.1.1.1.1.2) (ihG hWf.1.1.1.2) (ihBb hWf.2)
  | emptyRec x C t ihC ihT =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_emptyRec x (ihC hWf.1.2) (ihT hWf.2)
  | boolRec x C t u0 u1 ihC ihT ih0 ih1 =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_boolRec x (ihC hWf.1.1.1.2) (ihT hWf.1.1.2) (ih0 hWf.1.2) (ih1 hWf.2)
  | natRec x C z k r s t ihC ihZ ihS ihT =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_natRec x k r (ihC hWf.1.1.1.1.1.2) (ihZ hWf.1.1.1.1.2) (ihS hWf.1.2) (ihT hWf.2)
  | sumRec x C a u b v t ihC ihU ihV ihT =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_sumRec x a b (ihC hWf.1.1.1.1.1.2) (ihU hWf.1.1.1.2) (ihV hWf.1.2) (ihT hWf.2)
  | listRec x C z h t r c xs ihC ihZ ihCons ihXs =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_listRec x h t r (ihC hWf.1.1.1.1.1.1.2) (ihZ hWf.1.1.1.1.1.2) (ihCons hWf.1.2) (ihXs hWf.2)
  | s1Rec x C b i l sc ihC ihB ihL ihSc =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_s1Rec x i (ihC hWf.1.1.1.1.2) (ihB hWf.1.1.1.2) (ihL hWf.1.2) (ihSc hWf.2)
  | suspRec x C nT sT a i m sc ihC ihN ihS ihM ihSc =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_suspRec x a i (ihC hWf.1.1.1.1.1.1.2) (ihN hWf.1.1.1.1.1.2) (ihS hWf.1.1.1.1.2) (ihM hWf.1.2) (ihSc hWf.2)
  | truncRec x C a f sq sc ihC ihF ihSq ihSc =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_truncRec x a (ihC hWf.1.1.1.1.2) (ihF hWf.1.1.2) (ihSq hWf.1.2) (ihSc hWf.2)
  | idRec y p C A a0 d e ihC ihA ih0 ihD ihE =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_idRec y p (ihC hWf.1.1.1.1.2) (ihA hWf.1.1.1.2) (ih0 hWf.1.1.2) (ihD hWf.1.2) (ihE hWf.2)
  | quotRec x C a f eq tr sc ihC ihF ihEq ihTr ihSc =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_quotRec x a (ihC hWf.1.1.1.1.1.2) (ihF hWf.1.1.1.2) (ihEq hWf.1.1.2) (ihTr hWf.1.2) (ihSc hWf.2)
  | pushoutRec x M a fl b fr c i fg sc ihM ihFl ihFr ihFg ihSc =>
      dsimp only [prettySExprWf] at hWf; simp only [Bool.and_eq_true] at hWf
      exact sexprParses_pushoutRec x a b c i (ihM hWf.1.1.1.1.1.1.1.1.2) (ihFl hWf.1.1.1.1.1.1.2)
        (ihFr hWf.1.1.1.1.2) (ihFg hWf.1.2) (ihSc hWf.2)

end Feijoa.Frontend.V2

import Feijoa.Frontend.Parser
import Feijoa.Frontend.V2.PrettyV1
import Feijoa.Frontend.V2.PrettyV1Check.Defs

/-!
# `PrettyV1` Parser Round-Trip (`Feijoa.Frontend.V2.PrettyV1.ParseSound`)

Proves `parseModuleTokens_prettySModuleItems` (`#150`, strictly `[propext]`, zero
`Classical.choice`): for every `m : SModule` satisfying `PrettyWf m = true` and every
token stream `toks` whose `TokKind` sequence equals `(prettySModuleItems m).filterMap V1EmitItem.tok?`,
`parseModuleTokens toks` succeeds within its fuel budget `4 * toks.length + 8` and recovers
`m` up to source spans (`eraseModSpans`).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

local macro "by_fuel" : term =>
  `(by (try simp only [List.length_cons, List.length_append, List.length_nil] at *); omega)

/-! ## 1. Token Kind Projections, `HasKinds`, Lookahead Predicates & `mkQualExpr` -/

def toksOfItems (items : List V1EmitItem) : List TokKind :=
  items.filterMap V1EmitItem.tok?

@[simp] theorem toksOfItems_nil : toksOfItems [] = [] := rfl
@[simp] theorem toksOfItems_tok (k : TokKind) (xs : List V1EmitItem) :
    toksOfItems (.tok k :: xs) = k :: toksOfItems xs := rfl
@[simp] theorem toksOfItems_sp (xs : List V1EmitItem) : toksOfItems (.sp :: xs) = toksOfItems xs := rfl
@[simp] theorem toksOfItems_nl (xs : List V1EmitItem) : toksOfItems (.nl :: xs) = toksOfItems xs := rfl
@[simp] theorem toksOfItems_nl2 (xs : List V1EmitItem) : toksOfItems (.nl2 :: xs) = toksOfItems xs := rfl
@[simp] theorem toksOfItems_nlIndent (xs : List V1EmitItem) : toksOfItems (.nlIndent :: xs) = toksOfItems xs := rfl
@[simp] theorem toksOfItems_append (xs ys : List V1EmitItem) :
    toksOfItems (xs ++ ys) = toksOfItems xs ++ toksOfItems ys :=
  List.filterMap_append

def HasKinds (ts : List Tok) (ks : List TokKind) : Prop :=
  ts.map (·.kind) = ks

theorem HasKinds_nil {ts : List Tok} (h : HasKinds ts []) : ts = [] :=
  List.map_eq_nil_iff.mp h

theorem HasKinds_cons {ts : List Tok} {k : TokKind} {ks : List TokKind}
    (h : HasKinds ts (k :: ks)) :
    ∃ sp rest, ts = { kind := k, span := sp } :: rest ∧ HasKinds rest ks := by
  cases ts with
  | nil => cases h
  | cons t rest =>
      obtain ⟨k', sp⟩ := t
      injection h with hk hks
      subst hk
      exact ⟨sp, rest, rfl, hks⟩

theorem HasKinds_append {ks1 ks2 : List TokKind} :
    ∀ {ts : List Tok},
      HasKinds ts (ks1 ++ ks2) →
      ∃ ts1 ts2, ts = ts1 ++ ts2 ∧ HasKinds ts1 ks1 ∧ HasKinds ts2 ks2 := by
  induction ks1 with
  | nil => intro ts h; exact ⟨[], ts, rfl, rfl, h⟩
  | cons k ks1 ih =>
      intro ts h
      obtain ⟨sp, rest, rfl, hRest⟩ := HasKinds_cons h
      obtain ⟨ts1, ts2, rfl, h1, h2⟩ := ih hRest
      refine ⟨{ kind := k, span := sp } :: ts1, ts2, rfl, ?_, h2⟩
      simp only [HasKinds, List.map_cons, List.cons.injEq, true_and]
      exact h1

theorem HasKinds_length {ts : List Tok} {ks : List TokKind} (h : HasKinds ts ks) :
    ts.length = ks.length := by
  unfold HasKinds at h
  rw [← h, List.length_map]

def NonDotCont : List Tok → Prop
  | [] => True
  | t :: _ => t.kind ≠ .dot

def NonDotBraceCont : List Tok → Prop
  | [] => True
  | t :: _ => t.kind ≠ .dot ∧ t.kind ≠ .dotLBrace

def NonLvlAtomCont : List Tok → Prop
  | [] => True
  | t :: _ => isLvlAtomStart t.kind = false

def NonCofCont : List Tok → Prop
  | [] => True
  | t :: _ => t.kind ≠ .orOp ∧ t.kind ≠ .andOp

def NonExprCont : List Tok → Prop
  | [] => True
  | t :: _ => t.kind ≠ .atSign ∧ isAtomStart t.kind = false ∧ t.kind ≠ .dot ∧ t.kind ≠ .dotLBrace

theorem NonExprCont.toNonDotBraceCont {rem : List Tok} (h : NonExprCont rem) :
    NonDotBraceCont rem := by
  cases rem with
  | nil => trivial
  | cons _ _ => exact ⟨h.2.2.1, h.2.2.2⟩

theorem NonDotBraceCont.toNonDotCont {rem : List Tok} (h : NonDotBraceCont rem) :
    NonDotCont rem := by
  cases rem with
  | nil => trivial
  | cons _ _ => exact h.1

theorem nonDotBraceCont_of_atomStart {t : Tok} {rest : List Tok} (h : isAtomStart t.kind = true) :
    NonDotBraceCont (t :: rest) := by
  obtain ⟨k, sp⟩ := t
  dsimp only [NonDotBraceCont] at h ⊢
  cases k <;> first | contradiction | exact ⟨nofun, nofun⟩

theorem nonDotBraceCont_dim (r : SDim) (sp : Span) (rest : List Tok) :
    NonDotBraceCont ({ kind := ppSDimItem r, span := sp } :: rest) := by
  cases r <;> exact ⟨nofun, nofun⟩

theorem nonDotBraceCont_lparen (sp : Span) (rest : List Tok) :
    NonDotBraceCont ({ kind := .lparen, span := sp } :: rest) :=
  ⟨nofun, nofun⟩

theorem nonDotBraceCont_rparen (sp : Span) (rest : List Tok) :
    NonDotBraceCont ({ kind := .rparen, span := sp } :: rest) :=
  ⟨nofun, nofun⟩

theorem nonDotBraceCont_atSign (sp : Span) (rest : List Tok) :
    NonDotBraceCont ({ kind := .atSign, span := sp } :: rest) :=
  ⟨nofun, nofun⟩

theorem nonExprCont_rparen (sp : Span) (rest : List Tok) :
    NonExprCont ({ kind := .rparen, span := sp } :: rest) :=
  ⟨nofun, rfl, nofun, nofun⟩

theorem nonExprCont_comma (sp : Span) (rest : List Tok) :
    NonExprCont ({ kind := .comma, span := sp } :: rest) :=
  ⟨nofun, rfl, nofun, nofun⟩

theorem nonExprCont_colon (sp : Span) (rest : List Tok) :
    NonExprCont ({ kind := .colon, span := sp } :: rest) :=
  ⟨nofun, rfl, nofun, nofun⟩

theorem nonExprCont_pipe (sp : Span) (rest : List Tok) :
    NonExprCont ({ kind := .pipe, span := sp } :: rest) :=
  ⟨nofun, rfl, nofun, nofun⟩

theorem nonExprCont_rbracket (sp : Span) (rest : List Tok) :
    NonExprCont ({ kind := .rbracket, span := sp } :: rest) :=
  ⟨nofun, rfl, nofun, nofun⟩

theorem nonExprCont_colonEq (sp : Span) (rest : List Tok) :
    NonExprCont ({ kind := .colonEq, span := sp } :: rest) :=
  ⟨nofun, rfl, nofun, nofun⟩

theorem nonExprCont_declKind (k : SDeclKind) (sp : Span) (rest : List Tok) :
    NonExprCont ({ kind := declKindTok k, span := sp } :: rest) := by
  cases k <;> exact ⟨nofun, rfl, nofun, nofun⟩

theorem nonCofCont_arrow (sp : Span) (rest : List Tok) :
    NonCofCont ({ kind := .arrow, span := sp } :: rest) :=
  ⟨nofun, nofun⟩

theorem nonCofCont_rbracket (sp : Span) (rest : List Tok) :
    NonCofCont ({ kind := .rbracket, span := sp } :: rest) :=
  ⟨nofun, nofun⟩

theorem mkQualExprAux_snoc :
    ∀ (ms : List Name) (revMod : List Name) (curr x : Name) (lvls : List SLvl),
      mkQualExprAux revMod curr lvls (ms ++ [x]) =
        .qvar (revMod.reverse ++ curr :: ms) x lvls
  | [], revMod, curr, x, lvls => by
      simp [mkQualExprAux]
  | m1 :: ms, revMod, curr, x, lvls => by
      simp [mkQualExprAux, mkQualExprAux_snoc ms (curr :: revMod) m1 x lvls, List.append_assoc]

theorem mkQualExpr_snoc (m0 : Name) (ms : List Name) (x : Name) (lvls : List SLvl) :
    mkQualExpr m0 (ms ++ [x]) lvls = .qvar (m0 :: ms) x lvls := by
  simpa [mkQualExpr] using mkQualExprAux_snoc ms [] m0 x lvls

/-! ## 2. Difference-List `pp*ItemsAux` Append Decomposition -/

def dotTailItems : List Name → List V1EmitItem
  | [] => []
  | x :: xs => .tok .dot :: .tok (.ident x) :: dotTailItems xs

theorem dotTailItems_snoc :
    ∀ (ms : List Name) (x : Name),
      dotTailItems (ms ++ [x]) = dotTailItems ms ++ [.tok .dot, .tok (.ident x)]
  | [], _ => rfl
  | m1 :: ms, x => by simp [dotTailItems, dotTailItems_snoc ms x]

theorem ppModNameItemsAux_eq_dotTail :
    ∀ (m0 : Name) (ms : List Name) (acc : List V1EmitItem),
      ppModNameItemsAux (m0 :: ms) acc = .tok (.ident m0) :: (dotTailItems ms ++ acc)
  | _, [], _ => rfl
  | _, m1 :: ms, acc => by
      simp [ppModNameItemsAux, dotTailItems, ppModNameItemsAux_eq_dotTail m1 ms acc]

theorem ppModNameItemsAux_cons :
    ∀ (m : ModName) (it : V1EmitItem) (its : List V1EmitItem),
      ppModNameItemsAux m (it :: its) = ppModNameItemsAux m [] ++ (it :: its)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: y :: rest, it, its => by
      simp [ppModNameItemsAux, ppModNameItemsAux_cons (y :: rest) it its]

theorem ppModNameItemsAux_append (m : ModName) (acc : List V1EmitItem) :
    ppModNameItemsAux m acc = ppModNameItemsAux m [] ++ acc := by
  cases acc with
  | nil => simp
  | cons it its => exact ppModNameItemsAux_cons m it its

theorem ppSLvlItemsAux_cons (l : SLvl) :
    ∀ (wrap : Bool) (it : V1EmitItem) (its : List V1EmitItem),
      ppSLvlItemsAux wrap l (it :: its) = ppSLvlItemsAux wrap l [] ++ (it :: its) := by
  induction l with
  | nat _ | var _ => intro wrap _ _; cases wrap <;> rfl
  | succ l ih =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSLvlItemsAux] <;> simp [ih]
  | lmax a b ihA ihB =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSLvlItemsAux] <;> simp [ihA, ihB]

theorem ppSLvlItemsAux_append (l : SLvl) (wrap : Bool) (acc : List V1EmitItem) :
    ppSLvlItemsAux wrap l acc = ppSLvlItemsAux wrap l [] ++ acc := by
  cases acc with
  | nil => simp
  | cons it its => exact ppSLvlItemsAux_cons l wrap it its

theorem ppSLvlListRestItemsAux_cons :
    ∀ (ls : List SLvl) (it : V1EmitItem) (its : List V1EmitItem),
      ppSLvlListRestItemsAux ls (it :: its) = ppSLvlListRestItemsAux ls [] ++ (it :: its)
  | [], _, _ => rfl
  | l :: ls, it, its => by
      dsimp only [ppSLvlListRestItemsAux]
      rw [ppSLvlItemsAux_append l false (ppSLvlListRestItemsAux ls (it :: its)),
          ppSLvlItemsAux_append l false (ppSLvlListRestItemsAux ls []),
          ppSLvlListRestItemsAux_cons ls it its]
      simp [List.append_assoc]

theorem ppSLvlInstItemsAux_cons (ls : List SLvl) (it : V1EmitItem) (its : List V1EmitItem) :
    ppSLvlInstItemsAux ls (it :: its) = ppSLvlInstItemsAux ls [] ++ (it :: its) := by
  cases ls with
  | nil => rfl
  | cons l rest =>
      dsimp only [ppSLvlInstItemsAux]
      rw [ppSLvlItemsAux_append l false (ppSLvlListRestItemsAux rest (it :: its)),
          ppSLvlItemsAux_append l false (ppSLvlListRestItemsAux rest []),
          ppSLvlListRestItemsAux_cons rest it its]
      simp [List.append_assoc]

theorem ppSLvlInstItemsAux_append (ls : List SLvl) (acc : List V1EmitItem) :
    ppSLvlInstItemsAux ls acc = ppSLvlInstItemsAux ls [] ++ acc := by
  cases acc with
  | nil => simp
  | cons it its => exact ppSLvlInstItemsAux_cons ls it its

theorem ppSLvlParamsRestItemsAux_cons :
    ∀ (ps : List Name) (it : V1EmitItem) (its : List V1EmitItem),
      ppSLvlParamsRestItemsAux ps (it :: its) = ppSLvlParamsRestItemsAux ps [] ++ (it :: its)
  | [], _, _ => rfl
  | _ :: ps, it, its => by
      simp [ppSLvlParamsRestItemsAux, ppSLvlParamsRestItemsAux_cons ps it its]

theorem ppSLvlParamsItemsAux_cons (ps : List Name) (it : V1EmitItem) (its : List V1EmitItem) :
    ppSLvlParamsItemsAux ps (it :: its) = ppSLvlParamsItemsAux ps [] ++ (it :: its) := by
  cases ps with
  | nil => rfl
  | cons _ rest => simp [ppSLvlParamsItemsAux, ppSLvlParamsRestItemsAux_cons rest it its]

theorem ppSLvlParamsItemsAux_append (ps : List Name) (acc : List V1EmitItem) :
    ppSLvlParamsItemsAux ps acc = ppSLvlParamsItemsAux ps [] ++ acc := by
  cases acc with
  | nil => simp
  | cons it its => exact ppSLvlParamsItemsAux_cons ps it its

theorem ppSCofItemsAux_cons :
    ∀ (φ : SCof) (it : V1EmitItem) (its : List V1EmitItem),
      ppSCofItemsAux φ (it :: its) = ppSCofItemsAux φ [] ++ (it :: its)
  | .eq _ _, _, _ => rfl
  | .or a b, _, _ => by
      dsimp only [ppSCofItemsAux]
      simp [ppSCofItemsAux_cons a, ppSCofItemsAux_cons b]
  | .and a b, _, _ => by
      dsimp only [ppSCofItemsAux]
      simp [ppSCofItemsAux_cons a, ppSCofItemsAux_cons b]
  | .all _ a, _, _ => by
      dsimp only [ppSCofItemsAux]
      simp [ppSCofItemsAux_cons a]

theorem ppSCofItemsAux_append (φ : SCof) (acc : List V1EmitItem) :
    ppSCofItemsAux φ acc = ppSCofItemsAux φ [] ++ acc := by
  cases acc with
  | nil => simp
  | cons it its => exact ppSCofItemsAux_cons φ it its

theorem ppSExprItemsAux_cons (e : SExpr) :
    ∀ (wrap : Bool) (it : V1EmitItem) (its : List V1EmitItem),
      ppSExprItemsAux wrap e (it :: its) = ppSExprItemsAux wrap e [] ++ (it :: its) := by
  induction e with
  | empty | unit | bool | nat | s1 | tt | true | false | zero | natLit _
  | nil | base | north | south | abort | loop _ =>
      intro wrap _ _; cases wrap <;> rfl
  | var _ _ =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ppSLvlInstItemsAux_cons]
  | qvar _ _ _ =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ppModNameItemsAux_cons, ppSLvlInstItemsAux_cons]
  | u _ | cEmpty _ | cUnit _ | cBool _ | cNat _ | cS1 _ | cU _ _ =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ppSLvlItemsAux_cons]
  | el _ ih | lift _ ih | list _ ih | cList _ ih | succ _ ih | inl _ ih | inr _ ih
  | fst _ ih | snd _ ih | susp _ ih | cSusp _ ih | trunc _ ih | cTrunc _ ih
  | inTrunc _ ih | quotIn _ ih | inlP _ ih | inrP _ ih | merid _ _ ih | papp _ _ ih
  | plam _ _ ih =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ih]
  | idIn _ _ ih =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ppSCofItemsAux_cons, ih]
  | sum _ _ ih1 ih2 | cSum _ _ ih1 ih2 | cons _ _ ih1 ih2 | app _ _ ih1 ih2
  | pair _ _ ih1 ih2 | ann _ _ ih1 ih2 | squash _ _ _ ih1 ih2 | pi _ _ _ ih1 ih2
  | cPi _ _ _ ih1 ih2 | sigma _ _ _ ih1 ih2 | cSigma _ _ _ ih1 ih2 | lam _ _ _ ih1 ih2
  | coe _ _ _ _ _ ih1 ih2 | coeSusp _ _ _ _ _ ih1 ih2 | coeTrunc _ _ _ _ _ ih1 ih2
  | quot _ _ _ _ ih1 ih2 | cQuot _ _ _ _ ih1 ih2 | emptyRec _ _ _ ih1 ih2 =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ih1, ih2]
  | split _ _ _ _ ih1 ih2 =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ppSCofItemsAux_cons, ih1, ih2]
  | pathP _ _ _ _ ih1 ih2 ih3 | cPathP _ _ _ _ ih1 ih2 ih3
  | id _ _ _ ih1 ih2 ih3 | cId _ _ _ ih1 ih2 ih3
  | quotEq _ _ _ _ ih1 ih2 ih3 | glueP _ _ _ _ ih1 ih2 ih3
  | coeQuot _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ih1, ih2, ih3]
  | glue _ _ _ _ ih1 ih2 ih3 | cGlue _ _ _ _ ih1 ih2 ih3 | unglue _ _ _ _ ih1 ih2 ih3
  | com _ _ _ _ _ _ _ _ ih1 ih2 ih3 | fhcom _ _ _ _ _ _ _ ih1 ih2 ih3
  | hcom _ _ _ _ _ _ _ ih1 ih2 ih3 =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ppSCofItemsAux_cons, ih1, ih2, ih3]
  | coeId _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 | quotTrunc _ _ _ _ _ _ ih1 ih2 ih3 ih4
  | boolRec _ _ _ _ _ ih1 ih2 ih3 ih4 | natRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4
  | sumRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 | listRec _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4
  | s1Rec _ _ _ _ _ _ ih1 ih2 ih3 ih4 | truncRec _ _ _ _ _ _ ih1 ih2 ih3 ih4 =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ih1, ih2, ih3, ih4]
  | glueTm _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ppSCofItemsAux_cons, ih1, ih2, ih3, ih4, ih5]
  | pushout _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 | cPushout _ _ _ _ _ ih1 ih2 ih3 ih4 ih5
  | suspRec _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5
  | idRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5
  | quotRec _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5
  | pushoutRec _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ih1, ih2, ih3, ih4, ih5]
  | coePushout _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      intro wrap _ _; cases wrap <;> dsimp only [ppSExprItemsAux, isBareV1Atom] <;>
        simp [ih1, ih2, ih3, ih4, ih5, ih6]

theorem ppSExprItemsAux_append (e : SExpr) (wrap : Bool) (acc : List V1EmitItem) :
    ppSExprItemsAux wrap e acc = ppSExprItemsAux wrap e [] ++ acc := by
  cases acc with
  | nil => simp
  | cons it its => exact ppSExprItemsAux_cons e wrap it its

theorem ppSExprItemsAux_true_of_nonbare {e : SExpr} (hNB : isBareV1Atom e = false) :
    ppSExprItemsAux true e [] = [.tok .lparen] ++ ppSExprItemsAux false e [] ++ [.tok .rparen] := by
  have hCons := ppSExprItemsAux_cons e false (.tok .rparen) []
  cases e <;> first
    | contradiction
    | (dsimp only [ppSExprItemsAux, isBareV1Atom] at hCons ⊢
       simp only [List.singleton_append]
       exact congrArg (.tok .lparen :: ·) hCons)

theorem ppSExprItemsAux_false_of_bare {e : SExpr} (hB : isBareV1Atom e = true) :
    ppSExprItemsAux false e [] = ppSExprItemsAux true e [] := by
  cases e <;> first | contradiction | rfl

theorem ppSDeclItemsAux_append (d : SDecl) (acc : List V1EmitItem) :
    ppSDeclItemsAux d acc = ppSDeclItemsAux d [] ++ acc := by
  cases acc with
  | nil => simp
  | cons it its =>
      unfold ppSDeclItemsAux
      cases d.body with
      | none => simp [ppSLvlParamsItemsAux_cons, ppSExprItemsAux_cons]
      | some _ => simp [ppSLvlParamsItemsAux_cons, ppSExprItemsAux_cons]

theorem ppSDeclsItemsAux_append :
    ∀ (ds : List SDecl) (acc : List V1EmitItem),
      ppSDeclsItemsAux ds acc = ppSDeclsItemsAux ds [] ++ acc
  | [], _ => rfl
  | [d], acc => ppSDeclItemsAux_append d acc
  | d :: d2 :: rest, acc => by
      simp only [ppSDeclsItemsAux]
      rw [ppSDeclItemsAux_append d _, ppSDeclItemsAux_append d (.nl2 :: ppSDeclsItemsAux (d2 :: rest) []),
          ppSDeclsItemsAux_append (d2 :: rest) acc]
      simp [List.append_assoc]

theorem ppSImportsItemsAux_append :
    ∀ (imps : List (Span × ModName)) (acc : List V1EmitItem),
      ppSImportsItemsAux imps acc = ppSImportsItemsAux imps [] ++ acc
  | [], _ => rfl
  | (_, imp) :: rest, acc => by
      simp only [ppSImportsItemsAux]
      rw [ppModNameItemsAux_append imp _, ppModNameItemsAux_append imp (.nl :: ppSImportsItemsAux rest []),
          ppSImportsItemsAux_append rest acc]
      simp [List.append_assoc]

/-! ## 3. Dotted Names, Dimensions, Universe Levels & Cofibrations -/

abbrev toksAtom (e : SExpr) : List TokKind := toksOfItems (ppSExprItemsAux true e [])
abbrev toksExpr (e : SExpr) : List TokKind := toksOfItems (ppSExprItemsAux false e [])
abbrev toksCof (φ : SCof) : List TokKind := toksOfItems (ppSCofItemsAux φ [])
abbrev toksLvlAtom (l : SLvl) : List TokKind := toksOfItems (ppSLvlItemsAux true l [])
abbrev toksLvlExpr (l : SLvl) : List TokKind := toksOfItems (ppSLvlItemsAux false l [])

theorem parseDotNames_dotTailItems :
    ∀ (xs : List Name) (fuel : Nat) {ts rem : List Tok},
      HasKinds ts (toksOfItems (dotTailItems xs)) →
      NonDotCont rem →
      xs.length + 1 ≤ fuel →
      parseDotNames fuel (ts ++ rem) = .ok (xs, rem)
  | [], fuel, ts, rem, hK, hRem, hF => by
      rw [HasKinds_nil hK, List.nil_append]
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      cases rem with
      | nil => rfl
      | cons t rest =>
          dsimp only [NonDotCont] at hRem
          simp [parseDotNames, hRem]
  | x :: xs, fuel, ts, rem, hK, hRem, hF => by
      simp only [dotTailItems, toksOfItems_tok] at hK
      obtain ⟨spDot, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨spX, tsRest, rfl, hRest⟩ := HasKinds_cons h1
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
      have ih := parseDotNames_dotTailItems xs f (rem := rem) hRest hRem (by_fuel)
      simp only [List.cons_append, parseDotNames, ↓reduceIte, expectIdent, Bind.bind, Except.bind]
      rw [ih]

theorem parseModName_ppModNameItemsAux {m : ModName} (fuel : Nat) {ts rem : List Tok}
    (hm : validV1ModName m = true)
    (hK : HasKinds ts (toksOfItems (ppModNameItemsAux m [])))
    (hRem : NonDotCont rem)
    (hF : ts.length ≤ fuel) :
    1 ≤ ts.length ∧ parseModName fuel (ts ++ rem) = .ok (m, rem) := by
  cases m with
  | nil => simp [validV1ModName] at hm
  | cons m0 ms =>
      rw [ppModNameItemsAux_eq_dotTail m0 ms [], List.append_nil, toksOfItems_tok] at hK
      obtain ⟨sp0, tsDots, rfl, hDots⟩ := HasKinds_cons hK
      have hDotLen : ∀ xs, (toksOfItems (dotTailItems xs)).length = 2 * xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons _ rest ih =>
            simp only [dotTailItems, toksOfItems_tok, List.length_cons]
            omega
      have hDotMs := hDotLen ms
      have hTsLen := HasKinds_length hDots
      refine ⟨by_fuel, ?_⟩
      have hDotOk := parseDotNames_dotTailItems ms fuel (rem := rem) hDots hRem (by_fuel)
      simp only [List.cons_append, parseModName, expectIdent, Bind.bind, Except.bind]
      rw [hDotOk]

theorem parseDim_ppSDimItem (r : SDim) (sp : Span) (rest : List Tok) :
    parseDim ({ kind := ppSDimItem r, span := sp } :: rest) = .ok (r, rest) := by
  cases r <;> rfl

private theorem parseLvlAll_atom_lparen (f : Nat) (sp : Span) (rest : List Tok) :
    (parseLvlAll (f + 1)).atom ({ kind := .lparen, span := sp } :: rest) = (do
      let (l, ts1) ← (parseLvlAll f).expr rest
      let (_, rem) ← expectTok .rparen ts1
      .ok (l, rem)) := rfl

theorem parseLvlAll_ppSLvlItemsAux :
    ∀ (l : SLvl),
      (∃ k ks, toksLvlAtom l = k :: ks ∧ isLvlAtomStart k = true) ∧
      1 ≤ (toksLvlExpr l).length ∧
      (∀ (fuel : Nat) {ts rem : List Tok},
        HasKinds ts (toksLvlAtom l) → 2 * ts.length ≤ fuel →
        (parseLvlAll fuel).atom (ts ++ rem) = .ok (l, rem)) ∧
      (∀ (fuel : Nat) {ts rem : List Tok},
        HasKinds ts (toksLvlExpr l) → NonLvlAtomCont rem → 2 * ts.length ≤ fuel →
        (parseLvlAll fuel).expr (ts ++ rem) = .ok (l, rem))
  | .nat n => by
      refine ⟨⟨.natLit n, [], rfl, rfl⟩, by simp [toksLvlExpr, ppSLvlItemsAux], ?_, ?_⟩
      · intro fuel ts rem hK hF
        obtain ⟨sp, rest, rfl, hNil⟩ := HasKinds_cons hK
        rw [HasKinds_nil hNil] at hF ⊢
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
        rfl
      · intro fuel ts rem hK _ hF
        obtain ⟨sp, rest, rfl, hNil⟩ := HasKinds_cons hK
        rw [HasKinds_nil hNil] at hF ⊢
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by_fuel⟩
        rfl
  | .var x => by
      refine ⟨⟨.ident x, [], rfl, rfl⟩, by simp [toksLvlExpr, ppSLvlItemsAux], ?_, ?_⟩
      · intro fuel ts rem hK hF
        obtain ⟨sp, rest, rfl, hNil⟩ := HasKinds_cons hK
        rw [HasKinds_nil hNil] at hF ⊢
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
        rfl
      · intro fuel ts rem hK hRem hF
        obtain ⟨sp, rest, rfl, hNil⟩ := HasKinds_cons hK
        rw [HasKinds_nil hNil] at hF ⊢
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by_fuel⟩
        simp only [List.singleton_append, parseLvlAll]
        split
        · contradiction
        · cases rem with
          | nil => rfl
          | cons tNext r' =>
              dsimp only [NonLvlAtomCont] at hRem
              simp [hRem]
        · rfl
  | .succ l => by
      obtain ⟨⟨kL, ksL, hHeadL, _⟩, _, ihAtom, _⟩ := parseLvlAll_ppSLvlItemsAux l
      have hAtomEq : toksLvlAtom (.succ l) = [.lparen, .kwSucc] ++ toksLvlAtom l ++ [.rparen] := by
        simp [toksLvlAtom, ppSLvlItemsAux, ppSLvlItemsAux_cons]
      have hExprEq : toksLvlExpr (.succ l) = .kwSucc :: toksLvlAtom l := rfl
      refine ⟨⟨.lparen, _, hAtomEq, rfl⟩, by rw [hExprEq]; simp, ?_, ?_⟩
      · intro fuel ts rem hK hF
        rw [hAtomEq] at hK
        simp only [List.cons_append, List.nil_append] at hK
        obtain ⟨spLp, s1, rfl, h1⟩ := HasKinds_cons hK
        obtain ⟨spKw, s2, rfl, h2⟩ := HasKinds_cons h1
        obtain ⟨tsL, s3, rfl, hKL, h3⟩ := HasKinds_append h2
        obtain ⟨spRp, s4, rfl, hNil⟩ := HasKinds_cons h3
        rw [HasKinds_nil hNil] at hF ⊢
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by_fuel⟩
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        rw [parseLvlAll_atom_lparen]
        dsimp only [parseLvlAll, Bind.bind, Except.bind]
        rw [ihAtom f hKL (by_fuel)]
        dsimp only [expectTok, Bind.bind, Except.bind]
        simp only [↓reduceIte]
      · intro fuel ts rem hK _ hF
        rw [hExprEq] at hK
        obtain ⟨spKw, tsL, rfl, hKL⟩ := HasKinds_cons hK
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
        simp only [List.cons_append, parseLvlAll, Bind.bind, Except.bind]
        rw [ihAtom f hKL (by_fuel)]
  | .lmax a b => by
      obtain ⟨⟨kA, ksA, hHeadA, hStartA⟩, _, ihAtomA, _⟩ := parseLvlAll_ppSLvlItemsAux a
      obtain ⟨_, _, ihAtomB, _⟩ := parseLvlAll_ppSLvlItemsAux b
      have hAtomEq : toksLvlAtom (.lmax a b) =
          [.lparen, .ident ['m', 'a', 'x']] ++ toksLvlAtom a ++ toksLvlAtom b ++ [.rparen] := by
        simp [toksLvlAtom, ppSLvlItemsAux, ppSLvlItemsAux_cons, List.append_assoc]
      have hExprEq : toksLvlExpr (.lmax a b) =
          .ident ['m', 'a', 'x'] :: (toksLvlAtom a ++ toksLvlAtom b) := by
        simp [toksLvlExpr, ppSLvlItemsAux, ppSLvlItemsAux_cons]
      have hStepMax : ∀ (f : Nat) (spMax : Span) (tsA tsB r : List Tok),
          HasKinds tsA (toksLvlAtom a) → HasKinds tsB (toksLvlAtom b) →
          2 * tsA.length ≤ f → 2 * tsB.length ≤ f →
          (parseLvlAll (f + 1)).expr ({ kind := .ident ['m', 'a', 'x'], span := spMax } :: (tsA ++ (tsB ++ r))) =
            .ok (.lmax a b, r) := by
        intro f spMax tsA tsB r hKA hKB hFA hFB
        have hKA' := hKA
        rw [hHeadA] at hKA'
        obtain ⟨spA0, tsA', rfl, _⟩ := HasKinds_cons hKA'
        simp only [List.cons_append, parseLvlAll, hStartA, ↓reduceIte, Bind.bind, Except.bind]
        rw [← List.cons_append, ihAtomA f hKA hFA]
        dsimp only [Bind.bind, Except.bind]
        rw [ihAtomB f hKB hFB]
      refine ⟨⟨.lparen, _, hAtomEq, rfl⟩, by rw [hExprEq]; simp, ?_, ?_⟩
      · intro fuel ts rem hK hF
        rw [hAtomEq] at hK
        simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
        obtain ⟨spLp, s1, rfl, h1⟩ := HasKinds_cons hK
        obtain ⟨spMax, s2, rfl, h2⟩ := HasKinds_cons h1
        obtain ⟨tsA, s3, rfl, hKA, h3⟩ := HasKinds_append h2
        obtain ⟨tsB, s4, rfl, hKB, h4⟩ := HasKinds_append h3
        obtain ⟨spRp, s5, rfl, hNil⟩ := HasKinds_cons h4
        rw [HasKinds_nil hNil] at hF ⊢
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by_fuel⟩
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        rw [parseLvlAll_atom_lparen]
        dsimp only [Bind.bind, Except.bind]
        rw [hStepMax f spMax tsA tsB ({ kind := .rparen, span := spRp } :: rem) hKA hKB (by_fuel) (by_fuel)]
        dsimp only [expectTok, Bind.bind, Except.bind]
        simp only [↓reduceIte]
      · intro fuel ts rem hK _ hF
        rw [hExprEq] at hK
        obtain ⟨spMax, s1, rfl, h1⟩ := HasKinds_cons hK
        obtain ⟨tsA, tsB, rfl, hKA, hKB⟩ := HasKinds_append h1
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
        simp only [List.cons_append, List.append_assoc]
        exact hStepMax f spMax tsA tsB rem hKA hKB (by_fuel) (by_fuel)

theorem parseLvlListRest_ppSLvlListRestItemsAux :
    ∀ (ls : List SLvl) (lvlFuel fuel : Nat) {ts rem : List Tok},
      HasKinds ts (toksOfItems (ppSLvlListRestItemsAux ls [])) →
      2 * ts.length ≤ lvlFuel →
      ls.length + 1 ≤ fuel →
      (∃ k ks, toksOfItems (ppSLvlListRestItemsAux ls []) = k :: ks ∧ isLvlAtomStart k = false) ∧
      parseLvlListRest lvlFuel fuel (ts ++ rem) = .ok (ls, rem)
  | [], _, fuel, ts, rem, hK, _, hF => by
      obtain ⟨spRb, s1, rfl, hNil⟩ := HasKinds_cons hK
      rw [HasKinds_nil hNil]
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
      exact ⟨⟨.rbrace, [], rfl, rfl⟩, rfl⟩
  | l :: ls, lvlFuel, fuel, ts, rem, hK, hLF, hF => by
      have hEq : toksOfItems (ppSLvlListRestItemsAux (l :: ls) []) =
          .comma :: (toksLvlExpr l ++ toksOfItems (ppSLvlListRestItemsAux ls [])) := by
        dsimp only [ppSLvlListRestItemsAux]
        rw [ppSLvlItemsAux_append l false _, toksOfItems_tok, toksOfItems_sp, toksOfItems_append]
      refine ⟨⟨.comma, _, hEq, rfl⟩, ?_⟩
      rw [hEq] at hK
      obtain ⟨spC, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨tsL, tsRest, rfl, hKL, hKRest⟩ := HasKinds_append h1
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
      obtain ⟨⟨kR, ksR, hHeadR, hNotStart⟩, ihRest⟩ :=
        parseLvlListRest_ppSLvlListRestItemsAux ls lvlFuel f (rem := rem) hKRest (by_fuel) (by_fuel)
      have hNonLvl : NonLvlAtomCont (tsRest ++ rem) := by
        have hKR' := hKRest; rw [hHeadR] at hKR'
        obtain ⟨_, _, rfl, _⟩ := HasKinds_cons hKR'
        exact hNotStart
      have hLOk := (parseLvlAll_ppSLvlItemsAux l).2.2.2 lvlFuel hKL hNonLvl (by_fuel)
      simp only [List.cons_append, List.append_assoc, parseLvlListRest, Bind.bind, Except.bind]
      rw [hLOk]
      dsimp only [Bind.bind, Except.bind]
      rw [ihRest]

theorem parseOptLvlInst_ppSLvlInstItemsAux (ls : List SLvl) (fuel : Nat) {ts rem : List Tok}
    (hK : HasKinds ts (toksOfItems (ppSLvlInstItemsAux ls [])))
    (hRem : ls = [] → match rem with | [] => True | t :: _ => t.kind ≠ .dotLBrace)
    (hF : 2 * ts.length ≤ fuel) :
    parseOptLvlInst fuel (ts ++ rem) = .ok (ls, rem) := by
  cases ls with
  | nil =>
      rw [HasKinds_nil hK, List.nil_append]
      have hR := hRem rfl
      cases rem with
      | nil => rfl
      | cons t rest => simp [parseOptLvlInst, hR]
  | cons l rest =>
      have hEq : toksOfItems (ppSLvlInstItemsAux (l :: rest) []) =
          .dotLBrace :: (toksLvlExpr l ++ toksOfItems (ppSLvlListRestItemsAux rest [])) := by
        dsimp only [ppSLvlInstItemsAux]
        rw [ppSLvlItemsAux_append l false _, toksOfItems_tok, toksOfItems_append]
      rw [hEq] at hK
      obtain ⟨spDLB, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨tsL, tsRest, rfl, hKL, hKRest⟩ := HasKinds_append h1
      have hRestLen : rest.length + 1 ≤ tsRest.length := by
        rw [HasKinds_length hKRest]
        have hGen : ∀ xs, xs.length + 1 ≤ (toksOfItems (ppSLvlListRestItemsAux xs [])).length := by
          intro xs; induction xs with
          | nil => decide
          | cons r rs ih =>
              have hREq : toksOfItems (ppSLvlListRestItemsAux (r :: rs) []) =
                  .comma :: (toksLvlExpr r ++ toksOfItems (ppSLvlListRestItemsAux rs [])) := by
                dsimp only [ppSLvlListRestItemsAux]
                rw [ppSLvlItemsAux_append r false _, toksOfItems_tok, toksOfItems_sp, toksOfItems_append]
              rw [hREq]
              simp only [List.length_cons, List.length_append]
              have := (parseLvlAll_ppSLvlItemsAux r).2.1
              omega
        exact hGen rest
      obtain ⟨⟨kR, ksR, hHeadR, hNotStart⟩, hRestOk⟩ :=
        parseLvlListRest_ppSLvlListRestItemsAux rest fuel fuel (rem := rem)
          hKRest (by_fuel) (by_fuel)
      have hNonLvl : NonLvlAtomCont (tsRest ++ rem) := by
        have hKR' := hKRest; rw [hHeadR] at hKR'
        obtain ⟨_, _, rfl, _⟩ := HasKinds_cons hKR'
        exact hNotStart
      have hLOk := (parseLvlAll_ppSLvlItemsAux l).2.2.2 fuel hKL hNonLvl (by_fuel)
      simp only [List.cons_append, List.append_assoc, parseOptLvlInst, ↓reduceIte, Bind.bind, Except.bind]
      rw [hLOk]
      dsimp only [Bind.bind, Except.bind]
      rw [hRestOk]

theorem parseLvlParamsRest_ppSLvlParamsRestItemsAux :
    ∀ (ps : List Name) (fuel : Nat) {ts rem : List Tok},
      HasKinds ts (toksOfItems (ppSLvlParamsRestItemsAux ps [])) →
      ps.length + 1 ≤ fuel →
      parseLvlParamsRest fuel (ts ++ rem) = .ok (ps, rem)
  | [], fuel, ts, rem, hK, hF => by
      obtain ⟨spRb, s1, rfl, hNil⟩ := HasKinds_cons hK
      rw [HasKinds_nil hNil]
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
      rfl
  | p :: ps, fuel, ts, rem, hK, hF => by
      simp only [ppSLvlParamsRestItemsAux, toksOfItems_tok, toksOfItems_sp] at hK
      obtain ⟨spC, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨spP, tsRest, rfl, hRest⟩ := HasKinds_cons h1
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
      have ih := parseLvlParamsRest_ppSLvlParamsRestItemsAux ps f (rem := rem) hRest (by_fuel)
      simp only [List.cons_append, parseLvlParamsRest, expectIdent, Bind.bind, Except.bind]
      rw [ih]

theorem parseOptLvlParams_ppSLvlParamsItemsAux (ps : List Name) (fuel : Nat) {ts rem : List Tok}
    (hK : HasKinds ts (toksOfItems (ppSLvlParamsItemsAux ps [])))
    (hRem : match rem with | [] => True | t :: _ => t.kind ≠ .dotLBrace)
    (hF : ts.length ≤ fuel) :
    parseOptLvlParams fuel (ts ++ rem) = .ok (ps, rem) := by
  cases ps with
  | nil =>
      rw [HasKinds_nil hK, List.nil_append]
      cases rem with
      | nil => rfl
      | cons t rest => simp [parseOptLvlParams, hRem]
  | cons p rest =>
      simp only [ppSLvlParamsItemsAux, toksOfItems_tok] at hK
      obtain ⟨spDLB, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨spP, tsRest, rfl, hRest⟩ := HasKinds_cons h1
      have hRestLen : rest.length + 1 ≤ tsRest.length := by
        rw [HasKinds_length hRest]
        have hGen : ∀ xs, xs.length + 1 ≤ (toksOfItems (ppSLvlParamsRestItemsAux xs [])).length := by
          intro xs; induction xs with
          | nil => decide
          | cons _ rs ih =>
              simp only [ppSLvlParamsRestItemsAux, toksOfItems_tok, toksOfItems_sp, List.length_cons]
              omega
        exact hGen rest
      have hRestOk := parseLvlParamsRest_ppSLvlParamsRestItemsAux rest fuel (rem := rem) hRest (by_fuel)
      simp only [List.cons_append, parseOptLvlParams, ↓reduceIte, expectIdent, Bind.bind, Except.bind]
      rw [hRestOk]

private theorem parseCofAll_cofAtom_lparen (f : Nat) (sp : Span) (rest : List Tok) :
    (parseCofAll (f + 1)).cofAtom ({ kind := .lparen, span := sp } :: rest) = (do
      let (a, ts1) ← (parseCofAll f).cof rest
      let (_, rem) ← expectTok .rparen ts1
      .ok (a, rem)) := rfl

private theorem parseCofAll_cof_forall (f : Nat) (sp : Span) (rest : List Tok) :
    (parseCofAll (f + 1)).cof ({ kind := .kwForall, span := sp } :: rest) = (do
      let (_, i, ts1) ← expectIdent rest
      let (_, ts2) ← expectTok .dot ts1
      let (a, rem) ← (parseCofAll f).cof ts2
      .ok (.all i a, rem)) := rfl

private theorem parseCofAll_cof_ne_forall (f : Nat) {k : TokKind} (sp : Span) (rest : List Tok)
    (hNe : k ≠ .kwForall) :
    (parseCofAll (f + 1)).cof ({ kind := k, span := sp } :: rest) =
      (parseCofAll f).cofOr ({ kind := k, span := sp } :: rest) := by
  cases k <;> first | contradiction | rfl

private theorem parseCofAll_cofOr_succ (f : Nat) (ts : List Tok) :
    (parseCofAll (f + 1)).cofOr ts = (do
      let (a, ts1) ← (parseCofAll f).cofAnd ts
      match ts1 with
      | [] => .ok (a, [])
      | t :: rest =>
          if t.kind = .orOp then do
            let (b, rem) ← (parseCofAll f).cofOr rest
            .ok (.or a b, rem)
          else .ok (a, t :: rest)) := rfl

private theorem parseCofAll_cofAnd_succ (f : Nat) (ts : List Tok) :
    (parseCofAll (f + 1)).cofAnd ts = (do
      let (a, ts1) ← (parseCofAll f).cofAtom ts
      match ts1 with
      | [] => .ok (a, [])
      | t :: rest =>
          if t.kind = .andOp then do
            let (b, rem) ← (parseCofAll f).cofAnd rest
            .ok (.and a b, rem)
          else .ok (a, t :: rest)) := rfl

theorem parseCofAtom_ppSCofItemsAux :
    ∀ (φ : SCof),
      (∃ k ks, toksCof φ = k :: ks ∧ k ≠ .kwForall) ∧
      3 ≤ (toksCof φ).length ∧
      (∀ (fuel : Nat) {ts rem : List Tok},
        HasKinds ts (toksCof φ) → 3 * ts.length ≤ fuel →
        (parseCofAll fuel).cofAtom (ts ++ rem) = .ok (φ, rem))
  | .eq r s => by
      have hNe : ppSDimItem r ≠ .kwForall := by cases r <;> nofun
      refine ⟨⟨ppSDimItem r, [TokKind.eqSign, ppSDimItem s], rfl, hNe⟩,
              by simp [toksCof, ppSCofItemsAux], ?_⟩
      intro fuel ts rem hK hF
      obtain ⟨spR, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨spEq, s2, rfl, h2⟩ := HasKinds_cons h1
      obtain ⟨spS, s3, rfl, hNil⟩ := HasKinds_cons h2
      rw [HasKinds_nil hNil] at hF ⊢
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
      cases r <;> cases s <;> rfl
  | .all i a => by
      obtain ⟨⟨kA, ksA, hHeadA, hNeForallA⟩, _, ihA⟩ := parseCofAtom_ppSCofItemsAux a
      have hEq : toksCof (.all i a) = [.lparen, .kwForall, .ident i, .dot] ++ toksCof a ++ [.rparen] := by
        simp [toksCof, ppSCofItemsAux, ppSCofItemsAux_cons]
      refine ⟨⟨.lparen, _, hEq, nofun⟩, by rw [hEq]; simp, ?_⟩
      intro fuel ts rem hK hF
      rw [hEq] at hK
      simp only [List.cons_append, List.nil_append] at hK
      obtain ⟨spLp, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨spKw, s2, rfl, h2⟩ := HasKinds_cons h1
      obtain ⟨spI, s3, rfl, h3⟩ := HasKinds_cons h2
      obtain ⟨spDot, s4, rfl, h4⟩ := HasKinds_cons h3
      obtain ⟨tsA, s5, rfl, hKA, h5⟩ := HasKinds_append h4
      obtain ⟨spRp, s6, rfl, hNil⟩ := HasKinds_cons h5
      rw [HasKinds_nil hNil] at hF ⊢
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 5 := ⟨fuel - 5, by_fuel⟩
      have hKA' := hKA; rw [hHeadA] at hKA'
      obtain ⟨spA0, tsA', rfl, _⟩ := HasKinds_cons hKA'
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [parseCofAll_cofAtom_lparen]
      dsimp only [Bind.bind, Except.bind]
      rw [parseCofAll_cof_forall]
      dsimp only [expectIdent, expectTok, Bind.bind, Except.bind]
      simp only [↓reduceIte]
      rw [parseCofAll_cof_ne_forall _ _ _ hNeForallA, parseCofAll_cofOr_succ, parseCofAll_cofAnd_succ]
      dsimp only [Bind.bind, Except.bind]
      rw [← List.cons_append, ihA f hKA (by_fuel)]
      dsimp only [expectTok, Bind.bind, Except.bind]
      have hRpNeAnd : (TokKind.rparen = TokKind.andOp) = False := by decide
      have hRpNeOr : (TokKind.rparen = TokKind.orOp) = False := by decide
      simp only [hRpNeAnd, hRpNeOr, ↓reduceIte]
  | .or a b => by
      obtain ⟨⟨kA, ksA, hHeadA, hNeForallA⟩, _, ihA⟩ := parseCofAtom_ppSCofItemsAux a
      obtain ⟨_, _, ihB⟩ := parseCofAtom_ppSCofItemsAux b
      have hEq : toksCof (.or a b) = [.lparen] ++ toksCof a ++ [.orOp] ++ toksCof b ++ [.rparen] := by
        simp [toksCof, ppSCofItemsAux, ppSCofItemsAux_cons, List.append_assoc]
      refine ⟨⟨.lparen, _, hEq, nofun⟩, by rw [hEq]; simp; omega, ?_⟩
      intro fuel ts rem hK hF
      rw [hEq] at hK
      simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
      obtain ⟨spLp, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨tsA, s2, rfl, hKA, h2⟩ := HasKinds_append h1
      obtain ⟨spOr, s3, rfl, h3⟩ := HasKinds_cons h2
      obtain ⟨tsB, s4, rfl, hKB, h4⟩ := HasKinds_append h3
      obtain ⟨spRp, s5, rfl, hNil⟩ := HasKinds_cons h4
      rw [HasKinds_nil hNil] at hF ⊢
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 5 := ⟨fuel - 5, by_fuel⟩
      have hKA' := hKA; rw [hHeadA] at hKA'
      obtain ⟨spA0, tsA', rfl, _⟩ := HasKinds_cons hKA'
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [parseCofAll_cofAtom_lparen]
      dsimp only [Bind.bind, Except.bind]
      rw [parseCofAll_cof_ne_forall _ _ _ hNeForallA, parseCofAll_cofOr_succ, parseCofAll_cofAnd_succ]
      dsimp only [Bind.bind, Except.bind]
      rw [← List.cons_append, ihA (f + 1) hKA (by_fuel)]
      dsimp only [Bind.bind, Except.bind]
      have hOrNeAnd : (TokKind.orOp = TokKind.andOp) = False := by decide
      simp only [hOrNeAnd, ↓reduceIte]
      rw [parseCofAll_cofOr_succ, parseCofAll_cofAnd_succ]
      dsimp only [Bind.bind, Except.bind]
      rw [ihB f hKB (by_fuel)]
      dsimp only [expectTok, Bind.bind, Except.bind]
      have hRpNeAnd : (TokKind.rparen = TokKind.andOp) = False := by decide
      have hRpNeOr : (TokKind.rparen = TokKind.orOp) = False := by decide
      simp only [hRpNeAnd, hRpNeOr, ↓reduceIte]
  | .and a b => by
      obtain ⟨⟨kA, ksA, hHeadA, hNeForallA⟩, _, ihA⟩ := parseCofAtom_ppSCofItemsAux a
      obtain ⟨_, _, ihB⟩ := parseCofAtom_ppSCofItemsAux b
      have hEq : toksCof (.and a b) = [.lparen] ++ toksCof a ++ [.andOp] ++ toksCof b ++ [.rparen] := by
        simp [toksCof, ppSCofItemsAux, ppSCofItemsAux_cons, List.append_assoc]
      refine ⟨⟨.lparen, _, hEq, nofun⟩, by rw [hEq]; simp; omega, ?_⟩
      intro fuel ts rem hK hF
      rw [hEq] at hK
      simp only [List.cons_append, List.nil_append, List.append_assoc] at hK
      obtain ⟨spLp, s1, rfl, h1⟩ := HasKinds_cons hK
      obtain ⟨tsA, s2, rfl, hKA, h2⟩ := HasKinds_append h1
      obtain ⟨spAnd, s3, rfl, h3⟩ := HasKinds_cons h2
      obtain ⟨tsB, s4, rfl, hKB, h4⟩ := HasKinds_append h3
      obtain ⟨spRp, s5, rfl, hNil⟩ := HasKinds_cons h4
      rw [HasKinds_nil hNil] at hF ⊢
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 5 := ⟨fuel - 5, by_fuel⟩
      have hKA' := hKA; rw [hHeadA] at hKA'
      obtain ⟨spA0, tsA', rfl, _⟩ := HasKinds_cons hKA'
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [parseCofAll_cofAtom_lparen]
      dsimp only [Bind.bind, Except.bind]
      rw [parseCofAll_cof_ne_forall _ _ _ hNeForallA, parseCofAll_cofOr_succ, parseCofAll_cofAnd_succ]
      dsimp only [Bind.bind, Except.bind]
      rw [← List.cons_append, ihA (f + 1) hKA (by_fuel)]
      dsimp only [Bind.bind, Except.bind]
      simp only [↓reduceIte]
      rw [parseCofAll_cofAnd_succ]
      dsimp only [Bind.bind, Except.bind]
      rw [ihB f hKB (by_fuel)]
      dsimp only [expectTok, Bind.bind, Except.bind]
      have hRpNeAnd : (TokKind.rparen = TokKind.andOp) = False := by decide
      have hRpNeOr : (TokKind.rparen = TokKind.orOp) = False := by decide
      simp only [hRpNeAnd, hRpNeOr, ↓reduceIte]

theorem parseCof_ppSCofItemsAux (φ : SCof) (fuel : Nat) {ts rem : List Tok}
    (hK : HasKinds ts (toksCof φ))
    (hRem : NonCofCont rem)
    (hF : 4 * ts.length ≤ fuel) :
    (parseCofAll fuel).cof (ts ++ rem) = .ok (φ, rem) := by
  obtain ⟨⟨k0, ks0, hHead, hNeForall⟩, hLen3, hAtom⟩ := parseCofAtom_ppSCofItemsAux φ
  have hTsLen := HasKinds_length hK
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by_fuel⟩
  have hK' := hK; rw [hHead] at hK'
  obtain ⟨sp0, ts', rfl, _⟩ := HasKinds_cons hK'
  simp only [List.cons_append]
  rw [parseCofAll_cof_ne_forall _ _ _ hNeForall, parseCofAll_cofOr_succ, parseCofAll_cofAnd_succ]
  dsimp only [Bind.bind, Except.bind]
  rw [← List.cons_append, hAtom f hK (by_fuel)]
  cases rem with
  | nil => rfl
  | cons t r' =>
      obtain ⟨hNeOr, hNeAnd⟩ := hRem
      dsimp only [Bind.bind, Except.bind]
      simp only [hNeAnd, hNeOr, ↓reduceIte]

/-! ## 4. Surface Expressions (`SExprParses` & Shape Combinators) -/

def AtomParses (e : SExpr) : Prop :=
  (∃ k ks, toksAtom e = k :: ks ∧ isAtomStart k = true) ∧
  (∀ (fuel : Nat) {ts rem : List Tok},
    HasKinds ts (toksAtom e) →
    NonDotBraceCont rem →
    4 * ts.length ≤ fuel + 2 →
    (parseAll fuel).atom (ts ++ rem) = .ok (e, rem))

def ExprParses (e : SExpr) : Prop :=
  1 ≤ (toksExpr e).length ∧
  (∀ (fuel : Nat) {ts rem : List Tok},
    HasKinds ts (toksExpr e) →
    NonExprCont rem →
    4 * ts.length ≤ fuel →
    (parseAll fuel).expr (ts ++ rem) = .ok (e, rem))

def SExprParses (e : SExpr) : Prop :=
  AtomParses e ∧ ExprParses e

theorem AtomParses.len_pos {e : SExpr} (h : AtomParses e) : 1 ≤ (toksAtom e).length := by
  obtain ⟨⟨k, ks, hEq, _⟩, _⟩ := h
  rw [hEq]; simp

theorem AtomParses.nonDotBrace {e : SExpr} (h : AtomParses e) {ts rem : List Tok}
    (hK : HasKinds ts (toksAtom e)) : NonDotBraceCont (ts ++ rem) := by
  obtain ⟨⟨k, ks, hEq, hAt⟩, _⟩ := h
  rw [hEq] at hK
  obtain ⟨_, _, rfl, _⟩ := HasKinds_cons hK
  exact nonDotBraceCont_of_atomStart hAt

theorem parseAll_expr_succ (f : Nat) (ts : List Tok) :
    (parseAll (f + 1)).expr ts =
      parseExprStep (parseAll f) (parseCofAll (f + 1)).cof (parseLvlAll (f + 1)).atom ts := rfl

theorem parseAll_atom_succ (f : Nat) (ts : List Tok) :
    (parseAll (f + 1)).atom ts = parseAtomStep (parseAll f) (f + 1) ts := rfl

theorem parseAll_app_succ (f : Nat) (ts : List Tok) :
    (parseAll (f + 1)).app ts = (do
      let (head, ts1) ← (parseAll f).atom ts
      (parseAll f).appRest head ts1) := rfl

theorem parseExprStep_of_atomStart {fns : ParseFns}
    {cof : List Tok → Except FrontErr (SCof × List Tok)}
    {lvlAtom : List Tok → Except FrontErr (SLvl × List Tok)}
    {t : Tok} {rest : List Tok} (hAt : isAtomStart t.kind = true) :
    parseExprStep fns cof lvlAtom (t :: rest) = fns.app (t :: rest) := by
  obtain ⟨k, sp⟩ := t
  dsimp only at hAt
  cases k <;> first | contradiction | rfl

theorem parseAppRest_stop (fuel : Nat) {e : SExpr} {rem : List Tok}
    (hF : 1 ≤ fuel) (hRem : NonExprCont rem) :
    (parseAll fuel).appRest e rem = .ok (e, rem) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  cases rem with
  | nil => rfl
  | cons t rest =>
      obtain ⟨hNeAt, hNotStart, _, _⟩ := hRem
      simp [parseAll, hNeAt, hNotStart]

theorem sexprParses_of_bare {e : SExpr} (hBare : isBareV1Atom e = true) (hAt : AtomParses e) :
    SExprParses e := by
  have hEqToks : toksExpr e = toksAtom e := by
    simp only [toksExpr, toksAtom, ppSExprItemsAux_false_of_bare hBare]
  refine ⟨hAt, ?_, ?_⟩
  · rw [hEqToks]; exact hAt.len_pos
  · intro fuel ts rem hK hRem hF
    rw [hEqToks] at hK
    obtain ⟨⟨k, ks, hHead, hStart⟩, fnAt⟩ := hAt
    have hK' := hK; rw [hHead] at hK'
    obtain ⟨sp0, ts', rfl, _⟩ := HasKinds_cons hK'
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by_fuel⟩
    simp only [List.cons_append]
    rw [parseAll_expr_succ, parseExprStep_of_atomStart hStart, parseAll_app_succ]
    dsimp only [Bind.bind, Except.bind]
    rw [← List.cons_append, fnAt (f + 1) hK hRem.toNonDotBraceCont (by_fuel)]
    dsimp only [Bind.bind, Except.bind]
    exact parseAppRest_stop (f + 1) (by_fuel) hRem

theorem sexprParses_of_nonbare {e : SExpr} (hNB : isBareV1Atom e = false) (hEx : ExprParses e) :
    SExprParses e := by
  have hEqToks : toksAtom e = [.lparen] ++ toksExpr e ++ [.rparen] := by
    simp only [toksAtom, toksExpr, ppSExprItemsAux_true_of_nonbare hNB,
               toksOfItems_append, List.append_assoc]
    rfl
  refine ⟨⟨⟨.lparen, _, hEqToks, rfl⟩, ?_⟩, hEx⟩
  intro fuel ts rem hK _ hF
  rw [hEqToks] at hK
  simp only [List.cons_append, List.nil_append] at hK
  obtain ⟨spLp, s1, rfl, h1⟩ := HasKinds_cons hK
  obtain ⟨tsInner, s2, rfl, hKInner, h2⟩ := HasKinds_append h1
  obtain ⟨spRp, s3, rfl, hNil⟩ := HasKinds_cons h2
  rw [HasKinds_nil hNil] at hF ⊢
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by_fuel⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [parseAll_atom_succ]
  dsimp only [parseAtomStep, Bind.bind, Except.bind]
  rw [hEx.2 f hKInner (nonExprCont_rparen spRp rem) (by_fuel)]

end Feijoa.Frontend.V2

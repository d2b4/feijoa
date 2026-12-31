import Feijoa.Frontend.Resolve.Elab.Defs
import Feijoa.Frontend.Resolve.Table

/-!
# The symbols a declaration names

The elaborator looks at the global symbol table only through `resolveGlobal` and
`resolveQualGlobal`, and both keep only entries with the name they are asked for. So a declaration can
be resolved against the entries of the names that it uses, which `Tables` finds without reading the
whole table (`elabDecl_namedSyms`).
-/

namespace Feijoa.Frontend

open Feijoa.Syntax Feijoa.Frontend.Surface

/-! ## The names in an expression -/

/-- Put `x` in front, unless it is there. -/
def addName (x : Name) (ns : List Name) : List Name :=
  if ns.any (nameEq x) then ns else x :: ns

/-- The global names in an expression, in front of `ns`, each once. -/
def globalNames : ETm → List Name → List Name
  | .leaf (.gvar _ x _), ns => addName x ns
  | .unOp _ a, ns | .idIn _ a, ns | .plam _ a, ns | .papp a _, ns => globalNames a ns
  | .binOp _ a b, ns | .squash a b _, ns | .pi _ _ a b, ns | .sigma _ a b, ns | .cPi _ a b, ns
  | .cSigma _ a b, ns | .quot a _ _ b, ns | .cQuot a _ _ b, ns | .lam _ a b, ns | .split _ a _ b, ns
  | .coe _ a _ _ b, ns | .coeTrunc _ a _ _ b, ns | .emptyRec _ a b, ns => globalNames b (globalNames a ns)
  | .pathP _ a b c, ns | .cPathP _ a b c, ns | .id a b c, ns | .cId a b c, ns | .quotEq a b c _, ns
  | .glueP a b c _, ns | .glue _ a b c, ns | .cGlue _ a b c, ns | .unglue _ a b c, ns
  | .com _ a _ _ _ _ b c, ns | .fhcom a _ _ _ _ b c, ns | .coeQuot _ a _ _ b _ _ c, ns
  | .hcom a _ _ _ _ b c, ns => globalNames c (globalNames b (globalNames a ns))
  | .quotTrunc a b c e _ _, ns | .coeId _ a b c _ _ e, ns | .boolRec _ a b c e, ns
  | .natRec _ a b _ _ c e, ns | .sumRec _ a _ b _ c e, ns | .listRec _ a b _ _ _ c e, ns
  | .s1Rec _ a b _ c e, ns | .truncRec _ a _ b c e, ns =>
      globalNames e (globalNames c (globalNames b (globalNames a ns)))
  | .pushout a b c e f, ns | .cPushout a b c e f, ns | .glueTm _ a b c e f, ns
  | .idRec _ _ a b c e f, ns | .quotRec _ a _ b c e f, ns | .pushoutRec _ a _ b _ c _ _ e f, ns =>
      globalNames f (globalNames e (globalNames c (globalNames b (globalNames a ns))))
  | .coePushout _ a b c e f _ _ g, ns =>
      globalNames g (globalNames f (globalNames e (globalNames c (globalNames b (globalNames a ns)))))
  | .leaf _, ns | .lvar _, ns | .loop _, ns | .emeta .., ns => ns

/-- The global names in a declaration, each once. -/
def declNames (sd : CoreDecl) : List Name :=
  match sd.body with
  | some b => globalNames b (globalNames sd.ty [])
  | none => globalNames sd.ty []

/-- The entries whose name can be one of the names in `sd`. -/
def namedSyms {syms : List SymEntry} {ledger : List (DeclId × List DeclId)} (t : Tables syms ledger)
    (sd : CoreDecl) : List SymEntry :=
  (declNames sd).flatMap fun x => (t.named x).filter fun e => nameEq e.name x

/-! ## Nothing else is looked up -/

private theorem mem_addName {x y : Name} {ns : List Name} : x ∈ addName y ns ↔ x = y ∨ x ∈ ns := by
  unfold addName
  split
  · rename_i h
    obtain ⟨z, hz, hyz⟩ := List.any_eq_true.mp h
    have : y = z := nameEq_true_iff.mp hyz
    exact ⟨.inr, fun h => h.elim (fun h => h ▸ this ▸ hz) id⟩
  · exact List.mem_cons

/-- `x` is a global name in `t`. -/
private def Uses (x : Name) (t : ETm) : Prop := x ∈ globalNames t []

private theorem mem_globalNames (x : Name) (t : ETm) :
    ∀ ns : List Name, x ∈ globalNames t ns ↔ Uses x t ∨ x ∈ ns := by
  induction t using ETm.rec (motive_2 := fun _ => True) with
  | nil | cons => trivial
  | leaf k =>
      intro ns
      show _ ↔ x ∈ globalNames _ [] ∨ _
      cases k <;> simp [globalNames, mem_addName]
  | _ =>
      intro ns
      show _ ↔ x ∈ globalNames _ [] ∨ _
      simp only [globalNames, *, or_assoc, List.not_mem_nil, false_or]

private theorem addName_nodup {x : Name} {ns : List Name} (h : ns.Nodup) : (addName x ns).Nodup := by
  unfold addName
  split
  · exact h
  · rename_i hx
    refine List.nodup_cons.mpr ⟨fun hm => hx ?_, h⟩
    exact List.any_eq_true.mpr ⟨x, hm, nameEq_true_iff.mpr rfl⟩

private theorem globalNames_nodup (t : ETm) :
    ∀ ns : List Name, ns.Nodup → (globalNames t ns).Nodup := by
  induction t using ETm.rec (motive_2 := fun _ => True) with
  | nil | cons => trivial
  | leaf k => intro ns h; cases k <;> first | exact addName_nodup h | exact h
  | _ => intro ns h; first | exact h | (repeat' first | exact h | apply_assumption)

/-- The two tables have the same entries with each of the names `ns`. -/
private def Agree (syms syms' : List SymEntry) (ns : List Name) : Prop :=
  ∀ x ∈ ns, ∀ p : SymEntry → Bool, (∀ e, p e = true → e.name = x) → syms.filter p = syms'.filter p

private theorem agree_nil {syms syms' : List SymEntry} : Agree syms syms' [] := nofun

/-- The two tables have the same entries with each name in `t`. -/
private def AgreeOn (syms syms' : List SymEntry) (t : ETm) : Prop := Agree syms syms' (globalNames t [])

private theorem agree_globalNames {syms syms' : List SymEntry} (t : ETm) (ns : List Name) :
    Agree syms syms' (globalNames t ns) ↔ AgreeOn syms syms' t ∧ Agree syms syms' ns := by
  simp only [AgreeOn, Agree, mem_globalNames, List.not_mem_nil, or_false, or_imp, forall_and]

private theorem elabTyTm_agree {syms syms' : List SymEntry} (curMod : ModName)
    (impMods : List ModName) (lctx : List Name) (sp : Span) (se : ETm) :
    AgreeOn syms syms' se → ∀ (d n : Nat),
      elabTy syms curMod impMods lctx sp d n se = elabTy syms' curMod impMods lctx sp d n se ∧
        elabTm syms curMod impMods lctx sp d n se = elabTm syms' curMod impMods lctx sp d n se := by
  induction se using ETm.rec (motive_2 := fun _ => True) with
  | nil | cons => trivial
  | leaf k =>
      intro h d n
      cases k with
      | gvar m x ls =>
          have hx := h x (by simp [globalNames, mem_addName])
          have hG : ∀ sp, resolveGlobal syms curMod impMods sp x =
              resolveGlobal syms' curMod impMods sp x := fun sp => by
            unfold resolveGlobal
            rw [hx, hx] <;> exact fun e he => nameEq_true_iff.mp (Bool.and_eq_true_iff.mp he).1
          have hQ : ∀ sp m, resolveQualGlobal syms curMod impMods sp m x =
              resolveQualGlobal syms' curMod impMods sp m x := fun sp m => by
            unfold resolveQualGlobal
            rw [hx]; exact fun e he => nameEq_true_iff.mp (Bool.and_eq_true_iff.mp he).1
          cases m <;> constructor <;> simp only [elabTy, elabTm, hG, hQ]
      | _ => constructor <;> simp only [elabTy, elabTm]
  | unOp op | binOp op =>
      intro h d n
      replace h : Agree _ _ (globalNames _ []) := h
      simp only [globalNames, agree_globalNames, agree_nil, and_true] at h
      cases op <;> constructor <;> simp_all only [elabTy, elabTm]
  | _ =>
      intro h d n
      replace h : Agree _ _ (globalNames _ []) := h
      simp only [globalNames, agree_globalNames, agree_nil, and_true] at h
      constructor <;> simp_all only [elabTy, elabTm]

/-- Like `List.filter_eq_nil_iff`, whose proof in Lean's library uses the axiom of choice. -/
private theorem filter_nil_of_not {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, ¬ p x = true) → l.filter p = []
  | [], _ => rfl
  | x :: l, h => by
      rw [List.filter_cons_of_neg (h x (.head _)), filter_nil_of_not fun y hy => h y (.tail _ hy)]

private theorem filter_flatMap_of_nodup {α κ : Type} (key : α → κ) (f : κ → List α) (k : κ)
    (hf : ∀ k', ∀ x ∈ f k', key x = k') (p : α → Bool) (hp : ∀ x, p x = true → key x = k) :
    ∀ ks : List κ, ks.Nodup → k ∈ ks → (ks.flatMap f).filter p = (f k).filter p
  | [], _, h => nomatch h
  | k' :: ks, hn, hk => by
      have hnil : ∀ ks : List κ, k ∉ ks → (ks.flatMap f).filter p = [] := fun ks hks =>
        filter_nil_of_not fun x hx hpx => by
          obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hx
          exact hks ((hp x hpx).symm.trans (hf j x hxj) ▸ hj)
      rw [List.flatMap_cons, List.filter_append]
      obtain ⟨hk', hn⟩ := List.nodup_cons.mp hn
      cases hk with
      | head => rw [hnil ks hk', List.append_nil]
      | tail _ hk =>
          rw [filter_flatMap_of_nodup key f k hf p hp ks hn hk, filter_nil_of_not, List.nil_append]
          exact fun x hx hpx => hk' ((hp x hpx).symm.trans (hf k' x hx) ▸ hk)

private theorem filter_namedSyms {syms : List SymEntry} {ledger : List (DeclId × List DeclId)}
    (t : Tables syms ledger) (sd : CoreDecl) {x : Name} (hx : x ∈ declNames sd) (p : SymEntry → Bool)
    (hp : ∀ e, p e = true → e.name = x) : (namedSyms t sd).filter p = syms.filter p := by
  have hn : (declNames sd).Nodup := by
    unfold declNames
    split <;> simp only [globalNames_nodup, List.nodup_nil]
  rw [namedSyms, filter_flatMap_of_nodup SymEntry.name _ x _ p hp _ hn hx, List.filter_filter,
    ← t.filter_named x p hp]
  · refine List.filter_congr fun e _ => ?_
    cases hpe : p e with
    | false => rfl
    | true => rw [hp e hpe, nameEq_true_iff.mpr rfl]; rfl
  · exact fun y e he => nameEq_true_iff.mp (List.mem_filter.mp he).2

/-- **The named symbols suffice:** resolving a declaration against the entries of the names that it uses
    gives the same core declaration, or the same error, as resolving it against the whole table. -/
theorem elabDecl_namedSyms {syms : List SymEntry} {ledger : List (DeclId × List DeclId)}
    (t : Tables syms ledger) (curMod : ModName) (impMods : List ModName) (sd : CoreDecl) :
    elabDecl (namedSyms t sd) curMod impMods sd = elabDecl syms curMod impMods sd := by
  have hTy : AgreeOn (namedSyms t sd) syms sd.ty := fun x hx p hp =>
    filter_namedSyms t sd (by unfold declNames; split <;> simp_all [mem_globalNames]) p hp
  have hTm : ∀ b, sd.body = some b → AgreeOn (namedSyms t sd) syms b := fun b hb x hx p hp =>
    filter_namedSyms t sd (by unfold declNames; rw [hb]; simp_all [mem_globalNames]) p hp
  have h1 := fun d n => (elabTyTm_agree curMod impMods sd.levelParams sd.span sd.ty hTy d n).1
  unfold elabDecl
  simp only [h1]
  cases hb : sd.body with
  | none => cases sd.kind <;> rfl
  | some b =>
      have h2 := fun d n => (elabTyTm_agree curMod impMods sd.levelParams sd.span b (hTm b hb) d n).2
      cases sd.kind <;> simp only [h2]

end Feijoa.Frontend

import Feijoa.Frontend.Resolve.Elab.Defs

namespace Feijoa.Frontend

open Feijoa.Syntax Feijoa.Frontend.Surface

/-! ## 4. Independent Elaboration Relation & Verified Elaborator -/

/-- The kernel dimension that a core dimension stands for. -/
inductive ElabDim (d : Nat) : EDim → Dim d → Prop where
  | zero : ElabDim d .zero .zero
  | one : ElabDim d .one .one
  | var (i : Fin d) : ElabDim d (.var i.val) (.var i)

/-- The kernel cofibration that a core one stands for. -/
inductive ElabCof : (d : Nat) → ECof → Cof d → Prop where
  | eq {d sr ss r s} :
      ElabDim d sr r → ElabDim d ss s → ElabCof d (.eq sr ss) (.ceq r s)
  | or {d sa sb a b} :
      ElabCof d sa a → ElabCof d sb b → ElabCof d (.or sa sb) (.cor a b)
  | and {d sa sb a b} :
      ElabCof d sa a → ElabCof d sb b → ElabCof d (.and sa sb) (.cand a b)
  | all {d sa a} :
      ElabCof (d + 1) sa a → ElabCof d (.all sa) (.call a)

/-- The kernel level that a core level stands for. Its parameters are the declaration's, `lctx`. -/
inductive ElabLvl (lctx : List Name) : ELvl → Lvl → Prop where
  | zero : ElabLvl lctx .zero .zero
  | var {x} {i : Fin lctx.length} :
      lookupLocal lctx x = some i → ElabLvl lctx (.lparam x) (.lvar i.val)
  | succ {sl l} : ElabLvl lctx sl l → ElabLvl lctx (.succ sl) (.succ l)
  | lmax {sa sb a b} :
      ElabLvl lctx sa a → ElabLvl lctx sb b → ElabLvl lctx (.lmax sa sb) (.lmax a b)

/-- Declarative elaboration of a level instantiation list. -/
inductive ElabLvls (lctx : List Name) : List ELvl → List Lvl → Prop where
  | nil : ElabLvls lctx [] []
  | cons {sl sls l ls} :
      ElabLvl lctx sl l → ElabLvls lctx sls ls → ElabLvls lctx (sl :: sls) (l :: ls)

/-- Pairwise distinctness of declaration level parameter names. -/
def DistinctNames : List Name → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ DistinctNames xs

mutual
  /-- The kernel type that a core type stands for, under `d` dimension and `n` term binders. -/
  inductive ElabTy (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) :
      (d n : Nat) → ETm → Ty d n → Prop where
    | empty {d n} : ElabTy syms curMod impMods lctx d n (.leaf .empty) .empty
    | unit {d n} : ElabTy syms curMod impMods lctx d n (.leaf .unit) .unit
    | bool {d n} : ElabTy syms curMod impMods lctx d n (.leaf .bool) .bool
    | nat {d n} : ElabTy syms curMod impMods lctx d n (.leaf .nat) .nat
    | sum {d n sA sB A B} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTy syms curMod impMods lctx d n sB B →
        ElabTy syms curMod impMods lctx d n (.binOp .sum sA sB) (.sum A B)
    | pi {d n m x sA sB A B} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTy syms curMod impMods lctx d (n + 1) sB B →
        ElabTy syms curMod impMods lctx d n (.pi m x sA sB) (.pi A B)
    | sigma {d n x sA sB A B} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTy syms curMod impMods lctx d (n + 1) sB B →
        ElabTy syms curMod impMods lctx d n (.sigma x sA sB) (.sigma A B)
    | pathP {d n i sA sa0 sa1 A a0 a1} :
        ElabTy syms curMod impMods lctx (d + 1) n sA A →
        ElabTm syms curMod impMods lctx d n sa0 a0 →
        ElabTm syms curMod impMods lctx d n sa1 a1 →
        ElabTy syms curMod impMods lctx d n (.pathP i sA sa0 sa1) (.pathP A a0 a1)
    | u {d n sl l} :
        ElabLvl lctx sl l →
        ElabTy syms curMod impMods lctx d n (.leaf (.u sl)) (.u l)
    | el {d n sa a} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTy syms curMod impMods lctx d n (.unOp .el sa) (.el a)
    | glue {d n sφ sT se sB φ T e B} :
        ElabCof d sφ φ →
        ElabTy syms curMod impMods lctx d n sT T →
        ElabTm syms curMod impMods lctx d n se e →
        ElabTy syms curMod impMods lctx d n sB B →
        ElabTy syms curMod impMods lctx d n (.glue sφ sT se sB) (.glue φ T e B)
    | list {d n sA A} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTy syms curMod impMods lctx d n (.unOp .list sA) (.list A)
    | s1 {d n} :
        ElabTy syms curMod impMods lctx d n (.leaf .s1) .s1
    | susp {d n sA A} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTy syms curMod impMods lctx d n (.unOp .susp sA) (.susp A)
    | trunc {d n sA A} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTy syms curMod impMods lctx d n (.unOp .trunc sA) (.trunc A)
    | id {d n sA sa0 sa1 A a0 a1} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTm syms curMod impMods lctx d n sa0 a0 →
        ElabTm syms curMod impMods lctx d n sa1 a1 →
        ElabTy syms curMod impMods lctx d n (.id sA sa0 sa1) (.id A a0 a1)
    | quot {d n sA x y sR A R} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTy syms curMod impMods lctx d (n + 1 + 1) sR R →
        ElabTy syms curMod impMods lctx d n (.quot sA x y sR) (.quot A R)
    | pushout {d n sA sB sC sf sg A B C f g} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTy syms curMod impMods lctx d n sB B →
        ElabTy syms curMod impMods lctx d n sC C →
        ElabTm syms curMod impMods lctx d n sf f →
        ElabTm syms curMod impMods lctx d n sg g →
        ElabTy syms curMod impMods lctx d n (.pushout sA sB sC sf sg) (.pushout A B C f g)

  /-- The kernel term that a core term stands for. -/
  inductive ElabTm (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) :
      (d n : Nat) → ETm → Tm d n → Prop where
    | var_local {d n} (i : Fin n) : ElabTm syms curMod impMods lctx d n (.lvar i.val) (.var i)
    | var_global {d n x sls c ls} :
        ResolvesGlobal syms curMod impMods x c →
        ElabLvls lctx sls ls →
        ElabTm syms curMod impMods lctx d n (.leaf (.gvar none x sls)) (.const c ls)
    | qvar {d n mod x sls c ls} :
        ResolvesQualGlobal syms curMod impMods mod x c →
        ElabLvls lctx sls ls →
        ElabTm syms curMod impMods lctx d n (.leaf (.gvar (some mod) x sls)) (.const c ls)
    | emptyRec {d n x sC st C t} :
        ElabTy syms curMod impMods lctx d (n + 1) sC C →
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n (.emptyRec x sC st) (.emptyRec C t)
    | tt {d n} : ElabTm syms curMod impMods lctx d n (.leaf .tt) .tt
    | true {d n} : ElabTm syms curMod impMods lctx d n (.leaf .true) .true
    | false {d n} : ElabTm syms curMod impMods lctx d n (.leaf .false) .false
    | boolRec {d n x sC st su0 su1 C t u0 u1} :
        ElabTy syms curMod impMods lctx d (n + 1) sC C →
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n su0 u0 →
        ElabTm syms curMod impMods lctx d n su1 u1 →
        ElabTm syms curMod impMods lctx d n (.boolRec x sC st su0 su1) (.boolRec C t u0 u1)
    | zero {d n} : ElabTm syms curMod impMods lctx d n (.leaf .zero) .zero
    | natLit {d n} (k : Nat) : ElabTm syms curMod impMods lctx d n (.leaf (.natLit k)) (.natLit k)
    | succ {d n st t} :
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n (.unOp .succ st) (.succ t)
    | natRec {d n x sC sz k r ss st C z s t} :
        ElabTy syms curMod impMods lctx d (n + 1) sC C →
        ElabTm syms curMod impMods lctx d n sz z →
        ElabTm syms curMod impMods lctx d (n + 1 + 1) ss s →
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n (.natRec x sC sz k r ss st) (.natRec C z s t)
    | inl {d n st t} :
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n (.unOp .inl st) (.inl t)
    | inr {d n st t} :
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n (.unOp .inr st) (.inr t)
    | sumRec {d n x sC a su b sv st C u v t} :
        ElabTy syms curMod impMods lctx d (n + 1) sC C →
        ElabTm syms curMod impMods lctx d (n + 1) su u →
        ElabTm syms curMod impMods lctx d (n + 1) sv v →
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n (.sumRec x sC a su b sv st) (.sumRec C u v t)
    | lam {d n x sA st A t} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTm syms curMod impMods lctx d (n + 1) st t →
        ElabTm syms curMod impMods lctx d n (.lam x sA st) (.lam A t)
    | app {d n sf su f u} :
        ElabTm syms curMod impMods lctx d n sf f →
        ElabTm syms curMod impMods lctx d n su u →
        ElabTm syms curMod impMods lctx d n (.binOp .app sf su) (.app f u)
    | pair {d n st su t u} :
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n su u →
        ElabTm syms curMod impMods lctx d n (.binOp .pair st su) (.pair t u)
    | fst {d n sp p} :
        ElabTm syms curMod impMods lctx d n sp p →
        ElabTm syms curMod impMods lctx d n (.unOp .fst sp) (.fst p)
    | snd {d n sp p} :
        ElabTm syms curMod impMods lctx d n sp p →
        ElabTm syms curMod impMods lctx d n (.unOp .snd sp) (.snd p)
    | plam {d n i st t} :
        ElabTm syms curMod impMods lctx (d + 1) n st t →
        ElabTm syms curMod impMods lctx d n (.plam i st) (.plam t)
    | papp {d n sp sr p r} :
        ElabTm syms curMod impMods lctx d n sp p →
        ElabDim d sr r →
        ElabTm syms curMod impMods lctx d n (.papp sp sr) (.papp p r)
    | abort {d n} :
        ElabTm syms curMod impMods lctx d n (.leaf .abort) .abort
    | split {d n sφ st sψ su φ t ψ u} :
        ElabCof d sφ φ →
        ElabTm syms curMod impMods lctx d n st t →
        ElabCof d sψ ψ →
        ElabTm syms curMod impMods lctx d n su u →
        ElabTm syms curMod impMods lctx d n (.split sφ st sψ su) (.split φ t ψ u)
    | com {d n i sA sr sr' sφ j st sb A r r' φ t b} :
        ElabTy syms curMod impMods lctx (d + 1) n sA A →
        ElabDim d sr r →
        ElabDim d sr' r' →
        ElabCof d sφ φ →
        ElabTm syms curMod impMods lctx (d + 1) n st t →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.com i sA sr sr' sφ j st sb) (.com A r r' φ t b)
    | fhcom {d n sA sr sr' sφ j st sb A r r' φ t b} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabDim d sr r →
        ElabDim d sr' r' →
        ElabCof d sφ φ →
        ElabTm syms curMod impMods lctx (d + 1) n st t →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.fhcom sA sr sr' sφ j st sb) (.fhcom A r r' φ t b)
    | coe {d n i sA sr sr' sb A r r' b} :
        ElabTy syms curMod impMods lctx (d + 1) n sA A →
        ElabDim d sr r →
        ElabDim d sr' r' →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.coe i sA sr sr' sb) (Tm.coe A r r' b)
    | hcom {d n sA sr sr' sφ j st sb A r r' φ t b} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabDim d sr r →
        ElabDim d sr' r' →
        ElabCof d sφ φ →
        ElabTm syms curMod impMods lctx (d + 1) n st t →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.hcom sA sr sr' sφ j st sb) (Tm.hcom A r r' φ t b)
    | ann {d n st sA t A} :
        ElabTm syms curMod impMods lctx d n st t →
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTm syms curMod impMods lctx d n (.binOp .ann st sA) (.ann t A)
    | cEmpty {d n sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx d n (.leaf (.cEmpty sl)) (.cEmpty l)
    | cUnit {d n sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx d n (.leaf (.cUnit sl)) (.cUnit l)
    | cBool {d n sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx d n (.leaf (.cBool sl)) (.cBool l)
    | cNat {d n sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx d n (.leaf (.cNat sl)) (.cNat l)
    | cU {d n sl sj l j} :
        ElabLvl lctx sl l →
        ElabLvl lctx sj j →
        ElabTm syms curMod impMods lctx d n (.leaf (.cU sl sj)) (.cU l j)
    | cSum {d n sa sb a b} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.binOp .cSum sa sb) (.cSum a b)
    | cPi {d n x sa sb a b} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d (n + 1) sb b →
        ElabTm syms curMod impMods lctx d n (.cPi x sa sb) (.cPi a b)
    | cSigma {d n x sa sb a b} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d (n + 1) sb b →
        ElabTm syms curMod impMods lctx d n (.cSigma x sa sb) (.cSigma a b)
    | cPathP {d n i sa sa0 sa1 a a0 a1} :
        ElabTm syms curMod impMods lctx (d + 1) n sa a →
        ElabTm syms curMod impMods lctx d n sa0 a0 →
        ElabTm syms curMod impMods lctx d n sa1 a1 →
        ElabTm syms curMod impMods lctx d n (.cPathP i sa sa0 sa1) (.cPathP a a0 a1)
    | cGlue {d n sφ st se sb φ t e b} :
        ElabCof d sφ φ →
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n se e →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.cGlue sφ st se sb) (.cGlue φ t e b)
    | lift {d n sa a} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n (.unOp .lift sa) (.lift a)
    | glueTm {d n sφ sT se st sB sa φ T e t B a} :
        ElabCof d sφ φ →
        ElabTy syms curMod impMods lctx d n sT T →
        ElabTm syms curMod impMods lctx d n se e →
        ElabTm syms curMod impMods lctx d n st t →
        ElabTy syms curMod impMods lctx d n sB B →
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n (.glueTm sφ sT se st sB sa) (.glueTm φ T e B t a)
    | unglue {d n sφ se sB sg φ e B g} :
        ElabCof d sφ φ →
        ElabTm syms curMod impMods lctx d n se e →
        ElabTy syms curMod impMods lctx d n sB B →
        ElabTm syms curMod impMods lctx d n sg g →
        ElabTm syms curMod impMods lctx d n (.unglue sφ se sB sg) (.unglue φ e B g)
    | nil {d n} :
        ElabTm syms curMod impMods lctx d n (.leaf .nil) .nil
    | cons {d n sh st h t} :
        ElabTm syms curMod impMods lctx d n sh h →
        ElabTm syms curMod impMods lctx d n st t →
        ElabTm syms curMod impMods lctx d n (.binOp .cons sh st) (.cons h t)
    | listRec {d n x sC sz h t r sc sxs C z c xs} :
        ElabTy syms curMod impMods lctx d (n + 1) sC C →
        ElabTm syms curMod impMods lctx d n sz z →
        ElabTm syms curMod impMods lctx d (n + 1 + 1 + 1) sc c →
        ElabTm syms curMod impMods lctx d n sxs xs →
        ElabTm syms curMod impMods lctx d n (.listRec x sC sz h t r sc sxs) (.listRec C z c xs)
    | cList {d n sa a} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n (.unOp .cList sa) (.cList a)
    | cS1 {d n sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx d n (.leaf (.cS1 sl)) (.cS1 l)
    | base {d n} :
        ElabTm syms curMod impMods lctx d n (.leaf .base) .base
    | loop {d n sr r} :
        ElabDim d sr r →
        ElabTm syms curMod impMods lctx d n (.loop sr) (.loop r)
    | s1Rec {d n x sC sb i sl sx C b l x'} :
        ElabTy syms curMod impMods lctx d (n + 1) sC C →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx (d + 1) n sl l →
        ElabTm syms curMod impMods lctx d n sx x' →
        ElabTm syms curMod impMods lctx d n (.s1Rec x sC sb i sl sx) (.s1Rec C b l x')
    | cSusp {d n sa a} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n (.unOp .cSusp sa) (.cSusp a)
    | north {d n} :
        ElabTm syms curMod impMods lctx d n (.leaf .north) .north
    | south {d n} :
        ElabTm syms curMod impMods lctx d n (.leaf .south) .south
    | merid {d n sa sr a r} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabDim d sr r →
        ElabTm syms curMod impMods lctx d n (.merid sa sr) (.merid a r)
    | suspRec {d n x sC sn ss a i sm sx C nT sT m x'} :
        ElabTy syms curMod impMods lctx d (n + 1) sC C →
        ElabTm syms curMod impMods lctx d n sn nT →
        ElabTm syms curMod impMods lctx d n ss sT →
        ElabTm syms curMod impMods lctx (d + 1) (n + 1) sm m →
        ElabTm syms curMod impMods lctx d n sx x' →
        ElabTm syms curMod impMods lctx d n (.suspRec x sC sn ss a i sm sx) (.suspRec C nT sT m x')
    | coeSusp {d n i sA sr sr' sb A r r' b} :
        ElabTy syms curMod impMods lctx (d + 1) n sA A →
        ElabDim d sr r →
        ElabDim d sr' r' →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.coeSusp i sA sr sr' sb) (.coeSusp A r r' b)
    | cTrunc {d n sa a} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n (.unOp .cTrunc sa) (.cTrunc a)
    | inTrunc {d n sa a} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n (.unOp .inTrunc sa) (.inTrunc a)
    | squash {d n sx sy sr x y r} :
        ElabTm syms curMod impMods lctx d n sx x →
        ElabTm syms curMod impMods lctx d n sy y →
        ElabDim d sr r →
        ElabTm syms curMod impMods lctx d n (.squash sx sy sr) (.squash x y r)
    | truncRec {d n x sC a sf ssq sx C f sq x'} :
        ElabTy syms curMod impMods lctx d (n + 1) sC C →
        ElabTm syms curMod impMods lctx d (n + 1) sf f →
        ElabTm syms curMod impMods lctx d n ssq sq →
        ElabTm syms curMod impMods lctx d n sx x' →
        ElabTm syms curMod impMods lctx d n (.truncRec x sC a sf ssq sx) (.truncRec C f sq x')
    | coeTrunc {d n i sA sr sr' sb A r r' b} :
        ElabTy syms curMod impMods lctx (d + 1) n sA A →
        ElabDim d sr r →
        ElabDim d sr' r' →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.coeTrunc i sA sr sr' sb) (.coeTrunc A r r' b)
    | cId {d n sa sa0 sa1 a a0 a1} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n sa0 a0 →
        ElabTm syms curMod impMods lctx d n sa1 a1 →
        ElabTm syms curMod impMods lctx d n (.cId sa sa0 sa1) (.cId a a0 a1)
    | idIn {d n sφ sp φ p} :
        ElabCof d sφ φ →
        ElabTm syms curMod impMods lctx d n sp p →
        ElabTm syms curMod impMods lctx d n (.idIn sφ sp) (.idIn φ p)
    | idRec {d n y p sC sA sa0 sd se C A a0 dTerm e} :
        ElabTy syms curMod impMods lctx d n sA A →
        ElabTm syms curMod impMods lctx d n sa0 a0 →
        ElabTy syms curMod impMods lctx d (n + 1 + 1) sC C →
        ElabTm syms curMod impMods lctx d n sd dTerm →
        ElabTm syms curMod impMods lctx d n se e →
        ElabTm syms curMod impMods lctx d n (.idRec y p sC sA sa0 sd se) (.idRec A a0 C dTerm e)
    | coeId {d n i sA sa0 sa1 sr sr' sb A a0 a1 r r' b} :
        ElabTy syms curMod impMods lctx (d + 1) n sA A →
        ElabTm syms curMod impMods lctx (d + 1) n sa0 a0 →
        ElabTm syms curMod impMods lctx (d + 1) n sa1 a1 →
        ElabDim d sr r →
        ElabDim d sr' r' →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.coeId i sA sa0 sa1 sr sr' sb) (.coeId A a0 a1 r r' b)
    | cQuot {d n sa x y sr a r} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d (n + 1 + 1) sr r →
        ElabTm syms curMod impMods lctx d n (.cQuot sa x y sr) (.cQuot a r)
    | quotIn {d n sa a} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n (.unOp .quotIn sa) (.quotIn a)
    | quotEq {d n sa0 sa1 srel sr a0 a1 rel r} :
        ElabTm syms curMod impMods lctx d n sa0 a0 →
        ElabTm syms curMod impMods lctx d n sa1 a1 →
        ElabTm syms curMod impMods lctx d n srel rel →
        ElabDim d sr r →
        ElabTm syms curMod impMods lctx d n (.quotEq sa0 sa1 srel sr) (.quotEq a0 a1 rel r)
    | quotTrunc {d n sx sy sp sq sr ss x y p q r s} :
        ElabTm syms curMod impMods lctx d n sx x →
        ElabTm syms curMod impMods lctx d n sy y →
        ElabTm syms curMod impMods lctx d n sp p →
        ElabTm syms curMod impMods lctx d n sq q →
        ElabDim d sr r →
        ElabDim d ss s →
        ElabTm syms curMod impMods lctx d n (.quotTrunc sx sy sp sq sr ss) (.quotTrunc x y p q r s)
    | quotRec {d n x sC a sf seq str sx C f eq tr x'} :
        ElabTy syms curMod impMods lctx d (n + 1) sC C →
        ElabTm syms curMod impMods lctx d (n + 1) sf f →
        ElabTm syms curMod impMods lctx d n seq eq →
        ElabTm syms curMod impMods lctx d n str tr →
        ElabTm syms curMod impMods lctx d n sx x' →
        ElabTm syms curMod impMods lctx d n (.quotRec x sC a sf seq str sx) (.quotRec C f eq tr x')
    | coeQuot {d n i sA x y sR sr sr' sb A R r r' b} :
        ElabTy syms curMod impMods lctx (d + 1) n sA A →
        ElabTy syms curMod impMods lctx (d + 1) (n + 1 + 1) sR R →
        ElabDim d sr r →
        ElabDim d sr' r' →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.coeQuot i sA x y sR sr sr' sb) (.coeQuot A R r r' b)
    | cPushout {d n sa sb sc sf sg a b c f g} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n sc c →
        ElabTm syms curMod impMods lctx d n sf f →
        ElabTm syms curMod impMods lctx d n sg g →
        ElabTm syms curMod impMods lctx d n (.cPushout sa sb sc sf sg) (.cPushout a b c f g)
    | inlP {d n sa a} :
        ElabTm syms curMod impMods lctx d n sa a →
        ElabTm syms curMod impMods lctx d n (.unOp .inlP sa) (.inlP a)
    | inrP {d n sb b} :
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n (.unOp .inrP sb) (.inrP b)
    | glueP {d n sf sg sc sr f g c r} :
        ElabTm syms curMod impMods lctx d n sf f →
        ElabTm syms curMod impMods lctx d n sg g →
        ElabTm syms curMod impMods lctx d n sc c →
        ElabDim d sr r →
        ElabTm syms curMod impMods lctx d n (.glueP sf sg sc sr) (.glueP f g c r)
    | pushoutRec {d n x sM a sfl b sfr c i sfg sx M fl fr fg x'} :
        ElabTy syms curMod impMods lctx d (n + 1) sM M →
        ElabTm syms curMod impMods lctx d (n + 1) sfl fl →
        ElabTm syms curMod impMods lctx d (n + 1) sfr fr →
        ElabTm syms curMod impMods lctx (d + 1) (n + 1) sfg fg →
        ElabTm syms curMod impMods lctx d n sx x' →
        ElabTm syms curMod impMods lctx d n
          (.pushoutRec x sM a sfl b sfr c i sfg sx) (.pushoutRec M fl fr fg x')
    | coePushout {d n i sA sB sC sf sg sr sr' sb A B C f g r r' b} :
        ElabTy syms curMod impMods lctx (d + 1) n sA A →
        ElabTy syms curMod impMods lctx (d + 1) n sB B →
        ElabTy syms curMod impMods lctx (d + 1) n sC C →
        ElabTm syms curMod impMods lctx (d + 1) n sf f →
        ElabTm syms curMod impMods lctx (d + 1) n sg g →
        ElabDim d sr r →
        ElabDim d sr' r' →
        ElabTm syms curMod impMods lctx d n sb b →
        ElabTm syms curMod impMods lctx d n
          (.coePushout i sA sB sC sf sg sr sr' sb) (.coePushout A B C f g r r' b)
end

/-- Declarative faithfulness of top-level declaration elaboration: binds the
    declaration's level parameters, statement type, and body/transparency kind. -/
inductive ElaboratesDecl (syms : List SymEntry) (curMod : ModName) (impMods : List ModName) :
    CoreDecl → Decl → Prop where
  | defDecl {sd : CoreDecl} {sb : ETm} {ty : Ty 0 0} {body : Tm 0 0} :
      sd.kind = .defDecl → sd.body = some sb →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams 0 0 sd.ty ty →
      ElabTm syms curMod impMods sd.levelParams 0 0 sb body →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .defDecl body, sd.levelParams.length⟩
  | opaqueDecl {sd : CoreDecl} {sb : ETm} {ty : Ty 0 0} {body : Tm 0 0} :
      sd.kind = .opaqueDecl → sd.body = some sb →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams 0 0 sd.ty ty →
      ElabTm syms curMod impMods sd.levelParams 0 0 sb body →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .opaqueDecl body, sd.levelParams.length⟩
  | theoremDecl {sd : CoreDecl} {sb : ETm} {ty : Ty 0 0} {body : Tm 0 0} :
      sd.kind = .theoremDecl → sd.body = some sb →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams 0 0 sd.ty ty →
      ElabTm syms curMod impMods sd.levelParams 0 0 sb body →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .opaqueDecl body, sd.levelParams.length⟩
  | axiomDecl {sd : CoreDecl} {ty : Ty 0 0} :
      sd.kind = .axiomDecl → sd.body = none →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams 0 0 sd.ty ty →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .axiomDecl, sd.levelParams.length⟩

theorem elabDim_sound {d : Nat} {sp : Span} {sr : EDim} {r : Dim d}
    (h : elabDim d sp sr = .ok r) : ElabDim d sr r := by
  cases sr with
  | zero => simp [elabDim] at h; subst h; exact .zero
  | one => simp [elabDim] at h; subst h; exact .one
  | var i =>
      simp only [elabDim] at h
      split at h
      · injection h with hr; subst hr; exact .var ⟨i, _⟩
      · cases h

theorem elabCof_sound {sp : Span} :
    ∀ {d : Nat} {sc : ECof} {c : Cof d},
      elabCof d sp sc = .ok c → ElabCof d sc c
  | _, .eq _ _, _, h => by
      simp only [elabCof] at h
      obtain ⟨r, hr, h1⟩ := except_bind_ok h
      obtain ⟨s, hs, h2⟩ := except_bind_ok h1
      injection h2 with hc; subst hc
      exact .eq (elabDim_sound hr) (elabDim_sound hs)
  | _, .or _ _, _, h => by
      simp only [elabCof] at h
      obtain ⟨a, ha, h1⟩ := except_bind_ok h
      obtain ⟨b, hb, h2⟩ := except_bind_ok h1
      injection h2 with hc; subst hc
      exact .or (elabCof_sound ha) (elabCof_sound hb)
  | _, .and _ _, _, h => by
      simp only [elabCof] at h
      obtain ⟨a, ha, h1⟩ := except_bind_ok h
      obtain ⟨b, hb, h2⟩ := except_bind_ok h1
      injection h2 with hc; subst hc
      exact .and (elabCof_sound ha) (elabCof_sound hb)
  | _, .all _, _, h => by
      simp only [elabCof] at h
      obtain ⟨a, ha, h1⟩ := except_bind_ok h
      injection h1 with hc; subst hc
      exact .all (elabCof_sound ha)

theorem elabLvl_sound {lctx : List Name} {sp : Span} :
    ∀ {sl : ELvl} {l : Lvl}, elabLvl lctx sp sl = .ok l → ElabLvl lctx sl l
  | .zero, _, h => by simp [elabLvl] at h; subst h; exact .zero
  | .lmeta _, _, h => by cases h
  | .lparam x, _, h => by
      simp only [elabLvl] at h
      cases hl : lookupLocal lctx x with
      | none => rw [hl] at h; cases h
      | some i => rw [hl] at h; injection h with hl'; subst hl'; exact .var hl
  | .succ _, _, h => by
      simp only [elabLvl] at h
      obtain ⟨l, hl, h1⟩ := except_bind_ok h
      injection h1 with hr; subst hr
      exact .succ (elabLvl_sound hl)
  | .lmax _ _, _, h => by
      simp only [elabLvl] at h
      obtain ⟨a, ha, h1⟩ := except_bind_ok h
      obtain ⟨b, hb, h2⟩ := except_bind_ok h1
      injection h2 with hr; subst hr
      exact .lmax (elabLvl_sound ha) (elabLvl_sound hb)

theorem elabLvls_sound {lctx : List Name} {sp : Span} :
    ∀ {sls : List ELvl} {ls : List Lvl}, elabLvls lctx sp sls = .ok ls → ElabLvls lctx sls ls
  | [], _, h => by simp [elabLvls] at h; subst h; exact .nil
  | _ :: _, _, h => by
      simp only [elabLvls] at h
      obtain ⟨l, hl, h1⟩ := except_bind_ok h
      obtain ⟨ls, hls, h2⟩ := except_bind_ok h1
      injection h2 with hr; subst hr
      exact .cons (elabLvl_sound hl) (elabLvls_sound hls)
private theorem hasName_false_iff {x : Name} :
    ∀ {xs : List Name}, hasName x xs = false → ∀ y ∈ xs, x ≠ y
  | [], _, _, hy => nomatch hy
  | y :: ys, h, z, hz => by
      simp only [hasName] at h
      by_cases hxy : x = y
      · simp [hxy] at h
      · simp [hxy] at h
        cases List.mem_cons.mp hz with
        | inl heq => subst heq; exact hxy
        | inr htail => exact hasName_false_iff h z htail

theorem checkDistinctNames_sound {sp : Span} :
    ∀ {xs : List Name}, checkDistinctNames sp xs = .ok () → DistinctNames xs
  | [], _ => trivial
  | x :: xs, h => by
      simp only [checkDistinctNames] at h
      cases hh : hasName x xs with
      | true => rw [hh] at h; simp at h
      | false =>
          rw [hh] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨hasName_false_iff hh, checkDistinctNames_sound h⟩


mutual
  theorem elabTy_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
      {lctx : List Name} {sp : Span} {d n : Nat} :
      ∀ {se : ETm} {A : Ty d n},
        elabTy syms curMod impMods lctx sp d n se = .ok A →
        ElabTy syms curMod impMods lctx d n se A
    | .leaf .empty, _, h => by simp [elabTy] at h; subst h; exact .empty
    | .leaf .unit, _, h => by simp [elabTy] at h; subst h; exact .unit
    | .leaf .bool, _, h => by simp [elabTy] at h; subst h; exact .bool
    | .leaf .nat, _, h => by simp [elabTy] at h; subst h; exact .nat
    | .binOp .sum sA sB, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨B, hB, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .sum (elabTy_sound hA) (elabTy_sound hB)
    | .pi _ x sA sB, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨B, hB, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .pi (elabTy_sound hA) (elabTy_sound hB)
    | .sigma x sA sB, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨B, hB, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .sigma (elabTy_sound hA) (elabTy_sound hB)
    | .pathP i sA sa0 sa1, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, ha0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, ha1, h3⟩ := except_bind_ok h2
        injection h3 with hE; subst hE
        exact .pathP (elabTy_sound hA) (elabTm_sound ha0) (elabTm_sound ha1)
    | .leaf (.u sl), _, h => by
        simp only [elabTy] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .u (elabLvl_sound hl)
    | .unOp .el sa, _, h => by
        simp only [elabTy] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .el (elabTm_sound ha)
    | .glue sφ sT se sB, _, h => by
        simp only [elabTy] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨T, hT, h2⟩ := except_bind_ok h1
        obtain ⟨e, he, h3⟩ := except_bind_ok h2
        obtain ⟨B, hB, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .glue (elabCof_sound hφ) (elabTy_sound hT) (elabTm_sound he) (elabTy_sound hB)
    | .unOp .list sA, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .list (elabTy_sound hA)
    | .leaf .s1, _, h => by simp [elabTy] at h; subst h; exact .s1
    | .unOp .susp sA, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .susp (elabTy_sound hA)
    | .unOp .trunc sA, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .trunc (elabTy_sound hA)
    | .id sA sa0 sa1, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, h0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, h1', h3⟩ := except_bind_ok h2
        injection h3 with hE; subst hE
        exact .id (elabTy_sound hA) (elabTm_sound h0) (elabTm_sound h1')
    | .quot sA x y sR, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨R, hR, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .quot (elabTy_sound hA) (elabTy_sound hR)
    | .pushout sA sB sC sf sg, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨B, hB, h2⟩ := except_bind_ok h1
        obtain ⟨C, hC, h3⟩ := except_bind_ok h2
        obtain ⟨f, hF, h4⟩ := except_bind_ok h3
        obtain ⟨g, hG, h5⟩ := except_bind_ok h4
        injection h5 with hE; subst hE
        exact .pushout (elabTy_sound hA) (elabTy_sound hB) (elabTy_sound hC)
          (elabTm_sound hF) (elabTm_sound hG)
    | .lvar _, _, h | .leaf (.gvar _ _ _), _, h | .emeta _ _ _, _, h | .emptyRec _ _ _, _, h | .leaf .tt, _, h
    | .leaf .true, _, h | .leaf .false, _, h | .boolRec _ _ _ _ _, _, h | .leaf .zero, _, h | .leaf (.natLit _), _, h
    | .unOp .succ _, _, h | .natRec _ _ _ _ _ _ _, _, h | .unOp .inl _, _, h | .unOp .inr _, _, h
    | .sumRec _ _ _ _ _ _ _, _, h | .lam _ _ _, _, h | .binOp .app _ _, _, h
    | .binOp .pair _ _, _, h | .unOp .fst _, _, h | .unOp .snd _, _, h | .plam _ _, _, h
    | .papp _ _, _, h | .leaf .abort, _, h | .split _ _ _ _, _, h
    | .com _ _ _ _ _ _ _ _, _, h | .fhcom _ _ _ _ _ _ _, _, h
    | .coe _ _ _ _ _, _, h | .hcom _ _ _ _ _ _ _, _, h | .binOp .ann _ _, _, h
    | .leaf (.cEmpty _), _, h | .leaf (.cUnit _), _, h | .leaf (.cBool _), _, h | .leaf (.cNat _), _, h
    | .leaf (.cU _ _), _, h | .binOp .cSum _ _, _, h | .cPi _ _ _, _, h | .cSigma _ _ _, _, h
    | .cPathP _ _ _ _, _, h | .cGlue _ _ _ _, _, h | .unOp .lift _, _, h
    | .glueTm _ _ _ _ _ _, _, h | .unglue _ _ _ _, _, h
    | .leaf .nil, _, h | .binOp .cons _ _, _, h | .listRec _ _ _ _ _ _ _ _, _, h | .unOp .cList _, _, h
    | .leaf (.cS1 _), _, h | .leaf .base, _, h | .loop _, _, h | .s1Rec _ _ _ _ _ _, _, h
    | .unOp .cSusp _, _, h | .leaf .north, _, h | .leaf .south, _, h | .merid _ _, _, h
    | .suspRec _ _ _ _ _ _ _ _, _, h | .coeSusp _ _ _ _ _, _, h
    | .unOp .cTrunc _, _, h | .unOp .inTrunc _, _, h | .squash _ _ _, _, h
    | .truncRec _ _ _ _ _ _, _, h | .coeTrunc _ _ _ _ _, _, h
    | .cId _ _ _, _, h | .idIn _ _, _, h
    | .idRec _ _ _ _ _ _ _, _, h | .coeId _ _ _ _ _ _ _, _, h
    | .cQuot _ _ _ _, _, h | .unOp .quotIn _, _, h | .quotEq _ _ _ _, _, h
    | .quotTrunc _ _ _ _ _ _, _, h | .quotRec _ _ _ _ _ _ _, _, h
    | .coeQuot _ _ _ _ _ _ _ _, _, h
    | .cPushout _ _ _ _ _, _, h | .unOp .inlP _, _, h | .unOp .inrP _, _, h | .glueP _ _ _ _, _, h
    | .pushoutRec _ _ _ _ _ _ _ _ _ _, _, h | .coePushout _ _ _ _ _ _ _ _ _, _, h => by
        simp [elabTy] at h

  theorem elabTm_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
      {lctx : List Name} {sp : Span} {d n : Nat} :
      ∀ {se : ETm} {t : Tm d n},
        elabTm syms curMod impMods lctx sp d n se = .ok t →
        ElabTm syms curMod impMods lctx d n se t
    | .lvar i, _, h => by
        unfold elabTm at h
        split at h
        · injection h with ht; subst ht; exact .var_local ⟨i, _⟩
        · cases h
    | .leaf (.gvar none x sls), _, h => by
        simp only [elabTm] at h
        obtain ⟨c, hc, h1⟩ := except_bind_ok h
        obtain ⟨ls, hls, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .var_global (resolveGlobal_sound hc) (elabLvls_sound hls)
    | .leaf (.gvar (some mod) x sls), _, h => by
        simp only [elabTm] at h
        obtain ⟨c, hc, h1⟩ := except_bind_ok h
        obtain ⟨ls, hls, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .qvar (resolveQualGlobal_sound hc) (elabLvls_sound hls)
    | .emptyRec x sC st, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .emptyRec (elabTy_sound hC) (elabTm_sound ht)
    | .leaf .tt, _, h => by simp [elabTm] at h; subst h; exact .tt
    | .leaf .true, _, h => by simp [elabTm] at h; subst h; exact .true
    | .leaf .false, _, h => by simp [elabTm] at h; subst h; exact .false
    | .boolRec x sC st su0 su1, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        obtain ⟨u0, hu0, h3⟩ := except_bind_ok h2
        obtain ⟨u1, hu1, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .boolRec (elabTy_sound hC) (elabTm_sound ht) (elabTm_sound hu0) (elabTm_sound hu1)
    | .leaf .zero, _, h => by simp [elabTm] at h; subst h; exact .zero
    | .leaf (.natLit _), _, h => by simp [elabTm] at h; subst h; exact .natLit _
    | .unOp .succ st, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .succ (elabTm_sound ht)
    | .natRec x sC sz k r ss st, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨z, hz, h2⟩ := except_bind_ok h1
        obtain ⟨s, hs, h3⟩ := except_bind_ok h2
        obtain ⟨t, ht, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .natRec (elabTy_sound hC) (elabTm_sound hz) (elabTm_sound hs) (elabTm_sound ht)
    | .unOp .inl st, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .inl (elabTm_sound ht)
    | .unOp .inr st, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .inr (elabTm_sound ht)
    | .sumRec x sC a su b sv st, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨u, hu, h2⟩ := except_bind_ok h1
        obtain ⟨v, hv, h3⟩ := except_bind_ok h2
        obtain ⟨t, ht, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .sumRec (elabTy_sound hC) (elabTm_sound hu) (elabTm_sound hv) (elabTm_sound ht)
    | .lam x sA st, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .lam (elabTy_sound hA) (elabTm_sound ht)
    | .binOp .app sf su, _, h => by
        simp only [elabTm] at h
        obtain ⟨f, hf, h1⟩ := except_bind_ok h
        obtain ⟨u, hu, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .app (elabTm_sound hf) (elabTm_sound hu)
    | .binOp .pair st su, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        obtain ⟨u, hu, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .pair (elabTm_sound ht) (elabTm_sound hu)
    | .unOp .fst sp', _, h => by
        simp only [elabTm] at h
        obtain ⟨p, hp, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .fst (elabTm_sound hp)
    | .unOp .snd sp', _, h => by
        simp only [elabTm] at h
        obtain ⟨p, hp, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .snd (elabTm_sound hp)
    | .plam i st, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .plam (elabTm_sound ht)
    | .papp sp' sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨p, hp, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .papp (elabTm_sound hp) (elabDim_sound hr)
    | .leaf .abort, _, h => by simp [elabTm] at h; subst h; exact .abort
    | .split sφ st sψ su, _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        obtain ⟨ψ, hψ, h3⟩ := except_bind_ok h2
        obtain ⟨u, hu, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .split (elabCof_sound hφ) (elabTm_sound ht) (elabCof_sound hψ) (elabTm_sound hu)
    | .com i sA sr sr' sφ j st sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        obtain ⟨r', hr', h3⟩ := except_bind_ok h2
        obtain ⟨φ, hφ, h4⟩ := except_bind_ok h3
        obtain ⟨t, ht, h5⟩ := except_bind_ok h4
        obtain ⟨b, hb, h6⟩ := except_bind_ok h5
        injection h6 with hE; subst hE
        exact .com (elabTy_sound hA) (elabDim_sound hr) (elabDim_sound hr')
          (elabCof_sound hφ) (elabTm_sound ht) (elabTm_sound hb)
    | .fhcom sA sr sr' sφ j st sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        obtain ⟨r', hr', h3⟩ := except_bind_ok h2
        obtain ⟨φ, hφ, h4⟩ := except_bind_ok h3
        obtain ⟨t, ht, h5⟩ := except_bind_ok h4
        obtain ⟨b, hb, h6⟩ := except_bind_ok h5
        injection h6 with hE; subst hE
        exact .fhcom (elabTy_sound hA) (elabDim_sound hr) (elabDim_sound hr')
          (elabCof_sound hφ) (elabTm_sound ht) (elabTm_sound hb)
    | .coe i sA sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        obtain ⟨r', hr', h3⟩ := except_bind_ok h2
        obtain ⟨b, hb, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .coe (elabTy_sound hA) (elabDim_sound hr) (elabDim_sound hr') (elabTm_sound hb)
    | .hcom sA sr sr' sφ j st sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hr, h2⟩ := except_bind_ok h1
        obtain ⟨r', hr', h3⟩ := except_bind_ok h2
        obtain ⟨φ, hφ, h4⟩ := except_bind_ok h3
        obtain ⟨t, ht, h5⟩ := except_bind_ok h4
        obtain ⟨b, hb, h6⟩ := except_bind_ok h5
        injection h6 with hE; subst hE
        exact .hcom (elabTy_sound hA) (elabDim_sound hr) (elabDim_sound hr')
          (elabCof_sound hφ) (elabTm_sound ht) (elabTm_sound hb)
    | .binOp .ann st sA, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        obtain ⟨A, hA, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .ann (elabTm_sound ht) (elabTy_sound hA)
    | .leaf (.cEmpty sl), _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cEmpty (elabLvl_sound hl)
    | .leaf (.cUnit sl), _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cUnit (elabLvl_sound hl)
    | .leaf (.cBool sl), _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cBool (elabLvl_sound hl)
    | .leaf (.cNat sl), _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cNat (elabLvl_sound hl)
    | .leaf (.cU sl sj), _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        obtain ⟨j, hj, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .cU (elabLvl_sound hl) (elabLvl_sound hj)
    | .binOp .cSum sa sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        obtain ⟨b, hb, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .cSum (elabTm_sound ha) (elabTm_sound hb)
    | .cPi x sa sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        obtain ⟨b, hb, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .cPi (elabTm_sound ha) (elabTm_sound hb)
    | .cSigma x sa sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        obtain ⟨b, hb, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .cSigma (elabTm_sound ha) (elabTm_sound hb)
    | .cPathP i sa sa0 sa1, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        obtain ⟨a0, ha0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, ha1, h3⟩ := except_bind_ok h2
        injection h3 with hE; subst hE
        exact .cPathP (elabTm_sound ha) (elabTm_sound ha0) (elabTm_sound ha1)
    | .cGlue sφ st se sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        obtain ⟨e, he, h3⟩ := except_bind_ok h2
        obtain ⟨b, hb, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .cGlue (elabCof_sound hφ) (elabTm_sound ht) (elabTm_sound he) (elabTm_sound hb)
    | .unOp .lift sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, ha, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .lift (elabTm_sound ha)
    | .glueTm sφ sT se st sB sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨T, hT, h2⟩ := except_bind_ok h1
        obtain ⟨e, he, h3⟩ := except_bind_ok h2
        obtain ⟨t, ht, h4⟩ := except_bind_ok h3
        obtain ⟨B, hB, h5⟩ := except_bind_ok h4
        obtain ⟨a, ha, h6⟩ := except_bind_ok h5
        injection h6 with hE; subst hE
        exact .glueTm (elabCof_sound hφ) (elabTy_sound hT) (elabTm_sound he)
          (elabTm_sound ht) (elabTy_sound hB) (elabTm_sound ha)
    | .unglue sφ se sB sg, _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨e, he, h2⟩ := except_bind_ok h1
        obtain ⟨B, hB, h3⟩ := except_bind_ok h2
        obtain ⟨g, hg, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .unglue (elabCof_sound hφ) (elabTm_sound he) (elabTy_sound hB) (elabTm_sound hg)
    | .leaf .nil, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .nil
    | .binOp .cons sh st, _, h => by
        simp only [elabTm] at h
        obtain ⟨hd, hH, h1⟩ := except_bind_ok h
        obtain ⟨tl, hT, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .cons (elabTm_sound hH) (elabTm_sound hT)
    | .listRec x sC sz h0 t0 r0 sc sxs, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨z, hZ, h2⟩ := except_bind_ok h1
        obtain ⟨c, hSc, h3⟩ := except_bind_ok h2
        obtain ⟨xs, hXs, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .listRec (elabTy_sound hC) (elabTm_sound hZ) (elabTm_sound hSc) (elabTm_sound hXs)
    | .unOp .cList sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cList (elabTm_sound hA)
    | .leaf (.cS1 sl), _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cS1 (elabLvl_sound hl)
    | .leaf .base, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .base
    | .loop sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨r, hR, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .loop (elabDim_sound hR)
    | .s1Rec x sC sb i sl sx, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨b, hB, h2⟩ := except_bind_ok h1
        obtain ⟨l, hL, h3⟩ := except_bind_ok h2
        obtain ⟨x', hX, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .s1Rec (elabTy_sound hC) (elabTm_sound hB) (elabTm_sound hL) (elabTm_sound hX)
    | .unOp .cSusp sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cSusp (elabTm_sound hA)
    | .leaf .north, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .north
    | .leaf .south, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .south
    | .merid sa sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hR, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .merid (elabTm_sound hA) (elabDim_sound hR)
    | .suspRec x sC sn ss a i sm sx, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨nT, hN, h2⟩ := except_bind_ok h1
        obtain ⟨sT, hS, h3⟩ := except_bind_ok h2
        obtain ⟨m, hM, h4⟩ := except_bind_ok h3
        obtain ⟨x', hX, h5⟩ := except_bind_ok h4
        injection h5 with ht; subst ht
        exact .suspRec (elabTy_sound hC) (elabTm_sound hN) (elabTm_sound hS) (elabTm_sound hM) (elabTm_sound hX)
    | .coeSusp i sA sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hR, h2⟩ := except_bind_ok h1
        obtain ⟨r', hR', h3⟩ := except_bind_ok h2
        obtain ⟨b, hB, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .coeSusp (elabTy_sound hA) (elabDim_sound hR) (elabDim_sound hR') (elabTm_sound hB)
    | .unOp .cTrunc sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cTrunc (elabTm_sound hA)
    | .unOp .inTrunc sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .inTrunc (elabTm_sound hA)
    | .squash sx sy sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨x, hX, h1⟩ := except_bind_ok h
        obtain ⟨y, hY, h2⟩ := except_bind_ok h1
        obtain ⟨r, hR, h3⟩ := except_bind_ok h2
        injection h3 with ht; subst ht
        exact .squash (elabTm_sound hX) (elabTm_sound hY) (elabDim_sound hR)
    | .truncRec x sC a sf ssq sx, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨f, hF, h2⟩ := except_bind_ok h1
        obtain ⟨sq, hSq, h3⟩ := except_bind_ok h2
        obtain ⟨x', hX, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .truncRec (elabTy_sound hC) (elabTm_sound hF) (elabTm_sound hSq) (elabTm_sound hX)
    | .coeTrunc i sA sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hR, h2⟩ := except_bind_ok h1
        obtain ⟨r', hR', h3⟩ := except_bind_ok h2
        obtain ⟨b, hB, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .coeTrunc (elabTy_sound hA) (elabDim_sound hR) (elabDim_sound hR') (elabTm_sound hB)
    | .cId sa sa0 sa1, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, h0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, h1', h3⟩ := except_bind_ok h2
        injection h3 with ht; subst ht
        exact .cId (elabTm_sound hA) (elabTm_sound h0) (elabTm_sound h1')
    | .idIn sφ sp', _, h => by
        simp only [elabTm] at h
        obtain ⟨φ, hφ, h1⟩ := except_bind_ok h
        obtain ⟨p, hP, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .idIn (elabCof_sound hφ) (elabTm_sound hP)
    | .idRec y p sC sA sa0 sd se, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, h0, h2⟩ := except_bind_ok h1
        obtain ⟨C, hC, h3⟩ := except_bind_ok h2
        obtain ⟨dTerm, hD, h4⟩ := except_bind_ok h3
        obtain ⟨e, hE, h5⟩ := except_bind_ok h4
        injection h5 with ht; subst ht
        exact .idRec (elabTy_sound hA) (elabTm_sound h0) (elabTy_sound hC) (elabTm_sound hD) (elabTm_sound hE)
    | .coeId i sA sa0 sa1 sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨a0, h0, h2⟩ := except_bind_ok h1
        obtain ⟨a1, h1', h3⟩ := except_bind_ok h2
        obtain ⟨r, hR, h4⟩ := except_bind_ok h3
        obtain ⟨r', hR', h5⟩ := except_bind_ok h4
        obtain ⟨b, hB, h6⟩ := except_bind_ok h5
        injection h6 with ht; subst ht
        exact .coeId (elabTy_sound hA) (elabTm_sound h0) (elabTm_sound h1')
          (elabDim_sound hR) (elabDim_sound hR') (elabTm_sound hB)
    | .cQuot sa x y sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        obtain ⟨r, hR, h2⟩ := except_bind_ok h1
        injection h2 with ht; subst ht
        exact .cQuot (elabTm_sound hA) (elabTm_sound hR)
    | .unOp .quotIn sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .quotIn (elabTm_sound hA)
    | .quotEq sa0 sa1 srel sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨a0, h0, h1⟩ := except_bind_ok h
        obtain ⟨a1, h1', h2⟩ := except_bind_ok h1
        obtain ⟨rel, hRel, h3⟩ := except_bind_ok h2
        obtain ⟨r, hR, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .quotEq (elabTm_sound h0) (elabTm_sound h1') (elabTm_sound hRel) (elabDim_sound hR)
    | .quotTrunc sx sy sp' sq sr ss, _, h => by
        simp only [elabTm] at h
        obtain ⟨x, hX, h1⟩ := except_bind_ok h
        obtain ⟨y, hY, h2⟩ := except_bind_ok h1
        obtain ⟨p, hP, h3⟩ := except_bind_ok h2
        obtain ⟨q, hQ, h4⟩ := except_bind_ok h3
        obtain ⟨r, hR, h5⟩ := except_bind_ok h4
        obtain ⟨s, hS, h6⟩ := except_bind_ok h5
        injection h6 with ht; subst ht
        exact .quotTrunc (elabTm_sound hX) (elabTm_sound hY) (elabTm_sound hP) (elabTm_sound hQ)
          (elabDim_sound hR) (elabDim_sound hS)
    | .quotRec x sC a sf seq str sx, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨f, hF, h2⟩ := except_bind_ok h1
        obtain ⟨eq, hEq, h3⟩ := except_bind_ok h2
        obtain ⟨tr, hTr, h4⟩ := except_bind_ok h3
        obtain ⟨x', hX, h5⟩ := except_bind_ok h4
        injection h5 with ht; subst ht
        exact .quotRec (elabTy_sound hC) (elabTm_sound hF) (elabTm_sound hEq) (elabTm_sound hTr) (elabTm_sound hX)
    | .coeQuot i sA x y sR sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨R, hR, h2⟩ := except_bind_ok h1
        obtain ⟨r, hDimR, h3⟩ := except_bind_ok h2
        obtain ⟨r', hDimR', h4⟩ := except_bind_ok h3
        obtain ⟨b, hB, h5⟩ := except_bind_ok h4
        injection h5 with ht; subst ht
        exact .coeQuot (elabTy_sound hA) (elabTy_sound hR)
          (elabDim_sound hDimR) (elabDim_sound hDimR') (elabTm_sound hB)
    | .cPushout sa sb sc sf sg, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        obtain ⟨b, hB, h2⟩ := except_bind_ok h1
        obtain ⟨c, hC, h3⟩ := except_bind_ok h2
        obtain ⟨f, hF, h4⟩ := except_bind_ok h3
        obtain ⟨g, hG, h5⟩ := except_bind_ok h4
        injection h5 with ht; subst ht
        exact .cPushout (elabTm_sound hA) (elabTm_sound hB) (elabTm_sound hC)
          (elabTm_sound hF) (elabTm_sound hG)
    | .unOp .inlP sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .inlP (elabTm_sound hA)
    | .unOp .inrP sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨b, hB, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .inrP (elabTm_sound hB)
    | .glueP sf sg sc sr, _, h => by
        simp only [elabTm] at h
        obtain ⟨f, hF, h1⟩ := except_bind_ok h
        obtain ⟨g, hG, h2⟩ := except_bind_ok h1
        obtain ⟨c, hC, h3⟩ := except_bind_ok h2
        obtain ⟨r, hR, h4⟩ := except_bind_ok h3
        injection h4 with ht; subst ht
        exact .glueP (elabTm_sound hF) (elabTm_sound hG) (elabTm_sound hC) (elabDim_sound hR)
    | .pushoutRec x sM a sfl b sfr c i sfg sx, _, h => by
        simp only [elabTm] at h
        obtain ⟨M, hM, h1⟩ := except_bind_ok h
        obtain ⟨fl, hFl, h2⟩ := except_bind_ok h1
        obtain ⟨fr, hFr, h3⟩ := except_bind_ok h2
        obtain ⟨fg, hFg, h4⟩ := except_bind_ok h3
        obtain ⟨x', hX, h5⟩ := except_bind_ok h4
        injection h5 with ht; subst ht
        exact .pushoutRec (elabTy_sound hM) (elabTm_sound hFl) (elabTm_sound hFr)
          (elabTm_sound hFg) (elabTm_sound hX)
    | .coePushout i sA sB sC sf sg sr sr' sb, _, h => by
        simp only [elabTm] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨B, hB, h2⟩ := except_bind_ok h1
        obtain ⟨C, hC, h3⟩ := except_bind_ok h2
        obtain ⟨f, hF, h4⟩ := except_bind_ok h3
        obtain ⟨g, hG, h5⟩ := except_bind_ok h4
        obtain ⟨r, hDimR, h6⟩ := except_bind_ok h5
        obtain ⟨r', hDimR', h7⟩ := except_bind_ok h6
        obtain ⟨b, hBb, h8⟩ := except_bind_ok h7
        injection h8 with ht; subst ht
        exact .coePushout (elabTy_sound hA) (elabTy_sound hB) (elabTy_sound hC)
          (elabTm_sound hF) (elabTm_sound hG)
          (elabDim_sound hDimR) (elabDim_sound hDimR') (elabTm_sound hBb)
    | .emeta _ _ _, _, h | .leaf .empty, _, h | .leaf .unit, _, h | .leaf .bool, _, h | .leaf .nat, _, h
    | .binOp .sum _ _, _, h | .pi _ _ _ _, _, h | .sigma _ _ _, _, h | .pathP _ _ _ _, _, h
    | .leaf (.u _), _, h | .unOp .el _, _, h | .glue _ _ _ _, _, h | .unOp .list _, _, h | .leaf .s1, _, h
    | .unOp .susp _, _, h | .unOp .trunc _, _, h | .id _ _ _, _, h | .quot _ _ _ _, _, h
    | .pushout _ _ _ _ _, _, h => by
        simp [elabTm] at h
end

theorem elabDecl_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {sd : CoreDecl} {d : Decl}
    (h : elabDecl syms curMod impMods sd = .ok d) :
    ElaboratesDecl syms curMod impMods sd d := by
  unfold elabDecl at h
  obtain ⟨u, hDist, h0⟩ := except_bind_ok h
  cases u
  obtain ⟨ty, hTy, h1⟩ := except_bind_ok h0
  have hD := checkDistinctNames_sound hDist
  cases hk : sd.kind with
  | defDecl =>
      cases hb : sd.body with
      | none => rw [hk, hb] at h1; cases h1
      | some sb =>
          rw [hk, hb] at h1
          obtain ⟨body, hBody, h2⟩ := except_bind_ok h1
          injection h2 with hd; subst hd
          exact .defDecl hk hb hD (elabTy_sound hTy) (elabTm_sound hBody)
  | opaqueDecl =>
      cases hb : sd.body with
      | none => rw [hk, hb] at h1; cases h1
      | some sb =>
          rw [hk, hb] at h1
          obtain ⟨body, hBody, h2⟩ := except_bind_ok h1
          injection h2 with hd; subst hd
          exact .opaqueDecl hk hb hD (elabTy_sound hTy) (elabTm_sound hBody)
  | theoremDecl =>
      cases hb : sd.body with
      | none => rw [hk, hb] at h1; cases h1
      | some sb =>
          rw [hk, hb] at h1
          obtain ⟨body, hBody, h2⟩ := except_bind_ok h1
          injection h2 with hd; subst hd
          exact .theoremDecl hk hb hD (elabTy_sound hTy) (elabTm_sound hBody)
  | axiomDecl =>
      cases hb : sd.body with
      | some sb => rw [hk, hb] at h1; cases h1
      | none =>
          rw [hk, hb] at h1
          injection h1 with hd; subst hd
          exact .axiomDecl hk hb hD (elabTy_sound hTy)



end Feijoa.Frontend

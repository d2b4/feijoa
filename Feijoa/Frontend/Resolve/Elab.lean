import Feijoa.Frontend.Resolve.Graph

namespace Feijoa.Frontend

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel

/-! ## 4. Independent Elaboration Relation & Verified Elaborator -/

/-- Declarative dimension elaboration relation. -/
inductive ElabDim (dctx : List Name) : SDim → Dim dctx.length → Prop where
  | zero : ElabDim dctx .zero .zero
  | one : ElabDim dctx .one .one
  | var {x : Name} {i : Fin dctx.length} :
      lookupLocal dctx x = some i → ElabDim dctx (.var x) (.var i)

/-- Declarative Cartesian cofibration elaboration relation. -/
inductive ElabCof : (dctx : List Name) → SCof → Cof dctx.length → Prop where
  | eq {dctx sr ss r s} :
      ElabDim dctx sr r → ElabDim dctx ss s → ElabCof dctx (.eq sr ss) (.ceq r s)
  | or {dctx sa sb a b} :
      ElabCof dctx sa a → ElabCof dctx sb b → ElabCof dctx (.or sa sb) (.cor a b)
  | and {dctx sa sb a b} :
      ElabCof dctx sa a → ElabCof dctx sb b → ElabCof dctx (.and sa sb) (.cand a b)
  | all {dctx i sa a} :
      ElabCof (i :: dctx) sa a → ElabCof dctx (.all i sa) (.call a)

/-- Declarative universe-level elaboration relation against declaration level parameters `lctx`. -/
inductive ElabLvl (lctx : List Name) : SLvl → Lvl → Prop where
  | nat {n} : ElabLvl lctx (.nat n) (.ofNat n)
  | var {x} {i : Fin lctx.length} :
      lookupLocal lctx x = some i → ElabLvl lctx (.var x) (.lvar i.val)
  | succ {sl l} : ElabLvl lctx sl l → ElabLvl lctx (.succ sl) (.succ l)
  | lmax {sa sb a b} :
      ElabLvl lctx sa a → ElabLvl lctx sb b → ElabLvl lctx (.lmax sa sb) (.lmax a b)

/-- Declarative elaboration of a level instantiation list. -/
inductive ElabLvls (lctx : List Name) : List SLvl → List Lvl → Prop where
  | nil : ElabLvls lctx [] []
  | cons {sl sls l ls} :
      ElabLvl lctx sl l → ElabLvls lctx sls ls → ElabLvls lctx (sl :: sls) (l :: ls)

/-- Pairwise distinctness of declaration level parameter names. -/
def DistinctNames : List Name → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ DistinctNames xs

mutual
  /-- Declarative `V1` surface-to-core type elaboration relation. -/
  inductive ElabTy (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) :
      (dctx tctx : List Name) → SExpr → Ty dctx.length tctx.length → Prop where
    | empty {dctx tctx} : ElabTy syms curMod impMods lctx dctx tctx .empty .empty
    | unit {dctx tctx} : ElabTy syms curMod impMods lctx dctx tctx .unit .unit
    | bool {dctx tctx} : ElabTy syms curMod impMods lctx dctx tctx .bool .bool
    | nat {dctx tctx} : ElabTy syms curMod impMods lctx dctx tctx .nat .nat
    | sum {dctx tctx sA sB A B} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx tctx sB B →
        ElabTy syms curMod impMods lctx dctx tctx (.sum sA sB) (.sum A B)
    | pi {dctx tctx x sA sB A B} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sB B →
        ElabTy syms curMod impMods lctx dctx tctx (.pi x sA sB) (.pi A B)
    | sigma {dctx tctx x sA sB A B} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sB B →
        ElabTy syms curMod impMods lctx dctx tctx (.sigma x sA sB) (.sigma A B)
    | pathP {dctx tctx i sA sa0 sa1 A a0 a1} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTm syms curMod impMods lctx dctx tctx sa1 a1 →
        ElabTy syms curMod impMods lctx dctx tctx (.pathP i sA sa0 sa1) (.pathP A a0 a1)
    | u {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTy syms curMod impMods lctx dctx tctx (.u sl) (.u l)
    | el {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTy syms curMod impMods lctx dctx tctx (.el sa) (.el a)
    | glue {dctx tctx sφ sT se sB φ T e B} :
        ElabCof dctx sφ φ →
        ElabTy syms curMod impMods lctx dctx tctx sT T →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTy syms curMod impMods lctx dctx tctx sB B →
        ElabTy syms curMod impMods lctx dctx tctx (.glue sφ sT se sB) (.glue φ T e B)
    | list {dctx tctx sA A} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx tctx (.list sA) (.list A)
    | s1 {dctx tctx} :
        ElabTy syms curMod impMods lctx dctx tctx .s1 .s1
    | susp {dctx tctx sA A} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx tctx (.susp sA) (.susp A)
    | trunc {dctx tctx sA A} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx tctx (.trunc sA) (.trunc A)
    | id {dctx tctx sA sa0 sa1 A a0 a1} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTm syms curMod impMods lctx dctx tctx sa1 a1 →
        ElabTy syms curMod impMods lctx dctx tctx (.id sA sa0 sa1) (.id A a0 a1)
    | quot {dctx tctx sA x y sR A R} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx (y :: x :: tctx) sR R →
        ElabTy syms curMod impMods lctx dctx tctx (.quot sA x y sR) (.quot A R)
    | pushout {dctx tctx sA sB sC sf sg A B C f g} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTy syms curMod impMods lctx dctx tctx sB B →
        ElabTy syms curMod impMods lctx dctx tctx sC C →
        ElabTm syms curMod impMods lctx dctx tctx sf f →
        ElabTm syms curMod impMods lctx dctx tctx sg g →
        ElabTy syms curMod impMods lctx dctx tctx (.pushout sA sB sC sf sg) (.pushout A B C f g)

  /-- Declarative `V1` surface-to-core term elaboration relation. -/
  inductive ElabTm (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) :
      (dctx tctx : List Name) → SExpr → Tm dctx.length tctx.length → Prop where
    | var_local {dctx tctx x idx} :
        lookupLocal tctx x = some idx →
        ElabTm syms curMod impMods lctx dctx tctx (.var x []) (.var idx)
    | var_global {dctx tctx x sls c ls} :
        lookupLocal tctx x = none →
        ResolvesGlobal syms curMod impMods x c →
        ElabLvls lctx sls ls →
        ElabTm syms curMod impMods lctx dctx tctx (.var x sls) (.const c ls)
    | qvar {dctx tctx mod x sls c ls} :
        ResolvesQualGlobal syms curMod impMods mod x c →
        ElabLvls lctx sls ls →
        ElabTm syms curMod impMods lctx dctx tctx (.qvar mod x sls) (.const c ls)
    | emptyRec {dctx tctx x sC st C t} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.emptyRec x sC st) (.emptyRec C t)
    | tt {dctx tctx} : ElabTm syms curMod impMods lctx dctx tctx .tt .tt
    | true {dctx tctx} : ElabTm syms curMod impMods lctx dctx tctx .true .true
    | false {dctx tctx} : ElabTm syms curMod impMods lctx dctx tctx .false .false
    | boolRec {dctx tctx x sC st su0 su1 C t u0 u1} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx su0 u0 →
        ElabTm syms curMod impMods lctx dctx tctx su1 u1 →
        ElabTm syms curMod impMods lctx dctx tctx (.boolRec x sC st su0 su1) (.boolRec C t u0 u1)
    | zero {dctx tctx} : ElabTm syms curMod impMods lctx dctx tctx .zero .zero
    | natLit {dctx tctx} (k : Nat) : ElabTm syms curMod impMods lctx dctx tctx (.natLit k) (.natLit k)
    | succ {dctx tctx st t} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.succ st) (.succ t)
    | natRec {dctx tctx x sC sz k r ss st C z s t} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sz z →
        ElabTm syms curMod impMods lctx dctx (r :: k :: tctx) ss s →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.natRec x sC sz k r ss st) (.natRec C z s t)
    | inl {dctx tctx st t} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.inl st) (.inl t)
    | inr {dctx tctx st t} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.inr st) (.inr t)
    | sumRec {dctx tctx x sC a su b sv st C u v t} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx (a :: tctx) su u →
        ElabTm syms curMod impMods lctx dctx (b :: tctx) sv v →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.sumRec x sC a su b sv st) (.sumRec C u v t)
    | lam {dctx tctx x sA st A t} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTm syms curMod impMods lctx dctx (x :: tctx) st t →
        ElabTm syms curMod impMods lctx dctx tctx (.lam x sA st) (.lam A t)
    | app {dctx tctx sf su f u} :
        ElabTm syms curMod impMods lctx dctx tctx sf f →
        ElabTm syms curMod impMods lctx dctx tctx su u →
        ElabTm syms curMod impMods lctx dctx tctx (.app sf su) (.app f u)
    | pair {dctx tctx st su t u} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx su u →
        ElabTm syms curMod impMods lctx dctx tctx (.pair st su) (.pair t u)
    | fst {dctx tctx sp p} :
        ElabTm syms curMod impMods lctx dctx tctx sp p →
        ElabTm syms curMod impMods lctx dctx tctx (.fst sp) (.fst p)
    | snd {dctx tctx sp p} :
        ElabTm syms curMod impMods lctx dctx tctx sp p →
        ElabTm syms curMod impMods lctx dctx tctx (.snd sp) (.snd p)
    | plam {dctx tctx i st t} :
        ElabTm syms curMod impMods lctx (i :: dctx) tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.plam i st) (.plam t)
    | papp {dctx tctx sp sr p r} :
        ElabTm syms curMod impMods lctx dctx tctx sp p →
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.papp sp sr) (.papp p r)
    | abort {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .abort .abort
    | split {dctx tctx sφ st sψ su φ t ψ u} :
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabCof dctx sψ ψ →
        ElabTm syms curMod impMods lctx dctx tctx su u →
        ElabTm syms curMod impMods lctx dctx tctx (.split sφ st sψ su) (.split φ t ψ u)
    | com {dctx tctx i sA sr sr' sφ j st sb A r r' φ t b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx (j :: dctx) tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.com i sA sr sr' sφ j st sb) (.com A r r' φ t b)
    | fhcom {dctx tctx sA sr sr' sφ j st sb A r r' φ t b} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx (j :: dctx) tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.fhcom sA sr sr' sφ j st sb) (.fhcom A r r' φ t b)
    | coe {dctx tctx i sA sr sr' sb A r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.coe i sA sr sr' sb) (Tm.coe A r r' b)
    | hcom {dctx tctx sA sr sr' sφ j st sb A r r' φ t b} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx (j :: dctx) tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.hcom sA sr sr' sφ j st sb) (Tm.hcom A r r' φ t b)
    | ann {dctx tctx st sA t A} :
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTm syms curMod impMods lctx dctx tctx (.ann st sA) (.ann t A)
    | cEmpty {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cEmpty sl) (.cEmpty l)
    | cUnit {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cUnit sl) (.cUnit l)
    | cBool {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cBool sl) (.cBool l)
    | cNat {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cNat sl) (.cNat l)
    | cU {dctx tctx sl sj l j} :
        ElabLvl lctx sl l →
        ElabLvl lctx sj j →
        ElabTm syms curMod impMods lctx dctx tctx (.cU sl sj) (.cU l j)
    | cSum {dctx tctx sa sb a b} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.cSum sa sb) (.cSum a b)
    | cPi {dctx tctx x sa sb a b} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx (x :: tctx) sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.cPi x sa sb) (.cPi a b)
    | cSigma {dctx tctx x sa sb a b} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx (x :: tctx) sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.cSigma x sa sb) (.cSigma a b)
    | cPathP {dctx tctx i sa sa0 sa1 a a0 a1} :
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTm syms curMod impMods lctx dctx tctx sa1 a1 →
        ElabTm syms curMod impMods lctx dctx tctx (.cPathP i sa sa0 sa1) (.cPathP a a0 a1)
    | cGlue {dctx tctx sφ st se sb φ t e b} :
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.cGlue sφ st se sb) (.cGlue φ t e b)
    | lift {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.lift sa) (.lift a)
    | glueTm {dctx tctx sφ sT se st sB sa φ T e t B a} :
        ElabCof dctx sφ φ →
        ElabTy syms curMod impMods lctx dctx tctx sT T →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTy syms curMod impMods lctx dctx tctx sB B →
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.glueTm sφ sT se st sB sa) (.glueTm φ T e B t a)
    | unglue {dctx tctx sφ se sB sg φ e B g} :
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTy syms curMod impMods lctx dctx tctx sB B →
        ElabTm syms curMod impMods lctx dctx tctx sg g →
        ElabTm syms curMod impMods lctx dctx tctx (.unglue sφ se sB sg) (.unglue φ e B g)
    | nil {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .nil .nil
    | cons {dctx tctx sh st h t} :
        ElabTm syms curMod impMods lctx dctx tctx sh h →
        ElabTm syms curMod impMods lctx dctx tctx st t →
        ElabTm syms curMod impMods lctx dctx tctx (.cons sh st) (.cons h t)
    | listRec {dctx tctx x sC sz h t r sc sxs C z c xs} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sz z →
        ElabTm syms curMod impMods lctx dctx (r :: t :: h :: tctx) sc c →
        ElabTm syms curMod impMods lctx dctx tctx sxs xs →
        ElabTm syms curMod impMods lctx dctx tctx (.listRec x sC sz h t r sc sxs) (.listRec C z c xs)
    | cList {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.cList sa) (.cList a)
    | cS1 {dctx tctx sl l} :
        ElabLvl lctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx (.cS1 sl) (.cS1 l)
    | base {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .base .base
    | loop {dctx tctx sr r} :
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.loop sr) (.loop r)
    | s1Rec {dctx tctx x sC sb i sl sx C b l x'} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sl l →
        ElabTm syms curMod impMods lctx dctx tctx sx x' →
        ElabTm syms curMod impMods lctx dctx tctx (.s1Rec x sC sb i sl sx) (.s1Rec C b l x')
    | cSusp {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.cSusp sa) (.cSusp a)
    | north {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .north .north
    | south {dctx tctx} :
        ElabTm syms curMod impMods lctx dctx tctx .south .south
    | merid {dctx tctx sa sr a r} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.merid sa sr) (.merid a r)
    | suspRec {dctx tctx x sC sn ss a i sm sx C nT sT m x'} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sn nT →
        ElabTm syms curMod impMods lctx dctx tctx ss sT →
        ElabTm syms curMod impMods lctx (i :: dctx) (a :: tctx) sm m →
        ElabTm syms curMod impMods lctx dctx tctx sx x' →
        ElabTm syms curMod impMods lctx dctx tctx (.suspRec x sC sn ss a i sm sx) (.suspRec C nT sT m x')
    | coeSusp {dctx tctx i sA sr sr' sb A r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.coeSusp i sA sr sr' sb) (.coeSusp A r r' b)
    | cTrunc {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.cTrunc sa) (.cTrunc a)
    | inTrunc {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.inTrunc sa) (.inTrunc a)
    | squash {dctx tctx sx sy sr x y r} :
        ElabTm syms curMod impMods lctx dctx tctx sx x →
        ElabTm syms curMod impMods lctx dctx tctx sy y →
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.squash sx sy sr) (.squash x y r)
    | truncRec {dctx tctx x sC a sf ssq sx C f sq x'} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx (a :: tctx) sf f →
        ElabTm syms curMod impMods lctx dctx tctx ssq sq →
        ElabTm syms curMod impMods lctx dctx tctx sx x' →
        ElabTm syms curMod impMods lctx dctx tctx (.truncRec x sC a sf ssq sx) (.truncRec C f sq x')
    | coeTrunc {dctx tctx i sA sr sr' sb A r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.coeTrunc i sA sr sr' sb) (.coeTrunc A r r' b)
    | cId {dctx tctx sa sa0 sa1 a a0 a1} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTm syms curMod impMods lctx dctx tctx sa1 a1 →
        ElabTm syms curMod impMods lctx dctx tctx (.cId sa sa0 sa1) (.cId a a0 a1)
    | idIn {dctx tctx sφ sp φ p} :
        ElabCof dctx sφ φ →
        ElabTm syms curMod impMods lctx dctx tctx sp p →
        ElabTm syms curMod impMods lctx dctx tctx (.idIn sφ sp) (.idIn φ p)
    | idRec {dctx tctx y p sC sA sa0 sd se C A a0 dTerm e} :
        ElabTy syms curMod impMods lctx dctx tctx sA A →
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTy syms curMod impMods lctx dctx (p :: y :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx tctx sd dTerm →
        ElabTm syms curMod impMods lctx dctx tctx se e →
        ElabTm syms curMod impMods lctx dctx tctx (.idRec y p sC sA sa0 sd se) (.idRec A a0 C dTerm e)
    | coeId {dctx tctx i sA sa0 sa1 sr sr' sb A a0 a1 r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sa0 a0 →
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sa1 a1 →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.coeId i sA sa0 sa1 sr sr' sb) (.coeId A a0 a1 r r' b)
    | cQuot {dctx tctx sa x y sr a r} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx (y :: x :: tctx) sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.cQuot sa x y sr) (.cQuot a r)
    | quotIn {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.quotIn sa) (.quotIn a)
    | quotEq {dctx tctx sa0 sa1 srel sr a0 a1 rel r} :
        ElabTm syms curMod impMods lctx dctx tctx sa0 a0 →
        ElabTm syms curMod impMods lctx dctx tctx sa1 a1 →
        ElabTm syms curMod impMods lctx dctx tctx srel rel →
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.quotEq sa0 sa1 srel sr) (.quotEq a0 a1 rel r)
    | quotTrunc {dctx tctx sx sy sp sq sr ss x y p q r s} :
        ElabTm syms curMod impMods lctx dctx tctx sx x →
        ElabTm syms curMod impMods lctx dctx tctx sy y →
        ElabTm syms curMod impMods lctx dctx tctx sp p →
        ElabTm syms curMod impMods lctx dctx tctx sq q →
        ElabDim dctx sr r →
        ElabDim dctx ss s →
        ElabTm syms curMod impMods lctx dctx tctx (.quotTrunc sx sy sp sq sr ss) (.quotTrunc x y p q r s)
    | quotRec {dctx tctx x sC a sf seq str sx C f eq tr x'} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sC C →
        ElabTm syms curMod impMods lctx dctx (a :: tctx) sf f →
        ElabTm syms curMod impMods lctx dctx tctx seq eq →
        ElabTm syms curMod impMods lctx dctx tctx str tr →
        ElabTm syms curMod impMods lctx dctx tctx sx x' →
        ElabTm syms curMod impMods lctx dctx tctx (.quotRec x sC a sf seq str sx) (.quotRec C f eq tr x')
    | coeQuot {dctx tctx i sA x y sR sr sr' sb A R r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabTy syms curMod impMods lctx (i :: dctx) (y :: x :: tctx) sR R →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.coeQuot i sA x y sR sr sr' sb) (.coeQuot A R r r' b)
    | cPushout {dctx tctx sa sb sc sf sg a b c f g} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx sc c →
        ElabTm syms curMod impMods lctx dctx tctx sf f →
        ElabTm syms curMod impMods lctx dctx tctx sg g →
        ElabTm syms curMod impMods lctx dctx tctx (.cPushout sa sb sc sf sg) (.cPushout a b c f g)
    | inlP {dctx tctx sa a} :
        ElabTm syms curMod impMods lctx dctx tctx sa a →
        ElabTm syms curMod impMods lctx dctx tctx (.inlP sa) (.inlP a)
    | inrP {dctx tctx sb b} :
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx (.inrP sb) (.inrP b)
    | glueP {dctx tctx sf sg sc sr f g c r} :
        ElabTm syms curMod impMods lctx dctx tctx sf f →
        ElabTm syms curMod impMods lctx dctx tctx sg g →
        ElabTm syms curMod impMods lctx dctx tctx sc c →
        ElabDim dctx sr r →
        ElabTm syms curMod impMods lctx dctx tctx (.glueP sf sg sc sr) (.glueP f g c r)
    | pushoutRec {dctx tctx x sM a sfl b sfr c i sfg sx M fl fr fg x'} :
        ElabTy syms curMod impMods lctx dctx (x :: tctx) sM M →
        ElabTm syms curMod impMods lctx dctx (a :: tctx) sfl fl →
        ElabTm syms curMod impMods lctx dctx (b :: tctx) sfr fr →
        ElabTm syms curMod impMods lctx (i :: dctx) (c :: tctx) sfg fg →
        ElabTm syms curMod impMods lctx dctx tctx sx x' →
        ElabTm syms curMod impMods lctx dctx tctx
          (.pushoutRec x sM a sfl b sfr c i sfg sx) (.pushoutRec M fl fr fg x')
    | coePushout {dctx tctx i sA sB sC sf sg sr sr' sb A B C f g r r' b} :
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sA A →
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sB B →
        ElabTy syms curMod impMods lctx (i :: dctx) tctx sC C →
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sf f →
        ElabTm syms curMod impMods lctx (i :: dctx) tctx sg g →
        ElabDim dctx sr r →
        ElabDim dctx sr' r' →
        ElabTm syms curMod impMods lctx dctx tctx sb b →
        ElabTm syms curMod impMods lctx dctx tctx
          (.coePushout i sA sB sC sf sg sr sr' sb) (.coePushout A B C f g r r' b)
end

/-- Declarative faithfulness of top-level declaration elaboration: binds the
    declaration's level parameters, statement type, and body/transparency kind. -/
inductive ElaboratesDecl (syms : List SymEntry) (curMod : ModName) (impMods : List ModName) :
    SDecl → Decl → Prop where
  | defDecl {sd : SDecl} {sb : SExpr} {ty : Ty 0 0} {body : Tm 0 0} :
      sd.kind = .defDecl → sd.body = some sb →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams [] [] sd.ty ty →
      ElabTm syms curMod impMods sd.levelParams [] [] sb body →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .defDecl body, sd.levelParams.length⟩
  | opaqueDecl {sd : SDecl} {sb : SExpr} {ty : Ty 0 0} {body : Tm 0 0} :
      sd.kind = .opaqueDecl → sd.body = some sb →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams [] [] sd.ty ty →
      ElabTm syms curMod impMods sd.levelParams [] [] sb body →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .opaqueDecl body, sd.levelParams.length⟩
  | theoremDecl {sd : SDecl} {sb : SExpr} {ty : Ty 0 0} {body : Tm 0 0} :
      sd.kind = .theoremDecl → sd.body = some sb →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams [] [] sd.ty ty →
      ElabTm syms curMod impMods sd.levelParams [] [] sb body →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .opaqueDecl body, sd.levelParams.length⟩
  | axiomDecl {sd : SDecl} {ty : Ty 0 0} :
      sd.kind = .axiomDecl → sd.body = none →
      DistinctNames sd.levelParams →
      ElabTy syms curMod impMods sd.levelParams [] [] sd.ty ty →
      ElaboratesDecl syms curMod impMods sd ⟨ty, .axiomDecl, sd.levelParams.length⟩

/-- Elaborate a surface dimension expression into `Dim dctx.length`. -/
def elabDim (dctx : List Name) (sp : Span) : SDim → Except FrontErr (Dim dctx.length)
  | .zero => .ok .zero
  | .one => .ok .one
  | .var x =>
      match lookupLocal dctx x with
      | some i => .ok (.var i)
      | none => .error (.unknownDimVar sp x)

theorem elabDim_sound {dctx : List Name} {sp : Span} {sr : SDim} {r : Dim dctx.length}
    (h : elabDim dctx sp sr = .ok r) : ElabDim dctx sr r := by
  cases sr with
  | zero => simp [elabDim] at h; subst h; exact .zero
  | one => simp [elabDim] at h; subst h; exact .one
  | var x =>
      simp only [elabDim] at h
      cases hl : lookupLocal dctx x with
      | none => rw [hl] at h; cases h
      | some i => rw [hl] at h; injection h with hr; subst hr; exact .var hl

/-- Elaborate a surface cofibration formula into `Cof dctx.length`. -/
def elabCof (dctx : List Name) (sp : Span) : SCof → Except FrontErr (Cof dctx.length)
  | .eq sr ss => do
      let r ← elabDim dctx sp sr
      let s ← elabDim dctx sp ss
      .ok (.ceq r s)
  | .or sa sb => do
      let a ← elabCof dctx sp sa
      let b ← elabCof dctx sp sb
      .ok (.cor a b)
  | .and sa sb => do
      let a ← elabCof dctx sp sa
      let b ← elabCof dctx sp sb
      .ok (.cand a b)
  | .all i sa => do
      let a ← elabCof (i :: dctx) sp sa
      .ok (.call a)

theorem elabCof_sound {sp : Span} :
    ∀ {dctx : List Name} {sc : SCof} {c : Cof dctx.length},
      elabCof dctx sp sc = .ok c → ElabCof dctx sc c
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
  | _, .all _ _, _, h => by
      simp only [elabCof] at h
      obtain ⟨a, ha, h1⟩ := except_bind_ok h
      injection h1 with hc; subst hc
      exact .all (elabCof_sound ha)

/-- Elaborate a surface universe level expression against declaration level parameters `lctx`. -/
def elabLvl (lctx : List Name) (sp : Span) : SLvl → Except FrontErr Lvl
  | .nat n => .ok (.ofNat n)
  | .var x =>
      match lookupLocal lctx x with
      | some i => .ok (.lvar i.val)
      | none => .error (.unknownLevelVar sp x)
  | .succ sl => do
      let l ← elabLvl lctx sp sl
      .ok (.succ l)
  | .lmax sa sb => do
      let a ← elabLvl lctx sp sa
      let b ← elabLvl lctx sp sb
      .ok (.lmax a b)

theorem elabLvl_sound {lctx : List Name} {sp : Span} :
    ∀ {sl : SLvl} {l : Lvl}, elabLvl lctx sp sl = .ok l → ElabLvl lctx sl l
  | .nat _, _, h => by simp [elabLvl] at h; subst h; exact .nat
  | .var x, _, h => by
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

/-- Elaborate a list of surface universe levels against `lctx`. -/
def elabLvls (lctx : List Name) (sp : Span) : List SLvl → Except FrontErr (List Lvl)
  | [] => .ok []
  | sl :: rest => do
      let l ← elabLvl lctx sp sl
      let ls ← elabLvls lctx sp rest
      .ok (l :: ls)

theorem elabLvls_sound {lctx : List Name} {sp : Span} :
    ∀ {sls : List SLvl} {ls : List Lvl}, elabLvls lctx sp sls = .ok ls → ElabLvls lctx sls ls
  | [], _, h => by simp [elabLvls] at h; subst h; exact .nil
  | _ :: _, _, h => by
      simp only [elabLvls] at h
      obtain ⟨l, hl, h1⟩ := except_bind_ok h
      obtain ⟨ls, hls, h2⟩ := except_bind_ok h1
      injection h2 with hr; subst hr
      exact .cons (elabLvl_sound hl) (elabLvls_sound hls)

private def hasName (x : Name) : List Name → Bool
  | [] => false
  | y :: ys => if x = y then true else hasName x ys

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

/-- Check that declaration level parameters are pairwise distinct. -/
def checkDistinctNames (sp : Span) : List Name → Except FrontErr Unit
  | [] => .ok ()
  | x :: xs =>
      if hasName x xs then .error (.duplicateLevelParam sp x)
      else checkDistinctNames sp xs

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
  /-- Structurally recursive `V1` type elaborator. -/
  def elabTy (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) (sp : Span) (dctx tctx : List Name) :
      SExpr → Except FrontErr (Ty dctx.length tctx.length)
    | .empty => .ok .empty
    | .unit => .ok .unit
    | .bool => .ok .bool
    | .nat => .ok .nat
    | .sum sA sB => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        .ok (.sum A B)
    | .pi x sA sB => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sB
        .ok (.pi A B)
    | .sigma x sA sB => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sB
        .ok (.sigma A B)
    | .pathP i sA sa0 sa1 => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.pathP A a0 a1)
    | .u sl => do
        let l ← elabLvl lctx sp sl
        .ok (.u l)
    | .el sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.el a)
    | .glue sφ sT se sB => do
        let φ ← elabCof dctx sp sφ
        let T ← elabTy syms curMod impMods lctx sp dctx tctx sT
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        .ok (.glue φ T e B)
    | .list sA => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.list A)
    | .s1 => .ok .s1
    | .susp sA => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.susp A)
    | .trunc sA => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.trunc A)
    | .id sA sa0 sa1 => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.id A a0 a1)
    | .quot sA x y sR => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let R ← elabTy syms curMod impMods lctx sp dctx (y :: x :: tctx) sR
        .ok (.quot A R)
    | .pushout sA sB sC sf sg => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        let C ← elabTy syms curMod impMods lctx sp dctx tctx sC
        let f ← elabTm syms curMod impMods lctx sp dctx tctx sf
        let g ← elabTm syms curMod impMods lctx sp dctx tctx sg
        .ok (.pushout A B C f g)
    | _ => .error (.expectedType sp)

  /-- Structurally recursive `V1` term elaborator. -/
  def elabTm (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
      (lctx : List Name) (sp : Span) (dctx tctx : List Name) :
      SExpr → Except FrontErr (Tm dctx.length tctx.length)
    | .var x sls =>
        match lookupLocal tctx x with
        | some idx =>
            match sls with
            | [] => .ok (.var idx)
            | _ :: _ => .error (.expectedTerm sp)
        | none => do
            let c ← resolveGlobal syms curMod impMods sp x
            let ls ← elabLvls lctx sp sls
            .ok (.const c ls)
    | .qvar mod x sls => do
        let c ← resolveQualGlobal syms curMod impMods sp mod x
        let ls ← elabLvls lctx sp sls
        .ok (.const c ls)
    | .emptyRec x sC st => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.emptyRec C t)
    | .tt => .ok .tt
    | .true => .ok .true
    | .false => .ok .false
    | .boolRec x sC st su0 su1 => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let u0 ← elabTm syms curMod impMods lctx sp dctx tctx su0
        let u1 ← elabTm syms curMod impMods lctx sp dctx tctx su1
        .ok (.boolRec C t u0 u1)
    | .zero => .ok .zero
    | .natLit k => .ok (.natLit k)
    | .succ st => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.succ t)
    | .natRec x sC sz k r ss st => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let z ← elabTm syms curMod impMods lctx sp dctx tctx sz
        let s ← elabTm syms curMod impMods lctx sp dctx (r :: k :: tctx) ss
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.natRec C z s t)
    | .inl st => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.inl t)
    | .inr st => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.inr t)
    | .sumRec x sC a su b sv st => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let u ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) su
        let v ← elabTm syms curMod impMods lctx sp dctx (b :: tctx) sv
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.sumRec C u v t)
    | .lam x sA st => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let t ← elabTm syms curMod impMods lctx sp dctx (x :: tctx) st
        .ok (.lam A t)
    | .app sf su => do
        let f ← elabTm syms curMod impMods lctx sp dctx tctx sf
        let u ← elabTm syms curMod impMods lctx sp dctx tctx su
        .ok (.app f u)
    | .pair st su => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let u ← elabTm syms curMod impMods lctx sp dctx tctx su
        .ok (.pair t u)
    | .fst sp' => do
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        .ok (.fst p)
    | .snd sp' => do
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        .ok (.snd p)
    | .plam i st => do
        let t ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx st
        .ok (.plam t)
    | .papp sp' sr => do
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        let r ← elabDim dctx sp sr
        .ok (.papp p r)
    | .abort => .ok .abort
    | .split sφ st sψ su => do
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let ψ ← elabCof dctx sp sψ
        let u ← elabTm syms curMod impMods lctx sp dctx tctx su
        .ok (.split φ t ψ u)
    | .com i sA sr sr' sφ j st sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp (j :: dctx) tctx st
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.com A r r' φ t b)
    | .fhcom sA sr sr' sφ j st sb => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp (j :: dctx) tctx st
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.fhcom A r r' φ t b)
    | .coe i sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (Tm.coe A r r' b)
    | .hcom sA sr sr' sφ j st sb => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp (j :: dctx) tctx st
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (Tm.hcom A r r' φ t b)
    | .ann st sA => do
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        .ok (.ann t A)
    | .cEmpty sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cEmpty l)
    | .cUnit sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cUnit l)
    | .cBool sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cBool l)
    | .cNat sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cNat l)
    | .cU sl sj => do
        let l ← elabLvl lctx sp sl
        let j ← elabLvl lctx sp sj
        .ok (.cU l j)
    | .cSum sa sb => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.cSum a b)
    | .cPi x sa sb => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx (x :: tctx) sb
        .ok (.cPi a b)
    | .cSigma x sa sb => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx (x :: tctx) sb
        .ok (.cSigma a b)
    | .cPathP i sa sa0 sa1 => do
        let a ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sa
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.cPathP a a0 a1)
    | .cGlue sφ st se sb => do
        let φ ← elabCof dctx sp sφ
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.cGlue φ t e b)
    | .lift sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.lift a)
    | .glueTm sφ sT se st sB sa => do
        let φ ← elabCof dctx sp sφ
        let T ← elabTy syms curMod impMods lctx sp dctx tctx sT
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.glueTm φ T e B t a)
    | .unglue sφ se sB sg => do
        let φ ← elabCof dctx sp sφ
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        let B ← elabTy syms curMod impMods lctx sp dctx tctx sB
        let g ← elabTm syms curMod impMods lctx sp dctx tctx sg
        .ok (.unglue φ e B g)
    | .nil => .ok .nil
    | .cons sh st => do
        let h ← elabTm syms curMod impMods lctx sp dctx tctx sh
        let t ← elabTm syms curMod impMods lctx sp dctx tctx st
        .ok (.cons h t)
    | .listRec x sC sz h t r sc sxs => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let z ← elabTm syms curMod impMods lctx sp dctx tctx sz
        let c ← elabTm syms curMod impMods lctx sp dctx (r :: t :: h :: tctx) sc
        let xs ← elabTm syms curMod impMods lctx sp dctx tctx sxs
        .ok (.listRec C z c xs)
    | .cList sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.cList a)
    | .cS1 sl => do
        let l ← elabLvl lctx sp sl
        .ok (.cS1 l)
    | .base => .ok .base
    | .loop sr => do
        let r ← elabDim dctx sp sr
        .ok (.loop r)
    | .s1Rec x sC sb i sl sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        let l ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sl
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.s1Rec C b l x')
    | .cSusp sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.cSusp a)
    | .north => .ok .north
    | .south => .ok .south
    | .merid sa sr => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let r ← elabDim dctx sp sr
        .ok (.merid a r)
    | .suspRec x sC sn ss a i sm sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let nT ← elabTm syms curMod impMods lctx sp dctx tctx sn
        let sT ← elabTm syms curMod impMods lctx sp dctx tctx ss
        let m ← elabTm syms curMod impMods lctx sp (i :: dctx) (a :: tctx) sm
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.suspRec C nT sT m x')
    | .coeSusp i sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeSusp A r r' b)
    | .cTrunc sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.cTrunc a)
    | .inTrunc sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.inTrunc a)
    | .squash sx sy sr => do
        let x ← elabTm syms curMod impMods lctx sp dctx tctx sx
        let y ← elabTm syms curMod impMods lctx sp dctx tctx sy
        let r ← elabDim dctx sp sr
        .ok (.squash x y r)
    | .truncRec x sC a sf ssq sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let f ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) sf
        let sq ← elabTm syms curMod impMods lctx sp dctx tctx ssq
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.truncRec C f sq x')
    | .coeTrunc i sA sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeTrunc A r r' b)
    | .cId sa sa0 sa1 => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        .ok (.cId a a0 a1)
    | .idIn sφ sp' => do
        let φ ← elabCof dctx sp sφ
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        .ok (.idIn φ p)
    | .idRec y p sC sA sa0 sd se => do
        let A ← elabTy syms curMod impMods lctx sp dctx tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let C ← elabTy syms curMod impMods lctx sp dctx (p :: y :: tctx) sC
        let dTerm ← elabTm syms curMod impMods lctx sp dctx tctx sd
        let e ← elabTm syms curMod impMods lctx sp dctx tctx se
        .ok (.idRec A a0 C dTerm e)
    | .coeId i sA sa0 sa1 sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let a0 ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sa1
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeId A a0 a1 r r' b)
    | .cQuot sa x y sr => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let r ← elabTm syms curMod impMods lctx sp dctx (y :: x :: tctx) sr
        .ok (.cQuot a r)
    | .quotIn sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.quotIn a)
    | .quotEq sa0 sa1 srel sr => do
        let a0 ← elabTm syms curMod impMods lctx sp dctx tctx sa0
        let a1 ← elabTm syms curMod impMods lctx sp dctx tctx sa1
        let rel ← elabTm syms curMod impMods lctx sp dctx tctx srel
        let r ← elabDim dctx sp sr
        .ok (.quotEq a0 a1 rel r)
    | .quotTrunc sx sy sp' sq sr ss => do
        let x ← elabTm syms curMod impMods lctx sp dctx tctx sx
        let y ← elabTm syms curMod impMods lctx sp dctx tctx sy
        let p ← elabTm syms curMod impMods lctx sp dctx tctx sp'
        let q ← elabTm syms curMod impMods lctx sp dctx tctx sq
        let r ← elabDim dctx sp sr
        let s ← elabDim dctx sp ss
        .ok (.quotTrunc x y p q r s)
    | .quotRec x sC a sf seq str sx => do
        let C ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sC
        let f ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) sf
        let eq ← elabTm syms curMod impMods lctx sp dctx tctx seq
        let tr ← elabTm syms curMod impMods lctx sp dctx tctx str
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.quotRec C f eq tr x')
    | .coeQuot i sA x y sR sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let R ← elabTy syms curMod impMods lctx sp (i :: dctx) (y :: x :: tctx) sR
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coeQuot A R r r' b)
    | .cPushout sa sb sc sf sg => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        let c ← elabTm syms curMod impMods lctx sp dctx tctx sc
        let f ← elabTm syms curMod impMods lctx sp dctx tctx sf
        let g ← elabTm syms curMod impMods lctx sp dctx tctx sg
        .ok (.cPushout a b c f g)
    | .inlP sa => do
        let a ← elabTm syms curMod impMods lctx sp dctx tctx sa
        .ok (.inlP a)
    | .inrP sb => do
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.inrP b)
    | .glueP sf sg sc sr => do
        let f ← elabTm syms curMod impMods lctx sp dctx tctx sf
        let g ← elabTm syms curMod impMods lctx sp dctx tctx sg
        let c ← elabTm syms curMod impMods lctx sp dctx tctx sc
        let r ← elabDim dctx sp sr
        .ok (.glueP f g c r)
    | .pushoutRec x sM a sfl b sfr c i sfg sx => do
        let M ← elabTy syms curMod impMods lctx sp dctx (x :: tctx) sM
        let fl ← elabTm syms curMod impMods lctx sp dctx (a :: tctx) sfl
        let fr ← elabTm syms curMod impMods lctx sp dctx (b :: tctx) sfr
        let fg ← elabTm syms curMod impMods lctx sp (i :: dctx) (c :: tctx) sfg
        let x' ← elabTm syms curMod impMods lctx sp dctx tctx sx
        .ok (.pushoutRec M fl fr fg x')
    | .coePushout i sA sB sC sf sg sr sr' sb => do
        let A ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sA
        let B ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sB
        let C ← elabTy syms curMod impMods lctx sp (i :: dctx) tctx sC
        let f ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sf
        let g ← elabTm syms curMod impMods lctx sp (i :: dctx) tctx sg
        let r ← elabDim dctx sp sr
        let r' ← elabDim dctx sp sr'
        let b ← elabTm syms curMod impMods lctx sp dctx tctx sb
        .ok (.coePushout A B C f g r r' b)
    | _ => .error (.expectedTerm sp)
end

mutual
  theorem elabTy_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
      {lctx : List Name} {sp : Span} {dctx tctx : List Name} :
      ∀ {se : SExpr} {A : Ty dctx.length tctx.length},
        elabTy syms curMod impMods lctx sp dctx tctx se = .ok A →
        ElabTy syms curMod impMods lctx dctx tctx se A
    | .empty, _, h => by simp [elabTy] at h; subst h; exact .empty
    | .unit, _, h => by simp [elabTy] at h; subst h; exact .unit
    | .bool, _, h => by simp [elabTy] at h; subst h; exact .bool
    | .nat, _, h => by simp [elabTy] at h; subst h; exact .nat
    | .sum sA sB, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        obtain ⟨B, hB, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .sum (elabTy_sound hA) (elabTy_sound hB)
    | .pi x sA sB, _, h => by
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
    | .u sl, _, h => by
        simp only [elabTy] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .u (elabLvl_sound hl)
    | .el sa, _, h => by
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
    | .list sA, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .list (elabTy_sound hA)
    | .s1, _, h => by simp [elabTy] at h; subst h; exact .s1
    | .susp sA, _, h => by
        simp only [elabTy] at h
        obtain ⟨A, hA, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .susp (elabTy_sound hA)
    | .trunc sA, _, h => by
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
    | .var _ _, _, h | .qvar _ _ _, _, h | .emptyRec _ _ _, _, h | .tt, _, h
    | .true, _, h | .false, _, h | .boolRec _ _ _ _ _, _, h | .zero, _, h | .natLit _, _, h
    | .succ _, _, h | .natRec _ _ _ _ _ _ _, _, h | .inl _, _, h | .inr _, _, h
    | .sumRec _ _ _ _ _ _ _, _, h | .lam _ _ _, _, h | .app _ _, _, h
    | .pair _ _, _, h | .fst _, _, h | .snd _, _, h | .plam _ _, _, h
    | .papp _ _, _, h | .abort, _, h | .split _ _ _ _, _, h
    | .com _ _ _ _ _ _ _ _, _, h | .fhcom _ _ _ _ _ _ _, _, h
    | .coe _ _ _ _ _, _, h | .hcom _ _ _ _ _ _ _, _, h | .ann _ _, _, h
    | .cEmpty _, _, h | .cUnit _, _, h | .cBool _, _, h | .cNat _, _, h
    | .cU _ _, _, h | .cSum _ _, _, h | .cPi _ _ _, _, h | .cSigma _ _ _, _, h
    | .cPathP _ _ _ _, _, h | .cGlue _ _ _ _, _, h | .lift _, _, h
    | .glueTm _ _ _ _ _ _, _, h | .unglue _ _ _ _, _, h
    | .nil, _, h | .cons _ _, _, h | .listRec _ _ _ _ _ _ _ _, _, h | .cList _, _, h
    | .cS1 _, _, h | .base, _, h | .loop _, _, h | .s1Rec _ _ _ _ _ _, _, h
    | .cSusp _, _, h | .north, _, h | .south, _, h | .merid _ _, _, h
    | .suspRec _ _ _ _ _ _ _ _, _, h | .coeSusp _ _ _ _ _, _, h
    | .cTrunc _, _, h | .inTrunc _, _, h | .squash _ _ _, _, h
    | .truncRec _ _ _ _ _ _, _, h | .coeTrunc _ _ _ _ _, _, h
    | .cId _ _ _, _, h | .idIn _ _, _, h
    | .idRec _ _ _ _ _ _ _, _, h | .coeId _ _ _ _ _ _ _, _, h
    | .cQuot _ _ _ _, _, h | .quotIn _, _, h | .quotEq _ _ _ _, _, h
    | .quotTrunc _ _ _ _ _ _, _, h | .quotRec _ _ _ _ _ _ _, _, h
    | .coeQuot _ _ _ _ _ _ _ _, _, h
    | .cPushout _ _ _ _ _, _, h | .inlP _, _, h | .inrP _, _, h | .glueP _ _ _ _, _, h
    | .pushoutRec _ _ _ _ _ _ _ _ _ _, _, h | .coePushout _ _ _ _ _ _ _ _ _, _, h => by
        simp [elabTy] at h

  theorem elabTm_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
      {lctx : List Name} {sp : Span} {dctx tctx : List Name} :
      ∀ {se : SExpr} {t : Tm dctx.length tctx.length},
        elabTm syms curMod impMods lctx sp dctx tctx se = .ok t →
        ElabTm syms curMod impMods lctx dctx tctx se t
    | .var x sls, _, h => by
        simp only [elabTm] at h
        cases hl : lookupLocal tctx x with
        | some idx =>
            rw [hl] at h
            cases sls with
            | nil =>
                injection h with ht; subst ht
                exact .var_local hl
            | cons _ _ => cases h
        | none =>
            rw [hl] at h
            obtain ⟨c, hc, h1⟩ := except_bind_ok h
            obtain ⟨ls, hls, h2⟩ := except_bind_ok h1
            injection h2 with ht; subst ht
            exact .var_global hl (resolveGlobal_sound hc) (elabLvls_sound hls)
    | .qvar mod x sls, _, h => by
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
    | .tt, _, h => by simp [elabTm] at h; subst h; exact .tt
    | .true, _, h => by simp [elabTm] at h; subst h; exact .true
    | .false, _, h => by simp [elabTm] at h; subst h; exact .false
    | .boolRec x sC st su0 su1, _, h => by
        simp only [elabTm] at h
        obtain ⟨C, hC, h1⟩ := except_bind_ok h
        obtain ⟨t, ht, h2⟩ := except_bind_ok h1
        obtain ⟨u0, hu0, h3⟩ := except_bind_ok h2
        obtain ⟨u1, hu1, h4⟩ := except_bind_ok h3
        injection h4 with hE; subst hE
        exact .boolRec (elabTy_sound hC) (elabTm_sound ht) (elabTm_sound hu0) (elabTm_sound hu1)
    | .zero, _, h => by simp [elabTm] at h; subst h; exact .zero
    | .natLit _, _, h => by simp [elabTm] at h; subst h; exact .natLit _
    | .succ st, _, h => by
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
    | .inl st, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .inl (elabTm_sound ht)
    | .inr st, _, h => by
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
    | .app sf su, _, h => by
        simp only [elabTm] at h
        obtain ⟨f, hf, h1⟩ := except_bind_ok h
        obtain ⟨u, hu, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .app (elabTm_sound hf) (elabTm_sound hu)
    | .pair st su, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        obtain ⟨u, hu, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .pair (elabTm_sound ht) (elabTm_sound hu)
    | .fst sp', _, h => by
        simp only [elabTm] at h
        obtain ⟨p, hp, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .fst (elabTm_sound hp)
    | .snd sp', _, h => by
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
    | .abort, _, h => by simp [elabTm] at h; subst h; exact .abort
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
    | .ann st sA, _, h => by
        simp only [elabTm] at h
        obtain ⟨t, ht, h1⟩ := except_bind_ok h
        obtain ⟨A, hA, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .ann (elabTm_sound ht) (elabTy_sound hA)
    | .cEmpty sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cEmpty (elabLvl_sound hl)
    | .cUnit sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cUnit (elabLvl_sound hl)
    | .cBool sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cBool (elabLvl_sound hl)
    | .cNat sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with hE; subst hE
        exact .cNat (elabLvl_sound hl)
    | .cU sl sj, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        obtain ⟨j, hj, h2⟩ := except_bind_ok h1
        injection h2 with hE; subst hE
        exact .cU (elabLvl_sound hl) (elabLvl_sound hj)
    | .cSum sa sb, _, h => by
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
    | .lift sa, _, h => by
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
    | .nil, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .nil
    | .cons sh st, _, h => by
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
    | .cList sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cList (elabTm_sound hA)
    | .cS1 sl, _, h => by
        simp only [elabTm] at h
        obtain ⟨l, hl, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cS1 (elabLvl_sound hl)
    | .base, _, h => by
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
    | .cSusp sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cSusp (elabTm_sound hA)
    | .north, _, h => by
        simp only [elabTm] at h; injection h with ht; subst ht; exact .north
    | .south, _, h => by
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
    | .cTrunc sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .cTrunc (elabTm_sound hA)
    | .inTrunc sa, _, h => by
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
    | .quotIn sa, _, h => by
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
    | .inlP sa, _, h => by
        simp only [elabTm] at h
        obtain ⟨a, hA, h1⟩ := except_bind_ok h
        injection h1 with ht; subst ht
        exact .inlP (elabTm_sound hA)
    | .inrP sb, _, h => by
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
    | .empty, _, h | .unit, _, h | .bool, _, h | .nat, _, h
    | .sum _ _, _, h | .pi _ _ _, _, h | .sigma _ _ _, _, h | .pathP _ _ _ _, _, h
    | .u _, _, h | .el _, _, h | .glue _ _ _ _, _, h | .list _, _, h | .s1, _, h
    | .susp _, _, h | .trunc _, _, h | .id _ _ _, _, h | .quot _ _ _ _, _, h
    | .pushout _ _ _ _ _, _, h => by
        simp [elabTm] at h
end

/-- Elaborate a top-level surface declaration into a core `Decl`. -/
def elabDecl (syms : List SymEntry) (curMod : ModName) (impMods : List ModName)
    (sd : SDecl) : Except FrontErr Decl := do
  checkDistinctNames sd.span sd.levelParams
  let lctx := sd.levelParams
  let ty ← elabTy syms curMod impMods lctx sd.span [] [] sd.ty
  match sd.kind, sd.body with
  | .defDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span [] [] sb
      .ok ⟨ty, .defDecl body, lctx.length⟩
  | .opaqueDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span [] [] sb
      .ok ⟨ty, .opaqueDecl body, lctx.length⟩
  | .theoremDecl, some sb => do
      let body ← elabTm syms curMod impMods lctx sd.span [] [] sb
      .ok ⟨ty, .opaqueDecl body, lctx.length⟩
  | .axiomDecl, none =>
      .ok ⟨ty, .axiomDecl, lctx.length⟩
  | _, _ => .error (.expectedTerm sd.span)

theorem elabDecl_sound {syms : List SymEntry} {curMod : ModName} {impMods : List ModName}
    {sd : SDecl} {d : Decl}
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

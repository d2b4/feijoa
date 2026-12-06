import Feijoa.Frontend.AST

/-!
# Canonical `V1` Pretty-Printer (`Feijoa.Frontend.V2.PrettyV1`)

Renders elaborated canonical `V1` `SModule` AST back to `V1` `.fj` source text for
`feijoa check --emit-v1` and the cache's `v1Source`. No theorem says the output parses back
(issue #150); every caller that writes it goes through `prettySModuleChecked`
(`PrettyV1Check.lean`), which re-parses it and refuses text that does not give back the module.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

def ppName (n : Name) : String := String.ofList n

def ppModName (m : ModName) : String :=
  String.intercalate "." (m.map ppName)

def ppSDim : SDim → String
  | .zero => "0"
  | .one => "1"
  | .var x => ppName x

def ppSLvlCore (wrap : Bool) : SLvl → String
  | .nat n => toString n
  | .var x => ppName x
  | .succ l =>
      let raw := s!"succ {ppSLvlCore true l}"
      if wrap then s!"({raw})" else raw
  | .lmax a b =>
      let raw := s!"max {ppSLvlCore true a} {ppSLvlCore true b}"
      if wrap then s!"({raw})" else raw

def ppSLvlAtom (l : SLvl) : String := ppSLvlCore true l
def ppSLvlExpr (l : SLvl) : String := ppSLvlCore false l

def ppSLvlInst (ls : List SLvl) : String :=
  if ls.isEmpty then ""
  else ".{" ++ String.intercalate ", " (ls.map ppSLvlExpr) ++ "}"

def ppSLvlParams (ps : List Name) : String :=
  if ps.isEmpty then ""
  else ".{" ++ String.intercalate ", " (ps.map ppName) ++ "}"

def ppSCof : SCof → String
  | .eq r s => s!"{ppSDim r} = {ppSDim s}"
  | .or a b => s!"({ppSCof a} \\/ {ppSCof b})"
  | .and a b => s!"({ppSCof a} /\\ {ppSCof b})"
  | .all i a => s!"(forall {ppName i}. {ppSCof a})"

/-- Check whether an `SExpr` prints as a bare `V1` atom without outer parentheses. -/
def isBareV1Atom : SExpr → Bool
  | .empty | .unit | .bool | .nat | .s1 | .tt | .true | .false | .zero | .natLit _
  | .nil | .base | .north | .south | .abort | .var _ _ | .qvar _ _ _ | .pair _ _ | .ann _ _ => true
  | _ => false

/-- Structurally recursive canonical `V1` expression printer (`wrap = true` adds `(...)` for compound atoms). -/
def ppSExprCore (wrap : Bool) (e : SExpr) : String :=
  let raw : String :=
    match e with
    | .empty => "Empty" | .unit => "Unit" | .bool => "Bool" | .nat => "Nat" | .s1 => "S1"
    | .u l => s!"U {ppSLvlAtom l}" | .el a => s!"El {ppSExprCore true a}" | .lift a => s!"lift {ppSExprCore true a}"
    | .sum A B => s!"Sum {ppSExprCore true A} {ppSExprCore true B}"
    | .list A => s!"List {ppSExprCore true A}"
    | .pi x A B => s!"Pi ({ppName x} : {ppSExprCore false A}) -> {ppSExprCore false B}"
    | .sigma x A B => s!"Sigma ({ppName x} : {ppSExprCore false A}) * {ppSExprCore false B}"
    | .pathP i A a0 a1 => s!"PathP ({ppName i}. {ppSExprCore false A}) {ppSExprCore true a0} {ppSExprCore true a1}"
    | .glue φ T e B => s!"Glue [{ppSCof φ} -> ({ppSExprCore false T}, {ppSExprCore false e})] {ppSExprCore true B}"
    | .cEmpty l => s!"cEmpty {ppSLvlAtom l}" | .cUnit l => s!"cUnit {ppSLvlAtom l}" | .cBool l => s!"cBool {ppSLvlAtom l}"
    | .cNat l => s!"cNat {ppSLvlAtom l}" | .cS1 l => s!"cS1 {ppSLvlAtom l}" | .cU l j => s!"cU {ppSLvlAtom l} {ppSLvlAtom j}"
    | .cSum a b => s!"cSum {ppSExprCore true a} {ppSExprCore true b}"
    | .cList a => s!"cList {ppSExprCore true a}"
    | .cPi x a b => s!"cPi ({ppName x} : {ppSExprCore false a}) -> {ppSExprCore false b}"
    | .cSigma x a b => s!"cSigma ({ppName x} : {ppSExprCore false a}) * {ppSExprCore false b}"
    | .cPathP i a a0 a1 => s!"cPathP ({ppName i}. {ppSExprCore false a}) {ppSExprCore true a0} {ppSExprCore true a1}"
    | .cGlue φ t e b => s!"cGlue [{ppSCof φ} -> ({ppSExprCore false t}, {ppSExprCore false e})] {ppSExprCore true b}"
    | .var x ls => s!"{ppName x}{ppSLvlInst ls}" | .qvar m x ls => s!"{ppModName m}.{ppName x}{ppSLvlInst ls}"
    | .tt => "tt" | .true => "true" | .false => "false" | .zero => "zero"
    | .natLit k => toString k
    | .nil => "nil" | .base => "base" | .abort => "abort"
    | .succ t => s!"succ {ppSExprCore true t}"
    | .inl t => s!"inl {ppSExprCore true t}"
    | .inr t => s!"inr {ppSExprCore true t}"
    | .cons h t => s!"cons {ppSExprCore true h} {ppSExprCore true t}"
    | .loop r => s!"loop {ppSDim r}"
    | .lam x A b => s!"fun ({ppName x} : {ppSExprCore false A}) => {ppSExprCore false b}"
    | .app f u => s!"{ppSExprCore true f} {ppSExprCore true u}"
    | .pair a b => s!"({ppSExprCore false a}, {ppSExprCore false b})"
    | .fst p => s!"fst {ppSExprCore true p}" | .snd p => s!"snd {ppSExprCore true p}"
    | .plam i t => s!"<{ppName i}> {ppSExprCore false t}"
    | .papp p r => s!"{ppSExprCore true p} @ {ppSDim r}"
    | .ann t A => s!"({ppSExprCore false t} : {ppSExprCore false A})"
    | .split φ t ψ u => s!"split [{ppSCof φ} -> {ppSExprCore false t} | {ppSCof ψ} -> {ppSExprCore false u}]"
    | .com i A r r' φ j t b =>
        s!"com ({ppName i}. {ppSExprCore false A}) {ppSDim r} {ppSDim r'} [{ppSCof φ} -> {ppName j}. {ppSExprCore false t}] {ppSExprCore true b}"
    | .fhcom A r r' φ j t b =>
        s!"fhcom {ppSExprCore true A} {ppSDim r} {ppSDim r'} [{ppSCof φ} -> {ppName j}. {ppSExprCore false t}] {ppSExprCore true b}"
    | .coe i A r r' b => s!"coe ({ppName i}. {ppSExprCore false A}) {ppSDim r} {ppSDim r'} {ppSExprCore true b}"
    | .hcom A r r' φ j t b =>
        s!"hcom {ppSExprCore true A} {ppSDim r} {ppSDim r'} [{ppSCof φ} -> {ppName j}. {ppSExprCore false t}] {ppSExprCore true b}"
    | .glueTm φ T e t B a =>
        s!"glue [{ppSCof φ} -> ({ppSExprCore false T}, {ppSExprCore false e}, {ppSExprCore false t})] {ppSExprCore true B} {ppSExprCore true a}"
    | .unglue φ e B g => s!"unglue [{ppSCof φ} -> {ppSExprCore false e}] {ppSExprCore true B} {ppSExprCore true g}"
    | .emptyRec x C t => s!"emptyRec ({ppName x}. {ppSExprCore false C}) {ppSExprCore true t}"
    | .boolRec x C t u0 u1 =>
        s!"boolRec ({ppName x}. {ppSExprCore false C}) {ppSExprCore true t} {ppSExprCore true u0} {ppSExprCore true u1}"
    | .natRec x C z k r s t =>
        s!"natRec ({ppName x}. {ppSExprCore false C}) {ppSExprCore true z} ({ppName k} {ppName r}. {ppSExprCore false s}) {ppSExprCore true t}"
    | .sumRec x C a u b v t =>
        s!"sumRec ({ppName x}. {ppSExprCore false C}) ({ppName a}. {ppSExprCore false u}) ({ppName b}. {ppSExprCore false v}) {ppSExprCore true t}"
    | .listRec x C z h t r c xs =>
        s!"listRec ({ppName x}. {ppSExprCore false C}) {ppSExprCore true z} ({ppName h} {ppName t} {ppName r}. {ppSExprCore false c}) {ppSExprCore true xs}"
    | .s1Rec x C b i l sc =>
        s!"s1Rec ({ppName x}. {ppSExprCore false C}) {ppSExprCore true b} ({ppName i}. {ppSExprCore false l}) {ppSExprCore true sc}"
    | .susp A => s!"Susp {ppSExprCore true A}"
    | .cSusp a => s!"cSusp {ppSExprCore true a}"
    | .north => "north"
    | .south => "south"
    | .merid a r => s!"merid {ppSExprCore true a} {ppSDim r}"
    | .suspRec x C nT sT a i m sc =>
        s!"suspRec ({ppName x}. {ppSExprCore false C}) {ppSExprCore true nT} {ppSExprCore true sT} ({ppName a} {ppName i}. {ppSExprCore false m}) {ppSExprCore true sc}"
    | .coeSusp i A r r' b =>
        s!"coeSusp ({ppName i}. {ppSExprCore false A}) {ppSDim r} {ppSDim r'} {ppSExprCore true b}"
    | .trunc A => s!"Trunc {ppSExprCore true A}"
    | .cTrunc a => s!"cTrunc {ppSExprCore true a}"
    | .inTrunc a => s!"inTrunc {ppSExprCore true a}"
    | .squash x y r => s!"squash {ppSExprCore true x} {ppSExprCore true y} {ppSDim r}"
    | .truncRec x C a f sq sc =>
        s!"truncRec ({ppName x}. {ppSExprCore false C}) ({ppName a}. {ppSExprCore false f}) {ppSExprCore true sq} {ppSExprCore true sc}"
    | .coeTrunc i A r r' b =>
        s!"coeTrunc ({ppName i}. {ppSExprCore false A}) {ppSDim r} {ppSDim r'} {ppSExprCore true b}"
    | .id A a0 a1 => s!"Id {ppSExprCore true A} {ppSExprCore true a0} {ppSExprCore true a1}"
    | .cId a a0 a1 => s!"cId {ppSExprCore true a} {ppSExprCore true a0} {ppSExprCore true a1}"
    | .idIn φ p => s!"idIn [{ppSCof φ}] {ppSExprCore true p}"
    | .idRec y p C A a0 d e =>
        s!"idRec ({ppName y} {ppName p}. {ppSExprCore false C}) {ppSExprCore true A} {ppSExprCore true a0} {ppSExprCore true d} {ppSExprCore true e}"
    | .coeId i A a0 a1 r r' b =>
        s!"coeId ({ppName i}. {ppSExprCore false A}, {ppSExprCore false a0}, {ppSExprCore false a1}) {ppSDim r} {ppSDim r'} {ppSExprCore true b}"
    | .quot A x y R =>
        s!"Quot {ppSExprCore true A} ({ppName x} {ppName y}. {ppSExprCore false R})"
    | .cQuot a x y r =>
        s!"cQuot {ppSExprCore true a} ({ppName x} {ppName y}. {ppSExprCore false r})"
    | .quotIn a => s!"quotIn {ppSExprCore true a}"
    | .quotEq a0 a1 rel r =>
        s!"quotEq {ppSExprCore true a0} {ppSExprCore true a1} {ppSExprCore true rel} {ppSDim r}"
    | .quotTrunc x y p q r s =>
        s!"quotTrunc {ppSExprCore true x} {ppSExprCore true y} {ppSExprCore true p} {ppSExprCore true q} {ppSDim r} {ppSDim s}"
    | .quotRec x C a f eq tr sc =>
        s!"quotRec ({ppName x}. {ppSExprCore false C}) ({ppName a}. {ppSExprCore false f}) {ppSExprCore true eq} {ppSExprCore true tr} {ppSExprCore true sc}"
    | .coeQuot i A x y R r r' b =>
        s!"coeQuot ({ppName i}. {ppSExprCore false A}, ({ppName x} {ppName y}. {ppSExprCore false R})) {ppSDim r} {ppSDim r'} {ppSExprCore true b}"
    | .pushout A B C f g =>
        s!"Pushout {ppSExprCore true A} {ppSExprCore true B} {ppSExprCore true C} {ppSExprCore true f} {ppSExprCore true g}"
    | .cPushout a b c f g =>
        s!"cPushout {ppSExprCore true a} {ppSExprCore true b} {ppSExprCore true c} {ppSExprCore true f} {ppSExprCore true g}"
    | .inlP a => s!"inlP {ppSExprCore true a}"
    | .inrP b => s!"inrP {ppSExprCore true b}"
    | .glueP f g c r =>
        s!"glueP {ppSExprCore true f} {ppSExprCore true g} {ppSExprCore true c} {ppSDim r}"
    | .pushoutRec x M a fl b fr c i fg sc =>
        s!"pushoutRec ({ppName x}. {ppSExprCore false M}) ({ppName a}. {ppSExprCore false fl}) ({ppName b}. {ppSExprCore false fr}) ({ppName c} {ppName i}. {ppSExprCore false fg}) {ppSExprCore true sc}"
    | .coePushout i A B C f g r r' b =>
        s!"coePushout ({ppName i}. {ppSExprCore false A}, {ppSExprCore false B}, {ppSExprCore false C}, {ppSExprCore false f}, {ppSExprCore false g}) {ppSDim r} {ppSDim r'} {ppSExprCore true b}"
  if wrap && !isBareV1Atom e then s!"({raw})" else raw

def prettySExpr (e : SExpr) : String := ppSExprCore false e

def prettySDecl (d : SDecl) : String :=
  let kw := match d.kind with
    | .defDecl => "def" | .opaqueDecl => "opaque" | .theoremDecl => "theorem" | .axiomDecl => "axiom"
  let lps := ppSLvlParams d.levelParams
  match d.body with
  | none => s!"{kw} {ppName d.name}{lps} : {prettySExpr d.ty}"
  | some b => s!"{kw} {ppName d.name}{lps} : {prettySExpr d.ty} :=\n  {prettySExpr b}"

def prettySModule (m : SModule) : String :=
  let hdr := s!"module {ppModName m.name}\n\n"
  let imps := String.join (m.imports.map fun (_, imp) => s!"import {ppModName imp}\n")
  let ds := String.intercalate "\n\n" (m.decls.map prettySDecl)
  hdr ++ imps ++ (if imps.isEmpty then "" else "\n") ++ ds ++ "\n"

def prettySModules (mods : List SModule) : String :=
  String.intercalate "\n" (mods.map prettySModule)

end Feijoa.Frontend.V2

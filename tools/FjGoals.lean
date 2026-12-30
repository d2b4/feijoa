import Feijoa.CLI.ObjectFiles

/-!
# Two Tests on One Module: the Goal Pass, and the Names in Printed Core (`fj-goals`)

`feijoa check` and `feijoa check --goals` must accept the same modules (issue #414). They elaborate a
module in the same way, except that the goal pass records open goals where the other fails. This runs
the goal pass on one module, given the interface file that `feijoa elaborate` wrote for it. It fails if the
pass rejects the module, reports a goal, or gives importers another interface. The interface file may have
been written without the proofs (`--statements`), so run this only after `feijoa elaborate` has accepted the
whole module. Otherwise a wrong proof looks like a disagreement between the two.

The Bazel build (`bazel/feijoa.bzl`) runs it on every module of the library and the examples. Since the
interfaces agree module by module, the goal pass over a module with all its imports should see what it
saw here. That rests on a module getting the same answer inside a larger load as alone, which is tested
(`FeijoaTests/Surface/ImportLocality.lean`) and not proved. So the weekly run also compares the two commands
on the whole library (`tests/goal_parity.py --whole`).

It also tests the names that `--emit-core` shows for the variables of core, which are numbers
(ADR-31). Every statement and body in the module's core file must read back as the same term. This is
tried with the author's names, and with names chosen to clash: all binders with one name, all `_`, and all
with the name of a declaration of the module. `--emit-core` makes the same comparison and refuses to print a
module that fails it, so a mistake in choosing names would show there as a refusal. This finds it
earlier, on names that no author wrote.

Usage: `fj-goals <output> <source> <its interface file> <its core file> [<interface file of an import>]...`
-/

open Feijoa.CLI Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.Frontend.ObjectFile

/-- What the goal pass finds wrong with the module, if anything. -/
def disagreement (source : String) (own : ByteArray) (imported : List Interface) : Option String :=
  let result : Except ElabErr (List DisplayGoal × Interface) := do
    let m ← (parseSurfaceChars source.toList).mapError .parse
    let imports := m.imports.map Prod.snd
    let blocks ← blocksOf imported m.name imports
    let (goals, block) ← (inspectSurfaceBlockGoals ({} : ElaborateArgs).fuel blocks m).mapError .elab
    .ok (goals, { name := m.name, imports, globals := block.globals })
  match result with
  | .error e => some s!"the goal pass rejects it: {(diagnosticOfElabErr e).renderHuman}"
  | .ok (goals@(_ :: _), _) => some s!"the goal pass reports goals:\n{renderGoalsHuman goals}"
  | .ok ([], interface) =>
      if (encodeInterface interface).any (· == own) then none
      else some "the goal pass gives importers another interface than feijoa elaborate"

/-- `t` with the name `v` on every term binder and `d` on every dimension binder. -/
def withNames (v d : Name) (t : ETm) : ETm :=
  let rec go : ETm → ETm
    | .leaf k => .leaf k | .lvar i => .lvar i | .loop r => .loop r
    | .unOp o a => .unOp o (go a) | .binOp o a b => .binOp o (go a) (go b)
    | .merid a r => .merid (go a) r | .squash a b r => .squash (go a) (go b) r
    | .pi m _ A B => .pi m v (go A) (go B) | .sigma _ A B => .sigma v (go A) (go B)
    | .cPi _ A B => .cPi v (go A) (go B) | .cSigma _ A B => .cSigma v (go A) (go B)
    | .lam _ A b => .lam v (go A) (go b) | .plam _ b => .plam d (go b) | .papp p r => .papp (go p) r
    | .pathP _ A a b => .pathP d (go A) (go a) (go b) | .cPathP _ A a b => .cPathP d (go A) (go a) (go b)
    | .id A a b => .id (go A) (go a) (go b) | .cId A a b => .cId (go A) (go a) (go b) | .idIn φ p => .idIn φ (go p)
    | .quot A _ _ R => .quot (go A) v v (go R) | .cQuot A _ _ R => .cQuot (go A) v v (go R)
    | .quotEq a b s r => .quotEq (go a) (go b) (go s) r
    | .quotTrunc a b p q r s => .quotTrunc (go a) (go b) (go p) (go q) r s
    | .pushout A B C f g => .pushout (go A) (go B) (go C) (go f) (go g)
    | .cPushout A B C f g => .cPushout (go A) (go B) (go C) (go f) (go g)
    | .glueP f g c r => .glueP (go f) (go g) (go c) r | .split φ t ψ u => .split φ (go t) ψ (go u)
    | .glue φ T e B => .glue φ (go T) (go e) (go B) | .cGlue φ T e B => .cGlue φ (go T) (go e) (go B)
    | .glueTm φ T e t B a => .glueTm φ (go T) (go e) (go t) (go B) (go a)
    | .unglue φ e B g => .unglue φ (go e) (go B) (go g)
    | .com _ A r s φ _ t b => .com d (go A) r s φ d (go t) (go b)
    | .hcom A r s φ _ t b => .hcom (go A) r s φ d (go t) (go b)
    | .fhcom A r s φ _ t b => .fhcom (go A) r s φ d (go t) (go b)
    | .coe _ A r s b => .coe d (go A) r s (go b) | .coeSusp _ A r s b => .coeSusp d (go A) r s (go b)
    | .coeTrunc _ A r s b => .coeTrunc d (go A) r s (go b)
    | .coeId _ A x y r s b => .coeId d (go A) (go x) (go y) r s (go b)
    | .coeQuot _ A _ _ R r s b => .coeQuot d (go A) v v (go R) r s (go b)
    | .coePushout _ A B C f g r s b => .coePushout d (go A) (go B) (go C) (go f) (go g) r s (go b)
    | .emptyRec _ C t => .emptyRec v (go C) (go t)
    | .boolRec _ C t u w => .boolRec v (go C) (go t) (go u) (go w)
    | .natRec _ C z _ _ s t => .natRec v (go C) (go z) v v (go s) (go t)
    | .sumRec _ C _ u _ w t => .sumRec v (go C) v (go u) v (go w) (go t)
    | .listRec _ C z _ _ _ c l => .listRec v (go C) (go z) v v v (go c) (go l)
    | .s1Rec _ C b _ l t => .s1Rec v (go C) (go b) d (go l) (go t)
    | .suspRec _ C p q _ _ m t => .suspRec v (go C) (go p) (go q) v d (go m) (go t)
    | .truncRec _ C _ f q t => .truncRec v (go C) v (go f) (go q) (go t)
    | .idRec _ _ C A a e t => .idRec v v (go C) (go A) (go a) (go e) (go t)
    | .quotRec _ C _ f q s t => .quotRec v (go C) v (go f) (go q) (go s) (go t)
    | .pushoutRec _ C _ u _ w _ _ g t => .pushoutRec v (go C) v (go u) v (go w) v d (go g) (go t)
    | .emeta m ds ts => .emeta m ds ts
  go t

/-- The first declaration of the core module that names would show wrongly, if any. -/
def misnamed (m : CoreModule) : Option String :=
  let reads (t : ETm) : Bool :=
    let clash := m.decls.map (·.name) |>.take 3
    t.namedReadsBack && (['a'] :: wildcardName :: clash).all fun v =>
      (withNames v (if v == wildcardName then v else ['i']) t).namedReadsBack
  (m.decls.find? fun d => !(reads d.ty && d.body.all reads)).map fun d =>
    s!"with names, the core of {String.ofList d.name} reads back as another term"

def main (args : List String) : IO UInt32 := do
  let output :: source :: own :: core :: imported := args
    | IO.eprintln "usage: fj-goals <output> <source> <interface> <core> [<interface of an import>]..."; return 2
  let imported ← imported.mapM fun (path : String) => do
    match decodeInterface (← IO.FS.readBinFile path) with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"cannot use '{path}': {e.describe}")
  let core ← match decodeCore (← IO.FS.readBinFile core) with
    | .ok c => pure c.module
    | .error e => throw (IO.userError s!"cannot use '{core}': {e.describe}")
  if let some problem := misnamed core then
    IO.eprintln s!"error: {source}: {problem}"; return 1
  match disagreement (← IO.FS.readFile source) (← IO.FS.readBinFile own) imported with
  | some problem => IO.eprintln s!"error: {source}: {problem}"; return 1
  | none => IO.FS.writeFile output ""; return 0

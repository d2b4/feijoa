import FeijoaTests.Surface.Base

/-! # Instance arguments, stage 1 (ADR-19, issue #383)

The validator admits an elaborator-filled instance slot only through `SurfaceInstFill`: a hypothesis in
scope, or a declared structure projection of an admitted fill (`checkSurfaceInstFill_sound`). Each
adversarial core below is kernel-valid (`coreChecksOk`), so its rejection is the validator's
(`bodyMismatch`, verdict `1`), not the kernel's. The elaborator tests pin the error each misuse
reports. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

private def instAdvSrc : String :=
  "module InstAdv\n\
   \n\
   structure IsMag {A : U 0} (op : A -> A -> A) : U 0 where\n\
     mag_assoc : Pi (x y z : A) -> op x (op y z) = op (op x y) z\n\
   end\n\
   \n\
   structure IsMon {A : U 0} (op : A -> A -> A) (e : A) : U 0 extends IsMag op where\n\
     mon_unit_l : Pi (x : A) -> op e x = x\n\
   end\n\
   \n\
   def pick {A : U 0} {op : A -> A -> A} {e : A} (n : IsMon op e) : IsMag op := n.toIsMag\n\
   \n\
   def useMag {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := x\n\
   \n\
   def viaHyp {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := useMag x\n\
   \n\
   def viaParent {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] (x : A) : A := useMag x\n\
   \n\
   def viaExplicit {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] (x : A) : A := useMag {{pick N}} x\n"

/-- The elaborator's own output for `instAdvSrc` (`feijoa check --emit-core`). -/
private def instAdvCore : String :=
  "module InstAdv\n\
   def IsMag : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> U 0 :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => cPi (x : A) -> cPi (y : A) -> cPi (z : A) -> cPathP (_. A) ((op x) ((op y) z)) ((op ((op x) y)) z)\n\
   def IsMag_mk : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (mag_assoc : Pi (x : El A) -> Pi (y : El A) -> Pi (z : El A) -> PathP (_. El A) ((op x) ((op y) z)) ((op ((op x) y)) z)) -> El ((IsMag A) op) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (mag_assoc : Pi (x : El A) -> Pi (y : El A) -> Pi (z : El A) -> PathP (_. El A) ((op x) ((op y) z)) ((op ((op x) y)) z)) => mag_assoc\n\
   def IsMag_mag_assoc : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (self : El ((IsMag A) op)) -> Pi (x : El A) -> Pi (y : El A) -> Pi (z : El A) -> PathP (_. El A) ((op x) ((op y) z)) ((op ((op x) y)) z) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (self : El ((IsMag A) op)) => self\n\
   def IsMon : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> U 0 :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => cSigma (toIsMag : (IsMag A) op) * cPi (x : A) -> cPathP (_. A) ((op e) x) x\n\
   def IsMon_mk : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (toIsMag : El ((IsMag A) op)) -> Pi (mon_unit_l : Pi (x : El A) -> PathP (_. El A) ((op e) x) x) -> El (((IsMon A) op) e) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (toIsMag : El ((IsMag A) op)) => fun (mon_unit_l : Pi (x : El A) -> PathP (_. El A) ((op e) x) x) => (toIsMag, mon_unit_l)\n\
   def IsMon_toIsMag : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (self : El (((IsMon A) op) e)) -> El ((IsMag A) op) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (self : El (((IsMon A) op) e)) => fst self\n\
   def IsMon_mon_unit_l : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (self : El (((IsMon A) op) e)) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (self : El (((IsMon A) op) e)) => snd self\n\
   def pick : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (n : El (((IsMon A) op) e)) -> El ((IsMag A) op) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (n : El (((IsMon A) op) e)) => (((InstAdv.IsMon_toIsMag A) op) e) n\n\
   def useMag : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (M : El ((IsMag A) op)) -> Pi (x : El A) -> El A :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (M : El ((IsMag A) op)) => fun (x : El A) => x\n\
   def viaHyp : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (M : El ((IsMag A) op)) -> Pi (x : El A) -> El A :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (M : El ((IsMag A) op)) => fun (x : El A) => (((useMag A) op) M) x\n\
   def viaParent : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (N : El (((IsMon A) op) e)) -> Pi (x : El A) -> El A :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (N : El (((IsMon A) op) e)) => fun (x : El A) => (((useMag A) op) ((((InstAdv.IsMon_toIsMag A) op) e) N)) x\n\
   def viaExplicit : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (N : El (((IsMon A) op) e)) -> Pi (x : El A) -> El A :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (N : El (((IsMon A) op) e)) => fun (x : El A) => (((useMag A) op) ((((pick A) op) e) N)) x\n"

private def instAdvSurface : SurfaceModule := mustParseSurface instAdvSrc

-- The source parses, elaborates and checks, and the validator accepts the elaborator's output.
-- Two structures (type former, constructor and projections each) and six declarations.
#guard instAdvSurface.decls.length == 12
#guard match hygFile "InstAdv" instAdvSrc with
  | .ok _ => true
  | .error _ => false
#guard coreChecksOk (mustParseCore instAdvCore)
#guard hygVerdict instAdvSurface (mustParseCore instAdvCore) == 0

/-- `instAdvCore` with the core text `old` (which occurs once) replaced by `new`. -/
private def tamper (old new : String) : CoreModule :=
  mustParseCore (instAdvCore.replace old new)

private def hypSlot : String := "(((useMag A) op) M) x"
private def parSlot : String := "(((useMag A) op) ((((InstAdv.IsMon_toIsMag A) op) e) N)) x"
private def expSlot : String := "(((useMag A) op) ((((pick A) op) e) N)) x"

-- Positive controls for the tamper helper: replacing a slot by itself changes nothing.
#guard hygVerdict instAdvSurface (tamper hypSlot hypSlot) == 0
#guard hygVerdict instAdvSurface (tamper parSlot parSlot) == 0

-- A slot filled with a constructor application instead of the hypothesis `M`.
private def advMk : CoreModule :=
  tamper hypSlot "(((useMag A) op) (((IsMag_mk A) op) (((IsMag_mag_assoc A) op) M))) x"
#guard coreChecksOk advMk
#guard hygVerdict instAdvSurface advMk == 1

-- A slot filled with a beta-redex around the hypothesis: not syntactically a hypothesis.
private def advRedex : CoreModule :=
  tamper hypSlot "(((useMag A) op) ((fun (m : El ((IsMag A) op)) => m) M)) x"
#guard coreChecksOk advRedex
#guard hygVerdict instAdvSurface advRedex == 1

-- A slot filled with a global that is not a structure projection, applied to a hypothesis.
private def advNotProj : CoreModule :=
  tamper parSlot "(((useMag A) op) ((((pick A) op) e) N)) x"
#guard coreChecksOk advNotProj
#guard hygVerdict instAdvSurface advNotProj == 1

-- A slot filled with a parent projection of a term that is not itself an admitted fill.
private def advProjOfRedex : CoreModule :=
  tamper parSlot
    "(((useMag A) op) ((((InstAdv.IsMon_toIsMag A) op) e) ((fun (n : El (((IsMon A) op) e)) => n) N))) x"
#guard coreChecksOk advProjOfRedex
#guard hygVerdict instAdvSurface advProjOfRedex == 1

-- The author wrote `{{pick N}}`: an admitted tier-1 fill in its place is still a mismatch.
private def advExplicitSwap : CoreModule :=
  tamper expSlot "(((useMag A) op) ((((InstAdv.IsMon_toIsMag A) op) e) N)) x"
#guard coreChecksOk advExplicitSwap
#guard hygVerdict instAdvSurface advExplicitSwap == 1

-- `{{e}}` matches only at an instance slot: at an explicit one the validator rejects it.
private def instArgAtExplicitSurface : SurfaceModule :=
  mustParseSurface "module InstArgExp\ndef idN (n : Nat) : Nat := n\ndef bad (n : Nat) : Nat := idN {{n}}\n"
private def instArgAtExplicitCore : CoreModule :=
  mustParseCore "module InstArgExp\ndef idN : Pi (n : Nat) -> Nat := fun (n : Nat) => n\n\
    def bad : Pi (n : Nat) -> Nat := fun (n : Nat) => idN n\n"
#guard instArgAtExplicitSurface.decls.length == 2
#guard coreChecksOk instArgAtExplicitCore
#guard hygVerdict instArgAtExplicitSurface instArgAtExplicitCore == 1

/-! ## The recursion hypothesis of a `match` step is not a fill

The step branch of a surface `match` on `Nat` or `List` binds a recursion hypothesis the source
never wrote. The validator binds it with `ValCtx.bindRecHyp`, `.blocked` in `letEnv`, so
`SurfaceInstFill` does not admit it under any name: a core body can neither fill a slot with it nor
rename it onto a hypothesis of the source. Each tampered body below computes a different function
from the source's and is kernel-valid. -/

private def instIhSrc : String :=
  "module InstIh\n\
   structure Box (n : Nat) : U 0 where\n\
     box_val : Nat;\n\
     box_two : Nat\n\
   end\n\
   def get [B : Box zero] : Nat := B.box_val\n\
   def b [X : Box zero] (n : Nat) : Box zero :=\n\
     match n with\n\
     | zero => X\n\
     | succ k => Box_mk (succ get) zero\n\
     end\n\
   def r [X : Box zero] (n : Nat) : Box zero :=\n\
     match n with\n\
     | zero => X\n\
     | succ k => Box_mk (succ get) (r k).box_val\n\
     end\n\
   def bl [X : Box zero] (xs : List Nat) : Box zero :=\n\
     match xs with\n\
     | nil => X\n\
     | cons h t => Box_mk (succ get) h\n\
     end\n"

/-- The elaborator's own output for `instIhSrc` (`feijoa check --emit-core`). -/
private def instIhCore : String :=
  "module InstIh\n\
   def Box : Pi (n : Nat) -> U 0 :=\n\
     fun (n : Nat) => cSigma (box_val : cNat 0) * cNat 0\n\
   def Box_mk : Pi (n : Nat) -> Pi (box_val : Nat) -> Pi (box_two : Nat) -> El (Box n) :=\n\
     fun (n : Nat) => fun (box_val : Nat) => fun (box_two : Nat) => (box_val, box_two)\n\
   def Box_box_val : Pi (n : Nat) -> Pi (self : El (Box n)) -> Nat :=\n\
     fun (n : Nat) => fun (self : El (Box n)) => fst self\n\
   def Box_box_two : Pi (n : Nat) -> Pi (self : El (Box n)) -> Nat :=\n\
     fun (n : Nat) => fun (self : El (Box n)) => snd self\n\
   def get : Pi (B : El (Box zero)) -> Nat :=\n\
     fun (B : El (Box zero)) => (InstIh.Box_box_val zero) B\n\
   def b : Pi (X : El (Box zero)) -> Pi (n : Nat) -> El (Box zero) :=\n\
     fun (X : El (Box zero)) => fun (n : Nat) => natRec (_m2. El (Box zero)) X (k _ih2. ((Box_mk zero) (succ (get X))) zero) n\n\
   def r : Pi (X : El (Box zero)) -> Pi (n : Nat) -> El (Box zero) :=\n\
     fun (X : El (Box zero)) => fun (n : Nat) => natRec (_m2. El (Box zero)) X (k _ih2. ((Box_mk zero) (succ (get X))) ((InstIh.Box_box_val zero) _ih2)) n\n\
   def bl : Pi (X : El (Box zero)) -> Pi (xs : List Nat) -> El (Box zero) :=\n\
     fun (X : El (Box zero)) => fun (xs : List Nat) => listRec (_m2. El (Box zero)) X (h t _ih2. ((Box_mk zero) (succ (get X))) h) xs\n"

private def instIhSurface : SurfaceModule := mustParseSurface instIhSrc

#guard coreChecksOk (mustParseCore instIhCore)
#guard hygVerdict instIhSurface (mustParseCore instIhCore) == 0

/-- `instIhCore` with the core text `old` (which occurs once) replaced by `new`. -/
private def tamperIh (old new : String) : CoreModule :=
  mustParseCore (instIhCore.replace old new)

private def bStep : String := "(k _ih2. ((Box_mk zero) (succ (get X))) zero)"
private def rStep : String := "(k _ih2. ((Box_mk zero) (succ (get X))) ((InstIh.Box_box_val zero) _ih2))"
private def blStep : String := "(h t _ih2. ((Box_mk zero) (succ (get X))) h)"

#guard hygVerdict instIhSurface (tamperIh bStep bStep) == 0
#guard hygVerdict instIhSurface (tamperIh rStep rStep) == 0
#guard hygVerdict instIhSurface (tamperIh blStep blStep) == 0

-- A non-recursive `Nat` step: the slot holds the recursion hypothesis.
private def advIhFill : CoreModule := tamperIh bStep "(k _ih2. ((Box_mk zero) (succ (get _ih2))) zero)"
#guard coreChecksOk advIhFill
#guard hygVerdict instIhSurface advIhFill == 1
-- ...and the recursion hypothesis renamed onto the instance parameter `X`, capturing the fill.
private def advIhCapture : CoreModule := tamperIh bStep "(k X. ((Box_mk zero) (succ (get X))) zero)"
#guard coreChecksOk advIhCapture
#guard hygVerdict instIhSurface advIhCapture == 1
-- A structurally recursive step (`recBindersSafe`): the slot holds the recursion hypothesis.
private def advIhRecFill : CoreModule :=
  tamperIh rStep "(k _ih2. ((Box_mk zero) (succ (get _ih2))) ((InstIh.Box_box_val zero) _ih2))"
#guard coreChecksOk advIhRecFill
#guard hygVerdict instIhSurface advIhRecFill == 1
-- ...and the recursion hypothesis renamed to a fresh `Y` that fills the slot.
private def advIhRecRename : CoreModule :=
  tamperIh rStep "(k Y. ((Box_mk zero) (succ (get Y))) ((InstIh.Box_box_val zero) Y))"
#guard coreChecksOk advIhRecRename
#guard hygVerdict instIhSurface advIhRecRename == 1
-- A `List` step, filled and renamed.
private def advIhListFill : CoreModule := tamperIh blStep "(h t _ih2. ((Box_mk zero) (succ (get _ih2))) h)"
#guard coreChecksOk advIhListFill
#guard hygVerdict instIhSurface advIhListFill == 1
private def advIhListCapture : CoreModule := tamperIh blStep "(h t X. ((Box_mk zero) (succ (get X))) h)"
#guard coreChecksOk advIhListCapture
#guard hygVerdict instIhSurface advIhListCapture == 1

/-! ## Fills inside a zeta-expanded `let`

The validator checks a zeta-expanded `let`'s right-hand side at each use, under the binders between
the `let` and the use. A fill there must be a hypothesis in scope where the `let` was written:
`boundSinceLet` blocks the binders bound since, the recursion hypothesis of a `match` step and a
`fun` binder alike. -/

private def instLetSrc : String :=
  "module InstLet\n\
   structure Box (n : Nat) : U 0 where\n\
     box_val : Nat;\n\
     box_two : Nat\n\
   end\n\
   def get [B : Box zero] : Nat := B.box_val\n\
   def b [X : Box zero] (n : Nat) : Box zero :=\n\
     let g := get in\n\
     match n with\n\
     | zero => X\n\
     | succ k => Box_mk (succ g) zero\n\
     end\n\
   def r [X : Box zero] (n : Nat) : Box zero :=\n\
     let g := get in\n\
     match n with\n\
     | zero => X\n\
     | succ k => Box_mk (succ g) (r k).box_val\n\
     end\n\
   def bl [X : Box zero] (xs : List Nat) : Box zero :=\n\
     let g := get in\n\
     match xs with\n\
     | nil => X\n\
     | cons h t => Box_mk (succ g) h\n\
     end\n\
   def c [X : Box zero] (n : Nat) : Nat := let g := get in (fun (Y : Box zero) => g) (Box_mk n n)\n\
   def d [X : Box zero] (n : Nat) : Nat := let g := get in (fun (X : Box zero) => g) (Box_mk n n)\n"

/-- The elaborator's own output for `instLetSrc` (`feijoa check --emit-core`). In `d` the elaborator
    keeps the `let` as a redex, since expanding it would put `X` under the inner `X`. -/
private def instLetCore : String :=
  "module InstLet\n\
   def Box : Pi (n : Nat) -> U 0 :=\n\
     fun (n : Nat) => cSigma (box_val : cNat 0) * cNat 0\n\
   def Box_mk : Pi (n : Nat) -> Pi (box_val : Nat) -> Pi (box_two : Nat) -> El (Box n) :=\n\
     fun (n : Nat) => fun (box_val : Nat) => fun (box_two : Nat) => (box_val, box_two)\n\
   def Box_box_val : Pi (n : Nat) -> Pi (self : El (Box n)) -> Nat :=\n\
     fun (n : Nat) => fun (self : El (Box n)) => fst self\n\
   def Box_box_two : Pi (n : Nat) -> Pi (self : El (Box n)) -> Nat :=\n\
     fun (n : Nat) => fun (self : El (Box n)) => snd self\n\
   def get : Pi (B : El (Box zero)) -> Nat :=\n\
     fun (B : El (Box zero)) => (InstLet.Box_box_val zero) B\n\
   def b : Pi (X : El (Box zero)) -> Pi (n : Nat) -> El (Box zero) :=\n\
     fun (X : El (Box zero)) => fun (n : Nat) => natRec (_m3. El (Box zero)) X (k _ih3. ((Box_mk zero) (succ (get X))) zero) n\n\
   def r : Pi (X : El (Box zero)) -> Pi (n : Nat) -> El (Box zero) :=\n\
     fun (X : El (Box zero)) => fun (n : Nat) => natRec (_m3. El (Box zero)) X (k _ih3. ((Box_mk zero) (succ (get X))) ((InstLet.Box_box_val zero) _ih3)) n\n\
   def bl : Pi (X : El (Box zero)) -> Pi (xs : List Nat) -> El (Box zero) :=\n\
     fun (X : El (Box zero)) => fun (xs : List Nat) => listRec (_m3. El (Box zero)) X (h t _ih3. ((Box_mk zero) (succ (get X))) h) xs\n\
   def c : Pi (X : El (Box zero)) -> Pi (n : Nat) -> Nat :=\n\
     fun (X : El (Box zero)) => fun (n : Nat) => (fun (Y : El (Box zero)) => get X) (((Box_mk zero) n) n)\n\
   def d : Pi (X : El (Box zero)) -> Pi (n : Nat) -> Nat :=\n\
     fun (X : El (Box zero)) => fun (n : Nat) => (fun (g : Nat) => (fun (X : El (Box zero)) => g) (((Box_mk zero) n) n) : Pi (_m2 : Nat) -> Nat) (get X)\n"

private def instLetSurface : SurfaceModule := mustParseSurface instLetSrc

#guard coreChecksOk (mustParseCore instLetCore)
#guard hygVerdict instLetSurface (mustParseCore instLetCore) == 0

/-- `instLetCore` with the core text `old` (which occurs once) replaced by `new`. -/
private def tamperLet (old new : String) : CoreModule :=
  mustParseCore (instLetCore.replace old new)

private def bLetStep : String := "(k _ih3. ((Box_mk zero) (succ (get X))) zero)"
private def rLetStep : String := "(k _ih3. ((Box_mk zero) (succ (get X))) ((InstLet.Box_box_val zero) _ih3))"
private def blLetStep : String := "(h t _ih3. ((Box_mk zero) (succ (get X))) h)"
private def cLetBody : String := "(fun (Y : El (Box zero)) => get X)"
private def dLetBody : String :=
  "(fun (g : Nat) => (fun (X : El (Box zero)) => g) (((Box_mk zero) n) n) : Pi (_m2 : Nat) -> Nat) (get X)"

-- The recursion hypothesis fills the slot in the expanded `let`.
private def advLetIhFill : CoreModule := tamperLet bLetStep "(k _ih3. ((Box_mk zero) (succ (get _ih3))) zero)"
#guard coreChecksOk advLetIhFill
#guard hygVerdict instLetSurface advLetIhFill == 1
-- ...renamed onto the instance binder's name.
private def advLetIhCapture : CoreModule := tamperLet bLetStep "(k X. ((Box_mk zero) (succ (get X))) zero)"
#guard coreChecksOk advLetIhCapture
#guard hygVerdict instLetSurface advLetIhCapture == 1
-- The same in the recursive `r` and on `List`.
private def advLetIhRecFill : CoreModule :=
  tamperLet rLetStep "(k _ih3. ((Box_mk zero) (succ (get _ih3))) ((InstLet.Box_box_val zero) _ih3))"
#guard coreChecksOk advLetIhRecFill
#guard hygVerdict instLetSurface advLetIhRecFill == 1
private def advLetIhListFill : CoreModule := tamperLet blLetStep "(h t _ih3. ((Box_mk zero) (succ (get _ih3))) h)"
#guard coreChecksOk advLetIhListFill
#guard hygVerdict instLetSurface advLetIhListFill == 1
-- A `fun` binder bound after the `let` fills the slot.
private def advLetFunFill : CoreModule := tamperLet cLetBody "(fun (Y : El (Box zero)) => get Y)"
#guard coreChecksOk advLetFunFill
#guard hygVerdict instLetSurface advLetFunFill == 1
-- The `let` of `d` expanded, so `X` in its right-hand side denotes the inner binder.
private def advLetFunCapture : CoreModule := tamperLet dLetBody "(fun (X : El (Box zero)) => get X) (((Box_mk zero) n) n)"
#guard coreChecksOk advLetFunCapture
#guard hygVerdict instLetSurface advLetFunCapture == 1

/-! ### Zeta-`let` chains

A use that reaches a `let` through a second zeta-`let` (`let g := get in let h := g in ...`) checks
`get`'s fill under the binders bound since `h` and since `g`. `boundSinceLet` keeps a `.bound`
entry behind each binder it blocks, so the second lookup blocks it again (review of #393). -/

private def instLet2Src : String :=
  "module InstLet2\n\
   structure Box (n : Nat) : U 0 where\n\
     box_val : Nat;\n\
     box_two : Nat\n\
   end\n\
   def get [B : Box zero] : Nat := B.box_val\n\
   def c [X : Box zero] (n : Nat) : Nat :=\n\
     let g := get in\n\
     let h := g in\n\
     (fun (Y : Box zero) => h) (Box_mk n n)\n\
   def b [X : Box zero] (n : Nat) : Box zero :=\n\
     let g := get in\n\
     let h := succ g in\n\
     match n with\n\
     | zero => X\n\
     | succ k => Box_mk h zero\n\
     end\n\
   def bl [X : Box zero] (xs : List Nat) : Box zero :=\n\
     let g := get in\n\
     let h := g in\n\
     match xs with\n\
     | nil => X\n\
     | cons hd t => Box_mk (succ h) hd\n\
     end\n\
   def e [X : Box zero] (z : Nat) : Box zero :=\n\
     let g := get in\n\
     let h := g in\n\
     let X := z in\n\
     Box_mk X ((fun (z : Nat) => h) zero)\n"

/-- The elaborator's own output for `instLet2Src` (`feijoa check --emit-core`). -/
private def instLet2Core : String :=
  "module InstLet2\n\
   def Box : Pi (n : Nat) -> U 0 :=\n\
     fun (n : Nat) => cSigma (box_val : cNat 0) * cNat 0\n\
   def Box_mk : Pi (n : Nat) -> Pi (box_val : Nat) -> Pi (box_two : Nat) -> El (Box n) :=\n\
     fun (n : Nat) => fun (box_val : Nat) => fun (box_two : Nat) => (box_val, box_two)\n\
   def Box_box_val : Pi (n : Nat) -> Pi (self : El (Box n)) -> Nat :=\n\
     fun (n : Nat) => fun (self : El (Box n)) => fst self\n\
   def Box_box_two : Pi (n : Nat) -> Pi (self : El (Box n)) -> Nat :=\n\
     fun (n : Nat) => fun (self : El (Box n)) => snd self\n\
   def get : Pi (B : El (Box zero)) -> Nat :=\n\
     fun (B : El (Box zero)) => (InstLet2.Box_box_val zero) B\n\
   def c : Pi (X : El (Box zero)) -> Pi (n : Nat) -> Nat :=\n\
     fun (X : El (Box zero)) => fun (n : Nat) => (fun (Y : El (Box zero)) => get X) (((Box_mk zero) n) n)\n\
   def b : Pi (X : El (Box zero)) -> Pi (n : Nat) -> El (Box zero) :=\n\
     fun (X : El (Box zero)) => fun (n : Nat) => natRec (_m4. El (Box zero)) X (k _ih4. ((Box_mk zero) (succ (get X))) zero) n\n\
   def bl : Pi (X : El (Box zero)) -> Pi (xs : List Nat) -> El (Box zero) :=\n\
     fun (X : El (Box zero)) => fun (xs : List Nat) => listRec (_m4. El (Box zero)) X (hd t _ih4. ((Box_mk zero) (succ (get X))) hd) xs\n\
   def e : Pi (X : El (Box zero)) -> Pi (z : Nat) -> El (Box zero) :=\n\
     fun (X : El (Box zero)) => fun (z : Nat) => (fun (g : Nat) => ((Box_mk zero) z) ((fun (z : Nat) => g) zero) : Pi (_m2 : Nat) -> El (Box zero)) (get X)\n"

private def instLet2Surface : SurfaceModule := mustParseSurface instLet2Src

#guard coreChecksOk (mustParseCore instLet2Core)
#guard hygVerdict instLet2Surface (mustParseCore instLet2Core) == 0

/-- `instLet2Core` with the core text `old` (which occurs once) replaced by `new`. -/
private def tamperLet2 (old new : String) : CoreModule :=
  mustParseCore (instLet2Core.replace old new)

private def bLet2Step : String := "(k _ih4. ((Box_mk zero) (succ (get X))) zero)"
private def blLet2Step : String := "(hd t _ih4. ((Box_mk zero) (succ (get X))) hd)"

-- A `fun` binder bound after the second `let` fills the slot.
private def advLet2FunFill : CoreModule :=
  tamperLet2 "(fun (Y : El (Box zero)) => get X)" "(fun (Y : El (Box zero)) => get Y)"
#guard coreChecksOk advLet2FunFill
#guard hygVerdict instLet2Surface advLet2FunFill == 1
-- The recursion hypothesis fills the slot, as written and renamed onto the instance binder.
private def advLet2IhFill : CoreModule := tamperLet2 bLet2Step "(k _ih4. ((Box_mk zero) (succ (get _ih4))) zero)"
#guard coreChecksOk advLet2IhFill
#guard hygVerdict instLet2Surface advLet2IhFill == 1
private def advLet2IhCapture : CoreModule := tamperLet2 bLet2Step "(k X. ((Box_mk zero) (succ (get X))) zero)"
#guard coreChecksOk advLet2IhCapture
#guard hygVerdict instLet2Surface advLet2IhCapture == 1
-- The same on `List`.
private def advLet2IhListFill : CoreModule := tamperLet2 blLet2Step "(hd t _ih4. ((Box_mk zero) (succ (get _ih4))) hd)"
#guard coreChecksOk advLet2IhListFill
#guard hygVerdict instLet2Surface advLet2IhListFill == 1
private def advLet2IhListCapture : CoreModule := tamperLet2 blLet2Step "(hd t X. ((Box_mk zero) (succ (get X))) hd)"
#guard coreChecksOk advLet2IhListCapture
#guard hygVerdict instLet2Surface advLet2IhListCapture == 1

/-- Positive control: `e` with every `let` expanded. Under `fun (z : Nat)` the zeta-`let` `X := z`
    is blocked, and the outer instance binder `X` that `get`'s fill in `g` names is still admitted:
    `boundSinceLet` drops a blocked zeta-`let`'s own entry, which binds no name `g` was written
    under. -/
private def instLet2Expanded : CoreModule :=
  tamperLet2
    "(fun (g : Nat) => ((Box_mk zero) z) ((fun (z : Nat) => g) zero) : Pi (_m2 : Nat) -> El (Box zero)) (get X)"
    "((Box_mk zero) z) ((fun (z : Nat) => get X) zero)"
#guard coreChecksOk instLet2Expanded
#guard hygVerdict instLet2Surface instLet2Expanded == 0

/-! ## Elaborator errors -/

private def instPrelude : String :=
  "module InstErr\n\
   structure IsMag {A : U 0} (op : A -> A -> A) : U 0 where\n\
     mag_assoc : Pi (x y z : A) -> op x (op y z) = op (op x y) z\n\
   end\n\
   structure IsMon {A : U 0} (op : A -> A -> A) (e : A) : U 0 extends IsMag op where\n\
     mon_unit_l : Pi (x : A) -> op e x = x\n\
   end\n\
   def useMag {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := x\n"

private def instErrCode (body : String) : String :=
  match hygFile "InstErr" (instPrelude ++ body) with
  | .ok _ => "ok"
  | .error (.elabErr (.instanceNotFound ..)) => "INSTANCE_NOT_FOUND"
  | .error (.elabErr (.instanceAmbiguous ..)) => "INSTANCE_AMBIGUOUS"
  | .error (.elabErr (.instBinderNotClass ..)) => "INSTANCE_BINDER_NOT_CLASS"
  | .error (.elabErr (.misplacedInstArg ..)) => "MISPLACED_INSTANCE_ARG"
  | .error (.elabErr (.instanceNotHypothesis ..)) => "INSTANCE_NOT_HYPOTHESIS"
  | .error (.elabErr (.nameCapture ..)) => "NAME_CAPTURE"
  | .error (.parseOrGraph _) => "parse"
  | .error _ => "other"

-- No hypothesis of the class is in scope.
#guard instErrCode "def bad {A : U 0} {op : A -> A -> A} (x : A) : A := useMag x\n" ==
  "INSTANCE_NOT_FOUND"
-- Two hypotheses of one class: neither is chosen (rule 5), though both have one type.
#guard instErrCode "def bad {A : U 0} {op : A -> A -> A} [M1 : IsMag op] [M2 : IsMag op] (x : A) : A :=\n\
    useMag x\n" == "INSTANCE_AMBIGUOUS"
-- ...and `{{e}}` chooses.
#guard instErrCode "def ok {A : U 0} {op : A -> A -> A} [M1 : IsMag op] [M2 : IsMag op] (x : A) : A :=\n\
    useMag {{M2}} x\n" == "ok"
-- A diamond inside one hypothesis, with no `ishprop_*` proof for the class: ambiguous.
private def diamond : String :=
  "structure Both {A : U 0} (op : A -> A -> A) (e : A) : U 0 where\n\
     both_l : IsMon op e;\n\
     both_r : IsMon op e\n\
   end\n\
   def viaBoth {A : U 0} {op : A -> A -> A} {e : A} [B : Both op e] (x : A) : A := useMag x\n"
#guard instErrCode diamond == "INSTANCE_AMBIGUOUS"
-- With an `ishprop_ismag` proof the diamond resolves to the shortest path (rule 8).
#guard instErrCode ("axiom ishprop_ismag {A : U 0} (op : A -> A -> A) (p q : IsMag op) : p = q\n" ++ diamond) ==
  "ok"
-- An instance binder whose type is not a structure.
#guard instErrCode "def bad [n : Nat] (x : Nat) : Nat := x\n" == "INSTANCE_BINDER_NOT_CLASS"
-- `{{e}}` where the next binder is explicit.
#guard instErrCode "def bad {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := useMag {{M}} {{x}}\n" ==
  "MISPLACED_INSTANCE_ARG"
-- `@f` takes every argument plainly: `@f {{e}}` is misplaced, `@f e` is the form.
#guard instErrCode "def bad {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := @useMag A op {{M}} x\n" ==
  "MISPLACED_INSTANCE_ARG"
#guard instErrCode "def ok {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A := @useMag A op M x\n" ==
  "ok"
-- The only hypothesis of the class is shadowed by an unrelated inner binder of its name: a name
-- capture, as for an implicit argument, so renaming `Y` to `M` changes no verdict silently.
#guard instErrCode "def ok {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A :=\n\
    (fun (Y : Nat) => useMag x) zero\n" == "ok"
#guard instErrCode "def bad {A : U 0} {op : A -> A -> A} [M : IsMag op] (x : A) : A :=\n\
    (fun (M : Nat) => useMag x) zero\n" == "NAME_CAPTURE"
#guard instErrCode "def bad {A : U 0} {op : A -> A -> A} [M : IsMag op] (n : Nat) (x : A) : A :=\n\
    match n with\n  | zero => x\n  | succ M => useMag x\n  end\n" == "NAME_CAPTURE"
-- The recursion hypothesis of a `match` step is not a candidate: with no hypothesis of the class
-- in the source, the slot is not filled with it.
private def ihPrelude : String :=
  "structure Box (n : Nat) : U 0 where\n  box_val : Nat\nend\n\
   def get [B : Box zero] : Nat := B.box_val\n"
#guard instErrCode (ihPrelude ++ "def bad (n : Nat) : Box zero :=\n\
    match n with\n  | zero => Box_mk zero\n  | succ k => Box_mk (succ get)\n  end\n") ==
  "INSTANCE_NOT_FOUND"
-- ...and a hypothesis of the source is chosen beside it.
#guard instErrCode (ihPrelude ++ "def ok (n : Nat) : Box zero :=\n\
    match n with\n  | zero => Box_mk zero\n\
    | succ k => (fun (c : Box zero) => Box_mk (succ get) : Box zero -> Box zero) (ok k)\n  end\n") ==
  "ok"
-- A slot that unification solves with a term outside tier 1 is reported as such, in a body...
private def solvedPrelude : String :=
  ihPrelude ++ "def wit [B : Box zero] : get {{B}} = B.box_val := <i> B.box_val\n"
#guard instErrCode (solvedPrelude ++ "def bad : get {{Box_mk (succ zero)}} = succ zero := wit\n") ==
  "INSTANCE_NOT_HYPOTHESIS"
#guard instErrCode (solvedPrelude ++ "def ok : get {{Box_mk (succ zero)}} = succ zero := wit {{Box_mk (succ zero)}}\n") ==
  "ok"
-- ...and in a statement.
#guard instErrCode (solvedPrelude ++ "def Fam [B : Box zero] (p : get {{B}} = B.box_val) : U 0 := Nat\n\
    theorem bad : Fam (wit {{Box_mk (succ zero)}}) := zero\n") == "INSTANCE_NOT_HYPOTHESIS"
-- A slot unification solves with a hypothesis is a tier-1 fill.
#guard instErrCode (solvedPrelude ++ "def ok [C : Box zero] : get {{C}} = C.box_val := wit\n") == "ok"
-- Instance binders belong to declarations and section `variable` lines only.
#guard instErrCode "def bad (f : Pi [M : Nat] -> Nat) : Nat := zero\n" == "parse"
#guard instErrCode "structure S [n : Nat] : U 0 where\n  s_x : Nat\nend\n" == "parse"
-- A section `variable` line declares an instance binder for every declaration that uses it.
-- Shadowed hypotheses are candidates like the others, so the name of an inner binder decides no
-- choice (review of #393): with two hypotheses of the class each file is ambiguous...
#guard ["X", "B0", "B1"].all fun y =>
  instErrCode (ihPrelude ++ "def f [B0 : Box zero] [B1 : Box zero] (n : Nat) : Nat := (fun (" ++ y ++
    " : Nat) => get) n\n") == "INSTANCE_AMBIGUOUS"
#guard ["X", "Y"].all fun y =>
  instErrCode (ihPrelude ++ "def a [X : Box zero] (n : Nat) : Nat := (fun (" ++ y ++
    " : Box zero) => get) (Box_mk n)\n") == "INSTANCE_AMBIGUOUS"
-- ...and a slot that unification solves with a shadowed hypothesis is a name capture.
#guard instErrCode (solvedPrelude ++ "def u [C : Box zero] (n : Nat) : get {{C}} = C.box_val :=\n\
    match n with\n  | zero => wit\n  | succ k => wit\n  end\n") == "ok"
#guard instErrCode (solvedPrelude ++ "def u [C : Box zero] (n : Nat) : get {{C}} = C.box_val :=\n\
    match n with\n  | zero => wit\n  | succ C => wit\n  end\n") == "NAME_CAPTURE"
#guard instErrCode "section S\n\
    variable {A : U 0} {op : A -> A -> A} [M : IsMag op]\n\
    include M\n\
    def viaSection (x : A) : A := useMag x\n\
    def twice (x : A) : A := viaSection (viaSection x)\n\
  end S\n" == "ok"

end Feijoa.Surface.Tests

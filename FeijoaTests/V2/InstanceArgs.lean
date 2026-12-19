import FeijoaTests.V2.Base

/-! # Instance arguments, stage 1 (ADR-19, issue #383)

The validator admits an elaborator-filled instance slot only through `V2InstFill`: a hypothesis in
scope, or a declared structure projection of an admitted fill (`checkV2InstFill_sound`). Each
adversarial `V1` below is kernel-valid (`v1ChecksOk`), so its rejection is the validator's
(`bodyMismatch`, verdict `1`), not the kernel's. The elaborator tests pin the error each misuse
reports. -/

namespace Feijoa.V2.Tests

open Feijoa.Frontend
open Feijoa.Frontend.V2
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

/-- The elaborator's own output for `instAdvSrc` (`feijoa check --emit-v1`). -/
private def instAdvV1 : String :=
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

private def instAdvV2 : V2Module := mustParseV2 instAdvSrc

-- The source parses, elaborates and checks, and the validator accepts the elaborator's output.
-- Two structures (type former, constructor and projections each) and six declarations.
#guard instAdvV2.decls.length == 12
#guard match hygFile "InstAdv" instAdvSrc with
  | .ok _ => true
  | .error _ => false
#guard v1ChecksOk (mustParseV1 instAdvV1)
#guard hygVerdict instAdvV2 (mustParseV1 instAdvV1) == 0

/-- `instAdvV1` with the `V1` text `old` (which occurs once) replaced by `new`. -/
private def tamper (old new : String) : SModule :=
  mustParseV1 (instAdvV1.replace old new)

private def hypSlot : String := "(((useMag A) op) M) x"
private def parSlot : String := "(((useMag A) op) ((((InstAdv.IsMon_toIsMag A) op) e) N)) x"
private def expSlot : String := "(((useMag A) op) ((((pick A) op) e) N)) x"

-- Positive controls for the tamper helper: replacing a slot by itself changes nothing.
#guard hygVerdict instAdvV2 (tamper hypSlot hypSlot) == 0
#guard hygVerdict instAdvV2 (tamper parSlot parSlot) == 0

-- A slot filled with a constructor application instead of the hypothesis `M`.
private def advMk : SModule :=
  tamper hypSlot "(((useMag A) op) (((IsMag_mk A) op) (((IsMag_mag_assoc A) op) M))) x"
#guard v1ChecksOk advMk
#guard hygVerdict instAdvV2 advMk == 1

-- A slot filled with a beta-redex around the hypothesis: not syntactically a hypothesis.
private def advRedex : SModule :=
  tamper hypSlot "(((useMag A) op) ((fun (m : El ((IsMag A) op)) => m) M)) x"
#guard v1ChecksOk advRedex
#guard hygVerdict instAdvV2 advRedex == 1

-- A slot filled with a global that is not a structure projection, applied to a hypothesis.
private def advNotProj : SModule :=
  tamper parSlot "(((useMag A) op) ((((pick A) op) e) N)) x"
#guard v1ChecksOk advNotProj
#guard hygVerdict instAdvV2 advNotProj == 1

-- A slot filled with a parent projection of a term that is not itself an admitted fill.
private def advProjOfRedex : SModule :=
  tamper parSlot
    "(((useMag A) op) ((((InstAdv.IsMon_toIsMag A) op) e) ((fun (n : El (((IsMon A) op) e)) => n) N))) x"
#guard v1ChecksOk advProjOfRedex
#guard hygVerdict instAdvV2 advProjOfRedex == 1

-- The author wrote `{{pick N}}`: an admitted tier-1 fill in its place is still a mismatch.
private def advExplicitSwap : SModule :=
  tamper expSlot "(((useMag A) op) ((((InstAdv.IsMon_toIsMag A) op) e) N)) x"
#guard v1ChecksOk advExplicitSwap
#guard hygVerdict instAdvV2 advExplicitSwap == 1

-- `{{e}}` matches only at an instance slot: at an explicit one the validator rejects it.
private def instArgAtExplicitV2 : V2Module :=
  mustParseV2 "module InstArgExp\ndef idN (n : Nat) : Nat := n\ndef bad (n : Nat) : Nat := idN {{n}}\n"
private def instArgAtExplicitV1 : SModule :=
  mustParseV1 "module InstArgExp\ndef idN : Pi (n : Nat) -> Nat := fun (n : Nat) => n\n\
    def bad : Pi (n : Nat) -> Nat := fun (n : Nat) => idN n\n"
#guard instArgAtExplicitV2.decls.length == 2
#guard v1ChecksOk instArgAtExplicitV1
#guard hygVerdict instArgAtExplicitV2 instArgAtExplicitV1 == 1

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
-- Instance binders belong to declarations and section `variable` lines only.
#guard instErrCode "def bad (f : Pi [M : Nat] -> Nat) : Nat := zero\n" == "parse"
#guard instErrCode "structure S [n : Nat] : U 0 where\n  s_x : Nat\nend\n" == "parse"
-- A section `variable` line declares an instance binder for every declaration that uses it.
#guard instErrCode "section S\n\
    variable {A : U 0} {op : A -> A -> A} [M : IsMag op]\n\
    include M\n\
    def viaSection (x : A) : A := useMag x\n\
    def twice (x : A) : A := viaSection (viaSection x)\n\
  end S\n" == "ok"

end Feijoa.V2.Tests

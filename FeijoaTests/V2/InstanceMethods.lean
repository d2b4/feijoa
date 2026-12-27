import FeijoaTests.V2.Base

/-! # Instance arguments, stage 2: methods (ADR-19 rule 3, issue #384)

An unqualified field name `f` of a class `S` is the projection `S_f` whose receiver is an instance
slot. The validator admits it only through `V2Matches.methodApp`: `f` is no binder, `let` or
global; exactly one visible structure declares the field (`resolveMethod`); the `V1` head is that
structure's projection; and the `V1` spine reaches the receiver, which holds `{{e}}` or a fill
`V2InstFill` admits. Each adversarial `V1` below is kernel-valid (`v1ChecksOk`), so its rejection
is the validator's (verdict `1`), not the kernel's. -/

namespace Feijoa.V2.Tests

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

private def methSrc : String :=
  "module MethAdv\n\
   structure IsMag {A : U 0} (op : A -> A -> A) : U 0 where\n\
     mag_assoc : Pi (x y z : A) -> op x (op y z) = op (op x y) z\n\
   end\n\
   structure IsMon {A : U 0} (op : A -> A -> A) (e : A) : U 0 extends IsMag op where\n\
     mon_unit_l : Pi (x : A) -> op e x = x\n\
   end\n\
   structure IsLeft {A : U 0} (op : A -> A -> A) (e : A) : U 0 where\n\
     left_unit : Pi (x : A) -> op e x = x\n\
   end\n\
   def left_unit {A : U 0} {op : A -> A -> A} {e : A} [L : IsLeft op e] (x : A) : op e x = x := L.left_unit x\n\
   def viaHyp {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] [L : IsLeft op e] (x : A) : op e x = x := mon_unit_l x\n\
   def viaParent {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] (x y z : A) : op x (op y z) = op (op x y) z := mag_assoc x y z\n\
   def viaExplicit {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] (x : A) : op e x = x := mon_unit_l {{N}} x\n\
   def viaBare {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] : Pi (x : A) -> op e x = x := mon_unit_l\n\
   def viaGlobal {A : U 0} {op : A -> A -> A} {e : A} [L : IsLeft op e] (x : A) : op e x = x := left_unit x\n"

/-- The elaborator's own output for `methSrc` (`feijoa check --emit-core`). -/
private def methV1 : String :=
  "module MethAdv\n\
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
   def IsLeft : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> U 0 :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => cPi (x : A) -> cPathP (_. A) ((op e) x) x\n\
   def IsLeft_mk : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (left_unit : Pi (x : El A) -> PathP (_. El A) ((op e) x) x) -> El (((IsLeft A) op) e) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (left_unit : Pi (x : El A) -> PathP (_. El A) ((op e) x) x) => left_unit\n\
   def IsLeft_left_unit : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (self : El (((IsLeft A) op) e)) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (self : El (((IsLeft A) op) e)) => self\n\
   def left_unit : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (L : El (((IsLeft A) op) e)) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (L : El (((IsLeft A) op) e)) => fun (x : El A) => ((((MethAdv.IsLeft_left_unit A) op) e) L) x\n\
   def viaHyp : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (N : El (((IsMon A) op) e)) -> Pi (L : El (((IsLeft A) op) e)) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (N : El (((IsMon A) op) e)) => fun (L : El (((IsLeft A) op) e)) => fun (x : El A) => ((((MethAdv.IsMon_mon_unit_l A) op) e) N) x\n\
   def viaParent : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (N : El (((IsMon A) op) e)) -> Pi (x : El A) -> Pi (y : El A) -> Pi (z : El A) -> PathP (_. El A) ((op x) ((op y) z)) ((op ((op x) y)) z) :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (N : El (((IsMon A) op) e)) => fun (x : El A) => fun (y : El A) => fun (z : El A) => (((((MethAdv.IsMag_mag_assoc A) op) ((((MethAdv.IsMon_toIsMag A) op) e) N)) x) y) z\n\
   def viaExplicit : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (N : El (((IsMon A) op) e)) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (N : El (((IsMon A) op) e)) => fun (x : El A) => ((((MethAdv.IsMon_mon_unit_l A) op) e) N) x\n\
   def viaBare : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (N : El (((IsMon A) op) e)) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (N : El (((IsMon A) op) e)) => (((MethAdv.IsMon_mon_unit_l A) op) e) N\n\
   def viaGlobal : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (L : El (((IsLeft A) op) e)) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (L : El (((IsLeft A) op) e)) => fun (x : El A) => ((((left_unit A) op) e) L) x\n"

private def methV2 : V2Module := mustParseV2 methSrc

-- The source elaborates and checks, and the validator accepts the elaborator's output: three
-- structures (type former, constructor and projections each: ten declarations) and six more.
#guard methV2.decls.length == 16
#guard match hygFile "MethAdv" methSrc with
  | .ok _ => true
  | .error _ => false
#guard v1ChecksOk (mustParseV1 methV1)
#guard hygVerdict methV2 (mustParseV1 methV1) == 0

/-- `methV1` with the `V1` text `old` (which occurs once) replaced by `new`. -/
private def tamper (old new : String) : SModule :=
  mustParseV1 (methV1.replace old new)

private def hypCall : String := "((((MethAdv.IsMon_mon_unit_l A) op) e) N) x"
private def parCall : String :=
  "(((((MethAdv.IsMag_mag_assoc A) op) ((((MethAdv.IsMon_toIsMag A) op) e) N)) x) y) z"
private def globCall : String := "((((left_unit A) op) e) L) x"

-- Positive controls for the tamper helper.
#guard hygVerdict methV2 (tamper parCall parCall) == 0
#guard hygVerdict methV2 (tamper globCall globCall) == 0

-- `mon_unit_l` lowered to the field of another class with the same type, `IsLeft_left_unit`,
-- whose instance `L` is in scope: the validator rejects it (in `viaHyp`; `viaExplicit` has the
-- same call, and the first occurrence is `viaHyp`'s).
private def advWrongClass : SModule :=
  tamper "fun (L : El (((IsLeft A) op) e)) => fun (x : El A) => ((((MethAdv.IsMon_mon_unit_l A) op) e) N) x"
    "fun (L : El (((IsLeft A) op) e)) => fun (x : El A) => ((((MethAdv.IsLeft_left_unit A) op) e) L) x"
#guard v1ChecksOk advWrongClass
#guard hygVerdict methV2 advWrongClass == 1

-- The receiver of a method is an instance slot: a beta-redex around the hypothesis is no fill.
private def advRedexRecv : SModule :=
  tamper parCall
    "(((((MethAdv.IsMag_mag_assoc A) op) ((((MethAdv.IsMon_toIsMag A) op) e) ((fun (n : El (((IsMon A) op) e)) => n) N))) x) y) z"
#guard v1ChecksOk advRedexRecv
#guard hygVerdict methV2 advRedexRecv == 1

-- `mag_assoc` lowered to the parent's projection applied straight to `N`, skipping `toIsMag`:
-- ill-typed, so the kernel rejects it; the validator's verdict is not needed here.
#guard !v1ChecksOk (tamper parCall "(((((MethAdv.IsMag_mag_assoc A) op) N) x) y) z")

-- `left_unit` names a global: the method of the same name is not what `left_unit x` means.
private def advGlobalAsMethod : SModule :=
  tamper globCall "((((MethAdv.IsLeft_left_unit A) op) e) L) x"
#guard v1ChecksOk advGlobalAsMethod
#guard hygVerdict methV2 advGlobalAsMethod == 1

/-! ## Declarations checked by the validator alone

Each `V2` declaration below is appended to `methSrc` and each `V1` one to `methV1`; neither goes
through the elaborator. -/

private def withDecl (v2 v1 : String) : V2Module × SModule :=
  (mustParseV2 (methSrc ++ v2), mustParseV1 (methV1 ++ v1))

private def verdict (p : V2Module × SModule) : Nat := hygVerdict p.1 p.2

-- An author argument never stands in the receiver's place: `mon_unit_l M` is not `S_f ... M`,
-- though `M` is a hypothesis of the class and the `V1` term is well typed.
private def recvArg : V2Module × SModule :=
  withDecl
    "def recvArg {A : U 0} {op : A -> A -> A} {e : A} (M : IsMon op e) : Pi (x : A) -> op e x = x := mon_unit_l M\n"
    "def recvArg : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (M : El (((IsMon A) op) e)) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
       fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (M : El (((IsMon A) op) e)) => (((MethAdv.IsMon_mon_unit_l A) op) e) M\n"
#guard v1ChecksOk recvArg.2
#guard verdict recvArg == 1
-- ...while the bare method, whose slot holds `M`, is accepted against the same `V1`.
private def recvBare : V2Module × SModule :=
  withDecl
    "def recvArg {A : U 0} {op : A -> A -> A} {e : A} (M : IsMon op e) : Pi (x : A) -> op e x = x := mon_unit_l\n"
    "def recvArg : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (M : El (((IsMon A) op) e)) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
       fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (M : El (((IsMon A) op) e)) => (((MethAdv.IsMon_mon_unit_l A) op) e) M\n"
#guard verdict recvBare == 0

-- A local binder named like a field is the local, not the method.
private def shadowV2 : String :=
  "def shadow {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] (mon_unit_l : Pi (x : A) -> op e x = x) (x : A) : op e x = x := mon_unit_l x\n"
private def shadowV1 (body : String) : String :=
  "def shadow : Pi (A : U 0) -> Pi (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) -> Pi (e : El A) -> Pi (N : El (((IsMon A) op) e)) -> Pi (mon_unit_l : Pi (x : El A) -> PathP (_. El A) ((op e) x) x) -> Pi (x : El A) -> PathP (_. El A) ((op e) x) x :=\n\
     fun (A : U 0) => fun (op : Pi (_ : El A) -> Pi (_ : El A) -> El A) => fun (e : El A) => fun (N : El (((IsMon A) op) e)) => fun (mon_unit_l : Pi (x : El A) -> PathP (_. El A) ((op e) x) x) => fun (x : El A) => " ++ body ++ "\n"
#guard verdict (withDecl shadowV2 (shadowV1 "mon_unit_l x")) == 0
private def shadowAsMethod : V2Module × SModule :=
  withDecl shadowV2 (shadowV1 hypCall)
#guard v1ChecksOk shadowAsMethod.2
#guard verdict shadowAsMethod == 1

-- A field name that two visible structures declare names no method (`resolveMethod`), even
-- against the projection of one of them; `D.dup` names it.
private def dupStructs : String :=
  "structure DupA {A : U 0} (e : A) : U 0 where\n  dup : A\nend\n\
   structure DupB {A : U 0} (e : A) : U 0 where\n  dup : A\nend\n"
private def dupV1 : String :=
  "def DupA : Pi (A : U 0) -> Pi (e : El A) -> U 0 :=\n  fun (A : U 0) => fun (e : El A) => A\n\
   def DupA_mk : Pi (A : U 0) -> Pi (e : El A) -> Pi (dup : El A) -> El ((DupA A) e) :=\n  fun (A : U 0) => fun (e : El A) => fun (dup : El A) => dup\n\
   def DupA_dup : Pi (A : U 0) -> Pi (e : El A) -> Pi (self : El ((DupA A) e)) -> El A :=\n  fun (A : U 0) => fun (e : El A) => fun (self : El ((DupA A) e)) => self\n\
   def DupB : Pi (A : U 0) -> Pi (e : El A) -> U 0 :=\n  fun (A : U 0) => fun (e : El A) => A\n\
   def DupB_mk : Pi (A : U 0) -> Pi (e : El A) -> Pi (dup : El A) -> El ((DupB A) e) :=\n  fun (A : U 0) => fun (e : El A) => fun (dup : El A) => dup\n\
   def DupB_dup : Pi (A : U 0) -> Pi (e : El A) -> Pi (self : El ((DupB A) e)) -> El A :=\n  fun (A : U 0) => fun (e : El A) => fun (self : El ((DupB A) e)) => self\n\
   def useDup : Pi (A : U 0) -> Pi (e : El A) -> Pi (D : El ((DupA A) e)) -> El A :=\n\
     fun (A : U 0) => fun (e : El A) => fun (D : El ((DupA A) e)) => ((MethAdv.DupA_dup A) e) D\n"
private def dupMethod : V2Module × SModule :=
  withDecl (dupStructs ++ "def useDup {A : U 0} {e : A} [D : DupA e] : A := dup\n") dupV1
#guard v1ChecksOk dupMethod.2
#guard verdict dupMethod == 1
#guard verdict (withDecl (dupStructs ++ "def useDup {A : U 0} {e : A} [D : DupA e] : A := D.dup\n") dupV1) == 0

/-! ## Elaborator errors -/

private def methErrCode (body : String) : String :=
  match hygFile "MethAdv" (methSrc ++ body) with
  | .ok _ => "ok"
  | .error (.elabErr (.ambiguousMethod ..)) => "METHOD_AMBIGUOUS"
  | .error (.elabErr (.instanceNotFound ..)) => "INSTANCE_NOT_FOUND"
  | .error (.elabErr (.instanceAmbiguous ..)) => "INSTANCE_AMBIGUOUS"
  | .error (.elabErr (.unknownName ..)) => "UNKNOWN_NAME"
  | .error (.parseOrGraph _) => "parse"
  | .error _ => "other"

-- Two structures declare `dup`: the method is ambiguous, and the projection is the form.
#guard methErrCode (dupStructs ++ "def useDup {A : U 0} {e : A} [D : DupA e] : A := dup\n") ==
  "METHOD_AMBIGUOUS"
#guard methErrCode (dupStructs ++ "def useDup {A : U 0} {e : A} [D : DupA e] : A := D.dup\n") == "ok"
-- A method with no instance of its class in scope.
#guard methErrCode "def bad {A : U 0} {op : A -> A -> A} {e : A} (x : A) : op e x = x := mon_unit_l x\n" ==
  "INSTANCE_NOT_FOUND"
-- Two hypotheses of the class: neither is chosen, and `{{e}}` chooses.
#guard methErrCode "def bad {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] [M : IsMon op e] (x : A) :\n\
    op e x = x := mon_unit_l x\n" == "INSTANCE_AMBIGUOUS"
#guard methErrCode "def ok {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] [M : IsMon op e] (x : A) :\n\
    op e x = x := mon_unit_l {{M}} x\n" == "ok"
-- `@f` takes no method: write the projection `@S_f` with every argument.
#guard methErrCode "def bad {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] (x : A) : op e x = x :=\n\
    @mon_unit_l A op e N x\n" == "UNKNOWN_NAME"
#guard methErrCode "def ok {A : U 0} {op : A -> A -> A} {e : A} [N : IsMon op e] (x : A) : op e x = x :=\n\
    @IsMon_mon_unit_l A op e N x\n" == "ok"
-- A name that is no field of a visible structure stays unknown.
#guard methErrCode "def bad {A : U 0} (x : A) : A := not_a_field x\n" == "UNKNOWN_NAME"

end Feijoa.V2.Tests

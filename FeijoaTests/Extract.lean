import Feijoa.Kernel
import Feijoa.Extract
import Feijoa.CLI

namespace Feijoa.Extract.Tests

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend
open Feijoa.Extract

private def modN (segs : List String) : ModName := segs.map String.toList

/-! ## 1. `F1` Extraction (`add`, proof-erased `certAdd`, `cleanDouble` beside `unusedAx`, `dataDemo`) -/

private def extractF1Sig : Sig :=
  -- 0: axiom unusedAx : Bool
  let s0 := Sig.nil.snoc ⟨.bool, .axiomDecl, 0⟩
  -- 1: def add : Nat -> Nat -> Nat
  let addTy : Ty 0 0 := .pi .nat (.pi .nat .nat)
  let addBody : Tm 0 0 :=
    .lam .nat (.lam .nat (.natRec .nat (.var 0) (.succ (.var 0)) (.var 1)))
  let s1 := s0.snoc ⟨addTy, .defDecl addBody, 0⟩
  -- 2: def certAdd : Pi (m n : Nat) -> Sigma (s : Nat) * PathP (_. Nat) s (add m n)
  let certAddTy : Ty 0 0 :=
    .pi .nat (.pi .nat (.sigma .nat (.pathP .nat (.var 0) (.app (.app (.const 1) (.var 2)) (.var 1)))))
  let certAddBody : Tm 0 0 :=
    .lam .nat (.lam .nat
      (.pair (.app (.app (.const 1) (.var 1)) (.var 0))
        (.plam (.app (.app (.const 1) (.var 1)) (.var 0)))))
  let s2 := s1.snoc ⟨certAddTy, .defDecl certAddBody, 0⟩
  -- 3: def cleanDouble : Nat -> Nat := fun n => add n n
  let s3 := s2.snoc ⟨.pi .nat .nat, .defDecl (.lam .nat (.app (.app (.const 1) (.var 0)) (.var 0))), 0⟩
  -- 4: def dataDemo : Sigma (Sum Nat Bool) * Unit -> Sum (Sigma Bool * Nat) Unit
  let inTy : Ty 0 0 := .sigma (.sum .nat .bool) .unit
  let outTy : Ty 0 0 := .sum (.sigma .bool .nat) .unit
  let dataBody : Tm 0 0 :=
    .lam inTy
      (.sumRec outTy.tshift.tshift
        (.inl (.pair .true (.succ (.var 0))))
        (.boolRec outTy.tshift.tshift.tshift (.var 0)
          (.inl (.pair .false .zero))
          (.inr (.snd (.var 1))))
        (.fst (.var 0)))
  s3.snoc ⟨.pi inTy outTy.tshift, .defDecl dataBody, 0⟩

example : checkSig 32 extractF1Sig = .ok () := rfl

example :
    let rAdd :=
      match extractToIR 32 extractF1Sig 1 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat, .nat], output := .nat } then
            let f : Nat → Nat → Nat := (h ▸ prog.ir).eval ()
            some (f 17 25, f 0 7, f 5 0)
          else none
      | .error _ => none
    let rCert :=
      match extractToIR 32 extractF1Sig 2 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat, .nat], output := .nat } then
            let f : Nat → Nat → Nat := (h ▸ prog.ir).eval ()
            some (f 17 25, prog.hasErasedInputPreconds)
          else none
      | .error _ => none
    let rDouble :=
      match extractToIR 32 extractF1Sig 3 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat], output := .nat } then
            let f : Nat → Nat := (h ▸ prog.ir).eval ()
            some (f 21)
          else none
      | .error _ => none
    let rData :=
      match extractToIR 32 extractF1Sig 4 with
      | .ok prog =>
          if h : prog.sig =
              { inputs := [.pair (.sum .nat .bool) .unit]
                output := .sum (.pair .bool .nat) .unit } then
            let f := (h ▸ prog.ir).eval ()
            some (f (.inl 41, ()), f (.inr true, ()), f (.inr false, ()))
          else none
      | .error _ => none
    (rAdd, rCert, rDouble, rData) =
      (some (42, 7, 5), some (42, false), some 42,
       some (.inl (true, 42), .inl (false, 0), .inr ())) := rfl

/-! ## 2. Verified Strict RFC 8259 JSON Codecs -/

example :
    (decodeJsonChars .unit (encodeJsonChars .unit ()),
     decodeJsonChars .bool (encodeJsonChars .bool true),
     decodeJsonChars .nat (encodeJsonChars .nat 500001),
     decodeJsonChars (.pair .nat .bool) (encodeJsonChars (.pair .nat .bool) (42, false)),
     decodeJsonChars (.sum .nat .unit) (encodeJsonChars (.sum .nat .unit) (.inl 9)),
     decodeJsonChars (.sum .nat .unit) (encodeJsonChars (.sum .nat .unit) (.inr ()))) =
    (.ok (), .ok true, .ok 500001, .ok (42, false), .ok (.inl 9), .ok (.inr ())) := rfl

example :
    decodeArgsChars [.nat, .nat] (" [ 17 , 25 ] ".toList) = .ok (17, (25, ())) := rfl

example :
    decodeArgsChars [] (" [ ] ".toList) = .ok () := rfl

example :
    decodeJsonChars (.sum .nat .bool) (" { \"inl\" : 42 } ".toList) = .ok (.inl 42) := rfl

/-! ## 3. `F2` Static Cubical Extraction (`coe`, `com`, `fhcom`, `split`, `transportCert`) -/

private def extractF2Sig : Sig :=
  -- 0: coeNat : Nat -> Nat
  let s0 := Sig.nil.snoc ⟨.pi .nat .nat, .defDecl (.lam .nat (Tm.coe .nat .zero .one (.var 0))), 0⟩
  -- 1: coeSum : Sum Nat Bool -> Sum Nat Bool
  let sumTy : Ty 0 0 := .sum .nat .bool
  let s1 := s0.snoc ⟨.pi sumTy sumTy.tshift, .defDecl (.lam sumTy (Tm.coe sumTy.tshift.dshift .zero .one (.var 0))), 0⟩
  -- 2: coePiApp : Nat -> Nat
  let s2 := s1.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.app (Tm.coe (.pi .nat .nat) .zero .one (.lam .nat (.succ (.var 0)))) (.var 0))), 0⟩
  -- 3: transportCert : Pi (x y : Nat) (p : PathP Nat x y) (s : Sigma (n : Nat) * PathP Nat x n) -> Sigma (n : Nat) * PathP Nat y n
  let sigX : Ty 0 3 := .sigma .nat (.pathP .nat (.var 3) (.var 0))
  let sigY : Ty 0 4 := .sigma .nat (.pathP .nat (.var 3) (.var 0))
  let sigLine : Ty 1 4 := .sigma .nat (.pathP .nat (.papp (.var 2) (.var 1)) (.var 0))
  let transportTy : Ty 0 0 :=
    .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0)) (.pi sigX sigY)))
  let transportBody : Tm 0 0 :=
    .lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.lam sigX (Tm.coe sigLine .zero .one (.var 0)))))
  let s3 := s2.snoc ⟨transportTy, .defDecl transportBody, 0⟩
  -- 4: comRefl : Nat -> Nat
  let s4 := s3.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.com .nat .zero .zero (.ceq .zero .zero) (.succ (.var 0)) (.succ (.var 0)))), 0⟩
  -- 5: comFace : Nat -> Nat
  let s5 := s4.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.com .nat .zero .one (.ceq .zero .zero) (.succ (.var 0)) (.succ (.var 0)))), 0⟩
  -- 6: fhcomRefut : Nat -> Nat
  let s6 := s5.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.fhcom .nat .zero .one (.ceq .zero .one) .abort (.succ (.var 0)))), 0⟩
  -- 7: splitStatic : Nat -> Nat
  s6.snoc ⟨.pi .nat .nat,
    .defDecl (.lam .nat (.split (.ceq .zero .zero) (.succ (.var 0)) (.ceq .zero .one) .zero)), 0⟩

example : checkSig 32 extractF2Sig = .ok () := rfl

example :
    let evalNat1 (id : DeclId) (arg : Nat) : Option Nat :=
      match extractToIR 32 extractF2Sig id with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat], output := .nat } then
            some (((h ▸ prog.ir).eval ()) arg)
          else none
      | .error _ => none
    let rCoeSum :=
      match extractToIR 32 extractF2Sig 1 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.sum .nat .bool], output := .sum .nat .bool } then
            let f := (h ▸ prog.ir).eval ()
            some (f (.inl 7), f (.inr true))
          else none
      | .error _ => none
    let rTransport :=
      match extractToIR 32 extractF2Sig 3 with
      | .ok prog =>
          if h : prog.sig = { inputs := [.nat, .nat, .nat], output := .nat } then
            let f : Nat → Nat → Nat → Nat := (h ▸ prog.ir).eval ()
            some (f 10 20 99, prog.hasErasedInputPreconds)
          else none
      | .error _ => none
    (evalNat1 0 42, rCoeSum, evalNat1 2 41, rTransport,
     evalNat1 4 41, evalNat1 5 41, evalNat1 6 41, evalNat1 7 41) =
      (some 42, some (.inl 7, .inr true), some 42, some (99, true),
       some 42, some 42, some 42, some 42) := rfl

/-! ## 4. Compact End-to-End `checkCharModules` → `extractToIR` Smoke Test -/

private def smokeSrc : List Char :=
  String.toList "module Smoke\ndef inc : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n"

private def smokeFiles : ModName → Option (List Char) := fun m =>
  if m = modN ["Smoke"] then some smokeSrc else none

set_option maxRecDepth 8192 in
example :
    (match checkCharModules smokeFiles (modN ["Smoke"]) 32 with
     | .error _ => none
     | .ok r =>
         match extractToIR 32 r.sig 0 with
         | .ok prog =>
             if h : prog.sig = { inputs := [.nat], output := .nat } then
               let f : Nat → Nat := (h ▸ prog.ir).eval ()
               some (f 41)
             else none
         | .error _ => none) = some 42 := rfl

end Feijoa.Extract.Tests

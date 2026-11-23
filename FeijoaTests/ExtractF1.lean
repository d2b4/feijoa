import Feijoa.Extract
import Feijoa.CLI

namespace Feijoa.Extract.Tests

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Extract

private def modN (segs : List String) : ModName := segs.map String.toList

-- End-to-end: `.fj` source -> `checkCharModules` -> `extractToIR` -> `IRExpr.eval`
-- Includes `add`, proof-carrying `certAdd` (whose `PathP` field erases to `Nat`),
-- an unrelated `axiom` in the same module, and `cleanDouble` (allowed to extract!).
private def extractDemoSrc : List Char :=
  String.toList
    "module Examples.ExtractDemo\n\
     axiom unusedAx : Bool\n\
     def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
       fun (m : Nat) => fun (n : Nat) =>\n\
         natRec (_. Nat) n (k rec. succ rec) m\n\
     def certAdd :\n\
       Pi (m : Nat) -> Pi (n : Nat) ->\n\
         Sigma (s : Nat) * PathP (_. Nat) s (add m n) :=\n\
       fun (m : Nat) => fun (n : Nat) =>\n\
         (add m n, <i> add m n)\n\
     def cleanDouble : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => add n n\n\
     def dataDemo : Pi (p : Sigma (x : Sum Nat Bool) * Unit) -> Sum (Sigma (b : Bool) * Nat) Unit :=\n\
       fun (p : Sigma (x : Sum Nat Bool) * Unit) =>\n\
         sumRec (_. Sum (Sigma (b : Bool) * Nat) Unit)\n\
           (n. inl (true, succ n))\n\
           (b. boolRec (_. Sum (Sigma (b : Bool) * Nat) Unit) b (inl (false, zero)) (inr (snd p)))\n\
           (fst p)\n"

private def extractDemoFiles : ModName → Option (List Char) := fun m =>
  if m = modN ["Examples", "ExtractDemo"] then some extractDemoSrc else none

-- Extract `add` (1), proof-erased `certAdd` (2), `cleanDouble` (3, despite unrelated `axiom unusedAx`),
-- and `dataDemo` (4, all 5 `DataTy`s) from the single checked module in one kernel-verified pass!
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    (match checkCharModules extractDemoFiles (modN ["Examples", "ExtractDemo"]) 64 with
     | .error _ => none
     | .ok r =>
         let rAdd :=
           match extractToIR 64 r.sig 1 with
           | .ok prog =>
               if h : prog.sig = { inputs := [.nat, .nat], output := .nat } then
                 let f : Nat → Nat → Nat := (h ▸ prog.ir).eval ()
                 some (f 17 25, f 0 7, f 5 0)
               else none
           | .error _ => none
         let rCert :=
           match extractToIR 64 r.sig 2 with
           | .ok prog =>
               if h : prog.sig = { inputs := [.nat, .nat], output := .nat } then
                 let f : Nat → Nat → Nat := (h ▸ prog.ir).eval ()
                 some (f 17 25)
               else none
           | .error _ => none
         let rDouble :=
           match extractToIR 64 r.sig 3 with
           | .ok prog =>
               if h : prog.sig = { inputs := [.nat], output := .nat } then
                 let f : Nat → Nat := (h ▸ prog.ir).eval ()
                 some (f 21)
               else none
           | .error _ => none
         let rData :=
           match extractToIR 64 r.sig 4 with
           | .ok prog =>
               if h : prog.sig =
                   { inputs := [.pair (.sum .nat .bool) .unit]
                     output := .sum (.pair .bool .nat) .unit } then
                 let f := (h ▸ prog.ir).eval ()
                 some (f (.inl 41, ()), f (.inr true, ()), f (.inr false, ()))
               else none
           | .error _ => none
         some (rAdd, rCert, rDouble, rData)) =
      some (some (42, 7, 5), some 42, some 42,
        some (.inl (true, 42), .inl (false, 0), .inr ())) := rfl

-- Verified JSON codec concrete round-trips & whitespace tolerance across all 5 `DataTy`s.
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


end Feijoa.Extract.Tests

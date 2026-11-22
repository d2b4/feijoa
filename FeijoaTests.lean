import Feijoa
import FeijoaTests.Negative

open Feijoa

-- A free variable becomes bound when checked in a context with one binder.
example : (Term.var 0).isScoped 0 = false := rfl
example : (Term.var 0).isScoped 1 = true := rfl

-- λx. λy. x y refers to both binders.
example : (Term.lam (.lam (.app (.var 1) (.var 0)))).isScoped 0 = true := rfl

-- Either side of an application can introduce an out-of-scope reference.
example : (Term.lam (.app (.var 1) (.var 0))).isScoped 0 = false := rfl
example : (Term.lam (.app (.var 0) (.var 1))).isScoped 0 = false := rfl

namespace Feijoa.Cubical.Tests

-- The inner binder receives zero. The path application refers to the outer
-- binder and must still see the original dimension after both beta steps.
private def outer : Expr 1 1 :=
  .lineApp (.lineApp (.pathApp 0 (.var 1)) .zero) (.var 0)

example : outer.reduce Dim.var = .pathApp 0 (.var 0) := rfl
example : outer.reduce (fun _ => .zero : Fin 1 → Dim 0) = .pathApp 0 .zero := rfl
example : outer.reduce (fun _ => .one : Fin 1 → Dim 0) = .pathApp 0 .one := rfl

private def shadow : Expr 1 1 :=
  .lineApp (.lineApp (.pathApp 0 (.var 0)) .zero) (.var 0)

example : shadow.reduce Dim.var = .pathApp 0 .zero := rfl

example : negation.check.map Checked.extract = .ok ⟨true, false⟩ := rfl

-- The result applies the line at one, but the other face must also check.
example : ({ negation with left := .input } : Program).emitLean =
    .error .leftMismatch := rfl
example : ({ negation with right := .input } : Program).emitLean =
    .error .rightMismatch := rfl

-- Accept a boundary after Boolean reduction, even with the input still open.
private def identityProgram : Program where
  left := .branch (.lit false) (.lit false) .input
  right := .input
  line := .input
  result := .pathApp 0 .zero

example : identityProgram.check.map Checked.extract = .ok ⟨false, true⟩ := rfl

-- Agreement on the two runtime inputs is not a rule of judgmental equality.
example : ({ identityProgram with right := .branch .input (.lit true) (.lit false) } :
    Program).emitLean = .error .rightMismatch := rfl

-- Keep the result expression independent of the exporter's choice of example.
example : ({ negation with result := .lit true } : Program).check.map Checked.extract =
    .ok ⟨true, true⟩ := rfl
example : ({ negation with result := .lit false } : Program).check.map Checked.extract =
    .ok ⟨false, false⟩ := rfl

end Feijoa.Cubical.Tests

namespace Feijoa.Syntax.Tests

-- Diagonal substitution merges two distinct dimension variables cleanly.
private def twoDimApp : Tm 2 1 :=
  .papp (.papp (.var 0) (.var 1)) (.var 0)

example : twoDimApp.dsubst DSub.diag0 = .papp (.papp (.var 0) (.var 0)) (.var 0) := rfl

-- Commutation of term and dimension substitution under a path abstraction (`plam`).
private def plamVar : Tm 1 1 :=
  .plam (.papp (.var 0) (.var 0))

example (r : Dim 0) (u : Tm 1 0) :
    (plamVar.tsubst1 u).dsubst1 r = (plamVar.dsubst1 r).tsubst1 (u.dsubst1 r) :=
  Tm.tsubst1_dsubst (DSub.single r) plamVar u

-- Snoc signature lookup preserves earlier DeclIds after appending.
private def s0 : Sig := .snoc .nil { ty := .nat, kind := .defDecl .zero }
private def s1 : Sig := .snoc s0 { ty := .bool, kind := .defDecl .true }

example : s0.lookup 0 = some { ty := .nat, kind := .defDecl .zero } := rfl
example : s1.lookup 0 = some { ty := .nat, kind := .defDecl .zero } := rfl
example : s1.lookup 1 = some { ty := .bool, kind := .defDecl .true } := rfl
example : s1.lookup 2 = none := rfl

end Feijoa.Syntax.Tests

namespace Feijoa.Kernel.Tests

open Feijoa.Syntax
open Feijoa.Kernel

private def natArr {d n : Nat} : Ty d n := .pi .nat .nat

-- DeclId 0: add : Nat → Nat → Nat
private def addDecl : Decl :=
  { ty := .pi .nat (.pi .nat .nat)
    kind := .defDecl (.lam .nat (.lam .nat (.natRec .nat (.var 0) (.succ (.var 0)) (.var 1)))) }

-- DeclId 1: add_zero_left : Π (n : Nat), PathP Nat (add 0 n) n
private def addZeroLeftDecl : Decl :=
  { ty := .pi .nat (.pathP .nat (.app (.app (.const 0) .zero) (.var 0)) (.var 0))
    kind := .defDecl (.lam .nat (.plam (.var 0))) }

-- DeclId 2: add_zero_right : Π (n : Nat), PathP Nat (add n 0) n
private def addZeroRightDecl : Decl :=
  let motive : Ty 0 2 := .pathP .nat (.app (.app (.const 0) (.var 0)) .zero) (.var 0)
  { ty := .pi .nat (.pathP .nat (.app (.app (.const 0) (.var 0)) .zero) (.var 0))
    kind := .defDecl (.lam .nat (.natRec motive (.plam .zero)
      (.plam (.succ (.papp (.var 0) (.var 0)))) (.var 0))) }

-- DeclId 3: funext on `Nat → Nat` using open neutral `PathP` endpoint reduction `(h x) @ 0 ↦ f x`.
private def funextDecl : Decl :=
  let hTy : Ty 0 2 := .pi .nat (.pathP .nat (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))
  { ty := .pi natArr (.pi natArr (.pi hTy (.pathP natArr (.var 2) (.var 1))))
    kind := .defDecl (.lam natArr (.lam natArr (.lam hTy
      (.plam (.lam .nat (.papp (.app (.var 1) (.var 0)) (.var 0))))))) }

-- DeclId 4: ap on `Nat → Nat`
private def apDecl : Decl :=
  { ty := .pi natArr (.pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0))
      (.pathP .nat (.app (.var 3) (.var 2)) (.app (.var 3) (.var 1))))))
    kind := .defDecl (.lam natArr (.lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.plam (.app (.var 3) (.papp (.var 0) (.var 0)))))))) }

-- DeclId 5: unit η via PathP
private def unitEtaDecl : Decl :=
  { ty := .pi .unit (.pathP .unit (.var 0) .tt)
    kind := .defDecl (.lam .unit (.plam .tt)) }

-- DeclId 6: Sum swap
private def sumSwapDecl : Decl :=
  { ty := .pi (.sum .nat .bool) (.sum .bool .nat)
    kind := .defDecl (.lam (.sum .nat .bool)
      (.sumRec (.sum .bool .nat) (.inr (.var 0)) (.inl (.var 0)) (.var 0))) }

-- DeclId 7: Dependent Sigma projection
private def sigmaProjDecl : Decl :=
  let sigTy : Ty 0 0 := .sigma .nat (.pathP .nat (.var 0) (.var 0))
  { ty := .pi sigTy (.pathP .nat (.fst (.var 0)) (.fst (.var 0)))
    kind := .defDecl (.lam sigTy (.snd (.var 0))) }

-- DeclId 8: Empty elimination
private def exfalsoDecl : Decl :=
  { ty := .pi .empty .nat
    kind := .defDecl (.lam .empty (.emptyRec .nat (.var 0))) }

-- DeclId 9: Opaque definition (type-checks, does not unfold)
private def opaqueZeroDecl : Decl :=
  { ty := .nat
    kind := .opaqueDecl .zero }

-- DeclId 10: Axiom declaration
private def axiomNatDecl : Decl :=
  { ty := .nat
    kind := .axiomDecl }

private def sampleSig : Sig :=
  Sig.nil
    |> (·.snoc addDecl)
    |> (·.snoc addZeroLeftDecl)
    |> (·.snoc addZeroRightDecl)
    |> (·.snoc funextDecl)
    |> (·.snoc apDecl)
    |> (·.snoc unitEtaDecl)
    |> (·.snoc sumSwapDecl)
    |> (·.snoc sigmaProjDecl)
    |> (·.snoc exfalsoDecl)
    |> (·.snoc opaqueZeroDecl)
    |> (·.snoc axiomNatDecl)

example : checkSig 64 sampleSig = .ok () := rfl

-- Closed arithmetic computation: add 2 3 ≡ 5
private def two : Tm 0 0 := .succ (.succ .zero)
private def three : Tm 0 0 := .succ (.succ (.succ .zero))
private def five : Tm 0 0 := .succ (.succ (.succ (.succ (.succ .zero))))

example : convTm 64 sampleSig [] .nil (.app (.app (.const 0) two) three) five .nat = .ok true := rfl

-- Assumption-free prefix (declarations 0..9, including opaqueZero, excluding axiomNat)
private def afSampleSig : Sig :=
  Sig.nil
    |> (·.snoc addDecl)
    |> (·.snoc addZeroLeftDecl)
    |> (·.snoc addZeroRightDecl)
    |> (·.snoc funextDecl)
    |> (·.snoc apDecl)
    |> (·.snoc unitEtaDecl)
    |> (·.snoc sumSwapDecl)
    |> (·.snoc sigmaProjDecl)
    |> (·.snoc exfalsoDecl)
    |> (·.snoc opaqueZeroDecl)

private theorem afSampleSig_wf : Rules.SigWf afSampleSig :=
  checkSig_sound 64 (by rfl)

private theorem afSampleSig_af : Rules.AssumptionFree afSampleSig := by
  repeat (first | exact trivial | exact ⟨by assumption, by intro h; cases h⟩ | constructor)
  all_goals (first | exact trivial | (intro h; cases h))

-- Semantic model consequences on the checked 10-declaration signature
example (t : Tm 0 0) : ¬ Rules.HasType afSampleSig [] .nil t .empty :=
  Model.consistency afSampleSig_af afSampleSig_wf t

example (p : Tm 0 0) : ¬ Rules.HasType afSampleSig [] .nil p (.pathP .bool .true .false) :=
  Model.path_bool_disjoint afSampleSig_af afSampleSig_wf p

example : ¬ Rules.TmEq afSampleSig (d := 0) [] .nil .true .false .bool :=
  Model.bool_disjoint afSampleSig_af afSampleSig_wf

example : Model.EvalNat afSampleSig (.const 9) 0 :=
  Model.Steps.single (.const_opaque (A := .nat) (body := .zero) rfl)

end Feijoa.Kernel.Tests

namespace Feijoa.Frontend.Tests

open Feijoa.Frontend

set_option maxRecDepth 8192

private def modName (parts : List String) : ModName :=
  parts.map String.toList

private def natAddSrc : List Char :=
  String.toList
    "module Examples.NatAdd\n\
     -- Worked V1 example from docs/design/language.md\n\
     def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
       fun (m : Nat) =>\n\
         natRec (_. Pi (n : Nat) -> Nat)\n\
           (fun (n : Nat) => n)\n\
           (k rec. fun (n : Nat) => succ (rec n))\n\
           m\n\
     theorem add_zero_left :\n\
       Pi (n : Nat) -> PathP (_. Nat) (add zero n) n :=\n\
       fun (n : Nat) => <i> n\n"

private def natAddFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "NatAdd"] then some natAddSrc else none

-- Examples.NatAdd checks cleanly, covers both decls, and has zero assumptions.
example :
    (match checkCharModules natAddFiles (modName ["Examples", "NatAdd"]) 64 with
     | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
     | .error _ => (0, 0, [])) = (1, 2, [[], []]) := by
  decide

private def funextSrc : List Char :=
  String.toList
    "module Examples.Funext\n\
     theorem funext :\n\
       Pi (f : Pi (x : Nat) -> Nat) ->\n\
       Pi (g : Pi (x : Nat) -> Nat) ->\n\
       Pi (h : Pi (x : Nat) -> PathP (_. Nat) (f x) (g x)) ->\n\
       PathP (_. Pi (x : Nat) -> Nat) f g :=\n\
       fun (f : Pi (x : Nat) -> Nat) =>\n\
       fun (g : Pi (x : Nat) -> Nat) =>\n\
       fun (h : Pi (x : Nat) -> PathP (_. Nat) (f x) (g x)) =>\n\
         <i> fun (x : Nat) => (h x) @ i\n"

private def funextFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "Funext"] then some funextSrc else none

example :
    (match checkCharModules funextFiles (modName ["Examples", "Funext"]) 64 with
     | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
     | .error _ => (0, 0, [])) = (1, 1, [[]]) := by
  decide

private def natBaseSrc : List Char :=
  String.toList
    "module Examples.NatBase\n\
     def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
       fun (m : Nat) =>\n\
         natRec (_. Pi (n : Nat) -> Nat)\n\
           (fun (n : Nat) => n)\n\
           (k rec. fun (n : Nat) => succ (rec n))\n\
           m\n\
     def one : Nat := succ zero\n\
     def double : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => add n n\n"

private def natClientSrc : List Char :=
  String.toList
    "module Examples.NatClient\n\
     import Examples.NatBase\n\
     def two : Nat := Examples.NatBase.double one\n\
     def pairDemo : Sigma (x : Nat) * Bool := (add one one, true)\n\
     def sumDemo : Pi (s : Sum Nat Bool) -> Nat :=\n\
       fun (s : Sum Nat Bool) =>\n\
         sumRec (_. Nat) (a. a) (b. boolRec (_. Nat) b one zero) s\n\
     def exfalso : Pi (e : Empty) -> Unit :=\n\
       fun (e : Empty) => emptyRec (_. Unit) e\n\
     theorem two_eq : PathP (_. Nat) two (succ (succ zero)) :=\n\
       <i> succ (succ zero)\n"

private def multiFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "NatBase"] then some natBaseSrc
  else if m = modName ["Examples", "NatClient"] then some natClientSrc
  else none

-- Multi-file import resolution: NatBase loaded strictly before NatClient, 8 total decls.
set_option maxHeartbeats 800000 in
example :
    (match checkCharModules multiFiles (modName ["Examples", "NatClient"]) 64 with
     | .ok r => (r.modules.map (·.name), r.decls.length)
     | .error _ => ([], 0)) =
      ([modName ["Examples", "NatBase"], modName ["Examples", "NatClient"]], 8) := by
  decide

-- Transitive assumption ledger tracks axioms across def and theorem declarations.
private def axiomLedgerSrc : List Char :=
  String.toList
    "module Examples.Assumps\n\
     axiom magic : Nat\n\
     def useMagic : Nat := magic\n\
     theorem thmMagic : PathP (_. Nat) useMagic magic := <i> magic\n\
     def clean : Nat := zero\n"

private def axiomLedgerFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "Assumps"] then some axiomLedgerSrc else none

example :
    (match checkCharModules axiomLedgerFiles (modName ["Examples", "Assumps"]) 64 with
     | .ok r => r.decls.map (fun d => d.assumptions)
     | .error _ => []) = [[0], [0], [0], []] := by
  decide

-- Qualified name disambiguates two imported modules exporting the same symbol name.
private def ambigASrc : List Char := String.toList "module A\ndef foo : Nat := zero\n"
private def ambigBSrc : List Char := String.toList "module B\ndef foo : Nat := succ zero\n"
private def qualOkSrc : List Char :=
  String.toList "module C\nimport A\nimport B\ndef ok : Nat := A.foo\n"

private def qualOkFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["A"] then some ambigASrc
  else if m = modName ["B"] then some ambigBSrc
  else if m = modName ["C"] then some qualOkSrc
  else none

example :
    (match checkCharModules qualOkFiles (modName ["C"]) 64 with
     | .ok r => r.decls.length
     | .error _ => 0) = 3 := by
  decide

end Feijoa.Frontend.Tests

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

namespace Feijoa.Cof.Tests

open Feijoa.Syntax
open Feijoa.Kernel

-- Freshness + conjunction: `∀ i. ((i = j ∧ j = 0) ∨ j = 1) ⊢ j = 1`.
example :
    entailsDec 1
      [.call (.cor (.cand (.ceq (.var 0) (.var 1)) (.ceq (.var 1) .zero)) (.ceq (.var 1) .one))]
      (.ceq (.var 0) .one) = true := rfl

-- Distribution of `∧` over `∨`.
example :
    entailsDec 2
      [.cand (.ceq (.var 1) .zero) (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))]
      (.cor (.cand (.ceq (.var 1) .zero) (.ceq (.var 0) .zero))
            (.cand (.ceq (.var 0) .one) (.ceq (.var 1) .zero))) = true := rfl

-- Inconsistent diagonal face `i = j, i = 0, j = 1 ⊢ ⊥`.
example :
    entailsDec 2 [.ceq (.var 0) (.var 1), .ceq (.var 0) .zero, .ceq (.var 1) .one] .cbot = true := rfl

-- Cofibration interprovability: `(i = 0 ∧ j = 1) ∨ ⊥ ≡ (j = 1 ∧ i = 0)`.
example :
    cofEqDec 2 []
      (.cor (.cand (.ceq (.var 0) .zero) (.ceq (.var 1) .one)) .cbot)
      (.cand (.ceq (.var 1) .one) (.ceq (.var 0) .zero)) = true := rfl

end Feijoa.Cof.Tests

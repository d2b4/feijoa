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

private theorem afSampleSig_af : Rules.AssumptionFree afSampleSig := by
  repeat (first | exact trivial | exact ⟨by assumption, by intro h; cases h⟩ | refine ⟨?_, by intro h; cases h⟩)

private theorem afSampleSig_wf : Rules.SigWf afSampleSig :=
  checkSig_sound 64 (by rfl)

-- Semantic model consequences directly on the kernel-checked assumption-free signature
example (t : Tm 0 0) : ¬ Rules.HasType afSampleSig [] .nil t .empty :=
  Model.consistency afSampleSig_af afSampleSig_wf t

example (p : Tm 0 0) : ¬ Rules.HasType afSampleSig [] .nil p (.pathP .bool .true .false) :=
  Model.path_bool_disjoint afSampleSig_af afSampleSig_wf p

example : ¬ Rules.TmEq afSampleSig (d := 0) [] .nil .true .false .bool :=
  Model.bool_disjoint afSampleSig_af afSampleSig_wf

example : ¬ Rules.TyEq afSampleSig (d := 0) [] .nil (.u 0) (.u 1) :=
  Model.universe_level_disjoint afSampleSig_af afSampleSig_wf (by decide)

example (p : Tm 0 0) : ¬ Rules.HasType afSampleSig [] .nil p (.pathP (.u 0) (.cEmpty 0) (.cBool 0)) :=
  Model.path_empty_bool_disjoint afSampleSig_af afSampleSig_wf p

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

-- F2 front-end surface syntax: `hcom`, `com`, `coe`, `split`, `\/`, `/\`, `forall`, `abort`.
private def f2FrontSrc : List Char :=
  String.toList
    "module Examples.F2Surface\n\
     def coeN : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => coe (_. Nat) 0 1 n\n\
     def symN : Pi (x : Nat) -> Pi (y : Nat) -> Pi (p : PathP (_. Nat) x y) -> PathP (_. Nat) y x :=\n\
       fun (x : Nat) => fun (y : Nat) => fun (p : PathP (_. Nat) x y) =>\n\
         <i> hcom Nat 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> p @ j | i = 1 -> x]] x\n\
     def fhcomN : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => fhcom Nat 0 1 [0 = 1 -> _. abort] n\n\
     def allCofTest : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => com (_. Nat) 0 1 [forall i. i = 0 \\/ i = 1 -> _. abort] n\n"

private def f2FrontFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "F2Surface"] then some f2FrontSrc else none

set_option maxHeartbeats 800000 in
example :
    (match checkCharModules f2FrontFiles (modName ["Examples", "F2Surface"]) 64 with
     | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
     | .error _ => (0, 0, [])) = (1, 4, [[], [], [], []]) := by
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

-- F2 static cubical extraction: `coe` (Nat, Sum, Pi, dependent Sigma), `com` regularity,
-- `com` true face, `fhcom` refutable tube, and static `split` reduction.
private def extractF2Src : List Char :=
  String.toList
    "module Examples.ExtractF2\n\
     def coeNat : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => coe (_. Nat) 0 1 n\n\
     def coeSum : Pi (s : Sum Nat Bool) -> Sum Nat Bool :=\n\
       fun (s : Sum Nat Bool) => coe (_. Sum Nat Bool) 0 1 s\n\
     def coePiApp : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => (coe (_. Pi (x : Nat) -> Nat) 0 1 (fun (x : Nat) => succ x)) n\n\
     def transportCert :\n\
       Pi (x : Nat) -> Pi (y : Nat) -> Pi (p : PathP (_. Nat) x y) ->\n\
       Pi (s : Sigma (n : Nat) * PathP (_. Nat) x n) ->\n\
       Sigma (n : Nat) * PathP (_. Nat) y n :=\n\
       fun (x : Nat) => fun (y : Nat) => fun (p : PathP (_. Nat) x y) =>\n\
       fun (s : Sigma (n : Nat) * PathP (_. Nat) x n) =>\n\
         coe (i. Sigma (n : Nat) * PathP (_. Nat) (p @ i) n) 0 1 s\n\
     def comRefl : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => com (_. Nat) 0 0 [0 = 0 -> _. succ n] (succ n)\n\
     def comFace : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => com (_. Nat) 0 1 [0 = 0 -> _. succ n] (succ n)\n\
     def fhcomRefut : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => fhcom Nat 0 1 [0 = 1 -> _. abort] (succ n)\n\
     def splitStatic : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => split [0 = 0 -> succ n | 0 = 1 -> zero]\n"

private def extractF2Files : ModName → Option (List Char) := fun m =>
  if m = modN ["Examples", "ExtractF2"] then some extractF2Src else none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    (match checkCharModules extractF2Files (modN ["Examples", "ExtractF2"]) 64 with
     | .error _ => none
     | .ok r =>
         let evalNat1 (id : DeclId) (arg : Nat) : Option Nat :=
           match extractToIR 64 r.sig id with
           | .ok prog =>
               if h : prog.sig = { inputs := [.nat], output := .nat } then
                 some (((h ▸ prog.ir).eval ()) arg)
               else none
           | .error _ => none
         let rCoeSum :=
           match extractToIR 64 r.sig 1 with
           | .ok prog =>
               if h : prog.sig = { inputs := [.sum .nat .bool], output := .sum .nat .bool } then
                 let f := (h ▸ prog.ir).eval ()
                 some (f (.inl 7), f (.inr true))
               else none
           | .error _ => none
         let rTransport :=
           match extractToIR 64 r.sig 3 with
           | .ok prog =>
               if h : prog.sig = { inputs := [.nat, .nat, .nat], output := .nat } then
                 let f : Nat → Nat → Nat → Nat := (h ▸ prog.ir).eval ()
                 some (f 10 20 99)
               else none
           | .error _ => none
         some (evalNat1 0 42, rCoeSum, evalNat1 2 41, rTransport,
               evalNat1 4 41, evalNat1 5 41, evalNat1 6 41, evalNat1 7 41)) =
      some (some 42, some (.inl 7, .inr true), some 42, some 99,
            some 42, some 42, some 42, some 42) := rfl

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

namespace Feijoa.Kan.Tests

open Feijoa.Syntax
open Feijoa.Kernel

-- Helper: `f u k := com (_. Nat) 0 u (k = 0 ∨ k = 1) (t . split (k = 0) x (k = 1) (p @ t)) x`
-- in term scope `n = 3` (`x = var 2, y = var 1, p = var 0`).
private def connEdge {d : Nat} (u k : Dim d) : Tm d 3 :=
  let φ : Cof d := .cor (.ceq k .zero) (.ceq k .one)
  let tube : Tm (d + 1) 3 :=
    .split (.ceq k.dshift .zero) (.var 2) (.ceq k.dshift .one) (.papp (.var 0) (.var 0))
  .com .nat .zero u φ tube (.var 2)

-- DeclId 0: symNat : Π (x y : Nat) (p : PathP Nat x y), PathP Nat y x
private def symNatDecl : Decl :=
  let φ : Cof 1 := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tube : Tm 2 3 :=
    .split (.ceq (.var 1) .zero) (.papp (.var 0) (.var 0)) (.ceq (.var 1) .one) (.var 2)
  { ty := .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0))
      (.pathP .nat (.var 1) (.var 2))))
    kind := .defDecl (.lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.plam (.com .nat .zero .one φ tube (.var 2)))))) }

-- DeclId 1: transNat : Π (x y z : Nat) (p : PathP Nat x y) (q : PathP Nat y z), PathP Nat x z
private def transNatDecl : Decl :=
  let φ : Cof 1 := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tube : Tm 2 5 :=
    .split (.ceq (.var 1) .zero) (.var 4) (.ceq (.var 1) .one) (.papp (.var 0) (.var 0))
  { ty := .pi .nat (.pi .nat (.pi .nat
      (.pi (.pathP .nat (.var 2) (.var 1))
        (.pi (.pathP .nat (.var 2) (.var 1))
          (.pathP .nat (.var 4) (.var 2))))))
    kind := .defDecl (.lam .nat (.lam .nat (.lam .nat
      (.lam (.pathP .nat (.var 2) (.var 1))
        (.lam (.pathP .nat (.var 2) (.var 1))
          (.plam (.com .nat .zero .one φ tube (.papp (.var 1) (.var 0))))))))) }

-- DeclId 2: connNat : Cartesian connection (singleton contraction path component)
-- Π (x y : Nat) (p : PathP Nat x y), PathP (i . PathP Nat x (p @ i)) (<j> x) p
private def connNatDecl : Decl :=
  let φ1 : Cof 2 := .cor (.ceq (.var 1) .zero) (.ceq (.var 0) .zero)
  let φ2 : Cof 2 := .cor (.ceq (.var 1) .one) (.ceq (.var 0) .one)
  let φ : Cof 2 := .cor φ1 φ2
  let tube : Tm 3 3 :=
    .split φ1.dshift (.var 2)
      φ2.dshift (.split (.ceq (.var 2) .one) (connEdge (.var 1) (.var 0))
                        (.ceq (.var 1) .one) (connEdge (.var 2) (.var 0)))
  let retTy : Ty 0 3 :=
    .pathP (.pathP .nat (.var 2) (.papp (.var 0) (.var 0))) (.plam (.var 2)) (.var 0)
  { ty := .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0)) retTy))
    kind := .defDecl (.lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.plam (.plam (.com .nat .zero .one φ tube (.var 2))))))) }

-- Helper applying global `symNat` (DeclId 0) to 3 arguments.
private def appSym {d n : Nat} (x y p : Tm d n) : Tm d n :=
  .app (.app (.app (.const 0) x) y) p

-- DeclId 3: symReflNat : Π (x : Nat), PathP (PathP Nat x x) (symNat x x (<j> x)) (<j> x)
private def symReflNatDecl : Decl :=
  let reflX {d : Nat} : Tm d 1 := .plam (.var 0)
  let φ : Cof 2 := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tube : Tm 3 1 :=
    .split (.ceq (.var 1) .zero) (.var 0) (.ceq (.var 1) .one) (.var 0)
  { ty := .pi .nat (.pathP (.pathP .nat (.var 0) (.var 0))
      (appSym (.var 0) (.var 0) reflX) reflX)
    kind := .defDecl (.lam .nat (.plam (.plam (.com .nat (.var 1) .one φ tube (.var 0))))) }

-- DeclId 4: symSymNat : Π (x y : Nat) (p : PathP Nat x y),
--   PathP (PathP Nat x y) (symNat y x (symNat x y p)) p
-- Proved via `coe` along `connNat` (exercises `com` in `PathP` twice!).
private def symSymNatDecl : Decl :=
  let reflX {d : Nat} : Tm d 3 := .plam (.var 2)
  let r {d : Nat} : Tm d 3 := .app (.const 3) (.var 2)
  let symReflX {d : Nat} : Tm d 3 := appSym (.var 2) (.var 2) reflX
  let symSymReflX {d : Nat} : Tm d 3 := appSym (.var 2) (.var 2) symReflX
  let s1 : Tm 1 3 := appSym (.var 2) (.var 2) (.papp r (.var 0))
  let φk : Cof 1 := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let baseTube : Tm 2 3 :=
    .split (.ceq (.var 1) .zero) symSymReflX (.ceq (.var 1) .one) (.papp r (.var 0))
  let base : Tm 0 3 :=
    .plam (.com (.pathP .nat (.var 2) (.var 2)) .zero .one φk baseTube s1)
  let connAtI : Tm 1 3 := .papp (.app (.app (.app (.const 2) (.var 2)) (.var 1)) (.var 0)) (.var 0)
  let pAtI : Tm 1 3 := .papp (.var 0) (.var 0)
  let lineA : Ty 1 3 :=
    .pathP (.pathP .nat (.var 2) pAtI.dshift)
      (appSym pAtI (.var 2) (appSym (.var 2) pAtI connAtI))
      connAtI
  let body : Tm 0 3 := Tm.coe lineA .zero .one base
  { ty := .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0))
      (.pathP (.pathP .nat (.var 2) (.var 1))
        (appSym (.var 1) (.var 2) (appSym (.var 2) (.var 1) (.var 0)))
        (.var 0))))
    kind := .defDecl (.lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0)) body))) }

-- DeclId 5: comPiTest : open `com` in a dependent `Π` type (verifies `comPiReduct` boundary).
private def comPiTestDecl : Decl :=
  let pAtI3 : Ty 1 3 := .pi (.pathP .nat (.var 2) (.papp (.var 0) (.var 0))) .nat
  let ty03 : Ty 0 3 := .pi (.pathP .nat (.var 2) (.var 2)) .nat
  let ty13 : Ty 0 3 := .pi (.pathP .nat (.var 2) (.var 1)) .nat
  { ty := .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0)) (.pi ty03 ty13.tshift)))
    kind := .defDecl (.lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.lam ty03 (Tm.coe pAtI3.tshift .zero .one (.var 0)))))) }

-- DeclId 6: comSigmaTest : open `com` in a dependent `Σ` type (`Σ (z : Nat), PathP Nat (p @ i) z`).
private def comSigmaTestDecl : Decl :=
  let sigLine : Ty 1 3 := .sigma .nat (.pathP .nat (.papp (.var 1) (.var 0)) (.var 0))
  let sig0 : Ty 0 3 := .sigma .nat (.pathP .nat (.var 3) (.var 0))
  let sig1 : Ty 0 3 := .sigma .nat (.pathP .nat (.var 2) (.var 0))
  { ty := .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0)) (.pi sig0 sig1.tshift)))
    kind := .defDecl (.lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.lam sig0 (Tm.coe sigLine.tshift .zero .one (.var 0)))))) }

-- DeclId 7: comPathPTest : open `com` directly in a dependent `PathP` type (with nontrivial tube).
private def comPathPTestDecl : Decl :=
  -- Π (x y : Nat) (p : PathP Nat x y),
  --   PathP (PathP Nat x y) (com (_. PathP Nat x y) 0 1 (0 = 1) abort p) p
  --Wait: let's compose `p` with `refl y` directly in `PathP` with a 2D face `i = 0 ∨ i = 1`!
  let φ : Cof 1 := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tube : Tm 2 3 :=
    .split (.ceq (.var 1) .zero) (.var 0) (.ceq (.var 1) .one) (.var 0)
  { ty := .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0))
      (.pathP (.pathP .nat (.var 2) (.var 1)) (.var 0) (.var 0))))
    kind := .defDecl (.lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.plam (.com (.pathP .nat (.var 2) (.var 1)) .zero .one φ tube (.var 0)))))) }

-- DeclId 8: coeDiscreteTest : `coe` on `Bool`, `Nat`, `Sum Nat Bool`, and `Unit`.
private def coeDiscreteTestDecl : Decl :=
  let bCoe {n : Nat} : Tm 0 n := Tm.coe .bool .zero .one .true
  let nCoe {n : Nat} : Tm 0 n := Tm.coe .nat .zero .one (.succ .zero)
  let sCoe {n : Nat} : Tm 0 n := Tm.coe (.sum .nat .bool) .zero .one (.inl .zero)
  let uCoe {n : Nat} : Tm 0 n := Tm.coe .unit .zero .one .tt
  { ty := .sigma (.pathP .bool bCoe .true)
      (.sigma (.pathP .nat nCoe (.succ .zero))
        (.sigma (.pathP (.sum .nat .bool) sCoe (.inl .zero))
          (.pathP .unit uCoe .tt)))
    kind := .defDecl (.pair (.plam .true)
      (.pair (.plam (.succ .zero))
        (.pair (.plam (.inl .zero)) (.plam .tt)))) }

-- DeclId 9: diagPathComTest : diagonal cofibration `i = j` inside `com` + `split` on a 2D square,
-- overlapping nontrivially with all four cube faces `i = 0, i = 1, j = 0, j = 1`.
private def diagPathComTestDecl : Decl :=
  let φj : Cof 2 := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let φ : Cof 2 :=
    .cor (.ceq (.var 1) .zero)
      (.cor (.ceq (.var 1) .one)
        (.cor φj (.ceq (.var 1) (.var 0))))
  let tube : Tm 3 3 :=
    .split (.ceq (.var 2) .zero) (.var 2)
      (.cor (.ceq (.var 2) .one) (.cor φj.dshift (.ceq (.var 2) (.var 1))))
      (.split (.ceq (.var 2) .one) (.var 1)
        (.cor φj.dshift (.ceq (.var 2) (.var 1)))
        (.split φj.dshift (.papp (.var 0) (.var 2))
                (.ceq (.var 2) (.var 1)) (.papp (.var 0) (.var 1))))
  let cap : Tm 2 3 := .papp (.var 0) (.var 1)
  { ty := .pi .nat (.pi .nat (.pi (.pathP .nat (.var 1) (.var 0))
      (.pathP (.pathP .nat (.papp (.var 0) (.var 0)) (.papp (.var 0) (.var 0)))
        (.plam (.var 2)) (.plam (.var 1)))))
    kind := .defDecl (.lam .nat (.lam .nat (.lam (.pathP .nat (.var 1) (.var 0))
      (.plam (.plam (.com .nat .zero .one φ tube cap)))))) }

-- DeclId 10: cube3DSplitTest : 3D cube boundary split (`i=0 ∨ i=1 ∨ j=0 ∨ j=1 ∨ k=0 ∨ k=1`)
-- verifying multi-dimensional face-pruning performance inside `convTm`.
private def cube3DSplitTestDecl : Decl :=
  let φi : Cof 3 := .cor (.ceq (.var 2) .zero) (.ceq (.var 2) .one)
  let φj : Cof 3 := .cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one)
  let φk : Cof 3 := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let φ : Cof 3 := .cor φi (.cor φj φk)
  let tube : Tm 4 1 :=
    .split φi.dshift (.var 0)
      (.cor φj.dshift φk.dshift)
      (.split φj.dshift (.var 0) φk.dshift (.var 0))
  let cubeTy : Ty 0 1 :=
    .pathP (.pathP (.pathP .nat (.var 0) (.var 0)) (.plam (.var 0)) (.plam (.var 0)))
      (.plam (.plam (.var 0))) (.plam (.plam (.var 0)))
  { ty := .pi .nat cubeTy
    kind := .defDecl (.lam .nat (.plam (.plam (.plam (.com .nat .zero .one φ tube (.var 0)))))) }

private def f2Sig : Sig :=
  Sig.nil
    |> (·.snoc symNatDecl)
    |> (·.snoc transNatDecl)
    |> (·.snoc connNatDecl)
    |> (·.snoc symReflNatDecl)
    |> (·.snoc symSymNatDecl)
    |> (·.snoc comPiTestDecl)
    |> (·.snoc comSigmaTestDecl)
    |> (·.snoc comPathPTestDecl)
    |> (·.snoc coeDiscreteTestDecl)
    |> (·.snoc diagPathComTestDecl)
    |> (·.snoc cube3DSplitTestDecl)

-- Open regularity: `com (_. Nat) i i (0 = 1) abort n ≡ n` for open `i : I, n : Nat`.
example :
    convTm 32 .nil (d := 1) [] (.snoc .nil .nat)
      (.com .nat (.var 0) (.var 0) .cbot .abort (.var 0))
      (.var 0) .nat = .ok true := rfl

-- Open `boolRec` computing through `fhcom` (via `fhcom_true` constructor reduction).
example :
    let fh : Tm 1 1 := .fhcom .bool .zero .one (.ceq (.var 0) .zero) .true .true
    let lhs : Tm 1 1 := .boolRec .nat fh .zero (.succ .zero)
    let rhs : Tm 1 1 :=
      .com .nat .zero .one (.ceq (.var 0) .zero) (.boolRec .nat .true .zero (.succ .zero))
        (.boolRec .nat .true .zero (.succ .zero))
    convTm 32 .nil [] (.snoc .nil .nat) lhs rhs .nat = .ok true := rfl

-- Open `natRec` computing through `fhcom` (via `fhcom_zero` constructor reduction).
example :
    let fh : Tm 1 1 := .fhcom .nat .zero .one (.ceq (.var 0) .zero) .zero .zero
    let lhs : Tm 1 1 := .natRec .bool .true (.var 0) fh
    convTm 32 .nil [] (.snoc .nil .nat) lhs .true .bool = .ok true := rfl

-- Open `sumRec` computing through `fhcom` (via `fhcom_inl` constructor reduction).
example :
    let fh : Tm 1 1 := .fhcom (.sum .nat .bool) .zero .one (.ceq (.var 0) .zero) (.inl .zero) (.inl .zero)
    let lhs : Tm 1 1 := .sumRec .nat (.var 0) .zero fh
    convTm 32 .nil [] (.snoc .nil .nat) lhs .zero .nat = .ok true := rfl

-- Verified full-signature check on the 11-declaration `F2` signature!
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
private theorem f2Sig_wf : Rules.SigWf f2Sig :=
  checkSig_sound 64 (by rfl)

-- M2.6 bidirectional annotation regression positive test:
-- annotated `fst ((zero, zero) : Sigma (x : Nat) * Nat)` checks cleanly
-- (paired with unannotated `fst (pair zero zero)` returning `.cannotInfer` in `Negative.lean`).
example :
    checkDecl 16 .nil ⟨.nat, .defDecl (.fst (.ann (.pair .zero .zero) (.sigma .nat .nat)))⟩ = .ok () := rfl

end Feijoa.Kan.Tests

/-! ## Fragment `F3` Tests: Predicative Tarski Universes, `Glue`, and Computational Univalence -/

namespace Feijoa.F3.Tests

open Feijoa.Syntax
open Feijoa.Kernel

private abbrev nil0 : Ctx 0 0 := .nil

-- 1. Universe hierarchy & stratification
example : checkTyWf 16 .nil [] nil0 (.u 0) = .ok () := rfl
example : checkTyWf 16 .nil [] nil0 (.u 1) = .ok () := rfl
example : checkType 16 .nil [] nil0 (.cEmpty 0) (.u 0) = .ok () := rfl
example : checkType 16 .nil [] nil0 (.cUnit 0) (.u 0) = .ok () := rfl
example : checkType 16 .nil [] nil0 (.cBool 0) (.u 0) = .ok () := rfl
example : checkType 16 .nil [] nil0 (.cNat 0) (.u 0) = .ok () := rfl
example : checkType 16 .nil [] nil0 (.cU 1 0) (.u 1) = .ok () := rfl
example : checkType 16 .nil [] nil0 (.cU 2 1) (.u 2) = .ok () := rfl
example : inferType 16 .nil [] nil0 (.cU 0 0) = .error .invalidUniverseLevel := rfl
example : inferType 16 .nil [] nil0 (.cU 1 2) = .error .invalidUniverseLevel := rfl
example : inferType 16 .nil [] nil0 (.cSum (.cBool 0) (.cNat 1)) = .error .levelMismatch := rfl

-- 2. `El` decoding across all 10 code constructors & neutral `El (lift a) ≡ El a`
example : convTy 16 .nil [] nil0 (.el (.cEmpty 0)) .empty = .ok true := rfl
example : convTy 16 .nil [] nil0 (.el (.cUnit 0)) .unit = .ok true := rfl
example : convTy 16 .nil [] nil0 (.el (.cBool 0)) .bool = .ok true := rfl
example : convTy 16 .nil [] nil0 (.el (.cNat 0)) .nat = .ok true := rfl
example : convTy 16 .nil [] nil0 (.el (.cU 1 0)) (.u 0) = .ok true := rfl
example : convTy 16 .nil [] nil0 (.el (.cPi (.cBool 0) (.cNat 0))) (.pi .bool .nat) = .ok true := rfl
example : convTy 16 .nil [] nil0 (.el (.cSum (.cBool 0) (.cUnit 0))) (.sum .bool .unit) = .ok true := rfl
example : convTy 16 .nil [] nil0 (.el (.cSigma (.cNat 0) (.cBool 0))) (.sigma .nat .bool) = .ok true := rfl
example : convTy 16 .nil [] nil0 (.el (.cPathP (.cBool 0) .true .true)) (.pathP .bool .true .true) = .ok true := rfl
example :
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTy 32 .nil [] (.nil : Ctx 1 0)
      (.el (.cGlue φ (.cNat 0) (idEquiv .nat) (.cNat 0)))
      (.glue φ .nat (idEquiv .nat) .nat) = .ok true := rfl
example :
    convTy 16 .nil [] (.snoc nil0 (.u 0)) (.el (.lift (.var 0))) (.el (.var 0)) = .ok true := rfl

-- 3. `lift` cumulativity & commutation equations for all 10 code constructors
example : checkType 16 .nil [] nil0 (.lift (.cBool 0)) (.u 1) = .ok () := rfl
example : convTm 16 .nil [] nil0 (.lift (.cEmpty 0)) (.cEmpty 1) (.u 1) = .ok true := rfl
example : convTm 16 .nil [] nil0 (.lift (.cUnit 0)) (.cUnit 1) (.u 1) = .ok true := rfl
example : convTm 16 .nil [] nil0 (.lift (.cBool 0)) (.cBool 1) (.u 1) = .ok true := rfl
example : convTm 16 .nil [] nil0 (.lift (.cNat 0)) (.cNat 1) (.u 1) = .ok true := rfl
example : convTm 16 .nil [] nil0 (.lift (.cU 1 0)) (.cU 2 0) (.u 2) = .ok true := rfl
example :
    convTm 16 .nil [] nil0 (.lift (.cSum (.cBool 0) (.cNat 0))) (.cSum (.cBool 1) (.cNat 1)) (.u 1) = .ok true := rfl
example :
    convTm 16 .nil [] nil0 (.lift (.cPi (.cBool 0) (.cNat 0))) (.cPi (.cBool 1) (.cNat 1)) (.u 1) = .ok true := rfl
example :
    convTm 16 .nil [] nil0 (.lift (.cSigma (.cBool 0) (.cNat 0))) (.cSigma (.cBool 1) (.cNat 1)) (.u 1) = .ok true := rfl
example :
    convTm 16 .nil [] nil0 (.lift (.cPathP (.cBool 0) .true .true)) (.cPathP (.cBool 1) .true .true) (.u 1) = .ok true := rfl
example :
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.lift (.cGlue φ (.cNat 0) (idEquiv .nat) (.cNat 0)))
      (.cGlue φ (.cNat 1) (idEquiv .nat) (.cNat 1))
      (.u 1) = .ok true := rfl

-- 4. `idEquiv` checks at `equivTy A A`
example : checkType 32 .nil [] nil0 (idEquiv .bool) (equivTy .bool .bool) = .ok () := rfl
example : checkType 32 .nil [] nil0 (idEquiv .nat) (equivTy .nat .nat) = .ok () := rfl

-- 5. `Glue`, `glueTm`, `unglue` formation, face reduction, β, and η
example : checkTyWf 32 .nil [] nil0 (.glue .ctop .nat (idEquiv .nat) .nat) = .ok () := rfl
example : convTy 32 .nil [] nil0 (.glue .ctop .nat (idEquiv .nat) .nat) .nat = .ok true := rfl
example : checkTyWf 32 .nil [] nil0 (.glue .cbot .bool (idEquiv .bool) .nat) = .ok () := rfl
example :
    let g := Tm.glueTm .cbot .bool (idEquiv .bool) .nat .abort .zero
    checkType 32 .nil [] nil0 g (.glue .cbot .bool (idEquiv .bool) .nat) = .ok () := rfl
example :
    let g := Tm.glueTm .cbot .bool (idEquiv .bool) .nat .abort .zero
    convTm 32 .nil [] nil0 (.unglue .cbot (idEquiv .bool) .nat g) .zero .nat = .ok true := rfl
example :
    let g := Tm.glueTm .ctop .nat (idEquiv .nat) .nat .zero .zero
    convTm 32 .nil [] nil0 g .zero .nat = .ok true := rfl
-- Open `Glue` η equation: `g ≡ glueTm φ T e B g (unglue φ e B g)`
example :
    let φ : Cof 1 := .ceq (.var 0) .zero
    let G : Ty 1 0 := .glue φ .nat (idEquiv .nat) .nat
    let Γ : Ctx 1 1 := .snoc .nil G
    convTm 32 .nil [] Γ (.var 0)
      (.glueTm φ .nat (idEquiv .nat) .nat (.var 0) (.unglue φ (idEquiv .nat) .nat (.var 0)))
      G.tshift = .ok true := rfl

-- 6. Computational Univalence: `not : Bool → Bool` as a certified equivalence `negEquiv`
private def notTm {d n : Nat} : Tm d n :=
  .lam .bool (.boolRec .bool (.var 0) .false .true)

private def notNotEq {d n : Nat} (b : Tm d n) : Tm d n :=
  .boolRec (.pathP .bool (.app notTm (.app notTm (.var 0))) (.var 0)) b (.plam .true) (.plam .false)

-- Fiber contraction for `y = true` (center `false`) and `y = false` (center `true`)
private def negFiberContr (yCenter yVal : Tm 0 0) : Tm 0 0 :=
  let fib0 : Ty 0 0 := hfiber .bool .bool notTm yVal
  let mkPath : Tm 0 2 :=
    let p : Tm 0 2 := .var 0
    let φi : Cof 2 := .cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one)
    let qSq : Tm 2 2 :=
      Tm.hcom .bool .one (.var 0) φi
        (.split (.ceq (.var 2) .zero) yVal.closedShift
                (.ceq (.var 2) .one) (.papp p.dshift.dshift.dshift (.var 0)))
        yVal.closedShift
    let qSq0 : Tm 1 2 :=
      Tm.hcom .bool .one .zero (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
        (.split (.ceq (.var 1) .zero) yVal.closedShift
                (.ceq (.var 1) .one) (.papp p.dshift.dshift (.var 0)))
        yVal.closedShift
    let xLine : Tm 1 2 := .app notTm qSq0
    let φij : Cof 2 :=
      .cor (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
           (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
    let tubeIJ : Tm 3 2 :=
      .split (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
        (.split (.ceq (.var 1) .zero) (.papp (notNotEq qSq0.dshift.dshift) (.var 0))
                (.ceq (.var 1) .one) yVal.closedShift)
        (.cor (.ceq (.var 2) .zero) (.ceq (.var 2) .one))
        (.split (.ceq (.var 2) .zero) yVal.closedShift
                (.ceq (.var 2) .one) (.papp p.dshift.dshift.dshift (.var 1)))
    let qSq' : Tm 2 2 := Tm.hcom .bool .one .zero φij tubeIJ qSq
    .plam (.pair xLine (.plam qSq'))
  let motive : Ty 0 2 :=
    .pi (.pathP .bool (.app notTm (.var 0)) yVal.closedShift)
      (.pathP fib0.closedShift
        (.pair yCenter.closedShift (.plam yVal.closedShift))
        (.pair (.var 1) (.var 0)))
  let contrFn : Tm 0 0 :=
    .lam fib0
      (.app (.boolRec motive (.fst (.var 0))
              (.lam (.pathP .bool (.app notTm .true) yVal.closedShift) mkPath)
              (.lam (.pathP .bool (.app notTm .false) yVal.closedShift) mkPath))
            (.snd (.var 0)))
  .pair (.pair yCenter (.plam yVal.closedShift)) contrFn

private def negEquiv : Tm 0 0 :=
  .pair notTm
    (.lam .bool
      (.boolRec (isContr (hfiber .bool .bool notTm (.var 0)))
        (.var 0)
        (negFiberContr .false .true).tshift
        (negFiberContr .true .false).tshift))

-- Signature storing `const 0 = negEquiv : Bool ≃ Bool` and `const 1 = uaNeg : PathP (_. U 0) cBool cBool`
private def uaNegViaConst : Tm 0 0 :=
  .plam
    (.cGlue (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
      (.cBool 0)
      (.split (.ceq (.var 0) .zero) (.const 0)
              (.ceq (.var 0) .one) (idEquiv .bool).dshift)
      (.cBool 0))

private def f3Sig : Sig :=
  .snoc
    (.snoc .nil ⟨equivTy .bool .bool, .defDecl negEquiv⟩)
    ⟨.pathP (.u 0) (.cBool 0) (.cBool 0), .defDecl uaNegViaConst⟩

-- Verified full-signature check: certifies `negEquiv` and `uaNeg` once into `Rules.SigWf f3Sig`.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
private theorem f3Sig_wf : Rules.SigWf f3Sig :=
  checkSig_sound 32 (by rfl)

private theorem f3Sig_af : Rules.AssumptionFree f3Sig :=
  ⟨⟨trivial, by intro h; cases h⟩, by intro h; cases h⟩

-- Full `F3` semantic soundness applied directly to the checked univalent signature `f3Sig`!
example (t : Tm 0 0) : ¬ Rules.HasType f3Sig [] nil0 t .empty :=
  Model.consistency f3Sig_af f3Sig_wf t

example : ¬ Rules.TyEq f3Sig (d := 0) [] nil0 (.u 0) (.u 1) :=
  Model.universe_level_disjoint f3Sig_af f3Sig_wf (by decide)

example (p : Tm 0 0) : ¬ Rules.HasType f3Sig [] nil0 p (.pathP (.u 0) (.cEmpty 0) (.cBool 0)) :=
  Model.path_empty_bool_disjoint f3Sig_af f3Sig_wf p

-- Forward Computational Univalence β-computation (`0 → 1`):
-- transporting `true` along `ua negEquiv` computes to `false`, and `false` computes to `true`!
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    let transportTrue : Tm 0 0 := Tm.coe (.el (.papp (.const 1) (.var 0))) .zero .one .true
    convTm 32 f3Sig [] nil0 transportTrue .false .bool = .ok true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    let transportFalse : Tm 0 0 := Tm.coe (.el (.papp (.const 1) (.var 0))) .zero .one .false
    convTm 32 f3Sig [] nil0 transportFalse .true .bool = .ok true := rfl

-- Reverse Computational Univalence (`1 → 0`, exercising `contrExtend` / `wglue` / `negFiberContr`!):
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    let revTrue : Tm 0 0 := Tm.coe (.el (.papp (.const 1) (.var 0))) .one .zero .true
    convTm 32 f3Sig [] nil0 revTrue .false .bool = .ok true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    let revFalse : Tm 0 0 := Tm.coe (.el (.papp (.const 1) (.var 0))) .one .zero .false
    convTm 32 f3Sig [] nil0 revFalse .true .bool = .ok true := rfl

-- 7. `coe` in `Π` along `uaNeg`: transporting `λ (_ : Bool). true` across `El (uaNeg @ i) → El (uaNeg @ i)`
-- flips its result to `false`!
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    let uaTy : Ty 1 0 := .el (.papp (.const 1) (.var 0))
    let piLine : Ty 1 0 := .pi uaTy uaTy.tshift
    let constTrue : Tm 0 0 := .lam .bool .true
    let transported : Tm 0 0 := Tm.coe piLine .zero .one constTrue
    convTm 32 f3Sig [] nil0 (.app transported .true) .false .bool = .ok true := rfl

-- 8. `com` in `U 0`: typing, face reduction, and `coe` along `com` in `U 0` (Angiuli et al. §2.12).
-- `cUClosed` constructs symmetry of `uaNeg` in `U 0` via `com`; its endpoints at `i = 0, 1`
-- reduce to `cBool 0` (`El ≡ Bool`), and transporting along `El cUClosed` flips `Bool`!
private def cUClosed : Tm 1 0 :=
  .com (.u 0) .zero .one (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
    (.split (.ceq (.var 1) .zero) (.papp (.const 1) (.var 0))
            (.ceq (.var 1) .one) (.cBool 0))
    (.cBool 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example : checkType 32 f3Sig [] (.nil : Ctx 1 0) cUClosed (.u 0) = .ok () := rfl

example :
    convTy 32 .nil [] nil0
      (.el (.com (.u 0) .zero .one .ctop (.cNat 0) (.cNat 0))) .nat = .ok true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    convTm 32 f3Sig [] nil0 (Tm.coe (.el cUClosed) .zero .one .true) .false .bool = .ok true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    convTm 32 f3Sig [] nil0 (Tm.coe (.el cUClosed) .zero .one .false) .true .bool = .ok true := rfl

-- 9. `M3.5` Stage 1 `F3` static `Glue`/`ua` residualization, `∀ i` refutation, and `--lift-bool`.
example :
    Feijoa.Extract.isRefutable0 (.call (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))) = true := rfl

private def f3ExtractSig : Sig :=
  let uaLine : Ty 1 1 := .el (.papp (.const 1) (.var 0))
  let negByUABody : Tm 0 0 := .lam .bool (Tm.coe uaLine .zero .one (.var 0))
  let negByUARevBody : Tm 0 0 := .lam .bool (Tm.coe uaLine .one .zero (.var 0))
  let pathTy : Ty 1 3 := .pathP (.u 0) (.cBool 0) (.cBool 0)
  let dynLine : Ty 1 2 :=
    .el (.papp (.boolRec pathTy (.var 1) (.plam (.cBool 0)) (.const 1)) (.var 0))
  let dynUABody : Tm 0 0 := .lam .bool (.lam .bool (Tm.coe dynLine .zero .one (.var 0)))
  let s2 := f3Sig.snoc ⟨.pi .bool .bool, .defDecl negByUABody⟩
  let s3 := s2.snoc ⟨.pi .bool .bool, .defDecl negByUARevBody⟩
  s3.snoc ⟨.pi .bool (.pi .bool .bool), .defDecl dynUABody⟩

-- `negByUA` (decl 2) residualizes in strict mode and computes Boolean negation.
example :
    (match Feijoa.Extract.extractToIR 64 f3ExtractSig 2 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.bool], .bool⟩ =>
             let f : Bool → Bool := (h ▸ prog.ir).eval ()
             f true == false && f false == true
         | _ => false
     | .error _ => false) = true := rfl

-- `negByUARev` (decl 3) residualizes in strict mode (reverse `Glue` transport) and computes negation.
example :
    (match Feijoa.Extract.extractToIR 64 f3ExtractSig 3 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.bool], .bool⟩ =>
             let f : Bool → Bool := (h ▸ prog.ir).eval ()
             f true == false && f false == true
         | _ => false
     | .error _ => false) = true := rfl

-- `dynUA` (decl 4) is rejected in strict mode, and succeeds under `liftBool = true`!
example :
    (match Feijoa.Extract.extractToIR 64 f3ExtractSig 4 with
     | .error (.liveCubicalOp _) => true
     | _ => false) = true := rfl

example :
    (match Feijoa.Extract.extractToIRWith 64 f3ExtractSig 4 true with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.bool, .bool], .bool⟩ =>
             let f : Bool → Bool → Bool := (h ▸ prog.ir).eval ()
             f true true == true && f true false == false &&
             f false true == false && f false false == true
         | _ => false
     | .error _ => false) = true := rfl

end Feijoa.F3.Tests

/-! ## Fragment `F4` (`M4.1`) Tests: Built-in Polymorphic `List A` (Core, Kernel & Model) -/

namespace Feijoa.List.Tests

open Feijoa.Syntax
open Feijoa.Kernel

private abbrev nil0 : Ctx 0 0 := .nil

-- 1. Type formation, universe code `cList`, `El` decoding, and `lift` commutation
example : checkTyWf 16 .nil [] nil0 (.list .nat) = .ok () := rfl
example : checkTyWf 16 .nil [] nil0 (.list (.list .bool)) = .ok () := rfl
example : checkType 16 .nil [] nil0 (.cList (.cNat 0)) (.u 0) = .ok () := rfl
example : convTy 16 .nil [] nil0 (.el (.cList (.cNat 0))) (.list .nat) = .ok true := rfl
example :
    convTm 16 .nil [] nil0 (.lift (.cList (.cNat 0))) (.cList (.cNat 1)) (.u 1) = .ok true := rfl

-- 2. Checking-mode `nil` / `cons` and `listRec` beta reductions
example : checkType 16 .nil [] nil0 .nil (.list .nat) = .ok () := rfl
example :
    checkType 16 .nil [] nil0 (.cons .zero (.cons (.succ .zero) .nil)) (.list .nat) = .ok () := rfl

private def lengthDecl : Decl :=
  { ty := .pi (.list .nat) .nat
    kind := .defDecl (.lam (.list .nat) (.listRec .nat .zero (.succ (.var 0)) (.var 0))) }

private def appendDecl : Decl :=
  { ty := .pi (.list .nat) (.pi (.list .nat) (.list .nat))
    kind := .defDecl
      (.lam (.list .nat)
        (.lam (.list .nat)
          (.listRec (.list .nat) (.var 0) (.cons (.var 2) (.var 0)) (.var 1)))) }

-- Dependent cubical path induction over `List Nat`: `∀ xs, Path (List Nat) (append xs nil) xs`.
private def appendNilRightDecl : Decl :=
  let motive : Ty 0 1 := .pathP (.list .nat) (.app (.app (.const 1) (.var 0)) .nil) (.var 0)
  let motive2 : Ty 0 2 := .pathP (.list .nat) (.app (.app (.const 1) (.var 0)) .nil) (.var 0)
  let nilPf : Tm 0 1 := .plam .nil
  let consPf : Tm 0 4 := .plam (.cons (.var 2) (.papp (.var 0) (.var 0)))
  { ty := .pi (.list .nat) motive
    kind := .defDecl (.lam (.list .nat) (.listRec motive2 nilPf consPf (.var 0))) }

private def listSig : Sig :=
  Sig.nil
    |> (·.snoc lengthDecl)
    |> (·.snoc appendDecl)
    |> (·.snoc appendNilRightDecl)

example : checkSig 64 listSig = .ok () := rfl

private theorem listSig_wf : Rules.SigWf listSig :=
  checkSig_sound 64 (by rfl)

example :
    convTm 32 listSig [] nil0 (.app (.const 0) .nil) .zero .nat = .ok true := rfl

example :
    let xs : Tm 0 0 := .cons .zero (.cons (.succ .zero) .nil)
    convTm 32 listSig [] nil0 (.app (.const 0) xs) (.succ (.succ .zero)) .nat = .ok true := rfl

example :
    let xs : Tm 0 0 := .cons .zero .nil
    let ys : Tm 0 0 := .cons (.succ .zero) (.cons (.succ (.succ .zero)) .nil)
    let expected : Tm 0 0 := .cons .zero (.cons (.succ .zero) (.cons (.succ (.succ .zero)) .nil))
    convTm 32 listSig [] nil0 (.app (.app (.const 1) xs) ys) expected (.list .nat) = .ok true := rfl

-- 3. Open `com` and `fhcom` constructor computation on `List`
example :
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.com (.list .nat) .zero .one φ .nil .nil) .nil (.list .nat) = .ok true := rfl

example :
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.com (.list .nat) .zero .one φ (.cons .zero .nil) (.cons .zero .nil))
      (.cons .zero .nil) (.list .nat) = .ok true := rfl

example :
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.fhcom (.list .nat) .zero .one φ .nil .nil) .nil (.list .nat) = .ok true := rfl

example :
    let φ : Cof 1 := .ceq (.var 0) .zero
    convTm 32 .nil [] (.nil : Ctx 1 0)
      (.fhcom (.list .nat) .zero .one φ (.cons .zero .nil) (.cons .zero .nil))
      (.cons .zero .nil) (.list .nat) = .ok true := rfl

-- 4. Semantic model corollaries: adequacy and constructor disjointness for `List`
example :
    ¬ Rules.TmEq .nil (d := 0) [] nil0 .nil (.cons .zero .nil) (.list .nat) :=
  Feijoa.Model.list_nil_cons_disjoint (S := .nil) trivial .nil

example :
    ∃ xs : List Nat, Feijoa.Model.EvalListNat listSig
      (.app (.app (.const 1) (.cons .zero .nil)) (.cons (.succ .zero) .nil)) xs :=
  Feijoa.Model.adequacy_list
    (by simp [Rules.AssumptionFree, listSig, lengthDecl, appendDecl, appendNilRightDecl])
    listSig_wf
    (checkType_sound listSig_wf 32 .nil (.list (.nat .nil)) (by rfl))

-- 5. `M4.2` Stage 1 `List` extraction, `CoreIR.listFold`, verified JSON list codec & `V1` frontend
example :
    Feijoa.Extract.decodeJsonChars (.list .nat)
      (Feijoa.Extract.encodeJsonChars (.list .nat) [0, 1, 42]) = .ok [0, 1, 42] := rfl

example :
    Feijoa.Extract.decodeJsonChars (.list (.list .nat))
      (Feijoa.Extract.encodeJsonChars (.list (.list .nat)) [[1, 2], [], [3]]) = .ok [[1, 2], [], [3]] := rfl

example :
    Feijoa.Extract.decodeJsonChars (.list (.pair .bool .nat))
      (Feijoa.Extract.encodeJsonChars (.list (.pair .bool .nat)) [(true, 7), (false, 0)]) =
      .ok [(true, 7), (false, 0)] := rfl

example :
    (match Feijoa.Extract.extractToIR 64 listSig 1 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[.list .nat, .list .nat], .list .nat⟩ =>
             let f : List Nat → List Nat → List Nat := (h ▸ prog.ir).eval ()
             f [1, 2] [3, 4, 5] == [1, 2, 3, 4, 5] && f [] [9] == [9]
         | _ => false
     | .error _ => false) = true := rfl

private def listFrontSrc : String :=
  "module ListSmoke\n" ++
  "def appPoly : Pi (A : U 0) -> Pi (xs : List (El A)) -> Pi (ys : List (El A)) -> List (El A) :=\n" ++
  "  fun (A : U 0) => fun (xs : List (El A)) => fun (ys : List (El A)) =>\n" ++
  "    listRec (_. List (El A)) ys (h t r. cons h r) xs\n" ++
  "def appNat : Pi (xs : List Nat) -> Pi (ys : List Nat) -> List Nat := appPoly (cNat 0)\n" ++
  "def codeTy : U 0 := cList (cNat 0)\n"

set_option maxRecDepth 8192 in
example :
    (match Feijoa.Frontend.checkCharModules
        (fun m => if m = ["ListSmoke".toList] then some listFrontSrc.toList else none)
        ["ListSmoke".toList] 64 with
     | .ok rep => rep.decls.length == 3
     | .error _ => false) = true := by decide

end Feijoa.List.Tests

/-! ## Fragment `F4` (`M4.3`) Circle HIT `S¹` Positive Tests -/

namespace Feijoa.S1.Tests

open Feijoa.Syntax
open Feijoa.Kernel

private abbrev nil0 : Ctx 0 0 := .nil

-- 1. Type formation, universe code `cS1`, `El (cS1 0) ≡ S1`, `lift (cS1 0) ≡ cS1 1`.
example : checkTyWf 16 .nil [] nil0 .s1 = .ok () := rfl
example : inferType 16 .nil [] nil0 (.cS1 0) = .ok (.u 0) := rfl
example : convTy 16 .nil [] nil0 (.el (.cS1 0)) .s1 = .ok true := rfl
example : convTm 16 .nil [] nil0 (.lift (.cS1 0)) (.cS1 1) (.u 1) = .ok true := rfl

-- 2. Constructors `base`, `loop`, endpoint reductions `loop 0 ≡ base` and `loop 1 ≡ base`.
example : inferType 16 .nil [] nil0 .base = .ok .s1 := rfl
example : checkType 16 .nil [] nil0 (.plam (.loop (.var 0))) (.pathP .s1 .base .base) = .ok () := rfl
example : convTm 16 .nil [] nil0 (.loop .zero) .base .s1 = .ok true := rfl
example : convTm 16 .nil [] nil0 (.loop .one) .base .s1 = .ok true := rfl

-- 3. `s1Rec` typing and β-reductions on `base`, `loop`, and `fhcom S1`.
private def constS1ToNat : Tm 0 0 :=
  .lam .s1 (.s1Rec .nat (.succ .zero) (.succ .zero) (.var 0))

private def invLoopTm : Tm 0 0 :=
  .plam (.fhcom .s1 .zero .one (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
    (.split (.ceq (.var 1) .zero) (.loop (.var 0)) (.ceq (.var 1) .one) .base)
    .base)

example : checkType 32 .nil [] nil0 constS1ToNat (.pi .s1 .nat) = .ok () := rfl
example :
    convTm 32 .nil [] nil0 (.app constS1ToNat .base) (.succ .zero) .nat = .ok true := rfl
example :
    convTm 32 .nil [] nil0
      (.plam (.app constS1ToNat.dshift (.loop (.var 0))))
      (.plam (.succ .zero))
      (.pathP .nat (.succ .zero) (.succ .zero)) = .ok true := rfl
example : checkType 32 .nil [] nil0 invLoopTm (.pathP .s1 .base .base) = .ok () := rfl
example : convTm 32 .nil [] nil0 (.papp invLoopTm .zero) .base .s1 = .ok true := rfl
example : convTm 32 .nil [] nil0 (.papp invLoopTm .one) .base .s1 = .ok true := rfl
example :
    convTm 64 .nil [] nil0
      (.plam (.app constS1ToNat.dshift
        (.fhcom .s1 .zero .one (.ceq (.var 0) .zero) (.loop (.var 0)) .base)))
      (.plam (.succ .zero))
      (.pathP .nat (.succ .zero) (.succ .zero)) = .ok true := rfl

-- 4. Semantic non-triviality `loop ≠ refl` (`Feijoa.Model.circle_loop_ne_refl`) and
--    higher-path separation / failure of UIP (`Feijoa.Model.circle_loop_refl_path_empty`).
example :
    ¬ Feijoa.Rules.TmEq .nil (d := 0) [] nil0
      (.plam (.loop (.var 0))) (.plam .base) (.pathP .s1 .base .base) :=
  Feijoa.Model.circle_loop_ne_refl (S := .nil) trivial .nil

example (p : Tm 0 0) :
    ¬ Feijoa.Rules.HasType .nil (d := 0) [] nil0 p
      (.pathP (.pathP .s1 .base .base) (.plam (.loop (.var 0))) (.plam .base)) :=
  Feijoa.Model.circle_loop_refl_path_empty (S := .nil) trivial .nil p

-- 5. Closed `s1Rec` application reduces and extracts cleanly to canonical `Nat`.
private def s1ExtractSig : Sig :=
  Sig.nil.snoc ⟨.nat, .defDecl (.s1Rec .nat (.succ .zero) (.succ .zero) .base)⟩

example : checkSig 32 s1ExtractSig = .ok () := rfl
example :
    (match Feijoa.Extract.extractToIR 32 s1ExtractSig 0 with
     | .ok prog =>
         match h : prog.sig with
         | ⟨[], .nat⟩ => (h ▸ prog.ir).eval () == 1
         | _ => false
     | .error _ => false) = true := rfl

-- 6. V1 surface front-end parsing, resolution, and checking for `S1`, `cS1`, `base`, `loop`, `s1Rec`.
private def s1FrontSrc : String :=
  "module S1Smoke\n" ++
  "def circleCode : U 0 := cS1 0\n" ++
  "def fundamental : PathP (_. S1) base base := <i> loop i\n" ++
  "def constOne : Pi (x : S1) -> Nat := fun (x : S1) => s1Rec (_. Nat) (succ zero) (_. succ zero) x\n" ++
  "theorem constOne_loop : PathP (_. Nat) (constOne (loop 0)) (succ zero) := <i> succ zero\n"

set_option maxRecDepth 8192 in
example :
    (match Feijoa.Frontend.checkCharModules
        (fun m => if m = ["S1Smoke".toList] then some s1FrontSrc.toList else none)
        ["S1Smoke".toList] 64 with
     | .ok rep => rep.decls.length == 4
     | .error _ => false) = true := by decide

end Feijoa.S1.Tests

/-! ## Layer `L5` (`M4.5`) Fuel Monotonicity & Annotated Bidirectional Completeness Tests -/

namespace Feijoa.L5.Tests

open Feijoa.Syntax
open Feijoa.Kernel

-- 1. Concrete `F1`–`F4` canonical signature (Nat + List + S1 + PathP) proves `CanonSig` → `∃ fuel, checkSig fuel = .ok ()`.
private def canonF4Sig : Sig :=
  ((Sig.nil.snoc ⟨.list .nat, .defDecl (.cons .zero .nil)⟩).snoc
    ⟨.pathP .s1 .base .base, .defDecl (.plam .base)⟩).snoc
    ⟨.nat, .defDecl (.s1Rec .nat .zero .zero .base)⟩

private theorem canonF4Sig_canon : CanonSig canonF4Sig := by
  refine .snoc (.snoc (.snoc .nil ?_) ?_) ?_
  · exact .defDecl (.list .nat) (.cons (.ofSynth rfl .zero) .nil)
  · exact .defDecl (.pathP .s1 (.ofSynth rfl .base) (.ofSynth rfl .base))
      (.plam (.ofSynth rfl .base))
  · exact .defDecl .nat
      (.ofSynth rfl (.s1Rec .nat (.ofSynth rfl .zero) (.ofSynth rfl .zero) rfl rfl (.ofSynth rfl .base)))

example : ∃ fuel, checkSig fuel canonF4Sig = .ok () :=
  canonSig_complete canonF4Sig_canon

-- 2. Bidirectional completeness on non-syntactic conversion (`loop 0 ≡ base`, `loop 1 ≡ base`).
private def bidirLoopSig : Sig :=
  Sig.nil.snoc ⟨.pathP .s1 .base .base, .defDecl (.plam (.loop (.var 0)))⟩

private theorem bidirLoopSig_ok : BidirSig bidirLoopSig :=
  .snoc .nil
    (.defDecl
      (.pathP .s1 (.ofSynth rfl .base (convTyOk_refl _ _ _ _))
        (.ofSynth rfl .base (convTyOk_refl _ _ _ _)))
      (.plam (whnfTyOk_pathP _ _ _ _ _ _)
        (.ofSynth rfl (.loop (.var 0)) (convTyOk_refl _ _ _ _))
        ⟨4, rfl⟩ ⟨4, rfl⟩))

example : ∃ fuel, checkSig fuel bidirLoopSig = .ok () :=
  checkSig_complete bidirLoopSig_ok

example : Feijoa.Rules.SigWf bidirLoopSig :=
  BidirSig_sound bidirLoopSig_ok

-- 3. Fuel monotonicity preserves `.ok ()` and `.error .cannotInfer` across increasing budgets.
example : ∀ f ≥ 8, checkSig f canonF4Sig = .ok () :=
  fun _ hf => checkSig_mono_ok hf (rfl : checkSig 8 canonF4Sig = .ok ())

example : ∀ f : Nat,
    checkType f .nil (d := 0) [] .nil (.fst (.pair .zero .zero)) .nat = .error .cannotInfer :=
  unannotated_beta_redex_uncheckable

example : ∃ f,
    checkType f .nil (d := 0) [] .nil
      (.fst (.ann (.pair .zero .zero) (.sigma .nat .nat))) .nat = .ok () :=
  annotated_beta_redex_checkable

end Feijoa.L5.Tests

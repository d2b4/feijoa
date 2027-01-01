import Feijoa.Kernel

-- The guards below compare the annotations of `unglue` and `glueTm` after evaluation (`GlueCmp`).
attribute [local instance] Feijoa.Kernel.GlueCmp.evaluated

namespace Feijoa.Cof.Tests

open Feijoa.Syntax
open Feijoa.Kernel

-- Freshness + conjunction: `∀ i. ((i = j ∧ j = 0) ∨ j = 1) ⊢ j = 1`.
#guard
    entailsDec 1
      [.call (.cor (.cand (.ceq (.var 0) (.var 1)) (.ceq (.var 1) .zero)) (.ceq (.var 1) .one))]
      (.ceq (.var 0) .one) = true

-- Distribution of `∧` over `∨`.
#guard
    entailsDec 2
      [.cand (.ceq (.var 1) .zero) (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))]
      (.cor (.cand (.ceq (.var 1) .zero) (.ceq (.var 0) .zero))
            (.cand (.ceq (.var 0) .one) (.ceq (.var 1) .zero))) = true

-- Inconsistent diagonal face `i = j, i = 0, j = 1 ⊢ ⊥`.
#guard
    entailsDec 2 [.ceq (.var 0) (.var 1), .ceq (.var 0) .zero, .ceq (.var 1) .one] .cbot = true

-- Cofibration interprovability: `(i = 0 ∧ j = 1) ∨ ⊥ ≡ (j = 1 ∧ i = 0)`.
#guard
    cofEqDec 2 []
      (.cor (.cand (.ceq (.var 0) .zero) (.ceq (.var 1) .one)) .cbot)
      (.cand (.ceq (.var 1) .one) (.ceq (.var 0) .zero)) = true

-- Issue #152: multi-variable transitive chain in `DimUnifier` (`i₀ = i₁, i₁ = i₂, i₂ = i₃, i₃ = 1 ⊢ i₀ = 1`).
#guard
    entailsDec 4
      [.ceq (.var 0) (.var 1), .ceq (.var 1) (.var 2), .ceq (.var 2) (.var 3), .ceq (.var 3) .one]
      (.ceq (.var 0) .one) = true

-- Issue #152: short-circuiting DFS prunes an inconsistent prefix (`i₀ = 0, i₀ = 1`) at depth 2
-- without expanding a trailing chain of `k` binary disjunctions (`2^16` clauses in kernel `rfl`).
private def mkDisjChain : (k : Nat) → FaceCtx k
  | 0 => []
  | k + 1 => (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)) :: (mkDisjChain k).map Cof.dshift

#guard
    entailsDec 17
      (.ceq (.var 0) .zero :: .ceq (.var 0) .one :: (mkDisjChain 16).map Cof.dshift)
      .cbot = true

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
#guard
    convTm 32 .nil (d := 1) [] (.snoc .nil .nat)
      (.com .nat (.var 0) (.var 0) .cbot .abort (.var 0))
      (.var 0) .nat = .ok true

-- Open `boolRec` computing through `fhcom` (via `fhcom_true` constructor reduction).
#guard
    let fh : Tm 1 1 := .fhcom .bool .zero .one (.ceq (.var 0) .zero) .true .true
    let lhs : Tm 1 1 := .boolRec .nat fh .zero (.succ .zero)
    let rhs : Tm 1 1 :=
      .com .nat .zero .one (.ceq (.var 0) .zero) (.boolRec .nat .true .zero (.succ .zero))
        (.boolRec .nat .true .zero (.succ .zero))
    convTm 32 .nil [] (.snoc .nil .nat) lhs rhs .nat = .ok true

-- Open `natRec` computing through `fhcom` (via `fhcom_zero` constructor reduction).
#guard
    let fh : Tm 1 1 := .fhcom .nat .zero .one (.ceq (.var 0) .zero) .zero .zero
    let lhs : Tm 1 1 := .natRec .bool .true (.var 0) fh
    convTm 32 .nil [] (.snoc .nil .nat) lhs .true .bool = .ok true

-- Open `sumRec` computing through `fhcom` (via `fhcom_inl` constructor reduction).
#guard
    let fh : Tm 1 1 := .fhcom (.sum .nat .bool) .zero .one (.ceq (.var 0) .zero) (.inl .zero) (.inl .zero)
    let lhs : Tm 1 1 := .sumRec .nat (.var 0) .zero fh
    convTm 32 .nil [] (.snoc .nil .nat) lhs .zero .nat = .ok true

-- Verified full-signature check on the 11-declaration `F2` signature!
#guard checkSig 64 f2Sig = .ok ()

-- M2.6 bidirectional annotation regression positive test:
-- annotated `fst ((zero, zero) : Sigma (x : Nat) * Nat)` checks cleanly
-- (paired with unannotated `fst (pair zero zero)` returning `.cannotInfer` in `Negative.lean`).
#guard
    checkDecl 16 .nil ⟨.nat, .defDecl (.fst (.ann (.pair .zero .zero) (.sigma .nat .nat))), 0⟩ = .ok ()

/-! ## Compositions whose side computes only face by face (issue #494) -/

/-- `i = 0 ∨ i = 1` for the dimension `i`. -/
private def ends {d : Nat} (i : Dim d) : Cof d := .cor (.ceq i .zero) (.ceq i .one)

/-- `split [i = 0 -> t | i = 1 -> u]`. -/
private def atEnds {d n : Nat} (i : Dim d) (t u : Tm d n) : Tm d n :=
  .split (.ceq i .zero) t (.ceq i .one) u

-- The literal side is `1` on both faces, so the composition is `1`.
#guard
    headTm 8 true .nil (d := 1) (n := 0) [] .nil
      (.fhcom .nat .zero .one (ends (.var 0)) (atEnds (.var 1) (.natLit 1) (.natLit 1)) (.natLit 1))
      = .ok (.succ (.fhcom .nat .zero .one (ends (.var 0)) (.natLit 0) (.natLit 0)))

-- `succ x` on one face and `succ y` on the other: the arguments are joined.
#guard
    headTm 8 true .nil (d := 1) (n := 3) [] (.snoc (.snoc (.snoc .nil .nat) .nat) .nat)
      (.fhcom .nat .zero .one (ends (.var 0)) (atEnds (.var 1) (.succ (.var 0)) (.succ (.var 1)))
        (.succ (.var 2)))
      = .ok (.succ (.fhcom .nat .zero .one (ends (.var 0)) (atEnds (.var 1) (.var 0) (.var 1))
          (.var 2)))

-- A disjunct that cannot hold is skipped, on either side of the disjunction.
#guard
    headTm 8 true .nil (d := 1) (n := 1) [] (.snoc .nil .bool)
      (.fhcom .bool .zero .one (.cor .cbot (ends (.var 0)))
        (.split .cbot (.var 0) (ends (.var 1)) (atEnds (.var 1) .true .true)) .true)
      = .ok .true
#guard
    headTm 8 true .nil (d := 1) (n := 1) [] (.snoc .nil .bool)
      (.fhcom .bool .zero .one (.cor (ends (.var 0)) .cbot)
        (.split (ends (.var 1)) (atEnds (.var 1) .true .true) .cbot (.var 0)) .true)
      = .ok .true

-- The composition stays as it is when one face gives no constructor, or the faces differ.
#guard
    let t : Tm 1 1 := .fhcom .bool .zero .one (ends (.var 0)) (atEnds (.var 1) .true (.var 0)) .true
    headTm 8 true .nil [] (.snoc .nil .bool) t = .ok t
#guard
    let t : Tm 1 0 := .fhcom .bool .zero .one (ends (.var 0)) (atEnds (.var 1) .true .false) .true
    headTm 8 true .nil [] .nil t = .ok t

/-- `n` compositions, each the side of the next and each with a face of its own, around the
    stuck path application `p @ k`. No face helps, so none should be tried: trying one at each
    level takes `2 ^ n` steps. -/
private def stuckNest (n : Nat) : (k d : Nat) → Dim d → Tm d 1
  | 0, _, r => .papp (.var 0) r
  | k + 1, d, r =>
      let i : Dim d := if h : n - k - 1 + k < d then .var ⟨n - k - 1 + k, h⟩ else .zero
      .fhcom .nat .zero r (ends i) (stuckNest n k (d + 1) (.var 0)) (.natLit 1)

#guard [GlueCmp.evaluated, .everyFace].all fun way =>
    let t := stuckNest 40 40 40 .one
    headTm (cmp := way) 100 true .nil [] (.snoc .nil (.pathP .nat (.natLit 1) (.natLit 1))) t = .ok t

-- A face is worth trying when it decides a `split` that was undecided, and not when the `split` was
-- decided before: that one is followed into its branch.
#guard faceUnsticks (all := false) (raw := false) (elim := false) (d := 2) (n := 2) [ends (.var 0)] [.ceq (.var 0) .zero]
    (atEnds (.var 0) (.var 0) (.var 1)) = true
#guard faceUnsticks (all := false) (raw := false) (elim := false) (d := 2) (n := 2) [.ceq (.var 0) .zero] [.ceq (.var 1) .zero, .ceq (.var 0) .zero]
    (atEnds (.var 0) (.var 0) (.var 1)) = false
#guard faceUnsticks (all := false) (raw := false) (elim := false) (d := 2) (n := 2) [.ceq (.var 0) .zero] [.ceq (.var 1) .zero, .ceq (.var 0) .zero]
    (atEnds (.var 0) (atEnds (.var 1) (.var 0) (.var 1)) (.var 1)) = true

-- The same for a path put at an endpoint, a composition and `unglue`: here `i = 0` is the face that
-- was decided before, and `j = 0` the new one.
#guard
    let old : FaceCtx 2 := [.ceq (.var 0) .zero]
    let new : FaceCtx 2 := .ceq (.var 1) .zero :: old
    let on (φ : Cof 2) : List (Tm 2 1) :=
      [.fhcom .nat .zero .one φ (.var 0) (.var 0), .unglue φ (.var 0) .nat (.var 0)]
    (.papp (.var 0) (.var 1) :: on (.ceq (.var 1) .zero)).all (faceUnsticks false false false old new) &&
      !(.papp (.var 0) (.var 0) :: on (.ceq (.var 0) .zero)).any (faceUnsticks false false false old new)

-- The cap of a nested composition need not be in normal form. At the projection from a pair the walk cannot tell
-- whether the face helps, so the last way to check tries it (issue #517).
#guard
    let t : Tm 1 0 := .fhcom .nat .zero .one (.ceq .zero .one) .abort (.app (.fst (.pair (.lam .nat (.var 0)) .tt)) .zero)
    faceUnsticks true false false [ends (.var 0)] [.ceq (.var 0) .zero] t && !faceUnsticks false false false [ends (.var 0)] [.ceq (.var 0) .zero] t

-- `∀ j. (i = 0 ∨ i = 1)` is tried as `(∀ j. i = 0) ∨ (∀ j. i = 1)`.
#guard cofCases (d := 1) (.call (ends (.var 1))) = .cor (.call (.ceq (.var 1) .zero)) (.call (.ceq (.var 1) .one))

/-! ## `unglue` on a `glueTm` whose annotations are written differently (issue #544) -/

/-- An `unglue` on a `glueTm` whose base is `false`, with the annotations of each. -/
private def unglueOn {d : Nat} (φ φ' : Cof d) (e e' : Tm d 0) (B B' : Ty d 0) : Tm d 0 :=
  .unglue φ e B (.glueTm φ' .unit e' B' .tt .false)

private def unglues {d : Nat} (t : Tm d 0) : Bool := headTm 8 true .nil [] .nil t == .ok .false
private def unglueStuck {d : Nat} (t : Tm d 0) : Bool := headTm 8 true .nil [] .nil t == .ok t

/-- `Nat`, written as the decoding of a lifted code. -/
private def natCode {d : Nat} : Ty d 0 := .el (.lift (.cNat 0))

/-- `t`, written as a β-redex. -/
private def redex {d : Nat} (t : Tm d 0) : Tm d 0 := .app (.lam .unit (.var 0)) t

/-- `i = 0`, for the dimension `i` of the terms below. -/
private def at0 : Cof 1 := .ceq (.var 0) .zero

-- The base types are compared after evaluation, at the head and inside.
#guard unglues (d := 0) (unglueOn .cbot .cbot .tt .tt .nat natCode)
#guard unglues (d := 0) (unglueOn .cbot .cbot .tt .tt (.list .nat) (.list natCode))
#guard unglues (d := 0) (unglueOn .cbot .cbot .tt .tt (.pi .nat (.sum .bool .unit))
  (.pi natCode (.sum .bool .unit)))
#guard unglueStuck (d := 0) (unglueOn .cbot .cbot .tt .tt .nat .bool)
#guard unglueStuck (d := 0) (unglueOn .cbot .cbot .tt .tt (.list .nat) (.list .bool))

-- The faces are compared as formulas.
#guard unglues (d := 1) (unglueOn at0 (.cand at0 at0) .tt .tt .nat .nat)
#guard unglueStuck (d := 1) (unglueOn at0 (.ceq (.var 0) .one) .tt .tt .nat .nat)

-- On a face that cannot hold, any two equivalences agree. On a live face they are compared after
-- evaluation, on each disjunct.
#guard unglues (d := 0) (unglueOn .cbot .cbot .tt .zero .nat .nat)
#guard unglues (d := 1) (unglueOn at0 at0 .tt (redex .tt) .nat .nat)
#guard unglueStuck (d := 1) (unglueOn at0 at0 .tt .zero .nat .nat)
#guard unglues (d := 1) (unglueOn (ends (.var 0)) (ends (.var 0))
  (atEnds (.var 0) .tt (redex .zero))
  (atEnds (.var 0) (redex .tt) .zero) .nat .nat)
#guard unglueStuck (d := 1) (unglueOn (ends (.var 0)) (ends (.var 0)) (atEnds (.var 0) .tt .zero)
  (atEnds (.var 0) .tt .tt) .nat .nat)
#guard unglues (d := 1) (unglueOn (.cor .cbot at0) (.cor .cbot at0) (.split .cbot .tt at0 .zero)
  (.split .cbot .true at0 (redex .zero)) .nat .nat)

-- Compared as they are written, only the same annotations agree.
#guard headTm (cmp := .asWritten) 8 true .nil (d := 0) [] .nil
  (unglueOn .cbot .cbot .tt .tt .nat .nat) == .ok .false
#guard headTm (cmp := .asWritten) 8 true .nil (d := 0) [] .nil
  (unglueOn .cbot .cbot .tt .tt .nat natCode) == .ok (unglueOn .cbot .cbot .tt .tt .nat natCode)

-- `checkDecl` accepts what either way accepts. If the first way runs out of fuel, it does not
-- report the error of the second.
#guard CheckOutcome.orElse (.ok ()) (fun _ => .error .notPi) == .ok ()
#guard CheckOutcome.orElse (.error .notPi) (fun _ => .ok ()) == .ok ()
#guard CheckOutcome.orElse (.error .notPi) (fun _ => .error .notNat) == .error .notNat
#guard CheckOutcome.orElse (.outOfFuel .whnf) (fun _ => .ok ()) == .ok ()
#guard CheckOutcome.orElse (.outOfFuel .whnf) (fun _ => .error .notNat) == .outOfFuel .whnf

-- Limit: equivalences on a live face are normalized only at the head.
#guard unglueStuck (d := 1) (unglueOn at0 at0 (.pair .tt .tt) (.pair (redex .tt) .tt) .nat .nat)
-- Limit: universe levels are compared as they are written.
#guard unglueStuck (d := 0) (unglueOn .cbot .cbot .tt .tt (.u .zero) (.u (.lmax .zero .zero)))

end Feijoa.Kan.Tests

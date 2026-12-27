import Feijoa.Frontend.Surface.RingNorm

/-!
# `linarith` certificate search (`Feijoa.Frontend.Surface.Linarith`)

Untrusted proof generator behind the surface tactic `linarith OF` (issue #324,
[docs/design/linarith.md](../../../docs/design/linarith.md)), ported from the spike
`Feijoa/Experiments/Linarith/linarith_spike.py` (at commit `db7a20f`).

1. **Polynomials.** Each hypothesis `a < b`, `a ≤ b`, `a = b` and the negated goal is read as a
   polynomial with integer coefficients over `ring`'s atoms (`Ring.readRTm`); a product of atoms
   is one unknown of the linear problem. An atom `inv E` whose `E` is a closed ring expression
   with value `N ≥ 2` is a *numeral inverse*: every monomial `M = R * inv E` adds the field fact
   `N * M - R = 0`, closed under taking `R` (this clears numeral denominators).
2. **Certificate.** An exact rational simplex (Phase I, Bland's rule) finds non-negative
   multipliers whose combination is a non-positive constant `-c`, strict somewhere: the linear
   Positivstellensatz certificate Fourier–Motzkin elimination would also find.
3. **Proof.** The multipliers are scaled to integers. The emitted surface term scales and adds
   the hypotheses (`P`), carries `0 < P` (or `0 ≤ P`) along the identity
   `P = G * (s - t) + Σ μ * R * (E * inv E - 1)`, proved by `ring`'s normalizer (`Ring.REnv`) with
   `inv E` an atom, drops the field facts (`lintac_inv_rel`), and cancels `G`. A contradiction
   (`G = 0`) reaches `0 < 0`.

The term applies only the lemmas of `Hierarchy.LinarithTactic` and `Hierarchy.RingTactic`; the
elaborator and then the kernel check it, so nothing here is trusted.

Every function is total (structural recursion or explicit `fuel`) and uses no `String` (ADR-05).
-/

namespace Feijoa.Frontend.Surface.Linarith

open Feijoa.Frontend
open Feijoa.Frontend.Surface.Ring

/-! ## Exact rationals -/

/-- `x = 0` for an integer, by matching: `BEq Int` pulls `Classical.choice` into every theorem
    about the checker (ADR-05). -/
def intIsZero : Int → Bool
  | .ofNat 0 => true
  | _ => false

/-- A rational `num / den` with `den > 0`, kept in lowest terms. -/
structure LRat where
  num : Int
  den : Nat

namespace LRat

def zero : LRat := ⟨0, 1⟩

def mk' (n : Int) (d : Nat) : LRat :=
  if d == 0 then zero
  else
    let g := Nat.gcd n.natAbs d
    if g ≤ 1 then ⟨n, d⟩ else ⟨n / (g : Int), d / g⟩

def ofInt (n : Int) : LRat := ⟨n, 1⟩
def add (a b : LRat) : LRat := mk' (a.num * b.den + b.num * a.den) (a.den * b.den)
def neg (a : LRat) : LRat := ⟨-a.num, a.den⟩
def sub (a b : LRat) : LRat := add a (neg b)
def mul (a b : LRat) : LRat := mk' (a.num * b.num) (a.den * b.den)
def div (a b : LRat) : LRat :=
  if intIsZero b.num then zero
  else if b.num > 0 then mk' (a.num * b.den) (a.den * b.num.natAbs)
  else mk' (-(a.num * b.den)) (a.den * b.num.natAbs)
def isZero (a : LRat) : Bool := intIsZero a.num
def isNeg (a : LRat) : Bool := decide (a.num < 0)
def isPos (a : LRat) : Bool := decide (a.num > 0)
def lt (a b : LRat) : Bool := (sub a b).isNeg

end LRat

/-! ## Polynomials over atoms -/

/-- A monomial: atom indices sorted ascending, with repetition. -/
abbrev Monomial := List Nat

/-- A polynomial: monomials sorted by `Ring.lexCmp`, each once, with non-zero coefficients. -/
abbrev Poly := List (Monomial × Int)

def monoInsert (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: monoInsert a bs

def monoMul (m n : Monomial) : Monomial := m.foldr monoInsert n

def polyAddTerm (m : Monomial) (c : Int) : Poly → Poly
  | [] => if intIsZero c then [] else [(m, c)]
  | (m', c') :: rest =>
      match lexCmp m m' with
      | .lt => if intIsZero c then (m', c') :: rest else (m, c) :: (m', c') :: rest
      | .eq => if intIsZero (c + c') then rest else (m', c + c') :: rest
      | .gt => (m', c') :: polyAddTerm m c rest

def polyAdd (p q : Poly) : Poly := q.foldl (fun acc t => polyAddTerm t.1 t.2 acc) p

def polyScale (k : Int) (p : Poly) : Poly :=
  if intIsZero k then [] else p.map (fun t => (t.1, k * t.2))

def polyMul (p q : Poly) : Poly :=
  p.foldl (fun acc t => q.foldl (fun acc2 u => polyAddTerm (monoMul t.1 u.1) (t.2 * u.2) acc2) acc) []

def polyOf : RTm → Poly
  | .atom i => [([i], 1)]
  | .zero => []
  | .one => [([], 1)]
  | .num k => [([], (k : Int) + 1)]
  | .add a b => polyAdd (polyOf a) (polyOf b)
  | .mul a b => polyMul (polyOf a) (polyOf b)
  | .neg a => polyScale (-1) (polyOf a)

def polyCoef (p : Poly) (m : Monomial) : Int :=
  match p.find? (fun t => t.1 == m) with
  | some t => t.2
  | none => 0

/-- The value of a ring expression without atoms. -/
def closedVal : RTm → Option Int
  | .atom _ => none
  | .zero => some 0
  | .one => some 1
  | .num k => some ((k : Int) + 1)
  | .add a b => do return (← closedVal a) + (← closedVal b)
  | .mul a b => do return (← closedVal a) * (← closedVal b)
  | .neg a => do return -(← closedVal a)

/-! ## The linear problem -/

/-- A hypothesis `lhs < rhs`, `lhs ≤ rhs` or `lhs = rhs`. -/
inductive Rel where
  | lt | le | eq
  deriving DecidableEq

structure Hyp where
  rel : Rel
  lhs : RTm
  rhs : RTm
  /-- The relation's type is `El (lt a b)` (the order lands in a universe of codes). -/
  el : Bool := false

/-- How a hypothesis enters the certificate: `b - a` (`lt`, `le`, `eq`) or `a - b` (`eqr`). -/
inductive HypUse where
  | lt | le | eq | eqr
  deriving DecidableEq

/-- Where a fact comes from: a hypothesis, the negated goal, or the `j`-th field fact (`pos`
    for `R_j ≥ 0`, otherwise `-R_j ≥ 0`). -/
inductive Src where
  | hyp (i : Nat) (use : HypUse)
  | goal
  | rel (j : Nat) (pos : Bool)

/-- A fact `poly ≥ 0`, or `poly > 0` when `strict`. -/
structure Fact where
  poly : Poly
  strict : Bool
  src : Src

/-- The goal: `t < s` (`strict`), `t ≤ s`, or `Empty`. -/
inductive Goal where
  | rel (strict : Bool) (t s : RTm)
  | empty

/-- A numeral inverse: atom `atom` is `inv base`, and `base` has value `n ≥ 2`. -/
structure InvAtom where
  atom : Nat
  n : Nat
  base : RTm

/-- The field fact `n * mono - rest = 0`, where `mono` is `rest` times atom `atom`
    (`inv base`, `base = n`). -/
structure RelInfo where
  atom : Nat
  n : Nat
  base : RTm
  rest : Monomial
  mono : Monomial

/-- Close the field facts under taking the cofactor: every monomial in `todo` holding a numeral
    inverse yields one fact, and its cofactor is visited in turn. -/
def relsOf (invs : List InvAtom) : Nat → List Monomial → List RelInfo → List RelInfo
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, m :: todo, acc =>
      let new := invs.filter fun iv =>
        m.contains iv.atom && !(acc.any fun r => r.atom == iv.atom && r.mono == m)
      let rs := new.map fun iv => { atom := iv.atom, n := iv.n, base := iv.base, rest := m.erase iv.atom, mono := m : RelInfo }
      relsOf invs fuel (todo ++ rs.map (·.rest)) (acc ++ rs)

def relPoly (r : RelInfo) : Poly := polyAddTerm r.rest (-1) [(r.mono, (r.n : Int))]

def hypFacts : List Hyp → Nat → List Fact
  | [], _ => []
  | h :: hs, i =>
          let d := polyAdd (polyOf h.rhs) (polyScale (-1) (polyOf h.lhs))
          let here : List Fact := match h.rel with
            | .lt => [{ poly := d, strict := true, src := .hyp i .lt }]
            | .le => [{ poly := d, strict := false, src := .hyp i .le }]
            | .eq => [{ poly := d, strict := false, src := .hyp i .eq },
                      { poly := polyScale (-1) d, strict := false, src := .hyp i .eqr }]
          here ++ hypFacts hs (i + 1)

/-- Every fact of the problem: hypotheses, the negated goal, then the field facts. -/
def allFacts (hyps : List Hyp) (goal : Goal) (invs : List InvAtom) : List Fact × List RelInfo :=
  let base := hypFacts hyps 0 ++ (match goal with
    | .rel strict t s => [{ poly := polyAdd (polyOf t) (polyScale (-1) (polyOf s)), strict := !strict, src := .goal }]
    | .empty => [])
  let rels := relsOf invs 4096 (base.foldl (fun acc f => acc ++ f.poly.map (·.1)) []) []
  let relFacts := (rels.zip (List.range rels.length)).foldl (fun acc (r, j) =>
    acc ++ [{ poly := relPoly r, strict := false, src := .rel j true },
            { poly := polyScale (-1) (relPoly r), strict := false, src := .rel j false }]) []
  (base ++ relFacts, rels)

/-! ## Exact simplex, Phase I -/

abbrev Tab := List (List LRat)

def rowSub (f : LRat) : List LRat → List LRat → List LRat
  | a :: as, b :: bs => LRat.sub a (LRat.mul f b) :: rowSub f as bs
  | as, [] => as
  | [], _ => []

def pivotRows (r c : Nat) (row' : List LRat) : Tab → Nat → Tab
  | [], _ => []
  | ri :: rest, i =>
      let ri' :=
        if i == r then row'
        else
          let f := ri.getD c LRat.zero
          if f.isZero then ri else rowSub f ri row'
      ri' :: pivotRows r c row' rest (i + 1)

def pivotTab (T : Tab) (r c : Nat) : Tab :=
  let row := T.getD r []
  let p := row.getD c LRat.zero
  pivotRows r c (row.map (fun v => LRat.div v p)) T 0

/-- The reduced cost of column `j`: the Phase I cost is `1` on the artificial columns
    (`j ≥ n`), and the basic artificial rows are subtracted. -/
def reducedCost (T : Tab) (basis : List Nat) (n j : Nat) : LRat :=
  let c0 := if j ≥ n then LRat.ofInt 1 else LRat.zero
  (T.zip basis).foldl (fun acc (row, b) => if b ≥ n then LRat.sub acc (row.getD j LRat.zero) else acc) c0

def firstNegCost (T : Tab) (basis : List Nat) (n : Nat) : List Nat → Option Nat
  | [] => none
  | j :: js => if (reducedCost T basis n j).isNeg then some j else firstNegCost T basis n js

/-- The leaving row for entering column `e`: least ratio, ties to the least basic index. -/
def leavingRow (T : Tab) (basis : List Nat) (e w : Nat) : Option Nat :=
  let cands := ((T.zip basis).zip (List.range T.length)).filterMap fun ((row, b), i) =>
    let a := row.getD e LRat.zero
    if a.isPos then some (i, b, LRat.div (row.getD w LRat.zero) a) else none
  (cands.foldl (fun (best : Option (Nat × Nat × LRat)) (cand : Nat × Nat × LRat) =>
    match best with
    | none => some cand
    | some bst =>
        if LRat.lt cand.2.2 bst.2.2 || ((cand.2.2.sub bst.2.2).isZero && cand.2.1 < bst.2.1) then some cand
        else some bst) none).map (·.1)

def simplexLoop (n w : Nat) : Nat → Tab → List Nat → Option (Tab × List Nat)
  | 0, _, _ => none
  | fuel + 1, T, basis =>
      match firstNegCost T basis n (List.range w) with
      | none => some (T, basis)
      | some e =>
          match leavingRow T basis e w with
          | none => none
          | some r => simplexLoop n w fuel (pivotTab T r e) (basis.set r e)

def unitRow (m i : Nat) : List LRat :=
  (List.range m).map fun k => if k == i then LRat.ofInt 1 else LRat.zero

/-- A solution `x ≥ 0` of `A x = b` (each `b_i ≥ 0`), or `none`. -/
def feasible (A : List (List Int)) (b : List Int) (n : Nat) : Option (List LRat) :=
  let m := A.length
  let T : Tab := ((A.zip b).zip (List.range m)).map fun ((row, bi), i) =>
    row.map LRat.ofInt ++ unitRow m i ++ [LRat.ofInt bi]
  let basis := (List.range m).map (n + ·)
  let w := n + m
  match simplexLoop n w 20000 T basis with
  | none => none
  | some (T', basis') =>
      let vals := (T'.zip basis').map fun (row, bv) => (bv, row.getD w LRat.zero)
      if vals.any (fun (bv, v) => bv ≥ n && !v.isZero) then none
      else some ((List.range n).map fun j =>
        match vals.find? (·.1 == j) with
        | some (_, v) => v
        | none => LRat.zero)

/-- Non-negative integer multipliers `λ` for `facts` and a constant `c ≥ 0` with
    `Σ λ_f poly_f = -c` and `Σ_{strict} λ_f + c > 0`. -/
def certificate (facts : List Fact) : Option (List Nat × Nat) :=
  let monos : List Monomial := facts.foldl (fun acc f =>
    f.poly.foldl (fun acc2 t => if t.1.isEmpty || acc2.contains t.1 then acc2 else acc2 ++ [t.1]) acc) []
  let rowsM := monos.map fun m => facts.map (fun f => polyCoef f.poly m) ++ [0]
  let rowC := facts.map (fun f => polyCoef f.poly []) ++ [1]
  let rowS := facts.map (fun f => if f.strict then (1 : Int) else 0) ++ [1]
  let A := rowsM ++ [rowC, rowS]
  let b := monos.map (fun _ => (0 : Int)) ++ [0, 1]
  match feasible A b (facts.length + 1) with
  | none => none
  | some xs =>
      let L := xs.foldl (fun acc x => Nat.lcm acc x.den) 1
      let ints := xs.map fun x => x.num.natAbs * (L / x.den)
      some (ints.take facts.length, ints.getD facts.length 0)

/-! ## The proof -/

inductive LLem where
  | subPos | subNonneg | subNonnegEq | subNonnegEqR | ltOfSubPos | leOfSubNonneg | posPos
  | posNonneg | nonnegPos | nonnegNonneg | ltLe | onePos | coefPos | mulPos | mulNonneg
  | posOfMulPos | nonnegOfMulNonneg | ltEq | leEq | leRefl | eqDrop | zeroMul | zeroAdd | invRel
  | irrefl | absurdLt | absurdLe | antisym | cring

def LLem.suffix : LLem → Name
  | .subPos => ['s', 'u', 'b', '_', 'p', 'o', 's']
  | .subNonneg => ['s', 'u', 'b', '_', 'n', 'o', 'n', 'n', 'e', 'g']
  | .subNonnegEq => ['s', 'u', 'b', '_', 'n', 'o', 'n', 'n', 'e', 'g', '_', 'e', 'q']
  | .subNonnegEqR => ['s', 'u', 'b', '_', 'n', 'o', 'n', 'n', 'e', 'g', '_', 'e', 'q', '_', 'r']
  | .ltOfSubPos => ['l', 't', '_', 'o', 'f', '_', 's', 'u', 'b', '_', 'p', 'o', 's']
  | .leOfSubNonneg => ['l', 'e', '_', 'o', 'f', '_', 's', 'u', 'b', '_', 'n', 'o', 'n', 'n', 'e', 'g']
  | .posPos => ['p', 'o', 's', '_', 'p', 'o', 's']
  | .posNonneg => ['p', 'o', 's', '_', 'n', 'o', 'n', 'n', 'e', 'g']
  | .nonnegPos => ['n', 'o', 'n', 'n', 'e', 'g', '_', 'p', 'o', 's']
  | .nonnegNonneg => ['n', 'o', 'n', 'n', 'e', 'g', '_', 'n', 'o', 'n', 'n', 'e', 'g']
  | .ltLe => ['l', 't', '_', 'l', 'e']
  | .onePos => ['o', 'n', 'e', '_', 'p', 'o', 's']
  | .coefPos => ['c', 'o', 'e', 'f', '_', 'p', 'o', 's']
  | .mulPos => ['m', 'u', 'l', '_', 'p', 'o', 's']
  | .mulNonneg => ['m', 'u', 'l', '_', 'n', 'o', 'n', 'n', 'e', 'g']
  | .posOfMulPos => ['p', 'o', 's', '_', 'o', 'f', '_', 'm', 'u', 'l', '_', 'p', 'o', 's']
  | .nonnegOfMulNonneg => ['n', 'o', 'n', 'n', 'e', 'g', '_', 'o', 'f', '_', 'm', 'u', 'l', '_', 'n', 'o', 'n', 'n', 'e', 'g']
  | .ltEq => ['l', 't', '_', 'e', 'q']
  | .leEq => ['l', 'e', '_', 'e', 'q']
  | .leRefl => ['l', 'e', '_', 'r', 'e', 'f', 'l']
  | .eqDrop => ['e', 'q', '_', 'd', 'r', 'o', 'p']
  | .zeroMul => ['z', 'e', 'r', 'o', '_', 'm', 'u', 'l']
  | .zeroAdd => ['z', 'e', 'r', 'o', '_', 'a', 'd', 'd']
  | .invRel => ['i', 'n', 'v', '_', 'r', 'e', 'l']
  | .irrefl => ['i', 'r', 'r', 'e', 'f', 'l']
  | .absurdLt => ['a', 'b', 's', 'u', 'r', 'd', '_', 'l', 't']
  | .absurdLe => ['a', 'b', 's', 'u', 'r', 'd', '_', 'l', 'e']
  | .antisym => ['a', 'n', 't', 'i', 's', 'y', 'm']
  | .cring => ['c', 'r', 'i', 'n', 'g']

/-- The module that holds the lemma basis; a module using `linarith` imports it. -/
def lemmaModule : ModName :=
  [['H', 'i', 'e', 'r', 'a', 'r', 'c', 'h', 'y'], ['L', 'i', 'n', 'a', 'r', 'i', 't', 'h', 'T', 'a', 'c', 't', 'i', 'c']]

def LLem.name (l : LLem) : Name := ['l', 'i', 'n', 't', 'a', 'c', '_'] ++ l.suffix

/-- How the emitted proof names the ordered field, the ring, the atoms and the hypotheses. -/
structure LEnv where
  ring : REnv
  ofRef : SurfaceExpr
  /-- The local holding hypothesis `i` (only hypotheses the certificate uses are bound). -/
  hypE : Nat → SurfaceExpr

namespace LEnv
variable (L : LEnv)

def lin (l : LLem) (args : List SurfaceExpr) : SurfaceExpr :=
  args.foldl SurfaceExpr.app (.app (.qvar lemmaModule l.name) L.ofRef)

def tm (t : RTm) : SurfaceExpr := L.ring.tm t

def natE (k : Nat) : SurfaceExpr := .leaf (.natLit k)

/-- The numeral `v ≥ 1` as a ring expression (`one` for `1`, never `num 0`). -/
def numR (v : Nat) : RTm := if v ≤ 1 then .one else .num (v - 1)

/-- Right-nested sum of the scaled facts, with a proof of `0 < P` (`true`) or `0 ≤ P`. -/
def sumTerms : List (RTm × SurfaceExpr × Bool) → RTm × SurfaceExpr × Bool
  | [] => (.zero, L.lin .leRefl [], false)
  | [t] => t
  | (a, pa, sa) :: rest =>
      let (b, pb, sb) := sumTerms rest
      let l : LLem := match sa, sb with
        | true, true => .posPos
        | true, false => .posNonneg
        | false, true => .nonnegPos
        | false, false => .nonnegNonneg
      (.add a b, L.lin l [L.tm a, L.tm b, pa, pb], sa || sb)

/-- Sum of terms each proved equal to zero. -/
def sumZeros : List (RTm × SurfaceExpr) → Option (RTm × SurfaceExpr)
  | [] => none
  | [t] => some t
  | (a, pa) :: rest =>
      match sumZeros rest with
      | none => some (a, pa)
      | some (b, pb) => some (.add a b, L.lin .zeroAdd [L.tm a, L.tm b, pa, pb])

/-- The scaled term of hypothesis fact `h` (used as `use`) with multiplier `k ≥ 1`, and its sign
    proof. -/
def hypTerm (hyps : List Hyp) (i : Nat) (use : HypUse) (k : Nat) : Option (RTm × SurfaceExpr × Bool) := do
  let h ← hyps[i]?
  let a := h.lhs
  let b := h.rhs
  let hv := L.hypE i
  let (d, pf, strict) : RTm × SurfaceExpr × Bool := match use with
    | .lt => (.add b (.neg a), L.lin .subPos [L.tm a, L.tm b, hv], true)
    | .le => (.add b (.neg a), L.lin .subNonneg [L.tm a, L.tm b, hv], false)
    | .eq => (.add b (.neg a), L.lin .subNonnegEq [L.tm a, L.tm b, hv], false)
    | .eqr => (.add a (.neg b), L.lin .subNonnegEqR [L.tm a, L.tm b, hv], false)
  if k ≤ 1 then return (d, pf, strict)
  else return (.mul (.num (k - 1)) d, L.lin (if strict then .mulPos else .mulNonneg) [natE (k - 1), L.tm d, pf], strict)

/-- The proof of a goal from a certificate (`lam` per fact, constant `c`). -/
def buildProof (hyps : List Hyp) (goal : Goal) (facts : List Fact) (rels : List RelInfo)
    (lam : List Nat) (c : Nat) : Option SurfaceExpr := do
  let fl := facts.zip lam
  let hypTerms ← fl.foldlM (init := ([] : List (RTm × SurfaceExpr × Bool))) fun acc (f, k) =>
    match f.src with
    | .hyp i use => if k == 0 then pure acc else do pure (acc ++ [← L.hypTerm hyps i use k])
    | _ => pure acc
  let cTerms : List (RTm × SurfaceExpr × Bool) :=
    if c == 0 then []
    else if c == 1 then [(.one, L.lin .onePos [], true)]
    else [(.num (c - 1), L.lin .coefPos [natE (c - 1)], true)]
  let (P, pP, strictP) := L.sumTerms (hypTerms ++ cTerms)
  let G := fl.foldl (fun acc (f, k) => match f.src with | .goal => k | _ => acc) 0
  -- The target: `G * (s - t)`, or `zero` when the hypotheses contradict each other.
  let (tgt, dG?) : RTm × Option RTm := match goal with
    | .rel _ t s =>
        if G == 0 then (.zero, none)
        else
          let dG : RTm := .add s (.neg t)
          (if G == 1 then dG else .mul (.num (G - 1)) dG, some dG)
    | .empty => (.zero, none)
  -- The field facts, each `μ * R * (E * inv E - 1)` with a proof that it is zero.
  let zeros ← (rels.zip (List.range rels.length)).foldlM (init := ([] : List (RTm × SurfaceExpr))) fun acc (r, j) => do
    let pos := fl.foldl (fun a (f, k) => match f.src with | .rel j' true => if j' == j then a + k else a | _ => a) 0
    let negs := fl.foldl (fun a (f, k) => match f.src with | .rel j' false => if j' == j then a + k else a | _ => a) 0
    -- `P = tgt - Σ μ_j R_j` with `μ_j = pos - negs`, so the coefficient is `negs - pos`.
    if pos == negs then pure acc
    else
      let coef : RTm := if negs > pos then numR (negs - pos) else .neg (numR (pos - negs))
      let rj : RTm := .add (.mul r.base (.atom r.atom)) (.neg .one)
      let eqPf ← L.ring.proveEq (.num (r.n - 1)) r.base
      let relPf := L.lin .invRel [L.tm r.base, natE (r.n - 1), eqPf]
      let (inner, innerPf) : RTm × SurfaceExpr :=
        if r.rest.isEmpty then (rj, relPf)
        else (.mul (prodT r.rest) rj, L.lin .zeroMul [L.tm (prodT r.rest), L.tm rj, relPf])
      pure (acc ++ [(.mul coef inner, L.lin .zeroMul [L.tm coef, L.tm inner, innerPf])])
  let eqPf ← match L.sumZeros zeros with
    | none => L.ring.proveEq P tgt
    | some (T, pT) => do
        let idPf ← L.ring.proveEq P (.add tgt T)
        pure (L.lin .eqDrop [L.tm P, L.tm tgt, L.tm T, idPf, pT])
  let sgn := L.lin (if strictP then .ltEq else .leEq) [L.tm P, L.tm tgt, pP, eqPf]
  match goal, dG? with
  | .rel true t s, some dG =>
      if !strictP then none
      else
        let x := if G == 1 then sgn else L.lin .posOfMulPos [natE (G - 1), L.tm dG, sgn]
        pure (L.lin .ltOfSubPos [L.tm t, L.tm s, x])
  | .rel false t s, some dG =>
      let s1 := if strictP then L.lin .ltLe [L.tm tgt, sgn] else sgn
      let x := if G == 1 then s1 else L.lin .nonnegOfMulNonneg [natE (G - 1), L.tm dG, s1]
      pure (L.lin .leOfSubNonneg [L.tm t, L.tm s, x])
  | .rel strict t s, none =>
      if !strictP then none
      else pure (L.lin (if strict then .absurdLt else .absurdLe) [L.tm t, L.tm s, sgn])
  | .empty, _ => if !strictP then none else pure (L.lin .irrefl [sgn])

end LEnv

/-- The outcome of the search for one goal. -/
inductive Outcome where
  | proof (pf : SurfaceExpr) (usedHyps : List Nat)
  /-- No certificate; `onlyNonStrict` when the goal `t < s` fails but `t ≤ s` would follow. -/
  | noCertificate (onlyNonStrict : Bool)
  /-- A certificate was found but its proof could not be assembled (a generator bug). -/
  | internal

/-- The hypotheses a certificate uses. -/
def usedHyps (facts : List Fact) (lam : List Nat) : List Nat :=
  (facts.zip lam).foldl (fun acc (f, k) => match f.src with
    | .hyp i _ => if k == 0 || acc.contains i then acc else acc ++ [i]
    | _ => acc) []

/-- Search a certificate for `goal` from `hyps`; `mkEnv` names the used hypotheses' locals. -/
def search (hyps : List Hyp) (goal : Goal) (invs : List InvAtom) : Option (List Fact × List RelInfo × List Nat × Nat) :=
  let (facts, rels) := allFacts hyps goal invs
  (certificate facts).map fun (lam, c) => (facts, rels, lam, c)

def run (hyps : List Hyp) (goal : Goal) (invs : List InvAtom) (mkEnv : List Nat → LEnv) : Outcome :=
  match search hyps goal invs with
  | some (facts, rels, lam, c) =>
      let used := usedHyps facts lam
      match (mkEnv used).buildProof hyps goal facts rels lam c with
      | some pf => .proof pf used
      | none => .internal
  | none =>
      match goal with
      | .rel true t s => .noCertificate (search hyps (.rel false t s) invs).isSome
      | _ => .noCertificate false

end Feijoa.Frontend.Surface.Linarith

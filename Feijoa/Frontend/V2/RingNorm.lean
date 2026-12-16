import Feijoa.Frontend.V2.ElabIR

/-!
# `ring` normalizer (`Feijoa.Frontend.V2.RingNorm`)

Untrusted proof generator behind the `V2` tactic `ring C` (issue #302,
[docs/design/ring-automation.md](../../../docs/design/ring-automation.md)), ported from the spike
`Feijoa/Experiments/RingPaths/ring_paths.py`. It reads both sides of an equation as ring
expressions over atoms, normalizes each to a sorted sum of signed monomials, and records every
rewrite as one application of a `Hierarchy.RingTactic` lemma. The result is an ordinary surface
proof (`V2Expr`) that the elaborator and then the kernel check, so nothing here is trusted.

Normal forms carry no padding (design point 4): a product of no atoms is `one`, of one atom is
that atom, and of `a :: as` is `mult a (product as)`; a sum of no monomials is `zero`, of one is
that monomial, and of `m :: ms` is `plus m (sum ms)`. A monomial is a sign and a list of atom
indices sorted ascending; a sum is sorted by `monoLe` and never holds a monomial next to its
negation (insertion cancels them), so two ring-equal expressions have the same normal form.
Coefficients stay repeated monomials (`x + x` has two terms, design point 6).

Fields (design point 3): an atom `inv t` whose argument `t` has a non-zero hypothesis is the
*partner* of `t`'s atom. Products are sorted by `REnv.key`, which places a partner right after
its base, and `prodInsert` cancels a base against its partner (`REnv.cancel`), so a normal
product never holds both. Without partners (`ring C` on a commutative ring) `key` is the identity
and nothing cancels.

Every function is structurally recursive and uses no `String` (ADR-05).
-/

namespace Feijoa.Frontend.V2.Ring

open Feijoa.Frontend

/-- A ring expression over atoms, numbered by first occurrence in the goal. -/
inductive RTm where
  | atom (i : Nat)
  | zero
  | one
  | add (a b : RTm)
  | mul (a b : RTm)
  | neg (a : RTm)

/-- A signed monomial: `pos = false` negates the product of `atoms` (sorted ascending). -/
structure Mono where
  pos : Bool
  atoms : List Nat
  deriving DecidableEq

def prodT : List Nat → RTm
  | [] => .one
  | [a] => .atom a
  | a :: as => .mul (.atom a) (prodT as)

def monoT (m : Mono) : RTm :=
  if m.pos then prodT m.atoms else .neg (prodT m.atoms)

def sumT : List Mono → RTm
  | [] => .zero
  | [m] => monoT m
  | m :: ms => .add (monoT m) (sumT ms)

def lexCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else lexCmp as bs

/-- The order of monomials in a normal form: by atoms, then a negative before a positive. -/
def monoLe (m c : Mono) : Bool :=
  match lexCmp m.atoms c.atoms with
  | .lt => true
  | .gt => false
  | .eq => !m.pos || c.pos

/-- The lemmas of `lib/Hierarchy/RingTactic.fj` that the proofs apply (each takes `C` first). -/
inductive RLem where
  | refl | trans | sym
  | plusAssoc | plusComm | plus0l | plus0r | plusNegl | plusNegr
  | multAssoc | multComm | mult1l | mult1r | distrL | distrR
  | negNeg | negZero | negPlus | mult0l | mult0r | negMultL | negMultR | negMultNeg
  | plusCongl | plusCongr | plusCong | multCongl | multCongr | multCong | negCong

def RLem.suffix : RLem → Name
  | .refl => ['r', 'e', 'f', 'l']
  | .trans => ['t', 'r', 'a', 'n', 's']
  | .sym => ['s', 'y', 'm']
  | .plusAssoc => ['p', 'l', 'u', 's', '_', 'a', 's', 's', 'o', 'c']
  | .plusComm => ['p', 'l', 'u', 's', '_', 'c', 'o', 'm', 'm']
  | .plus0l => ['p', 'l', 'u', 's', '_', '0', '_', 'l']
  | .plus0r => ['p', 'l', 'u', 's', '_', '0', '_', 'r']
  | .plusNegl => ['p', 'l', 'u', 's', '_', 'n', 'e', 'g', '_', 'l']
  | .plusNegr => ['p', 'l', 'u', 's', '_', 'n', 'e', 'g', '_', 'r']
  | .multAssoc => ['m', 'u', 'l', 't', '_', 'a', 's', 's', 'o', 'c']
  | .multComm => ['m', 'u', 'l', 't', '_', 'c', 'o', 'm', 'm']
  | .mult1l => ['m', 'u', 'l', 't', '_', '1', '_', 'l']
  | .mult1r => ['m', 'u', 'l', 't', '_', '1', '_', 'r']
  | .distrL => ['d', 'i', 's', 't', 'r', '_', 'l']
  | .distrR => ['d', 'i', 's', 't', 'r', '_', 'r']
  | .negNeg => ['n', 'e', 'g', '_', 'n', 'e', 'g']
  | .negZero => ['n', 'e', 'g', '_', 'z', 'e', 'r', 'o']
  | .negPlus => ['n', 'e', 'g', '_', 'p', 'l', 'u', 's']
  | .mult0l => ['m', 'u', 'l', 't', '_', '0', '_', 'l']
  | .mult0r => ['m', 'u', 'l', 't', '_', '0', '_', 'r']
  | .negMultL => ['n', 'e', 'g', '_', 'm', 'u', 'l', 't', '_', 'l']
  | .negMultR => ['n', 'e', 'g', '_', 'm', 'u', 'l', 't', '_', 'r']
  | .negMultNeg => ['n', 'e', 'g', '_', 'm', 'u', 'l', 't', '_', 'n', 'e', 'g']
  | .plusCongl => ['p', 'l', 'u', 's', '_', 'c', 'o', 'n', 'g', 'l']
  | .plusCongr => ['p', 'l', 'u', 's', '_', 'c', 'o', 'n', 'g', 'r']
  | .plusCong => ['p', 'l', 'u', 's', '_', 'c', 'o', 'n', 'g']
  | .multCongl => ['m', 'u', 'l', 't', '_', 'c', 'o', 'n', 'g', 'l']
  | .multCongr => ['m', 'u', 'l', 't', '_', 'c', 'o', 'n', 'g', 'r']
  | .multCong => ['m', 'u', 'l', 't', '_', 'c', 'o', 'n', 'g']
  | .negCong => ['n', 'e', 'g', '_', 'c', 'o', 'n', 'g']

/-- The module that holds the lemma basis; a module using `ring` imports it. -/
def lemmaModule : ModName := [['H', 'i', 'e', 'r', 'a', 'r', 'c', 'h', 'y'], ['R', 'i', 'n', 'g', 'T', 'a', 'c', 't', 'i', 'c']]

def RLem.name (l : RLem) : Name := ['r', 'i', 'n', 'g', 't', 'a', 'c', '_'] ++ l.suffix

/-- The module that holds the two inverse lemmas over an `IsDecField` (`Hierarchy.FieldTactic`). -/
def fieldModule : ModName :=
  [['H', 'i', 'e', 'r', 'a', 'r', 'c', 'h', 'y'], ['F', 'i', 'e', 'l', 'd', 'T', 'a', 'c', 't', 'i', 'c']]

/-- `fieldtac_mult_inv_r F x h : mult x (inv x) = o`. -/
def fieldInvR : Name := ['f', 'i', 'e', 'l', 'd', 't', 'a', 'c', '_', 'm', 'u', 'l', 't', '_', 'i', 'n', 'v', '_', 'r']
/-- `fieldtac_mult_inv_l F x h : mult (inv x) x = o`. -/
def fieldInvL : Name := ['f', 'i', 'e', 'l', 'd', 't', 'a', 'c', '_', 'm', 'u', 'l', 't', '_', 'i', 'n', 'v', '_', 'l']

/-- How the emitted proof names the structure, the operations and the atoms. -/
structure REnv where
  cRef : V2Expr
  plusE : V2Expr
  multE : V2Expr
  negE : V2Expr
  zeroE : V2Expr
  oneE : V2Expr
  atomE : Nat → V2Expr
  /-- The sort key of an atom in a product; injective. -/
  key : Nat → Nat := id
  /-- A proof of `mult (atom a) (atom c) = one` when `a` and `c` are partners. -/
  cancel : Nat → Nat → Option V2Expr := fun _ _ => none

/-- `none` stands for a reflexivity proof, which the emitted term leaves out. -/
abbrev Pf := Option V2Expr

namespace REnv
variable (E : REnv)

def tm : RTm → V2Expr
  | .atom i => E.atomE i
  | .zero => E.zeroE
  | .one => E.oneE
  | .add a b => .app (.app E.plusE (tm a)) (tm b)
  | .mul a b => .app (.app E.multE (tm a)) (tm b)
  | .neg a => .app E.negE (tm a)

def lem (l : RLem) (args : List V2Expr) : V2Expr :=
  args.foldl V2Expr.app (.app (.qvar lemmaModule l.name) E.cRef)

def lemT (l : RLem) (args : List RTm) : Pf :=
  some (E.lem l (args.map E.tm))

def trans : Pf → Pf → Pf
  | none, q => q
  | p, none => p
  | some p, some q => some (E.lem .trans [p, q])

def sym : Pf → Pf
  | none => none
  | some p => some (E.lem .sym [p])

/-- `plus a b = plus a' b'` from `p : a = a'` and `q : b = b'`; a `none` side stays `a` (or `b`). -/
def congPlus (p : Pf) (a : RTm) (q : Pf) (b : RTm) : Pf :=
  match p, q with
  | none, none => none
  | some p, none => some (E.lem .plusCongl [p, E.tm b])
  | none, some q => some (E.lem .plusCongr [E.tm a, q])
  | some p, some q => some (E.lem .plusCong [p, q])

def congMult (p : Pf) (a : RTm) (q : Pf) (b : RTm) : Pf :=
  match p, q with
  | none, none => none
  | some p, none => some (E.lem .multCongl [p, E.tm b])
  | none, some q => some (E.lem .multCongr [E.tm a, q])
  | some p, some q => some (E.lem .multCong [p, q])

def congNeg : Pf → Pf
  | none => none
  | some p => some (E.lem .negCong [p])

/-- From `p : mult (atom c) X = mult (atom c) (prodT out)`, a proof that it equals
    `prodT (c :: out)`; the two differ only when `out` is empty (`prodT [] = one`). -/
def consProd (c : Nat) (out : List Nat) (p : Pf) : List Nat × Pf :=
  match out with
  | [] => ([c], E.trans p (E.lemT .mult1r [.atom c]))
  | o :: os => (c :: o :: os, p)

/-- Insert atom `a` into the sorted product `cs`: a proof of `prodT (a :: cs) = prodT out`.
    A partner of `a` met on the way cancels with it; an atom equal to `a` is stepped past, so
    that a partner after a run of equal atoms is still reached. -/
def prodInsert (a : Nat) : List Nat → List Nat × Pf
  | [] => ([a], none)
  | c :: rest =>
      match E.cancel a c with
      | some h =>
          match rest with
          | [] => ([], some h)
          | rest'@(_ :: _) =>
              let X := prodT rest'
              (rest', E.trans (E.lemT .multAssoc [.atom a, .atom c, X])
                (E.trans (E.congMult (some h) (.mul (.atom a) (.atom c)) none X) (E.lemT .mult1l [X])))
      | none =>
          if a = c then
            match rest with
            | [] => ([a, c], none)
            | rest'@(_ :: _) =>
                -- `mult a (mult c X)` is `mult c (mult a X)` itself, since `a = c`.
                let (out, q) := prodInsert a rest'
                E.consProd c out (E.congMult none (.atom c) q (prodT (a :: rest')))
          else if E.key a ≤ E.key c then (a :: c :: rest, none)
          else
            match rest with
            | [] => ([c, a], E.lemT .multComm [.atom a, .atom c])
            | rest'@(_ :: _) =>
                let X := prodT rest'
                let swap := E.trans (E.lemT .multAssoc [.atom a, .atom c, X])
                  (E.trans (E.congMult (E.lemT .multComm [.atom a, .atom c]) (.mul (.atom a) (.atom c)) none X)
                    (E.sym (E.lemT .multAssoc [.atom c, .atom a, X])))
                let (out, q) := prodInsert a rest'
                E.consProd c out (E.trans swap (E.congMult none (.atom c) q (prodT (a :: rest'))))

/-- A proof of `mult (prodT A) (prodT B) = prodT out`, `out` sorted. -/
def prodMul : List Nat → List Nat → List Nat × Pf
  | [], B => (B, E.lemT .mult1l [prodT B])
  | a :: as, [] => (a :: as, E.lemT .mult1r [prodT (a :: as)])
  | [a], b :: bs => E.prodInsert a (b :: bs)
  | a :: rest@(_ :: _), b :: bs =>
      let (C, q) := prodMul rest (b :: bs)
      let p0 := E.trans (E.sym (E.lemT .multAssoc [.atom a, prodT rest, prodT (b :: bs)]))
        (E.congMult none (.atom a) q (.mul (prodT rest) (prodT (b :: bs))))
      match C with
      | [] => ([a], E.trans p0 (E.lemT .mult1r [.atom a]))
      | c :: cs =>
          let (out, s) := E.prodInsert a (c :: cs)
          (out, E.trans p0 s)

/-- A proof of `mult (monoT m) (monoT n) = monoT r`. -/
def monoMul (m n : Mono) : Mono × Pf :=
  let (C, q) := E.prodMul m.atoms n.atoms
  let PM := prodT m.atoms
  let PN := prodT n.atoms
  match m.pos, n.pos with
  | true, true => (⟨true, C⟩, q)
  | false, true => (⟨false, C⟩, E.trans (E.lemT .negMultL [PM, PN]) (E.congNeg q))
  | true, false => (⟨false, C⟩, E.trans (E.lemT .negMultR [PM, PN]) (E.congNeg q))
  | false, false => (⟨true, C⟩, E.trans (E.lemT .negMultNeg [PM, PN]) q)

/-- Insert monomial `m` into the normal form `cs`, cancelling it against its negation:
    a proof of `sumT (m :: cs) = sumT out`. -/
def sumInsert (m : Mono) : List Mono → List Mono × Pf
  | [] => ([m], none)
  | c :: rest =>
      let M := monoT m
      let Cc := monoT c
      if m.atoms = c.atoms ∧ m.pos ≠ c.pos then
        let z := if m.pos then E.lemT .plusNegr [prodT m.atoms] else E.lemT .plusNegl [prodT c.atoms]
        match rest with
        | [] => ([], z)
        | rest@(_ :: _) =>
            let X := sumT rest
            (rest, E.trans (E.lemT .plusAssoc [M, Cc, X])
              (E.trans (E.congPlus z (.add M Cc) none X) (E.lemT .plus0l [X])))
      else if monoLe m c then (m :: c :: rest, none)
      else
        match rest with
        | [] => ([c, m], E.lemT .plusComm [M, Cc])
        | rest@(_ :: _) =>
            let X := sumT rest
            let swap := E.trans (E.lemT .plusAssoc [M, Cc, X])
              (E.trans (E.congPlus (E.lemT .plusComm [M, Cc]) (.add M Cc) none X)
                (E.sym (E.lemT .plusAssoc [Cc, M, X])))
            let (out, q) := sumInsert m rest
            let p := E.trans swap (E.congPlus none Cc q (sumT (m :: rest)))
            match out with
            | [] => ([c], E.trans p (E.lemT .plus0r [Cc]))
            | o :: os => (c :: o :: os, p)

/-- A proof of `plus (sumT A) (sumT B) = sumT out`. -/
def addNf : List Mono → List Mono → List Mono × Pf
  | [], B => (B, E.lemT .plus0l [sumT B])
  | m :: ms, [] => (m :: ms, E.lemT .plus0r [sumT (m :: ms)])
  | [m], b :: bs => E.sumInsert m (b :: bs)
  | m :: rest@(_ :: _), b :: bs =>
      let M := monoT m
      let (C, q) := addNf rest (b :: bs)
      let p0 := E.trans (E.sym (E.lemT .plusAssoc [M, sumT rest, sumT (b :: bs)]))
        (E.congPlus none M q (.add (sumT rest) (sumT (b :: bs))))
      match C with
      | [] => ([m], E.trans p0 (E.lemT .plus0r [M]))
      | c :: cs =>
          let (out, s) := E.sumInsert m (c :: cs)
          (out, E.trans p0 s)

/-- A proof of `neg (monoT m) = monoT m'`. -/
def negMono (m : Mono) : Mono × Pf :=
  if m.pos then (⟨false, m.atoms⟩, none)
  else (⟨true, m.atoms⟩, E.lemT .negNeg [prodT m.atoms])

/-- A proof of `neg (sumT A) = sumT out`. Negation keeps the order: monomials with equal atoms
    share one sign in a normal form. -/
def negNf : List Mono → List Mono × Pf
  | [] => ([], E.lemT .negZero [])
  | [m] => let (m', p) := E.negMono m; ([m'], p)
  | m :: rest@(_ :: _) =>
      let (m', p) := E.negMono m
      let (out, q) := negNf rest
      (m' :: out, E.trans (E.lemT .negPlus [monoT m, sumT rest])
        (E.congPlus p (.neg (monoT m)) q (.neg (sumT rest))))

/-- A proof of `mult (monoT m) (sumT B) = sumT out`. -/
def monoMulSum (m : Mono) : List Mono → List Mono × Pf
  | [] => ([], E.lemT .mult0r [monoT m])
  | [n] => let (r, p) := E.monoMul m n; ([r], p)
  | n :: rest@(_ :: _) =>
      let M := monoT m
      let (rr, p) := E.monoMul m n
      let (out2, q) := monoMulSum m rest
      let p0 := E.trans (E.lemT .distrL [M, monoT n, sumT rest])
        (E.congPlus p (.mul M (monoT n)) q (.mul M (sumT rest)))
      match out2 with
      | [] => ([rr], E.trans p0 (E.lemT .plus0r [monoT rr]))
      | o :: os =>
          let (out, s) := E.sumInsert rr (o :: os)
          (out, E.trans p0 s)

/-- A proof of `mult (sumT A) (sumT B) = sumT out`. -/
def mulNf : List Mono → List Mono → List Mono × Pf
  | [], B => ([], E.lemT .mult0l [sumT B])
  | m :: ms, [] => ([], E.lemT .mult0r [sumT (m :: ms)])
  | [m], b :: bs => E.monoMulSum m (b :: bs)
  | m :: rest@(_ :: _), b :: bs =>
      let M := monoT m
      let SB := sumT (b :: bs)
      let (x1, p1) := E.monoMulSum m (b :: bs)
      let (x2, p2) := mulNf rest (b :: bs)
      let p0 := E.trans (E.lemT .distrR [M, sumT rest, SB])
        (E.congPlus p1 (.mul M SB) p2 (.mul (sumT rest) SB))
      let (out, q) := E.addNf x1 x2
      (out, E.trans p0 q)

/-- Normalize `t`: its normal form and a proof of `t = sumT out`. A `none` proof means `t` is
    already `sumT out`. -/
def norm : RTm → List Mono × Pf
  | .zero => ([], none)
  | .one => ([⟨true, []⟩], none)
  | .atom i => ([⟨true, [i]⟩], none)
  | .neg t =>
      let (A, p) := norm t
      let (B, q) := E.negNf A
      (B, E.trans (E.congNeg p) q)
  | .add t u =>
      let (A, p) := norm t
      let (B, q) := norm u
      let (C, r) := E.addNf A B
      (C, E.trans (E.congPlus p t q u) r)
  | .mul t u =>
      let (A, p) := norm t
      let (B, q) := norm u
      let (C, r) := E.mulNf A B
      (C, E.trans (E.congMult p t q u) r)

/-- A proof of `lhs = rhs`, or `none` when the two normal forms differ. -/
def proveEq (lhs rhs : RTm) : Option V2Expr :=
  let (A, p) := E.norm lhs
  let (B, q) := E.norm rhs
  if A = B then
    match E.trans p (E.sym q) with
    | some pf => some pf
    | none => some (E.lem .refl [E.tm lhs])
  else none

end REnv

/-! ## Reading the goal -/

/-- The ring operations as they occur in the goal. -/
structure ROps where
  plus : ETm
  mult : ETm
  zero : ETm
  one : ETm
  neg : ETm
  /-- Terms read as atoms even when they are sums or products: the compound arguments of
      non-zero hypotheses, so that `inv (y - x)` can cancel against `y - x`. -/
  opaques : List ETm := []

/-- Index of `t` in the atom table, adding it when new. -/
def atomIndex (atoms : List ETm) (t : ETm) : Nat × List ETm :=
  match atoms.findIdx? (· == t) with
  | some i => (i, atoms)
  | none => (atoms.length, atoms ++ [t])

/-- Read `t` as a ring expression over atoms; any subterm that is not an operation of `ops`
    applied to the right number of arguments is an atom. -/
def readRTm (ops : ROps) (atoms : List ETm) (t : ETm) : RTm × List ETm :=
  match t with
  | .binOp .app (.binOp .app f a) b =>
      if ops.opaques.any (· == t) then
        let (i, atoms) := atomIndex atoms t
        (.atom i, atoms)
      else if t == ops.zero then (.zero, atoms)
      else if t == ops.one then (.one, atoms)
      else if f == ops.plus then
        let (ra, atoms) := readRTm ops atoms a
        let (rb, atoms) := readRTm ops atoms b
        (.add ra rb, atoms)
      else if f == ops.mult then
        let (ra, atoms) := readRTm ops atoms a
        let (rb, atoms) := readRTm ops atoms b
        (.mul ra rb, atoms)
      else if .binOp .app f a == ops.neg then
        let (rb, atoms) := readRTm ops atoms b
        (.neg rb, atoms)
      else
        let (i, atoms) := atomIndex atoms t
        (.atom i, atoms)
  | .binOp .app f a =>
      if ops.opaques.any (· == t) then
        let (i, atoms) := atomIndex atoms t
        (.atom i, atoms)
      else if t == ops.zero then (.zero, atoms)
      else if t == ops.one then (.one, atoms)
      else if f == ops.neg then
        let (ra, atoms) := readRTm ops atoms a
        (.neg ra, atoms)
      else
        let (i, atoms) := atomIndex atoms t
        (.atom i, atoms)
  | _ =>
      if t == ops.zero then (.zero, atoms)
      else if t == ops.one then (.one, atoms)
      else
        let (i, atoms) := atomIndex atoms t
        (.atom i, atoms)
termination_by structural t

/-- Render a ring expression as an `ETm` in a context `shift` binders below the goal's, where
    atom `i` is `atomT i`. -/
def rtmToETm (ops : ROps) (atomT : Nat → ETm) (shift : Nat) : RTm → ETm
  | .atom i => atomT i
  | .zero => ops.zero.tshift 0 shift
  | .one => ops.one.tshift 0 shift
  | .add a b => .binOp .app (.binOp .app (ops.plus.tshift 0 shift) (rtmToETm ops atomT shift a)) (rtmToETm ops atomT shift b)
  | .mul a b => .binOp .app (.binOp .app (ops.mult.tshift 0 shift) (rtmToETm ops atomT shift a)) (rtmToETm ops atomT shift b)
  | .neg a => .binOp .app (ops.neg.tshift 0 shift) (rtmToETm ops atomT shift a)

end Feijoa.Frontend.V2.Ring

module

public import Feijoa.Syntax.FastSubst.Reducts
public import Feijoa.Syntax.Uses.Defs

@[expose] public section

/-!
# The table of delayed arguments (ADR-36)

The evaluator of `Eval/Shared/Eval.lean` runs a term in an environment instead of substituting. An
argument is a cell of a table, which the evaluator passes along. A cell is evaluated when its value is
first needed, and later uses find the value there. So each argument is evaluated at most once.

This file has the table, reading a term back from it, and the collection that frees cells. The proofs
that they are right are in `TableSound.lean`, `ReadSound.lean` and `CollectSound.lean`.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

/-! ## Terms in environments -/

/-- Terms that are their own value, unless they are a constant to unfold, and that have no parts. -/
def isAtom {d n : Nat} : Tm d n → Bool
  | .var _ | .const _ _ | .leaf _ => true
  | _ => false

/-- An argument: an atom, or the number of a cell. -/
inductive Arg (d n : Nat) : Type where
  | atom (t : Tm d n) (h : isAtom t = true) : Arg d n
  | ref (a : Nat) : Arg d n

/-- An environment: `k` arguments on top of the ambient context. -/
inductive Env (d n : Nat) : Nat → Type where
  | nil : Env d n 0
  | cons {k : Nat} (ρ : Env d n k) (x : Arg d n) : Env d n (k + 1)

/-- The argument that the variable `x` stands for. -/
def Env.get {d n : Nat} : {k : Nat} → Env d n k → (x : Nat) → x < k → Arg d n
  | _, .cons _ v, 0, _ => v
  | _, .cons ρ _, x + 1, h => ρ.get x (Nat.lt_of_succ_lt_succ h)

/-- The term `t` in the environment `ρ`. `need` has a bit for each entry of `ρ` that `t` reads. It is
    computed at most once, and only if something asks for it. -/
structure Clo (d n : Nat) : Type where
  {k : Nat}
  t : Tm d (n + k)
  ρ : Env d n k
  need : Thunk Nat
  ok : need.get = t.used 0 k

@[inline] def Clo.of {d n k : Nat} (t : Tm d (n + k)) (ρ : Env d n k) : Clo d n :=
  ⟨t, ρ, .mk fun _ => t.used 0 k, rfl⟩

/-- What the evaluator can be asked to evaluate. -/
inductive Code (d n : Nat) : Type where
  | clo (c : Clo d n) : Code d n
  /-- The eliminator `c` with `p` in the place of its scrutinee. -/
  | elim (c : Clo d n) (p : Arg d n) : Code d n
  /-- `c` applied to arguments. -/
  | app (c : Clo d n) (args : List (Arg d n)) : Code d n

/-- Constructors with one part. -/
def isCon1 : TmUnOp → Bool
  | .succ | .inl | .inr | .inTrunc | .quotIn | .inlP | .inrP => true
  | _ => false
/-- Constructors with two parts. -/
def isCon2 : TmBinOp → Bool
  | .pair | .cons => true
  | _ => false

/-- Codes that are weak-head normal as they stand, but whose parts are not arguments. -/
def isCode1 : TmUnOp → Bool
  | .cList => true
  | _ => false
@[inherit_doc isCode1]
def isCode2 : TmBinOp → Bool
  | .cSum => true
  | _ => false

/-- Terms that are weak-head normal as they stand, whatever their parts are. -/
def isNormal {d n : Nat} : Tm d n → Bool
  | .leaf _ | .lam _ _ | .plam _ | .idIn _ _ | .cBinder _ _ _ | .cPathP _ _ _ => true
  | .unOp op _ => isCon1 op || isCode1 op
  | .binOp op _ _ => isCon2 op || isCode2 op
  | _ => false

/-- A weak-head normal form. The parts of a constructor are arguments, and a function keeps its
    environment. -/
inductive Val (d n : Nat) : Type where
  | clo (c : Clo d n) : Val d n
  | con1 (op : TmUnOp) (x : Arg d n) : Val d n
  | con2 (op : TmBinOp) (x y : Arg d n) : Val d n
  | tm (t : Tm d n) : Val d n

/-! ## The table -/

/-- What a cell was before it was evaluated. -/
inductive Src (d n : Nat) : Type where
  | code (s : Code d n) : Src d n
  /-- The same term as the value. -/
  | same : Src d n
  /-- Dropped to save memory. -/
  | gone : Src d n

/-- A place in the table. A cell in use has what it was, its value once that is known, the term that
    it stands for once that was read back, and a number that no other cell of this evaluation gets. -/
inductive Cell (d n : Nat) : Type where
  | free : Cell d n
  | mk (src : Src d n) (val : Option (Val d n)) (tm : Option (Tm d n)) (id : Nat) : Cell d n

/-- A map from numbers: a search tree on their binary digits, the last digit first. -/
inductive Tree (α : Type) : Type where
  | leaf : Tree α
  | node (key : Nat) (v : α) (l r : Tree α) : Tree α

namespace Tree
variable {α : Type}

/-- `path` is what is left of the digits of `key`. -/
def find (key path : Nat) : Tree α → Option α
  | leaf => none
  | node k v l r =>
      if key = k then some v else if path % 2 = 0 then l.find key (path / 2) else r.find key (path / 2)

def insert (key : Nat) (v : α) (path : Nat) : Tree α → Tree α
  | leaf => node key v leaf leaf
  | node k w l r =>
      if key = k then node k v l r
      else if path % 2 = 0 then node k w (l.insert key v (path / 2)) r
      else node k w l (r.insert key v (path / 2))

end Tree

/-- The arguments of one evaluation, and the values of the definitions that it used. -/
structure Table (d n : Nat) : Type where
  cells : Array (Cell d n)
  /-- The value of each definition that was unfolded, for each choice of its levels. -/
  defs : Tree (List (List Lvl × Val d n))
  /-- Cells that are not in use. -/
  free : Array Nat
  /-- With this many cells, and none free, it is time for a collection. -/
  limit : Nat
  /-- Whether a collection drops what a cell was before it was evaluated. -/
  drop : Bool
  /-- The numbers of cells whose source was needed and gone. With one here, the evaluation has failed
      and starts again. -/
  missing : List Nat
  /-- How many cells were made so far. -/
  made : Nat
  /-- The numbers of the cells that an earlier try missed, and that keep their source. -/
  want : Tree Unit

def Table.empty {d n : Nat} (want : Tree Unit) : Table d n := ⟨#[], .leaf, #[], 4096, false, [], 0, want⟩

section
variable {d n : Nat}

/-- Put a new cell in the table. -/
def Table.alloc (h : Table d n) (src : Src d n) (val : Option (Val d n)) : Arg d n × Table d n :=
  match h with
  | ⟨cs, ds, fr, l, dr, ms, id, wa⟩ =>
    match fr.back? with
    | some a =>
      match cs[a]? with
      | some .free =>
        (.ref a, ⟨cs.setIfInBounds a (.mk src val none id), ds, fr.pop, l, dr, ms, id + 1, wa⟩)
      | _ => (.ref cs.size, ⟨cs.push (.mk src val none id), ds, fr, l, dr, ms, id + 1, wa⟩)
    | none => (.ref cs.size, ⟨cs.push (.mk src val none id), ds, fr, l, dr, ms, id + 1, wa⟩)

def Cell.setVal (v : Val d n) : Cell d n → Cell d n
  | .free => .free
  | .mk src _ tm id => .mk src (some v) tm id
def Cell.setTm (t : Tm d n) : Cell d n → Cell d n
  | .free => .free
  | .mk src val _ id => .mk src val (some t) id

def Table.setVal (h : Table d n) (a : Nat) (v : Val d n) : Table d n :=
  match h with
  | ⟨cs, ds, fr, l, dr, ms, id, wa⟩ => ⟨cs.modify a (·.setVal v), ds, fr, l, dr, ms, id, wa⟩
/-- Keep the term that was read back for the cell `a`, unless the reading failed. -/
def Table.setTm (h : Table d n) (a : Nat) (t : Tm d n) : Table d n :=
  match h with
  | ⟨cs, ds, fr, l, dr, [], id, wa⟩ => ⟨cs.modify a (·.setTm t), ds, fr, l, dr, [], id, wa⟩
  | h => h
/-- The source of the cell with the number `id` is needed and gone. -/
def Table.miss (h : Table d n) (id : Nat) : Table d n :=
  match h with
  | ⟨cs, ds, fr, l, dr, ms, m, wa⟩ => ⟨cs, ds, fr, l, dr, id :: ms, m, wa⟩

/-- The value for the levels `ls`. -/
def valueAt (ls : List Lvl) : List (List Lvl × Val d n) → Option (Val d n)
  | [] => none
  | (k, v) :: vs => if ls = k then some v else valueAt ls vs

def Table.getDef (h : Table d n) (c : DeclId) (ls : List Lvl) : Option (Val d n) :=
  match h.defs.find c c with
  | some vs => valueAt ls vs
  | none => none
def Table.setDef (h : Table d n) (c : DeclId) (ls : List Lvl) (v : Val d n) : Table d n :=
  match h with
  | ⟨cs, ds, fr, l, dr, ms, id, wa⟩ =>
    let vs := match ds.find c c with | some vs => vs | none => []
    ⟨cs, ds.insert c ((ls, v) :: vs) c, fr, l, dr, ms, id, wa⟩

/-- The term `u` in the environment `ρ` as an argument. -/
def Table.delay {k : Nat} (h : Table d n) (u : Tm d (n + k)) (ρ : Env d n k) : Arg d n × Table d n :=
  match u with
  | .var x =>
      if hx : x.val < k then (ρ.get x.val hx, h) else (.atom (.var ⟨x.val - k, by omega⟩) rfl, h)
  | .const c ls => (.atom (.const c ls) rfl, h)
  | .leaf l => (.atom (.leaf l) rfl, h)
  | .lam A b => h.alloc .same (some (.clo (.of (.lam A b) ρ)))
  | .plam b => h.alloc .same (some (.clo (.of (.plam b) ρ)))
  | u => h.alloc (.code (.clo (.of u ρ))) none

/-- The terms `us` in the environment `ρ` as arguments, in front of `args`. -/
def Table.delayAll {k : Nat} (h : Table d n) (ρ : Env d n k) (args : List (Arg d n)) :
    List (Tm d (n + k)) → List (Arg d n) × Table d n
  | [] => (args, h)
  | u :: us =>
      let (x, h) := h.delay u ρ
      let (xs, h) := h.delayAll ρ args us
      (x :: xs, h)

/-! ## Reading back -/

/-- The scrutinee of an eliminator that the evaluator runs in the environment. -/
def scrut? {d n : Nat} : Tm d n → Option (Tm d n)
  | .fst p | .snd p | .papp p _ | .boolRec _ p _ _ | .natRec _ _ _ p | .sumRec _ _ _ p
  | .listRec _ _ _ p | .truncRec _ _ _ p | .quotRec _ _ _ _ p | .pushoutRec _ _ _ _ p => some p
  | _ => none

/-- The eliminator with `p` in the place of its scrutinee. -/
def setScrut {d n : Nat} (p : Tm d n) : Tm d n → Tm d n
  | .fst _ => .fst p
  | .snd _ => .snd p
  | .papp _ r => .papp p r
  | .boolRec C _ u v => .boolRec C p u v
  | .natRec C z s _ => .natRec C z s p
  | .sumRec C u v _ => .sumRec C u v p
  | .listRec C z c _ => .listRec C z c p
  | .truncRec C f sq _ => .truncRec C f sq p
  | .quotRec C f eq tr _ => .quotRec C f eq tr p
  | .pushoutRec M fl fr fg _ => .pushoutRec M fl fr fg p
  | t => t

/-- The terms of the entries that have a bit in `need`. `rd` reads an argument. -/
@[specialize] def readEnv (rd : Table d n → Arg d n → Tm d n × Table d n) (h : Table d n) (need : Nat) :
    {k : Nat} → Env d n k → { a : Array (Tm d n) // a.size = k } × Table d n
  | _, .nil => (⟨#[], rfl⟩, h)
  | _, .cons ρ x =>
      let (a, h) := readEnv rd h (need / 2) ρ
      let (t, h) := if need % 2 = 1 then rd h x else (.tt, h)
      (⟨a.1.push t, by rw [Array.size_push, a.2]⟩, h)

@[inline] def readClo (rd : Table d n → Arg d n → Tm d n × Table d n) (h : Table d n) (c : Clo d n) :
    Tm d n × Table d n :=
  match c with
  | ⟨t, .nil, _, _⟩ => (t, h)
  | ⟨t, .cons ρ x, need, _⟩ =>
      let (a, h) := readEnv rd h need.get (.cons ρ x)
      (t.tsubstFast (.spine a.1 a.2), h)

@[specialize] def readArgs (rd : Table d n → Arg d n → Tm d n × Table d n) (h : Table d n) :
    List (Arg d n) → List (Tm d n) × Table d n
  | [] => ([], h)
  | x :: xs => let (t, h) := rd h x; let (ts, h) := readArgs rd h xs; (t :: ts, h)

@[inline] def readCode (rd : Table d n → Arg d n → Tm d n × Table d n) (h : Table d n) :
    Code d n → Tm d n × Table d n
  | .clo c => readClo rd h c
  | .elim c p => let (p, h) := rd h p; let (t, h) := readClo rd h c; (setScrut p t, h)
  | .app c args => let (t, h) := readClo rd h c; let (ts, h) := readArgs rd h args; (mkApps t ts, h)

@[inline] def readVal (rd : Table d n → Arg d n → Tm d n × Table d n) (h : Table d n) :
    Val d n → Tm d n × Table d n
  | .clo c => readClo rd h c
  | .con1 op x => let (a, h) := rd h x; (.unOp op a, h)
  | .con2 op x y => let (a, h) := rd h x; let (b, h) := rd h y; (.binOp op a b, h)
  | .tm t => (t, h)

/-- The term that an argument stands for. Each cell on the way stands for a smaller term than the one
    before it, so the number of cells is fuel enough. -/
def Table.read : Nat → Table d n → Arg d n → Tm d n × Table d n
  | _, h, .atom t _ => (t, h)
  | 0, h, .ref _ => (.tt, h.miss 0)
  | fuel + 1, h, .ref a =>
      match h.cells[a]? with
      | some (.mk _ _ (some t) _) => (t, h)
      | some (.mk (.code s) _ none _) =>
          let (t, h) := readCode (Table.read fuel) h s
          (t, h.setTm a t)
      | some (.mk .same (some v) none _) =>
          let (t, h) := readVal (Table.read fuel) h v
          (t, h.setTm a t)
      | some (.mk _ _ none id) => (.tt, h.miss id)
      | _ => (.tt, h.miss 0)

def Table.clo (h : Table d n) (c : Clo d n) : Tm d n × Table d n :=
  readClo (Table.read (h.cells.size + 1)) h c
def Table.val (h : Table d n) (v : Val d n) : Tm d n × Table d n :=
  readVal (Table.read (h.cells.size + 1)) h v
def Table.args (h : Table d n) (xs : List (Arg d n)) : List (Tm d n) × Table d n :=
  readArgs (Table.read (h.cells.size + 1)) h xs

/-! ## Collections

A collection marks the cells that are still in use and lists the others as free. -/

/-- What a step that waits for another one still needs. -/
inductive Root (d n : Nat) : Type where
  | code (s : Code d n) : Root d n
  | args (xs : List (Arg d n)) : Root d n
  /-- The cell that will get the value. -/
  | upd (a : Nat) : Root d n

/-- `on[a]` says what is needed of the cell `a`: 1 for its value, 2 for its source, 4 for the place,
    which a step that is evaluating the cell will write to, or a sum of these. `todo` are the cells to
    look at, and `work` counts steps. -/
structure Mark where
  on : Array Nat
  todo : List Nat
  work : Nat

def Mark.arg (l : Nat) (m : Mark) : Arg d n → Mark
  | .atom _ _ => m
  | .ref a =>
    match m with
    | ⟨on, todo, w⟩ =>
      match on[a]? with
      | none => ⟨on, todo, w + 1⟩
      | some b =>
        if b ||| l = b then ⟨on, todo, w + 1⟩ else ⟨on.setIfInBounds a (b ||| l), a :: todo, w + 1⟩

/-- Mark the entries that have a bit in `need`. -/
def Mark.env (l : Nat) (m : Mark) (need : Nat) : {k : Nat} → Env d n k → Mark
  | _, .nil => m
  | _, .cons ρ x =>
      if need = 0 then m else Mark.env l (if need % 2 = 1 then m.arg l x else m) (need / 2) ρ

def Mark.args (l : Nat) (m : Mark) : List (Arg d n) → Mark
  | [] => m
  | x :: xs => Mark.args l (m.arg l x) xs

def Mark.clo (l : Nat) (m : Mark) (c : Clo d n) : Mark :=
  match c with
  | ⟨_, .nil, _, _⟩ => m
  | ⟨_, .cons ρ x, need, _⟩ => m.env l need.get (.cons ρ x)

def Mark.code (l : Nat) (m : Mark) : Code d n → Mark
  | .clo c => m.clo l c
  | .elim c p => (m.clo l c).arg l p
  | .app c xs => (m.clo l c).args l xs

def Mark.val (l : Nat) (m : Mark) : Val d n → Mark
  | .clo c => m.clo l c
  | .con1 _ x => m.arg l x
  | .con2 _ x y => (m.arg l x).arg l y
  | .tm _ => m

def Mark.roots (m : Mark) : List (Root d n) → Mark
  | [] => m
  | .code s :: rs => Mark.roots { m.code 1 s with work := (m.code 1 s).work + 1 } rs
  | .args xs :: rs => Mark.roots (m.args 1 xs) rs
  | .upd a :: rs => Mark.roots (m.arg (d := d) (n := n) 4 (.ref a)) rs

def Mark.vals (m : Mark) : List (List Lvl × Val d n) → Mark
  | [] => m
  | v :: vs => Mark.vals (m.val 1 v.2) vs
def Mark.defs (m : Mark) : Tree (List (List Lvl × Val d n)) → Mark
  | .leaf => m
  | .node _ vs l r => Mark.defs (Mark.defs (m.vals vs) l) r

/-- Whether the source of the cell is a function or a constructor, so that its value is the same term. -/
def Code.isIntro : Code d n → Bool
  | .clo c =>
      match c.t with
      | .lam _ _ | .plam _ => true
      | .unOp op _ => isCon1 op
      | .binOp op _ _ => isCon2 op
      | _ => false
  | _ => false

/-- What is left of a cell of which `b` is needed. -/
def Cell.strip (b : Nat) : Cell d n → Cell d n
  | .mk (.code s) (some v) tm id =>
      if b &&& 2 = 0 then .mk (if s.isIntro then .same else .gone) (some v) tm id
      else if b &&& 1 = 0 then .mk (.code s) none tm id
      else .mk (.code s) (some v) tm id
  | .mk (.code s) none tm id => if b &&& 6 = 4 then .mk .gone none tm id else .mk (.code s) none tm id
  | c => c

/-- What is needed of a cell that is marked with `b`. All, if nothing may be dropped. -/
def keepBits (drop : Bool) (want : Tree Unit) (b : Nat) : Cell d n → Nat
  | .free => b
  | .mk _ _ _ id => if !drop || (want.find id id).isSome then b ||| 3 else b

/-- What the parts of a cell are marked with, if `b` is what is needed of it. -/
def level (b : Nat) : Nat := if b &&& 3 = 0 then 1 else b &&& 3

/-- Mark what a cell refers to, once it is stripped. -/
def Mark.cell (b : Nat) (m : Mark) : Cell d n → Mark
  | .free => m
  | .mk src val _ _ =>
      let m := match src, val with
        | .code s, some _ => m.code 2 s
        | .code s, none => m.code (level b) s
        | _, _ => m
      match src, val with
        | _, none => m
        | .same, some v => m.val (level b) v
        | _, some v => m.val 1 v

/-- Mark all that the marked cells refer to. `none` if the fuel does not reach. Each step takes a cell
    from the list, and a cell comes to the list at most once for each of its three marks. -/
def Mark.scan (drop : Bool) (want : Tree Unit) (cs : Array (Cell d n)) : Nat → Mark → Option Mark
  | 0, _ => none
  | fuel + 1, m =>
    match m with
    | ⟨on, todo, w⟩ =>
      match todo with
      | [] => some ⟨on, [], w⟩
      | a :: todo =>
        match cs[a]?, on[a]? with
        | some c, some b =>
            let b := keepBits drop want b c
            Mark.scan drop want cs fuel (Mark.cell b ⟨on, todo, w + 1⟩ (c.strip b))
        | _, _ => Mark.scan drop want cs fuel ⟨on, todo, w + 1⟩

/-- Strip the cells below `i` that are marked, and free the others. -/
def sweep (drop : Bool) (want : Tree Unit) (on : Array Nat) :
    Nat → Array (Cell d n) → Array Nat → Array (Cell d n) × Array Nat
  | 0, cs, fr => (cs, fr)
  | i + 1, cs, fr =>
      match on[i]? with
      | some (b + 1) =>
          sweep drop want on i (cs.modify i fun c => c.strip (keepBits drop want (b + 1) c)) fr
      | _ => sweep drop want on i (cs.modify i fun _ => .free) (fr.push i)

/-- Free the cells that neither the roots nor a definition need. A collection costs no more than the
    steps since the last one, up to a factor, because the next one waits for as many new cells. With
    `full` the later ones drop no source either. -/
def Table.collect (h : Table d n) (full : Bool) (rs : List (Root d n)) : Table d n :=
  match h with
  | ⟨cs, ds, fr, l, dr, ms, id, wa⟩ =>
    let drop := dr && !full
    let m : Mark := ((⟨Array.replicate cs.size 0, [], 0⟩ : Mark).roots rs).defs ds
    match m.scan drop wa cs (4 * cs.size + 1) with
    | none => ⟨cs, ds, fr, l, dr, ms, id, wa⟩
    | some m =>
      let size := cs.size
      let (cs, fr) := sweep drop wa m.on size cs #[]
      let live := size - fr.size
      ⟨cs, ds, fr, max 4096 (2 * live + m.work / 8), dr || Nat.ble 16384 live, ms, id, wa⟩

end

end Feijoa.Kernel.Shared

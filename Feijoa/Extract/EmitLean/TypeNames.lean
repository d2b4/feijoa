import Feijoa.Extract.CoreIR.Defs

/-!
# Names for the types of an emitted program (`Feijoa/Extract/EmitLean/TypeNames.lean`)

Lean needs the type of a value at each `inl`, `inr` and function argument. A type of `k` parts, written in full
at each of thousands of places, made an emitted program grow with the third power of `k` (issue #726). So the
printer writes a large type once, as `abbrev T7 : Type := Sum Unit T6`, and its name everywhere else.

Finding equal types is the standard problem of hash-consing (Filliâtre and Conchon 2006), which compilers use for this
purpose (Shao, League and Monnier 1998): each different type has one number, and a type is found from its constructor
and the numbers of its parts. `NatMap` is a binary trie, so a search takes as many steps as the number has bits, and no
hash can collide.

`nameTypes_sound` in `TypeNamesSound.lean` says what the names mean. `Feijoa/Cost/TypeNames.lean` bounds the steps, and
`Feijoa/Cost/EmittedText.lean` the text of the program.
-/

namespace Feijoa.Extract

/-! ## 1. A map from numbers -/

/-- A map from numbers to values: a binary trie over the bits of the number, the lowest first. -/
inductive NatMap (α : Type) where
  | empty
  | node (zero : Option α) (even odd : NatMap α)

namespace NatMap

def get {α : Type} : NatMap α → Nat → Option α
  | .empty, _ => none
  | .node z e o, k => if k = 0 then z else if k % 2 = 0 then e.get (k / 2) else o.get (k / 2)

/-- `m` with the value `v` at `k`, for `k < fuel`. -/
def set {α : Type} (v : α) : (fuel : Nat) → NatMap α → Nat → NatMap α
  | 0, m, _ => m
  | fuel + 1, .empty, k =>
      if k = 0 then .node (some v) .empty .empty
      else if k % 2 = 0 then .node none (set v fuel .empty (k / 2)) .empty
      else .node none .empty (set v fuel .empty (k / 2))
  | fuel + 1, .node z e o, k =>
      if k = 0 then .node (some v) e o
      else if k % 2 = 0 then .node z (set v fuel e (k / 2)) o
      else .node z e (set v fuel o (k / 2))

end NatMap

/-! ## 2. Types with names in them -/

/-- A type is written out up to this number of constructors, and has a name of its own beyond. -/
def nameLimit : Nat := 8

/-- A type as the printer writes it: `name n` stands for the type that the `n`-th definition gives. -/
inductive TyRef where
  | name (n : Nat)
  | unit
  | bool
  | nat
  | pair (A B : TyRef)
  | sum (A B : TyRef)
  | list (A : TyRef)
  | arr (A B : TyRef)

namespace TyRef

/-- The number of constructors. A name counts `nameLimit`, so that a type with a part that has a name gets one too. -/
def nodes : TyRef → Nat
  | .name _ => nameLimit
  | .unit | .bool | .nat => 1
  | .pair A B | .sum A B | .arr A B => A.nodes + B.nodes + 1
  | .list A => A.nodes + 1

/-- The type that is meant, if `Ts` has the types of the names. -/
def expand (Ts : List IRTy) : TyRef → Option IRTy
  | .name n => Ts[n]?
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .pair A B => match A.expand Ts, B.expand Ts with
      | some A, some B => some (.pair A B)
      | _, _ => none
  | .sum A B => match A.expand Ts, B.expand Ts with
      | some A, some B => some (.sum A B)
      | _, _ => none
  | .list A => match A.expand Ts with
      | some A => some (.list A)
      | none => none
  | .arr A B => match A.expand Ts, B.expand Ts with
      | some A, some B => some (.arr A B)
      | _, _ => none

/-- A type written out in full. -/
def ofTy : IRTy → TyRef
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .pair (ofTy A) (ofTy B)
  | .sum A B => .sum (ofTy A) (ofTy B)
  | .list A => .list (ofTy A)
  | .arr A B => .arr (ofTy A) (ofTy B)

end TyRef

/-! ## 3. The table -/

/-- The constructors of `IRTy` with parts. `list` has one part, and the second counts as `unit`. -/
inductive TyKind where
  | pair | sum | list | arr
  deriving DecidableEq

namespace TyKind

def code : TyKind → Nat
  | .pair => 0
  | .sum => 1
  | .list => 2
  | .arr => 3

def ty : TyKind → IRTy → IRTy → IRTy
  | .pair, A, B => .pair A B
  | .sum, A, B => .sum A B
  | .list, A, _ => .list A
  | .arr, A, B => .arr A B

def ref : TyKind → TyRef → TyRef → TyRef
  | .pair, A, B => .pair A B
  | .sum, A, B => .sum A B
  | .list, A, _ => .list A
  | .arr, A, B => .arr A B

end TyKind

/-- What the table knows of a type: its number, and how the printer writes it. -/
structure TyEntry where
  id : Nat
  ref : TyRef

/-- The types met so far. The numbers 0, 1 and 2 are `Unit`, `Bool` and `Nat`. -/
structure TyTable where
  /-- At `4 * i + code`, then at `j`: the type with this constructor and the parts `i` and `j`. -/
  parts : NatMap (NatMap TyEntry) := .empty
  /-- The next free number. -/
  next : Nat := 3
  /-- The definitions, the newest first. -/
  defs : List TyRef := []
  /-- How many they are. -/
  named : Nat := 0

namespace TyTable

def find? (t : TyTable) (c : TyKind) (i j : Nat) : Option TyEntry :=
  match t.parts.get (4 * i + c.code) with
  | some m => m.get j
  | none => none

/-- The entry for the type with this constructor and these parts, which are in the table. -/
def add (t : TyTable) (c : TyKind) (a b : TyEntry) : TyEntry × TyTable :=
  match t.find? c a.id b.id with
  | some e => (e, t)
  | none =>
      let r := c.ref a.ref b.ref
      let k := 4 * a.id + c.code
      let m := match t.parts.get k with
        | some m => m
        | none => .empty
      let put := fun (e : TyEntry) => t.parts.set (m.set e (b.id + 1) b.id) (k + 1) k
      if r.nodes ≤ nameLimit then
        let e : TyEntry := ⟨t.next, r⟩
        (e, ⟨put e, t.next + 1, t.defs, t.named⟩)
      else
        let e : TyEntry := ⟨t.next, .name t.named⟩
        (e, ⟨put e, t.next + 1, r :: t.defs, t.named + 1⟩)

/-- The entry of a type, added with its parts if it is new. -/
def number : IRTy → TyTable → TyEntry × TyTable
  | .unit, t => (⟨0, .unit⟩, t)
  | .bool, t => (⟨1, .bool⟩, t)
  | .nat, t => (⟨2, .nat⟩, t)
  | .pair A B, t => match number A t with
      | (a, t) => match number B t with
        | (b, t) => t.add .pair a b
  | .sum A B, t => match number A t with
      | (a, t) => match number B t with
        | (b, t) => t.add .sum a b
  | .list A, t => match number A t with
      | (a, t) => t.add .list a ⟨0, .unit⟩
  | .arr A B, t => match number A t with
      | (a, t) => match number B t with
        | (b, t) => t.add .arr a b

/-- The entry of a type that is in the table. -/
def entry? (t : TyTable) : IRTy → Option TyEntry
  | .unit => some ⟨0, .unit⟩
  | .bool => some ⟨1, .bool⟩
  | .nat => some ⟨2, .nat⟩
  | .pair A B => match t.entry? A, t.entry? B with
      | some a, some b => t.find? .pair a.id b.id
      | _, _ => none
  | .sum A B => match t.entry? A, t.entry? B with
      | some a, some b => t.find? .sum a.id b.id
      | _, _ => none
  | .list A => match t.entry? A with
      | some a => t.find? .list a.id 0
      | none => none
  | .arr A B => match t.entry? A, t.entry? B with
      | some a, some b => t.find? .arr a.id b.id
      | _, _ => none

/-- How the printer writes a type: as its entry says, and in full if there is none. The types of the program all have one. -/
def ref (t : TyTable) (A : IRTy) : TyRef :=
  match t.entry? A with
  | some e => e.ref
  | none => .ofTy A

/-- The table with all of these types. -/
def addAll : List IRTy → TyTable → TyTable
  | [], t => t
  | A :: As, t => addAll As (number A t).2

end TyTable

end Feijoa.Extract

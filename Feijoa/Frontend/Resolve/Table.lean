import Feijoa.Frontend.Resolve.Graph

/-!
# Finding a declaration by its name or number (`Feijoa.Frontend.Resolve.Table`)

The checker keeps its symbols and its assumption ledger as lists, and the theorems about it speak of
those lists. Reading them from the front for each declaration made checking a module take time
quadratic in its number of declarations (#620). `Tables` holds the same entries in two trees, so that
a lookup reads only the entries whose key has the same hash.
-/

namespace Feijoa.Frontend

open Feijoa.Syntax

/-- A binary tree of buckets. The bits of a hash, the lowest first, are the way to its bucket. -/
inductive Trie (α : Type) where
  | nil
  | bucket (xs : List α)
  | node (l r : Trie α)

namespace Trie

variable {α : Type}

/-- The entries at the hash `h`, below `depth` bits. The last one inserted comes first. -/
def get : (depth : Nat) → (h : Nat) → Trie α → List α
  | 0, _, .bucket xs => xs
  | depth + 1, h, .node l r => if h % 2 = 0 then get depth (h / 2) l else get depth (h / 2) r
  | _, _, _ => []

/-- Insert `x` at the hash `h`. -/
def insert (x : α) : (depth : Nat) → (h : Nat) → Trie α → Trie α
  | 0, _, .bucket xs => .bucket (x :: xs)
  | 0, _, _ => .bucket [x]
  | depth + 1, h, .node l r =>
      if h % 2 = 0 then .node (insert x depth (h / 2) l) r else .node l (insert x depth (h / 2) r)
  | depth + 1, h, _ =>
      if h % 2 = 0 then .node (insert x depth (h / 2) .nil) .nil
      else .node .nil (insert x depth (h / 2) .nil)

@[simp] theorem get_nil : ∀ (depth h : Nat), get depth h (.nil : Trie α) = []
  | 0, _ | _ + 1, _ => rfl

theorem get_insert_self (x : α) : ∀ (depth h : Nat) (t : Trie α),
    get depth h (insert x depth h t) = x :: get depth h t
  | 0, _, .nil | 0, _, .bucket _ | 0, _, .node .. => rfl
  | depth + 1, h, t => by
      cases t <;> by_cases hb : h % 2 = 0 <;> simp [insert, get, hb, get_insert_self x depth]

/-- An insertion at another hash either goes to another bucket or puts `x` in front. -/
theorem get_insert (x : α) : ∀ (depth h h' : Nat) (t : Trie α),
    get depth h (insert x depth h' t) = get depth h t ∨
      get depth h (insert x depth h' t) = x :: get depth h t
  | 0, _, _, .nil | 0, _, _, .bucket _ | 0, _, _, .node .. => .inr rfl
  | depth + 1, h, h', t => by
      cases t <;> by_cases hb : h % 2 = 0 <;> by_cases hb' : h' % 2 = 0 <;>
        simp only [insert, get, hb, hb', ↓reduceIte] <;>
        first
          | exact .inl rfl
          | exact .inl trivial
          | exact .inl (get_nil ..)
          | exact get_insert x depth _ _ _
          | (have := get_insert x depth (h / 2) (h' / 2) .nil; rwa [get_nil] at this)

/-- Both tables have 2 to the power 14 buckets, so a bucket stays short up to some ten thousands of entries.
    A tree of a few entries has only the way to each. -/
def depth : Nat := 14

/-- The tree of all entries of a list, each at the hash of its key. -/
def ofList {κ : Type} (key : α → κ) (hash : κ → Nat) : List α → Trie α
  | [] => .nil
  | x :: xs => (ofList key hash xs).insert x depth (hash (key x))

/-- **The bucket of a key has all entries with that key**, in the order of the list. -/
theorem filter_get_ofList {κ : Type} (key : α → κ) (hash : κ → Nat) (k : κ) (p : α → Bool)
    (hp : ∀ x, p x = true → key x = k) : ∀ xs : List α,
    ((ofList key hash xs).get depth (hash k)).filter p = xs.filter p
  | [] => by simp [ofList]
  | x :: xs => by
      have ih := filter_get_ofList key hash k p hp xs
      cases hx : p x with
      | true =>
          rw [ofList, hp x hx, get_insert_self, List.filter_cons_of_pos hx, List.filter_cons_of_pos hx, ih]
      | false =>
          have hx' : ¬ p x = true := by simp [hx]
          rw [List.filter_cons_of_neg hx']
          cases get_insert x depth (hash k) (hash (key x)) (ofList key hash xs) with
          | inl h => rw [ofList, h, ih]
          | inr h => rw [ofList, h, List.filter_cons_of_neg hx', ih]

end Trie

/-- A hash of a name. No proof needs to know anything about it. It uses only arithmetic that Lean's kernel
    also computes, so that `decide` can still run the checker on a small example. -/
def hashName (x : Name) : Nat :=
  x.foldl (fun h c => (h * 31 + c.toNat) % 65536) 7

/-- The entries of `syms` by their names, and those of `ledger` by their numbers. -/
structure RawTables where
  names : Trie SymEntry
  assumptions : Trie (DeclId × List DeclId)

/-- The tables of two lists, read from the lists. -/
def rawTablesOf (syms : List SymEntry) (ledger : List (DeclId × List DeclId)) : RawTables where
  names := .ofList SymEntry.name hashName syms
  assumptions := .ofList Prod.fst id ledger

/-- The tables of two lists, however they were made. There is only one value of this type. -/
def Tables (syms : List SymEntry) (ledger : List (DeclId × List DeclId)) : Type :=
  { t : RawTables // t = rawTablesOf syms ledger }

instance (syms : List SymEntry) (ledger : List (DeclId × List DeclId)) :
    Subsingleton (Tables syms ledger) :=
  ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

/-- The tables with one more entry in each list, which copies one path in each tree. -/
def Tables.push {syms : List SymEntry} {ledger : List (DeclId × List DeclId)} (t : Tables syms ledger)
    (e : SymEntry) (l : DeclId × List DeclId) : Tables (e :: syms) (l :: ledger) :=
  ⟨⟨t.1.names.insert e Trie.depth (hashName e.name), t.1.assumptions.insert l Trie.depth l.1⟩, by
    rw [t.2]; rfl⟩

/-- The tables with one more symbol. -/
def Tables.pushName {syms : List SymEntry} {ledger : List (DeclId × List DeclId)}
    (t : Tables syms ledger) (e : SymEntry) : Tables (e :: syms) ledger :=
  ⟨⟨t.1.names.insert e Trie.depth (hashName e.name), t.1.assumptions⟩, by rw [t.2]; rfl⟩

/-- The entries whose name can be `x`. -/
def Tables.named {syms : List SymEntry} {ledger : List (DeclId × List DeclId)} (t : Tables syms ledger)
    (x : Name) : List SymEntry :=
  t.1.names.get Trie.depth (hashName x)

theorem Tables.filter_named {syms : List SymEntry} {ledger : List (DeclId × List DeclId)}
    (t : Tables syms ledger) (x : Name) (p : SymEntry → Bool) (hp : ∀ e, p e = true → e.name = x) :
    (t.named x).filter p = syms.filter p := by
  unfold named
  rw [t.2]
  exact Trie.filter_get_ofList _ _ x p hp syms

theorem Tables.hasDecl_named {syms : List SymEntry} {ledger : List (DeclId × List DeclId)}
    (t : Tables syms ledger) (mod : ModName) (x : Name) :
    hasDecl (t.named x) mod x = hasDecl syms mod x := by
  have h : ∀ l, hasDecl l mod x = !(l.filter fun e => modNameEq e.mod mod && nameEq e.name x).isEmpty := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih => rw [hasDecl]; split <;> simp_all
  rw [h, h, t.filter_named x _ fun e he => nameEq_true_iff.mp (Bool.and_eq_true_iff.mp he).2]

end Feijoa.Frontend

import Feijoa.Frontend.AST
import Feijoa.Frontend.Surface.ElabIR.Types
import Std.Data.HashMap.Raw

/-!
# The Format of Object Files (`Feijoa.Frontend.ObjectFile.Format`)

What core files (`ObjectFile/Core.lean`), interface files (`ObjectFile/Interface.lean`), and checked
interfaces and check records (`ObjectFile/Checked.lean`) have in common. `docs/design/object-files.md` explains the design.

A file is a header, a payload and a checksum. The payload is a table of nodes followed by a body.
Each distinct term is one node: a tag byte, then numbers, which are literals or the positions of
earlier nodes. So a term that occurs often is stored once, and reading it back gives one shared
object. All numbers in the payload are variable-length: seven bits to a byte, least significant
first, with the high bit set on every byte but the last (LEB128).

Bytes 0 to 3 are `fjob`, byte 4 is `formatVersion`, byte 5 is the kind of file, and bytes 6 to 9
are the length of the payload. The last four bytes are the CRC-32 of everything before them. Both
fixed-size numbers are little-endian.

A reader refuses a file whose checksum is wrong, or whose payload does not describe a term. It does
not test that a writer would have chosen the same bytes, for example the shortest form of a number.
The checksum is there to notice damage. Forged files are out of scope (ADR-23).

The theorems that a file reads back mention this code, so it may not use `Classical.choice`. That is
why it compares fixed-size numbers as `Nat`s and uses a `HashMap.Raw`.
-/

namespace Feijoa.Frontend.ObjectFile

open Feijoa.Frontend
open Feijoa.Frontend.Surface

/-- The version of the format. Increase it with every change to what a file holds or to a tag. The
    tags follow the constructors of `CoreExpr`, `ETm`, `Tm` and the types inside them. -/
def formatVersion : UInt8 := 2

/-- The kinds of object file. -/
inductive Kind where
  | core
  | interface
  | checked
  | record
  deriving DecidableEq, Repr

def Kind.code : Kind → UInt8
  | .core => 0
  | .interface => 1
  | .checked => 2
  | .record => 3

def Kind.describe : Kind → String
  | .core => "a core file"
  | .interface => "an interface file"
  | .checked => "a checked interface"
  | .record => "a check record"

/-- Why a file was refused. -/
inductive ReadErr where
  | notObjectFile
  | otherVersion (found : UInt8)
  | wrongKind (expected : Kind)
  | damaged
  deriving DecidableEq, Repr

def ReadErr.describe : ReadErr → String
  | .notObjectFile => "it is not an object file"
  | .otherVersion v => s!"it has format version {v}, and this feijoa reads version {formatVersion}"
  | .wrongKind k => s!"it is not {k.describe}"
  | .damaged => "it is damaged"

/-! ## The checksum -/

/-- The remainders of CRC-32 for each byte (polynomial `0xEDB88320`, as in zlib and PNG). -/
def crcTable : Vector UInt32 256 := Vector.ofFn fun i =>
  let shift (c : UInt32) : UInt32 := if (c &&& 1).toNat = 1 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1
  Nat.repeat shift 8 (UInt32.ofNat i.val)

def crc32 (b : ByteArray) : UInt32 :=
  let step (c : UInt32) (x : UInt8) : UInt32 :=
    crcTable[(c.toUInt8 ^^^ x).toNat]'(UInt8.toNat_lt _) ^^^ (c >>> 8)
  ~~~ b.foldl step 0xFFFFFFFF

def putUInt32 (b : ByteArray) (n : UInt32) : ByteArray :=
  (((b.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8

def getUInt32 (b : ByteArray) (at_ : Nat) : Option UInt32 :=
  if h : at_ + 4 ≤ b.size then
    some (b[at_].toUInt32 ||| (b[at_ + 1].toUInt32 <<< 8) ||| (b[at_ + 2].toUInt32 <<< 16) |||
      (b[at_ + 3].toUInt32 <<< 24))
  else none

/-! ## Header and checksum -/

def magic : ByteArray := ⟨#[0x66, 0x6a, 0x6f, 0x62]⟩

/-- The file with this payload, or `none` if its length does not fit the header. -/
def wrap (kind : Kind) (payload : ByteArray) : Option ByteArray :=
  if payload.size < 2 ^ 32 then
    let b := putUInt32 ((magic.push formatVersion).push kind.code) payload.size.toUInt32 ++ payload
    some (putUInt32 b (crc32 b))
  else none

/-- The payload of a file. -/
def unwrap (kind : Kind) (b : ByteArray) : Except ReadErr ByteArray :=
  if b.extract 0 4 != magic then .error .notObjectFile
  else match b[4]?, b[5]? with
    | some version, some code =>
        if version.toNat ≠ formatVersion.toNat then .error (.otherVersion version)
        else if code.toNat ≠ kind.code.toNat then .error (.wrongKind kind)
        else match getUInt32 b 6 with
          | none => .error .damaged
          | some size =>
              let stop := 10 + size.toNat
              if b.size = stop + 4 ∧
                  (getUInt32 b stop).map (·.toNat) = some (crc32 (b.extract 0 stop)).toNat then
                .ok (b.extract 10 stop)
              else .error .damaged
    | _, _ => .error .damaged

/-! ## Writing -/

/-- `putNat` with a bound on the number of bytes. -/
def putNatAux : Nat → ByteArray → Nat → ByteArray
  | 0, b, _ => b
  | k + 1, b, n =>
      if n < 128 then b.push n.toUInt8 else putNatAux k (b.push (n % 128 + 128).toUInt8) (n / 128)

/-- Append a variable-length number. -/
def putNat (b : ByteArray) (n : Nat) : ByteArray :=
  putNatAux (n.log2 / 7 + 1) b n

structure Encoder where
  /-- The position of each node written so far, by its bytes. The empty table is written out, because
      `∅` brings in `Classical.choice`. -/
  positions : Std.HashMap.Raw ByteArray Nat := ⟨⟨0, .replicate 8 .nil⟩⟩
  nodes : ByteArray := .empty
  body : ByteArray := .empty

/-- A writer fails on a term that no file may hold: one with an unsolved hole. -/
abbrev Put := StateT Encoder Option

/-- The position of the node with this tag and these numbers. It is added if it is new. -/
def node (tag : UInt8) (fields : List Nat) : Put Nat := fun e =>
  let bytes := fields.foldl putNat (ByteArray.empty.push tag)
  match e.positions[bytes]? with
  | some i => some (i, e)
  | none =>
      let i := e.positions.size
      some (i, { e with positions := e.positions.insert bytes i, nodes := e.nodes ++ bytes })

/-- Append a number to the body. -/
def emit (n : Nat) : Put Unit :=
  modify fun e => { e with body := putNat e.body n }

/-- Append bytes to the body, as they are. -/
def emitBytes (bytes : ByteArray) : Put Unit := do
  emit bytes.size
  modify fun e => { e with body := e.body ++ bytes }

/-- Append a list to the body. -/
def emitList {α : Type} (xs : List α) (f : α → Put Unit) : Put Unit := do
  emit xs.length
  xs.forM f

def putList {α : Type} (tag : UInt8) (put : α → Put Nat) (xs : List α) : Put Nat := do
  node tag (xs.length :: (← xs.mapM put))

def putName (x : Name) : Put Nat := node 0 (x.length :: x.map Char.toNat)

def putModName (m : ModName) : Put Nat := putList 1 putName m

/-- The file that `write` describes. -/
def encode (kind : Kind) (write : Put Unit) : Option ByteArray := do
  let (_, e) ← write {}
  wrap kind (putNat .empty e.positions.size ++ e.nodes ++ e.body)

/-! ## Reading -/

/-- What a node stands for. -/
inductive Value where
  | name (x : Name)
  | modName (m : ModName)
  | lvl (l : SLvl)
  | lvls (ls : List SLvl)
  | dim (r : SDim)
  | cof (φ : SCof)
  | expr (e : CoreExpr)
  | elvl (l : ELvl)
  | elvls (ls : List ELvl)
  | edim (r : EDim)
  | ecof (φ : ECof)
  | leaf (k : ELeaf)
  | tm (t : ETm)
  | klvl (l : Syntax.Lvl)
  | klvls (ls : List Syntax.Lvl)
  | kdim (d : Nat) (r : Syntax.Dim d)
  | kcof (d : Nat) (φ : Syntax.Cof d)
  | kty (d n : Nat) (A : Syntax.Ty d n)
  | ktm (d n : Nat) (t : Syntax.Tm d n)

structure Input where
  bytes : ByteArray
  /-- The nodes read so far. -/
  values : Array Value

/-- A reader, from a position in the input to a result and the next position. -/
abbrev Get := ReaderT Input (StateT Nat Option)

/-- `getNat` with a bound on the number of bytes. -/
def getNatAux (b : ByteArray) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | k + 1, pos, scale, acc =>
      if h : pos < b.size then
        let x := b[pos].toNat
        if x < 128 then some (acc + x * scale, pos + 1)
        else getNatAux b k (pos + 1) (scale * 128) (acc + (x - 128) * scale)
      else none

/-- Read a variable-length number. -/
@[inline] def getNat : Get Nat := fun i pos =>
  if h : pos < i.bytes.size then
    let x := i.bytes[pos].toNat
    if x < 128 then some (x, pos + 1) else getNatAux i.bytes (i.bytes.size - pos) pos 1 0
  else none

/-- Read a node's tag. -/
@[inline] def getTag : Get Nat := fun i pos =>
  if h : pos < i.bytes.size then some (i.bytes[pos].toNat, pos + 1) else none

/-- Read a number and give the earlier node at that position. -/
@[inline] def getValue : Get Value := do
  let n ← getNat
  let some v := (← read).values[n]? | failure
  return v

/-- What `emitBytes` wrote. -/
def getBytes : Get ByteArray := do
  let n ← getNat
  fun i pos => if pos + n ≤ i.bytes.size then some (i.bytes.extract pos (pos + n), pos + n) else none

def getListAux {α : Type} (get : Get α) : Nat → List α → Get (List α)
  | 0, acc => return acc.reverse
  | k + 1, acc => do getListAux get k ((← get) :: acc)

/-- Read a length and that many elements. -/
def getList {α : Type} (get : Get α) : Get (List α) := do
  let n ← getNat
  -- Each element takes at least a byte, so a damaged length cannot make this run long.
  if n > (← read).bytes.size then failure
  getListAux get n []

/-- What `emitList` wrote for the `toList` of an option. -/
def getOption {α : Type} (get : Get α) : Get (Option α) := do
  match ← getList get with
  | [] => return none
  | [x] => return some x
  | _ => failure

def getName : Get Name := do
  let .name x ← getValue | failure
  return x

def getModName : Get ModName := do
  let .modName m ← getValue | failure
  return m

def getNodesAux (getNode : Nat → Get Value) (b : ByteArray) :
    Nat → Array Value → Nat → Option (Array Value × Nat)
  | 0, values, pos => some (values, pos)
  | k + 1, values, pos => do
      let (v, pos) ← (do getNode (← getTag) : Get Value) ⟨b, values⟩ pos
      getNodesAux getNode b k (values.push v) pos

/-- Read a file: its table with `getNode`, which is given each node's tag, then its body. Every
    byte has to be used. -/
def decode {α : Type} (kind : Kind) (getNode : Nat → Get Value) (getBody : Get α) (b : ByteArray) :
    Except ReadErr α := do
  let payload ← unwrap kind b
  let result : Option α := do
    let (n, pos) ← getNat ⟨payload, #[]⟩ 0
    if n > payload.size then none
    let (values, pos) ← getNodesAux getNode payload n #[] pos
    let (x, pos) ← getBody ⟨payload, values⟩ pos
    if pos == payload.size then some x else none
  match result with
  | some x => .ok x
  | none => .error .damaged

/-- `b`, if reading it gives `x` back. -/
def readsBack {α : Type} [DecidableEq α] (read : ByteArray → Except ReadErr α) (x : α)
    (b : ByteArray) : Option ByteArray :=
  match read b with
  | .ok y => if y = x then some b else none
  | .error _ => none

theorem readsBack_ok {α : Type} [DecidableEq α] {read : ByteArray → Except ReadErr α} {x : α}
    {b b' : ByteArray} (h : readsBack read x b = some b') : read b' = .ok x := by
  unfold readsBack at h
  split at h
  · rename_i y hy
    split at h
    · rename_i hyx
      cases h
      rw [hy, hyx]
    · cases h
  · cases h

end Feijoa.Frontend.ObjectFile

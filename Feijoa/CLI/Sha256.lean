/-!
# SHA-256 (`Feijoa.CLI.Sha256`)

A pure, total implementation of SHA-256 (FIPS 180-4, §6.2) over `ByteArray`, for the
content-addressed `.fjc` module cache (`Feijoa.CLI.Cache`, issue #57). Lean `4.36.0` ships no
SHA-256 in its core library or in Lake, and mainline code may not bind a C implementation
(Gate `[5/7]` bans the `extern` attribute), so it is written here.

The digest is used only to name and check cache artifacts. The cache stays outside the soundness
trusted base (ADR-16): a wrong digest can only cause a cache miss or a rejected hint, never an
accepted declaration that the verified validator and kernel did not check.

Tests: `FeijoaTests/Sha256.lean` checks the FIPS 180-4 example vectors and digests of 132 inputs
computed independently with Python's `hashlib`; `tests/extraction.sh` compares the compiled
binary's source digests with `hashlib` on real files.
-/

namespace Feijoa.CLI

/-- The 64 round constants `K₀ … K₆₃` (FIPS 180-4, §4.2.2). -/
private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value `H⁽⁰⁾` (FIPS 180-4, §5.3.3). -/
private def sha256H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Read the big-endian 32-bit word at byte offset `off` of `b`. -/
@[inline] private def wordAt (b : ByteArray) (off : Nat) : UInt32 :=
  ((b.get! off).toUInt32 <<< 24) ||| ((b.get! (off + 1)).toUInt32 <<< 16) |||
    ((b.get! (off + 2)).toUInt32 <<< 8) ||| (b.get! (off + 3)).toUInt32

/-- Process the 64-byte block of `b` at byte offset `off` (FIPS 180-4, §6.2.2). -/
private def compress (h : Array UInt32) (b : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    w := w.push (wordAt b (off + 4 * i))
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!
  let mut bb := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for i in [0:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& bb) ^^^ (a &&& c) ^^^ (bb &&& c)
    let t2 := s0 + maj
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := bb
    bb := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + bb, h[2]! + c, h[3]! + d,
           h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

/-- Pad a message to a multiple of 64 bytes: a `1` bit, zeros, and the 64-bit big-endian bit
    length (FIPS 180-4, §5.1.1). -/
private def pad (msg : ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let zeros := (55 + 64 - len % 64) % 64
  let mut out := msg.push 0x80
  for _ in [0:zeros] do
    out := out.push 0
  let bits := len * 8
  for i in [0:8] do
    out := out.push (UInt8.ofNat ((bits >>> (8 * (7 - i))) % 256))
  return out

/-- The SHA-256 digest of `msg`, as 32 bytes. -/
def sha256 (msg : ByteArray) : ByteArray := Id.run do
  let p := pad msg
  let mut h := sha256H0
  for blk in [0:p.size / 64] do
    h := compress h p (64 * blk)
  let mut out := ByteArray.emptyWithCapacity 32
  for x in h do
    out := out.push (x >>> 24).toUInt8
    out := out.push (x >>> 16).toUInt8
    out := out.push (x >>> 8).toUInt8
    out := out.push x.toUInt8
  return out

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

/-- Lowercase hexadecimal rendering of a byte string. -/
def bytesToHex (b : ByteArray) : String :=
  b.foldl (fun s x => (s.push (hexDigit (x >>> 4))).push (hexDigit (x &&& 0xF))) ""

/-- The SHA-256 digest of `msg` as 64 lowercase hexadecimal characters. -/
def sha256Hex (msg : ByteArray) : String :=
  bytesToHex (sha256 msg)

/-- The SHA-256 digest of the UTF-8 encoding of `s`. For a source file read as `String` (the
    checker rejects input that is not valid UTF-8) this is the digest of the file's bytes. -/
def sha256HexOfString (s : String) : String :=
  sha256Hex s.toUTF8

end Feijoa.CLI

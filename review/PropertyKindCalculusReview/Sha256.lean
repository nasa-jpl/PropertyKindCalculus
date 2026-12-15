/-
# SHA-256

The digest of a review fingerprint (`Review.Item`): SHA-256 (FIPS 180-4) of a byte string, in
lowercase hexadecimal. Plain Lean over `UInt32`, so a client computes a fingerprint with nothing
but this library; the test vectors are in `PropertyKindCalculusReviewTests`.
-/

module

@[expose] public section Blanket

namespace PropertyKindCalculus.Review.Sha256

/-- The round constants: the fractional parts of the cube roots of the first 64 primes. -/
def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value: the fractional parts of the square roots of the first 8 primes. -/
def initial : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message with its padding: a `1` bit, zeros, and the bit length in 64 bits. -/
def pad (msg : ByteArray) : ByteArray := Id.run do
  let bits : UInt64 := msg.size.toUInt64 * 8
  let mut out := msg.push 0x80
  while out.size % 64 != 56 do out := out.push 0
  for i in [0:8] do
    out := out.push (bits >>> (56 - 8 * i).toUInt64).toUInt8
  return out

/-- The big-endian 32-bit word at byte `i`. -/
def word (b : ByteArray) (i : Nat) : UInt32 :=
  (b[i]!.toUInt32 <<< 24) ||| (b[i + 1]!.toUInt32 <<< 16) ||| (b[i + 2]!.toUInt32 <<< 8) ||| b[i + 3]!.toUInt32

/-- Fold the 64-byte block at `offset` into the hash value `h`. -/
def compress (h : Array UInt32) (b : ByteArray) (offset : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for i in [0:16] do w := w.push (word b (offset + 4 * i))
  for i in [16:64] do
    let s0 := rotr w[i - 15]! 7 ^^^ rotr w[i - 15]! 18 ^^^ (w[i - 15]! >>> 3)
    let s1 := rotr w[i - 2]! 17 ^^^ rotr w[i - 2]! 19 ^^^ (w[i - 2]! >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut (a, b', c, d, e, f, g, hh) := (h[0]!, h[1]!, h[2]!, h[3]!, h[4]!, h[5]!, h[6]!, h[7]!)
  for i in [0:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ (~~~e &&& g)
    let t1 := hh + s1 + ch + k[i]! + w[i]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b') ^^^ (a &&& c) ^^^ (b' &&& c)
    let t2 := s0 + maj
    (a, b', c, d, e, f, g, hh) := (t1 + t2, a, b', c, d + t1, e, f, g)
  return #[h[0]! + a, h[1]! + b', h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

def hexDigit (n : UInt32) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n.toNat) else Char.ofNat ('a'.toNat + n.toNat - 10)

/-- A 32-bit word as 8 lowercase hexadecimal digits. -/
def hexWord (x : UInt32) : String :=
  String.ofList ((List.range 8).map fun i => hexDigit ((x >>> (28 - 4 * i).toUInt32) &&& 0xf))

/-- The SHA-256 digest of `msg`, as 64 lowercase hexadecimal digits. -/
def ofBytes (msg : ByteArray) : String := Id.run do
  let padded := pad msg
  let mut h := initial
  for block in [0:padded.size / 64] do h := compress h padded (64 * block)
  return String.join (h.toList.map hexWord)

/-- The SHA-256 digest of the UTF-8 encoding of `s`. -/
def ofString (s : String) : String := ofBytes s.toUTF8

end PropertyKindCalculus.Review.Sha256

end Blanket

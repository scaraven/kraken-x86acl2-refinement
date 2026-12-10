import KrakenRefinement.Manual.Sdm

/-!
Stage U2, comparison (d): FIPS 180-4 SHA-256 known answers computed with the hand-written SDM
semantics only. Every step on the state and the message schedule is one of the manual
operations `pshufb128`, `palignr128`, `pblendw128`, `sha256rnds2`, `sha256msg1`, `sha256msg2`
(`KrakenRefinement/Manual/Sdm.lean`), plus `paddd` (dword-wise addition, the one operation the
model itself implements). This is the sequence of `sha_hw.c`, which runs it on the CPU:
* the state is held as ABEF and CDGH (`SHA256RNDS2` operand layout); it is converted from and to
  the memory order H0..H7 with `pshufb` (dword reversal), `palignr x, x, 8` and `pblendw`;
* a block is four loads, each byte-swapped to big-endian dwords by `pshufb`;
* four rounds are `paddd` of the message dwords and K, `sha256rnds2`, `palignr m, m, 8` (the high
  two dwords to the low two; the usual code uses `pshufd 0x0e`), `sha256rnds2`;
* the schedule is `sha256msg1`, `palignr` by 4, `paddd`, `sha256msg2`.
The known answers are the FIPS 180-4 / NIST CSRC examples ("abc", the 448-bit message, one
million 'a') and the empty message; `#guard` fails the file on any wrong digest. Run from the
repository root: `timeout 1800 lake env lean test/u2/sha/ShaKat.lean` (about 10 s; silent when
every digest is right). The CPU run: `gcc -O1 -msha -msse4.1 -o W/sha_hw test/u2/sha/sha_hw.c &&
W/sha_hw` (output in `sha_hw.out`).
-/

open KrakenRefinement.Manual

def K : Array (BitVec 32) := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def H0 : Array (BitVec 32) := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f,
  0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Four dwords, dword 0 first. -/
def dw4 (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

/-- `paddd`: dword-wise addition modulo 2^32. -/
def paddd (x y : BitVec 128) : BitVec 128 :=
  dw4 (x.extractLsb' 0 32 + y.extractLsb' 0 32) (x.extractLsb' 32 32 + y.extractLsb' 32 32)
    (x.extractLsb' 64 32 + y.extractLsb' 64 32) (x.extractLsb' 96 32 + y.extractLsb' 96 32)

/-- A 16-byte load (byte 0 lowest). -/
def load (bs : ByteArray) (o : Nat) : BitVec 128 :=
  BitVec.ofNat 128 ((List.range 16).foldr (fun j acc => acc * 256 + (bs.get! (o + j)).toNat) 0)

/-- `pshufb` controls: big-endian dwords; dword order reversed. -/
def BSWAP : BitVec 128 := 0x0c0d0e0f08090a0b0405060700010203
def REV : BitVec 128 := 0x03020100070605040b0a09080f0e0d0c

def kv (i : Nat) : BitVec 128 := dw4 K[4*i]! K[4*i+1]! K[4*i+2]! K[4*i+3]!

/-- One 64-byte block at offset `o`, on (ABEF, CDGH). -/
def block (bs : ByteArray) (o : Nat) (st : BitVec 128 × BitVec 128) : BitVec 128 × BitVec 128 :=
  Id.run do
  let (abef0, cdgh0) := st
  let mut abef := abef0
  let mut cdgh := cdgh0
  let mut m : Array (BitVec 128) := (List.range 4).toArray.map fun k =>
    pshufb128 (load bs (o + 16 * k)) BSWAP
  for i in List.range 16 do
    if i ≥ 4 then
      -- W[4i..4i+3] from the last four groups
      let x := sha256msg1 m[0]! m[1]!
      let x := paddd x (palignr128 m[3]! m[2]! 4)
      m := #[m[1]!, m[2]!, m[3]!, sha256msg2 x m[3]!]
    let w := m[if i ≥ 4 then 3 else i]!
    let msg := paddd w (kv i)
    cdgh := sha256rnds2 cdgh abef msg
    abef := sha256rnds2 abef cdgh (palignr128 msg msg 8)
  return (paddd abef abef0, paddd cdgh cdgh0)

/-- Memory order H0..H7 (two loads) to (ABEF, CDGH). -/
def toAbef (lo hi : BitVec 128) : BitVec 128 × BitVec 128 :=
  let x := pshufb128 lo REV     -- H3 H2 H1 H0 (dword 0 first)
  let y := pshufb128 hi REV     -- H7 H6 H5 H4
  (pblendw128 x (palignr128 y y 8) 0x0f, pblendw128 y (palignr128 x x 8) 0xf0)

/-- (ABEF, CDGH) back to memory order. -/
def fromAbef (abef cdgh : BitVec 128) : BitVec 128 × BitVec 128 :=
  let x := pblendw128 abef (palignr128 cdgh cdgh 8) 0x0f
  let y := pblendw128 cdgh (palignr128 abef abef 8) 0xf0
  (pshufb128 x REV, pshufb128 y REV)

def pad (msg : ByteArray) : ByteArray := Id.run do
  let n := msg.size
  let mut b := msg.push 0x80
  while b.size % 64 != 56 do b := b.push 0
  for j in List.range 8 do b := b.push (UInt8.ofNat ((8 * n) / 2 ^ (8 * (7 - j)) % 256))
  return b

def hex32 (v : BitVec 32) : String :=
  let s := String.ofList (Nat.toDigits 16 v.toNat)
  String.ofList (List.replicate (8 - s.length) '0') ++ s

def sha256 (msg : ByteArray) : String := Id.run do
  let b := pad msg
  let mut st := toAbef (dw4 H0[0]! H0[1]! H0[2]! H0[3]!) (dw4 H0[4]! H0[5]! H0[6]! H0[7]!)
  for k in List.range (b.size / 64) do st := block b (64 * k) st
  let (lo, hi) := fromAbef st.1 st.2
  return String.join ((List.range 8).map fun j =>
    hex32 ((if j < 4 then lo else hi).extractLsb' (32 * (j % 4)) 32))

#guard sha256 "abc".toUTF8 ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard sha256 ByteArray.empty ==
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

#guard sha256 (ByteArray.mk (Array.replicate 1000000 0x61)) ==
  "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"

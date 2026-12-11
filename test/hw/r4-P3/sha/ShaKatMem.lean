import Lockstep3.Core
import KrakenRefinement.Manual.Step
import KrakenRefinement.Model.Regs
import KrakenRefinement.Encoder.Vex

/-!
Round 4 stage P3: FIPS 180-4 SHA-256 known answers through the memory forms, over `xstepM` and
Kraken.

The sequence of stage U2's `test/u2/sha/ShaKat.lean` (same state layout, schedule and rounds),
except that every `pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1` and `sha256msg2`
is one instruction with its source operand in memory, `op xmm1, [rdi]` (`sha256rnds2` with the
round keys in xmm0), as `Enc.encodeAtX` encodes it at `CODE`. Each such step builds the machine
state (xmm1, xmm0, `rdi = DATA`, the 16 source bytes at the 16-byte aligned `DATA`), runs one
Kraken step and one `xstepM` step (decode, effective address, load and the manual semantics),
and takes xmm1 from `xstepM` if Kraken's xmm1 is the same; otherwise it takes 0, which spoils
the digest. Only `paddd` is computed in Lean. The final `#eval` throws, failing the file, on a
wrong digest.

Known answers: "abc", the 448-bit message (two blocks) and the empty message (the million-'a'
answer of `ShaKat.lean` is left out for time). Run from the repository root, after
`lake build Lockstep3 KrakenRefinement.Manual.Step`:
`timeout 1800 lake env lean test/hw/r4-P3/sha/ShaKatMem.lean` (about 2 s; silent when every digest
is right). Self-tests run on scratch copies: a wrong expected digest fails the file, and so does
`xstep` (the model alone, which fails on these bytes) in place of `xstepM`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement KrakenRefinement.Manual Lockstep3
open Sail Sail.ConcurrencyInterfaceV1 Out

def CODE : Nat := 0x10004000
def DATA : Nat := 0x10000e00

partial def drive : Effects → Except String MachineState
  | .done s => .ok s
  | .require_read_access _ k => drive (k ())
  | .require_write_access _ k => drive (k ())
  | .require_exec_access _ k => drive (k ())
  | _ => .error "Kraken: fault or unsupported effect"

def kraken (i : Instr) (d : MachineData) (len : Nat) : Except String MachineData :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  let p : Std.Rco Int64 := ⟨Int64.ofNat CODE, Int64.ofNat (CODE + len)⟩
  (·.data) <$> drive (i.interp d p (fun d' => Effects.done ⟨d', Int64.ofNat (CODE + len)⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

/-- One memory-form step: `mk` builds the operation from the memory operand `[rdi]`; xmm1 = `x`,
xmm0 = `x0`, the 16 bytes at `DATA` = `y`. The result is xmm1 after `xstepM`, if Kraken agrees
on it, else 0. -/
def viaMem [SailChoice] (c : SailChoice.src.α)
    (mk : AvxRegOrMem .W128 → AvxOperation .W128) (x y : BitVec 128) (x0 : BitVec 128 := 0) :
    BitVec 128 := Id.run do
  let A : AddrExpr := ⟨some (.reg .rdi), none, .int64 0⟩
  let i : Instr := .avx .W64 .W128 (mk (.mem A))
  let h : Enc.HintX := ({ disp := Enc.Choice.auto : Enc.Hint }, { vex3 := false : Enc.VexHint })
  let some bs := Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ (Int64.ofNat CODE) h i
    | return 0
  let z : RegZmms := (({} : RegZmms).set512 .mm1 (x.zeroExtend 512)).set512 .mm0 (x0.zeroExtend 512)
  let r : Reg64s := { rdi := DATA.toUInt64 }
  let d0 : MachineData := { regs := r, zmms := z }
  let d : MachineData := { d0 with dmem := (List.range 16).foldl (fun m j =>
    m.insert (BitVec.ofNat 64 (DATA + j)) (y.extractLsb' (8 * j) 8).toNat.toUInt8) d0.dmem }
  let s : MachineState := ⟨d, Int64.ofNat CODE⟩
  let cl := (List.range bs.length).map fun j => (BitVec.ofNat 64 (CODE + j), bs.getD j 0)
  let L := (List.range 16).map fun j => BitVec.ofNat 64 (DATA + j)
  let σ := buildσ cl L s c
  let .ok d' := kraken i d bs.length | return 0
  let some τ := xstepM σ | return 0
  let some (Z : Vector (BitVec 512) 32) := τ.regs.get? .zmms | return 0
  let v := Z.toList.getD 1 0
  if v != d'.zmms.get512 .mm1 then return 0
  if xrip τ != some (CODE + bs.length) then return 0
  return v.extractLsb' 0 128

def KC : Array (BitVec 32) := #[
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

def dw4 (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

def paddd (x y : BitVec 128) : BitVec 128 :=
  dw4 (x.extractLsb' 0 32 + y.extractLsb' 0 32) (x.extractLsb' 32 32 + y.extractLsb' 32 32)
    (x.extractLsb' 64 32 + y.extractLsb' 64 32) (x.extractLsb' 96 32 + y.extractLsb' 96 32)

def load (bs : ByteArray) (o : Nat) : BitVec 128 :=
  BitVec.ofNat 128 ((List.range 16).foldr (fun j acc => acc * 256 + (bs.get! (o + j)).toNat) 0)

def BSWAP : BitVec 128 := 0x0c0d0e0f08090a0b0405060700010203
def REV : BitVec 128 := 0x03020100070605040b0a09080f0e0d0c

def kv (i : Nat) : BitVec 128 :=
  dw4 (KC.getD (4 * i) 0) (KC.getD (4 * i + 1) 0) (KC.getD (4 * i + 2) 0) (KC.getD (4 * i + 3) 0)

section
variable [SailChoice] (c : SailChoice.src.α)
local notation "X1" => AvxRegOrMem.avx (AvxReg.xmm RegMm.mm1)

/-- `pshufb xmm1, [m]` with xmm1 = `x`, [m] = `y`; likewise for the others. -/
def mPshufb (x y : BitVec 128) := viaMem c (fun m => .pshufb X1 m) x y
def mPalignr (x y : BitVec 128) (i : Int64) := viaMem c (fun m => .palignr X1 m (.int64 i)) x y
def mPblendw (x y : BitVec 128) (i : Int64) := viaMem c (fun m => .pblendw X1 m (.int64 i)) x y
def mRnds2 (x y k : BitVec 128) := viaMem c (fun m => .sha256rnds2 X1 m) x y k
def mMsg1 (x y : BitVec 128) := viaMem c (fun m => .sha256msg1 X1 m) x y
def mMsg2 (x y : BitVec 128) := viaMem c (fun m => .sha256msg2 X1 m) x y

/-- One 64-byte block at offset `o`, on (ABEF, CDGH): `ShaKat.block` with the memory forms (the
byte swap of a data load is `pshufb` with the data in xmm1 and the control `BSWAP` in memory). -/
def block (bs : ByteArray) (o : Nat) (st : BitVec 128 × BitVec 128) : BitVec 128 × BitVec 128 :=
  Id.run do
  let (abef0, cdgh0) := st
  let mut abef := abef0
  let mut cdgh := cdgh0
  let mut m : Array (BitVec 128) := (List.range 4).toArray.map fun k =>
    mPshufb c (load bs (o + 16 * k)) BSWAP
  for i in List.range 16 do
    if i ≥ 4 then
      let x := mMsg1 c m[0]! m[1]!
      let x := paddd x (mPalignr c m[3]! m[2]! 4)
      m := #[m[1]!, m[2]!, m[3]!, mMsg2 c x m[3]!]
    let w := m[if i ≥ 4 then 3 else i]!
    let msg := paddd w (kv i)
    cdgh := mRnds2 c cdgh abef msg
    abef := mRnds2 c abef cdgh (mPalignr c msg msg 8)
  return (paddd abef abef0, paddd cdgh cdgh0)

def toAbef (lo hi : BitVec 128) : BitVec 128 × BitVec 128 :=
  let x := mPshufb c lo REV
  let y := mPshufb c hi REV
  (mPblendw c x (mPalignr c y y 8) 0x0f, mPblendw c y (mPalignr c x x 8) 0xf0)

def fromAbef (abef cdgh : BitVec 128) : BitVec 128 × BitVec 128 :=
  let x := mPblendw c abef (mPalignr c cdgh cdgh 8) 0x0f
  let y := mPblendw c cdgh (mPalignr c abef abef 8) 0xf0
  (mPshufb c x REV, mPshufb c y REV)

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
  let mut st := toAbef c (dw4 H0[0]! H0[1]! H0[2]! H0[3]!) (dw4 H0[4]! H0[5]! H0[6]! H0[7]!)
  for k in List.range (b.size / 64) do st := block c b (64 * k) st
  let (lo, hi) := fromAbef c st.1 st.2
  return String.join ((List.range 8).map fun j =>
    hex32 ((if j < 4 then lo else hi).extractLsb' (32 * (j % 4)) 32))
end

def katMain : IO Bool := runChoice "trivial" (mix 7) fun c => do
  let cases : List (ByteArray × String) :=
    [("abc".toUTF8, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
     ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8,
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
     (ByteArray.empty, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")]
  let mut ok := true
  for (m, want) in cases do
    let got := sha256 c m
    if got != want then
      IO.println s!"WRONG digest: got {got}, want {want}"
      ok := false
  return ok

#eval do
  let ok ← katMain
  if !ok then throw (IO.userError "a SHA-256 known answer through the memory forms is wrong")

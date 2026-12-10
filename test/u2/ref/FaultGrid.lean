import KrakenRefinement.Manual.Exec

/-!
Round 4 stage S: the fault checks of the manual semantics (`faultM`, `Manual/Exec.lean`) on a
grid of control-register values, for comparison with the SDM fault table transcribed in
`faults.py`. For every intercepted operation (one decoded instruction per operation and
encoding), CR0 in {pinned, pinned + TS, pinned + EM, pinned + TS + EM}, CR4 in {pinned,
pinned - OSXSAVE, pinned - OSFXSR, pinned - both} and XCR0 in 0..255 plus 0x2E7, it prints

  op \t enc \t KL \t cr0 \t cr4 \t xcr0 \t fault (0/1)

Run from the repository root: `timeout 1800 lake env lean test/u2/ref/FaultGrid.lean > grid.tsv`.
-/

open KrakenRefinement.Manual

def encName : MEnc → String
  | .legacy => "legacy" | .vex => "vex" | .evex => "evex"

def opName : MOp → String
  | .pshufb => "pshufb" | .palignr => "palignr" | .pblendw => "pblendw"
  | .sha256rnds2 => "sha256rnds2" | .sha256msg1 => "sha256msg1" | .sha256msg2 => "sha256msg2"
  | .vmovToXmm w => if w then "vmovq_to_xmm" else "vmovd_to_xmm"
  | .vmovFromXmm w => if w then "vmovq_from_xmm" else "vmovd_from_xmm"
  | .vmovqXmm => "vmovq_xmm" | .vpsrld => "vpsrld"
  | .vmovdqu32 st => if st then "vmovdqu32_st" else "vmovdqu32"
  | .vmovdqa32 st => if st then "vmovdqa32_st" else "vmovdqa32"
  | .vprord => "vprord" | .vpternlogd => "vpternlogd"

def mk (op : MOp) (enc : MEnc) (KL : Nat) : MDec :=
  { op, enc, KL, reg := 1, rm := 2, vvvv := 3, imm := 5, len := 6 }

def decs : List MDec :=
  [.pshufb, .palignr, .pblendw, .sha256rnds2, .sha256msg1, .sha256msg2].map (mk · .legacy 4) ++
  [mk (.vmovToXmm false) .vex 4, mk (.vmovToXmm true) .vex 4, mk (.vmovFromXmm false) .vex 4,
   mk (.vmovFromXmm true) .vex 4, mk .vmovqXmm .vex 4, mk .vpsrld .vex 4, mk .vpsrld .vex 8] ++
  ([4, 8, 16].flatMap fun KL =>
    [mk (.vmovdqu32 false) .evex KL, mk (.vmovdqu32 true) .evex KL, mk (.vmovdqa32 false) .evex KL,
     mk (.vmovdqa32 true) .evex KL, mk .vprord .evex KL, mk .vpternlogd .evex KL]) ++
  [mk .vpsrld .evex 16]

def main' : IO Unit := do
  let cr0s : List (BitVec 64) := [0x8005_0033, 0x8005_003B, 0x8005_0037, 0x8005_003F]
  let cr4s : List (BitVec 64) := [0x4_0620, 0x620, 0x4_0420, 0x420]
  let xcr0s : List (BitVec 64) := (List.range 256).map (BitVec.ofNat 64) ++ [0x2E7]
  for d in decs do
    for cr0 in cr0s do
      for cr4 in cr4s do
        for x in xcr0s do
          IO.println s!"{opName d.op}\t{encName d.enc}\t{d.KL}\t{cr0.toHex}\t{cr4.toHex}\t\
            {x.toHex}\t{if faultM d cr0 cr4 x then 1 else 0}"

#eval main'

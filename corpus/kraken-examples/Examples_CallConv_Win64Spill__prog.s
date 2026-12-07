# extracted from Kraken/X64/Examples/CallConv/Win64Spill.lean (def prog)
win64_spill:
  subq $24, %rsp
  movaps %xmm0, (%rsp)
  movaps (%rsp), %xmm1
  addq $24, %rsp
  ret

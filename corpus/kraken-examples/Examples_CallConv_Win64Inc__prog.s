# extracted from Kraken/X64/Examples/CallConv/Win64Inc.lean (def prog)
win64_inc:
  movq %rcx, 8(%rsp)
  movq 8(%rsp), %rax
  addq $1, %rax
  ret
win64_caller:

  subq $40, %rsp
  call win64_inc
  addq $40, %rsp
  ret

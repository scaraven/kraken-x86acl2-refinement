# extracted from Kraken/X64/Examples/CallConv/SysVInc.lean (def prog)
sysv_inc:
  movq %rdi, %rax
  addq $1, %rax
  ret
sysv_caller:

  subq $8, %rsp
  call sysv_inc
  addq $8, %rsp
  ret

memcpy:
  movq %rdi, %rax
  movl %esi, %ecx
  orl %eax, %ecx
  movl %edx, %edi
  orl %ecx, %edi
  testb $7, %dil
  je .LBB1_4
  testq %rdx, %rdx
  je .LBB1_7
  xorl %ecx, %ecx
.LBB1_3:
  movzbl (%rsi,%rcx), %edi
  movb %dil, (%rax,%rcx)
  incq %rcx
  cmpq %rcx, %rdx
  jne .LBB1_3
  jmp .LBB1_7
.LBB1_4:
  testq %rdx, %rdx
  je .LBB1_7
  xorl %ecx, %ecx
.LBB1_6:
  movq (%rsi,%rcx), %rdi
  movq %rdi, (%rax,%rcx)
  addq $8, %rcx
  cmpq %rdx, %rcx
  jb .LBB1_6
.LBB1_7:
  retq

memset:
  movq %rdi, %rax
  movl %edx, %ecx
  orl %eax, %ecx
  testb $7, %cl
  je .LBB2_4
  testq %rdx, %rdx
  je .LBB2_7
  xorl %ecx, %ecx
.LBB2_3:
  movb %sil, (%rax,%rcx)
  incq %rcx
  cmpq %rcx, %rdx
  jne .LBB2_3
  jmp .LBB2_7
.LBB2_4:
  testq %rdx, %rdx
  je .LBB2_7
  movzbl %sil, %esi
  movabsq $72340172838076673, %rcx
  imulq %rsi, %rcx
  xorl %esi, %esi
.LBB2_6:
  movq %rcx, (%rax,%rsi)
  addq $8, %rsi
  cmpq %rdx, %rsi
  jb .LBB2_6
.LBB2_7:
  retq

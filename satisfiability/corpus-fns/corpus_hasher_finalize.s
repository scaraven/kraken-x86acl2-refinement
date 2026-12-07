_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize:
  pushq %r15
  pushq %r14
  pushq %r12
  pushq %rbx
  subq $344, %rsp
  movq %rsi, %r15
  movq %rdi, %rbx
  leaq 144(%rsp), %rdi
  movl $200, %edx
  callq *memcpy@GOTPCREL(%rip)
  movq 336(%r15), %r14
  cmpq $137, %r14
  jae .LBB11_3
  cmpq $136, %r14
  je .LBB11_4
  addq $200, %r15
  leaq 8(%rsp), %r12
  movl $136, %edx
  movq %r12, %rdi
  xorl %esi, %esi
  callq *memset@GOTPCREL(%rip)
  movq %r12, %rdi
  movq %r15, %rsi
  movq %r14, %rdx
  callq *memcpy@GOTPCREL(%rip)
  xorb $1, 8(%rsp,%r14)
  xorb $-128, 143(%rsp)
  movq 8(%rsp), %rax
  xorq %rax, 144(%rsp)
  movq 16(%rsp), %rax
  xorq %rax, 152(%rsp)
  movq 24(%rsp), %rax
  xorq %rax, 160(%rsp)
  movq 32(%rsp), %rax
  xorq %rax, 168(%rsp)
  movq 40(%rsp), %rax
  xorq %rax, 176(%rsp)
  movq 48(%rsp), %rax
  xorq %rax, 184(%rsp)
  movq 56(%rsp), %rax
  xorq %rax, 192(%rsp)
  movq 64(%rsp), %rax
  xorq %rax, 200(%rsp)
  movq 72(%rsp), %rax
  xorq %rax, 208(%rsp)
  movq 80(%rsp), %rax
  xorq %rax, 216(%rsp)
  movq 88(%rsp), %rax
  xorq %rax, 224(%rsp)
  movq 96(%rsp), %rax
  xorq %rax, 232(%rsp)
  movq 104(%rsp), %rax
  xorq %rax, 240(%rsp)
  movq 112(%rsp), %rax
  xorq %rax, 248(%rsp)
  movq 120(%rsp), %rax
  xorq %rax, 256(%rsp)
  movq 128(%rsp), %rax
  xorq %rax, 264(%rsp)
  movq 136(%rsp), %rax
  xorq %rax, 272(%rsp)
  leaq 144(%rsp), %rdi
  callq _RNvCsndc0WgnAaH_9keccak2568keccak_f
  movq 168(%rsp), %rax
  movq %rax, 24(%rbx)
  movq 160(%rsp), %rax
  movq %rax, 16(%rbx)
  movq 144(%rsp), %rax
  movq 152(%rsp), %rcx
  movq %rcx, 8(%rbx)
  movq %rax, (%rbx)
  addq $344, %rsp
  popq %rbx
  popq %r12
  popq %r14
  popq %r15
  retq
.LBB11_3:
  movl $136, %edx
  xorl %edi, %edi
  movq %r14, %rsi
  callq _RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB11_4:
  callq _RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt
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
_RNvCsndc0WgnAaH_9keccak2568keccak_f:
  pushq %rbp
  pushq %r15
  pushq %r14
  pushq %r13
  pushq %r12
  pushq %rbx
  subq $112, %rsp
  movq (%rdi), %r13
  movq 8(%rdi), %r10
  movq 40(%rdi), %rdx
  movq 120(%rdi), %rax
  movq 160(%rdi), %rcx
  movq %rdx, -48(%rsp)
  xorq %r13, %rdx
  movq %rax, -56(%rsp)
  movq %rcx, -40(%rsp)
  xorq %rcx, %rax
  xorq %rdx, %rax
  movq 48(%rdi), %rdx
  movq 88(%rdi), %r14
  movq 168(%rdi), %rcx
  movq %rdx, -112(%rsp)
  xorq %r10, %rdx
  movq %r14, -72(%rsp)
  movq %rcx, -24(%rsp)
  xorq %rcx, %r14
  xorq %rdx, %r14
  movq 16(%rdi), %rcx
  movq 56(%rdi), %rdx
  movq 96(%rdi), %rbx
  movq %rdx, -96(%rsp)
  movq %rcx, -64(%rsp)
  xorq %rcx, %rdx
  movq 136(%rdi), %r15
  movq %r15, -120(%rsp)
  xorq %rbx, %r15
  xorq %rdx, %r15
  movq 24(%rdi), %r8
  movq 64(%rdi), %rdx
  movq %rdx, 40(%rsp)
  xorq %r8, %rdx
  movq 104(%rdi), %rcx
  movq 184(%rdi), %rbp
  movq %rbp, -32(%rsp)
  movq %rcx, -88(%rsp)
  xorq %rcx, %rbp
  xorq %rdx, %rbp
  movq 32(%rdi), %rcx
  movq 72(%rdi), %rdx
  movq %rdx, -104(%rsp)
  movq %rcx, 32(%rsp)
  xorq %rcx, %rdx
  movq 112(%rdi), %rcx
  movq 152(%rdi), %rsi
  movq %rcx, -16(%rsp)
  movq %rsi, -128(%rsp)
  xorq %rsi, %rcx
  xorq %rdx, %rcx
  movq 80(%rdi), %rdx
  movq %rdx, -80(%rsp)
  xorq %rdx, %rax
  movq 128(%rdi), %rsi
  movq %rsi, %rdx
  xorq %rsi, %r14
  movq 176(%rdi), %r11
  xorq %r11, %r15
  movq 144(%rdi), %r12
  xorq %r12, %rbp
  movq %rdi, 88(%rsp)
  movq 192(%rdi), %r9
  xorq %r9, %rcx
  movl $8, %edi
  movq %rdi, 48(%rsp)
.LBB9_1:
  movq %r14, %rsi
  rolq %rsi
  xorq %rcx, %rsi
  movq %rsi, %rdi
  movq %rsi, 16(%rsp)
  movq %rbp, %rsi
  rolq %rsi
  rolq %rcx
  xorq %r14, %rsi
  movq %rsi, %r14
  movq %rsi, 96(%rsp)
  movq %r15, %rsi
  rolq %rsi
  xorq %r15, %rcx
  xorq %rax, %rsi
  movq %rsi, 8(%rsp)
  rolq %rax
  xorq %rbp, %rax
  xorq %rdi, %r13
  xorq %r14, %rbx
  movq -112(%rsp), %rbp
  xorq %rsi, %rbp
  rolq $43, %rbx
  rolq $44, %rbp
  xorq %rcx, %r12
  rolq $21, %r12
  xorq %rax, %r9
  movq %rbx, %r14
  notq %r14
  rolq $14, %r9
  andq %r12, %r14
  movq %r13, %r15
  notq %r15
  xorq %rbp, %r14
  movq %r14, 56(%rsp)
  andq %rbp, %r15
  movq %rbp, %rdi
  notq %rdi
  andq %rbx, %rdi
  movq %r9, %rsi
  notq %rsi
  andq %r13, %rsi
  xorq %r12, %rsi
  movq %rsi, -112(%rsp)
  notq %r12
  andq %r9, %r12
  xorq %rbx, %r12
  movq %r12, 80(%rsp)
  xorq %r9, %r15
  movq %r15, (%rsp)
  leaq anon_0(%rip), %r15
  movq 48(%rsp), %rsi
  xorq -8(%rsi,%r15), %rdi
  xorq %r13, %rdi
  movq %rdi, 104(%rsp)
  xorq %rcx, %r8
  movq -80(%rsp), %rdi
  movq 16(%rsp), %r13
  xorq %r13, %rdi
  rolq $28, %r8
  rolq $3, %rdi
  movq 8(%rsp), %r12
  xorq %r12, %rdx
  movq -104(%rsp), %r14
  xorq %rax, %r14
  rolq $45, %rdx
  rolq $20, %r14
  movq 96(%rsp), %r15
  xorq %r15, %r11
  rolq $61, %r11
  movq %r14, %rsi
  notq %rsi
  movq %rdx, %rbx
  notq %rbx
  andq %rdi, %rsi
  movq %rsi, %r9
  andq %r11, %rbx
  xorq %rdi, %rbx
  movq %rbx, 64(%rsp)
  notq %rdi
  movq %r11, %rsi
  notq %rsi
  andq %r8, %rsi
  andq %rdx, %rdi
  xorq %rdx, %rsi
  movq %rsi, 72(%rsp)
  xorq %r8, %r9
  movq %r9, -80(%rsp)
  notq %r8
  xorq %r14, %rdi
  movq %rdi, -104(%rsp)
  andq %r14, %r8
  xorq %r11, %r8
  movq %r8, 24(%rsp)
  movq -96(%rsp), %r11
  xorq %r15, %r11
  rolq $6, %r11
  movq -88(%rsp), %rsi
  xorq %rcx, %rsi
  xorq %r12, %r10
  rolq $25, %rsi
  rolq %r10
  movq -128(%rsp), %r9
  xorq %rax, %r9
  movq -40(%rsp), %r8
  movq %r13, %r14
  xorq %r13, %r8
  rolq $8, %r9
  rolq $18, %r8
  movq %r11, %rdx
  notq %rdx
  andq %rsi, %rdx
  movq %rdx, %rdi
  movq %r9, %rdx
  notq %rdx
  andq %r8, %rdx
  xorq %rsi, %rdx
  movq %rdx, -8(%rsp)
  notq %rsi
  movq %r8, %rbp
  notq %rbp
  andq %r10, %rbp
  xorq %r9, %rbp
  movq %rbp, -88(%rsp)
  andq %r9, %rsi
  movq %rsi, -128(%rsp)
  xorq %r10, %rdi
  movq %rdi, -96(%rsp)
  notq %r10
  andq %r11, %r10
  movq %r10, %r13
  xorq %r8, %r13
  movq %r13, -40(%rsp)
  movq -48(%rsp), %r8
  xorq %r14, %r8
  rolq $36, %r8
  movq -72(%rsp), %rdx
  xorq %r12, %rdx
  movq -120(%rsp), %r10
  xorq %r15, %r10
  rolq $10, %rdx
  rolq $15, %r10
  movq -32(%rsp), %rdi
  xorq %rcx, %rdi
  movq 32(%rsp), %r9
  xorq %rax, %r9
  rolq $56, %rdi
  rolq $27, %r9
  xorq -64(%rsp), %r15
  movq %r8, %rsi
  notq %rsi
  andq %rdx, %rsi
  movq %r10, %r14
  notq %r14
  andq %rdi, %r14
  xorq %rdx, %r14
  movq %r14, -72(%rsp)
  notq %rdx
  andq %r10, %rdx
  movq %rdi, %r12
  notq %r12
  andq %r9, %r12
  xorq %r10, %r12
  xorq %r9, %rsi
  movq %rsi, -32(%rsp)
  xorq %r8, %rdx
  movq %rdx, -48(%rsp)
  notq %r9
  andq %r8, %r9
  xorq %rdi, %r9
  movq %r9, %rdi
  movq %r9, -120(%rsp)
  movq 80(%rsp), %r8
  xorq 64(%rsp), %r8
  movq -8(%rsp), %rbx
  xorq %r14, %rbx
  xorq %r8, %rbx
  movq -112(%rsp), %r9
  xorq 72(%rsp), %r9
  movq %rbp, %r8
  xorq %r12, %r8
  xorq %r9, %r8
  movq -128(%rsp), %r14
  xorq %r11, %r14
  movq %r14, -128(%rsp)
  movq (%rsp), %r9
  xorq 24(%rsp), %r9
  xorq %rdi, %r13
  xorq %r9, %r13
  movq %r13, -64(%rsp)
  xorq 40(%rsp), %rcx
  movq -16(%rsp), %r9
  xorq %rax, %r9
  movq 56(%rsp), %rax
  xorq -104(%rsp), %rax
  movq %r14, %r10
  xorq %rdx, %r10
  xorq %rax, %r10
  movq 16(%rsp), %rbp
  xorq -56(%rsp), %rbp
  movq 8(%rsp), %r11
  xorq -24(%rsp), %r11
  rolq $62, %r15
  rolq $41, %rbp
  rolq $55, %rcx
  rolq $2, %r11
  rolq $39, %r9
  movq %rcx, %rax
  notq %rax
  andq %r9, %rax
  movq %rax, %r14
  movq %rbp, %r13
  notq %r13
  andq %r11, %r13
  xorq %r9, %r13
  notq %r9
  movq %r11, %rax
  notq %rax
  andq %rbp, %r9
  andq %r15, %rax
  xorq %rbp, %rax
  movq %rax, %rbp
  movq %rax, -56(%rsp)
  xorq %r15, %r14
  movq %r14, 8(%rsp)
  xorq %rcx, %r9
  movq %r9, 16(%rsp)
  notq %r15
  andq %rcx, %r15
  xorq %r11, %r15
  movq %r15, %rdi
  movq -80(%rsp), %rax
  xorq -96(%rsp), %rax
  xorq %rsi, %rax
  xorq %r14, %rax
  movq 104(%rsp), %rcx
  xorq %rcx, %rax
  xorq %r13, %rbx
  xorq %rbp, %r8
  movq -64(%rsp), %r11
  xorq %r15, %r11
  xorq %r9, %r10
  movq %r8, %r9
  rolq %r9
  xorq %r10, %r9
  movq %r10, %rdx
  rolq %rdx
  xorq %r11, %rdx
  movq %rbx, %rsi
  rolq %rsi
  xorq %rax, %rsi
  movq %rsi, %r14
  rolq %r11
  rolq %rax
  xorq %rbx, %r11
  xorq %r8, %rax
  xorq %rax, %rdi
  movq 24(%rsp), %rbp
  xorq %rax, %rbp
  xorq %rax, -120(%rsp)
  xorq %rax, (%rsp)
  xorq -40(%rsp), %rax
  movq %rax, -16(%rsp)
  movq -8(%rsp), %rax
  xorq %r9, %rax
  rolq $43, %rax
  xorq %r11, %r12
  movq -104(%rsp), %r15
  xorq %rsi, %r15
  rolq $21, %r12
  rolq $44, %r15
  xorq %rdx, %rcx
  rolq $14, %rdi
  movq %rax, %rsi
  notq %rsi
  andq %r12, %rsi
  xorq %r15, %rsi
  movq %rsi, -8(%rsp)
  movq %rcx, %rsi
  notq %rsi
  andq %r15, %rsi
  notq %r15
  andq %rax, %r15
  movq %rdi, %r8
  notq %r8
  andq %rcx, %r8
  movq %rcx, %r10
  xorq %r12, %r8
  notq %r12
  andq %rdi, %r12
  xorq %rax, %r12
  movq %r12, -64(%rsp)
  xorq %rdi, %rsi
  movq %rsi, 32(%rsp)
  movq 48(%rsp), %rcx
  leaq anon_0(%rip), %rsi
  xorq (%rcx,%rsi), %r15
  xorq %r10, %r15
  movq %r15, 24(%rsp)
  movq -112(%rsp), %r10
  xorq %r11, %r10
  rolq $28, %r10
  movq -96(%rsp), %rsi
  xorq %rdx, %rsi
  movq %rdx, %r15
  rolq $3, %rsi
  movq %r14, %rbx
  movq -48(%rsp), %rax
  xorq %r14, %rax
  rolq $45, %rax
  rolq $20, %rbp
  xorq %r9, %r13
  rolq $61, %r13
  movq %rbp, %rdx
  notq %rdx
  movq %rax, %r14
  notq %r14
  andq %rsi, %rdx
  andq %r13, %r14
  xorq %rsi, %r14
  movq %r14, -96(%rsp)
  notq %rsi
  movq %r13, %r14
  notq %r14
  andq %r10, %r14
  andq %rax, %rsi
  xorq %rax, %r14
  movq %r14, 40(%rsp)
  xorq %r10, %rdx
  movq %rdx, -48(%rsp)
  notq %r10
  xorq %rbp, %rsi
  movq %rsi, -112(%rsp)
  andq %rbp, %r10
  xorq %r13, %r10
  movq %r10, -104(%rsp)
  movq 64(%rsp), %rdi
  xorq %r9, %rdi
  movq -72(%rsp), %rax
  xorq %r9, %rax
  xorq 80(%rsp), %r9
  rolq $6, %rdi
  movq 56(%rsp), %r14
  xorq %rbx, %r14
  movq -88(%rsp), %rdx
  movq %r11, %r10
  xorq %r11, %rdx
  rolq %r14
  rolq $25, %rdx
  movq %rdx, -88(%rsp)
  movq -120(%rsp), %rsi
  rolq $8, %rsi
  movq %rsi, -120(%rsp)
  movq 8(%rsp), %r12
  movq %r15, %rcx
  movq %r15, -24(%rsp)
  xorq %r15, %r12
  rolq $18, %r12
  movq %rdi, %rbp
  notq %rbp
  andq %rdx, %rbp
  xorq %r14, %rbp
  movq %rdx, %r11
  notq %r11
  movq %r12, %rdx
  movq %r12, %r13
  notq %rdx
  andq %rsi, %r11
  andq %r14, %rdx
  movq %rdx, %rsi
  notq %r14
  andq %rdi, %r14
  movq %r14, 56(%rsp)
  xorq %rdi, %r11
  movq %r11, -72(%rsp)
  movq -80(%rsp), %r15
  xorq %rcx, %r15
  rolq $36, %r15
  movq -128(%rsp), %r12
  xorq %rbx, %r12
  movq %rbx, %rcx
  rolq $15, %rax
  rolq $10, %r12
  movq -56(%rsp), %r11
  xorq %r10, %r11
  movq %r10, %r14
  rolq $56, %r11
  movq %r15, %rdi
  movq %r15, %r10
  notq %rdi
  movq %rax, %r15
  notq %r15
  andq %r12, %rdi
  andq %r11, %r15
  xorq %r12, %r15
  movq %r12, %rdx
  movq (%rsp), %rbx
  rolq $27, %rbx
  notq %rdx
  andq %rax, %rdx
  movq %r11, %r12
  notq %r12
  andq %rbx, %r12
  xorq %rax, %r12
  xorq %rbx, %rdi
  movq %rdi, -56(%rsp)
  xorq %r10, %rdx
  movq %rdx, (%rsp)
  notq %rbx
  andq %r10, %rbx
  xorq %r11, %rbx
  movq %rbx, -128(%rsp)
  movq %rcx, %rax
  xorq 16(%rsp), %rax
  movq -120(%rsp), %rbx
  movq %rsi, %rdx
  xorq %rbx, %rdx
  notq %rbx
  movq 56(%rsp), %rdi
  xorq %r13, %rdi
  andq %r13, %rbx
  xorq 72(%rsp), %r14
  movq -24(%rsp), %rcx
  xorq -32(%rsp), %rcx
  rolq $62, %r9
  rolq $41, %rcx
  rolq $55, %r14
  rolq $2, %rax
  movq -16(%rsp), %r10
  rolq $39, %r10
  movq %r14, %r13
  notq %r13
  andq %r10, %r13
  movq %rcx, %r11
  notq %r11
  andq %rax, %r11
  xorq %r10, %r11
  notq %r10
  movq %rax, %rsi
  notq %rsi
  andq %rcx, %r10
  andq %r9, %rsi
  xorq %rcx, %rsi
  xorq %r9, %r13
  xorq %r14, %r10
  notq %r9
  andq %r14, %r9
  xorq %rax, %r9
  xorq -88(%rsp), %rbx
  movq -64(%rsp), %rax
  xorq -96(%rsp), %rax
  xorq %rbx, %rax
  movq %r15, -120(%rsp)
  xorq %r11, %r15
  xorq %rax, %r15
  movq -48(%rsp), %rax
  movq %rbp, -80(%rsp)
  xorq %rbp, %rax
  movq 40(%rsp), %rbp
  movq %rdx, -88(%rsp)
  xorq %rdx, %rbp
  movq -8(%rsp), %r14
  xorq -112(%rsp), %r14
  movq 32(%rsp), %rcx
  movq %rdi, -16(%rsp)
  xorq %rdi, %rcx
  xorq -104(%rsp), %rcx
  movq (%rsp), %rdi
  xorq -72(%rsp), %r14
  xorq -56(%rsp), %rax
  xorq %r12, %rbp
  xorq %r8, %rbp
  movq %rdi, %rdx
  xorq %rdi, %r14
  xorq -128(%rsp), %rcx
  movq %r13, -40(%rsp)
  xorq %r13, %rax
  movq 24(%rsp), %r13
  xorq %r13, %rax
  movq %r10, -24(%rsp)
  xorq %r10, %r14
  movq -8(%rsp), %r10
  movq %rsi, -32(%rsp)
  xorq %rsi, %rbp
  xorq %r9, %rcx
  movq 48(%rsp), %rsi
  addq $16, %rsi
  movq %rsi, 48(%rsp)
  cmpq $200, %rsi
  jne .LBB9_1
  movq 88(%rsp), %rax
  movq %r13, (%rax)
  movq -112(%rsp), %rcx
  movq %rcx, 48(%rax)
  movq %r8, 24(%rax)
  movq -104(%rsp), %rcx
  movq %rcx, 72(%rax)
  movq %r10, 8(%rax)
  movq -96(%rsp), %rcx
  movq %rcx, 56(%rax)
  movq -40(%rsp), %rcx
  movq %rcx, 160(%rax)
  movq 32(%rsp), %rcx
  movq %rcx, 32(%rax)
  movq -48(%rsp), %rcx
  movq %rcx, 40(%rax)
  movq -72(%rsp), %rcx
  movq %rcx, 88(%rax)
  movq -120(%rsp), %rcx
  movq %rcx, 136(%rax)
  movq -32(%rsp), %rcx
  movq %rcx, 184(%rax)
  movq -64(%rsp), %rcx
  movq %rcx, 16(%rax)
  movq 40(%rsp), %rcx
  movq %rcx, 64(%rax)
  movq -16(%rsp), %rcx
  movq %rcx, 112(%rax)
  movq -56(%rsp), %rcx
  movq %rcx, 120(%rax)
  movq -24(%rsp), %rcx
  movq %rcx, 168(%rax)
  movq -80(%rsp), %rcx
  movq %rcx, 80(%rax)
  movq %rbx, 96(%rax)
  movq -88(%rsp), %rcx
  movq %rcx, 104(%rax)
  movq %rdx, 128(%rax)
  movq %r12, 144(%rax)
  movq -128(%rsp), %rcx
  movq %rcx, 152(%rax)
  movq %r11, 176(%rax)
  movq %r9, 192(%rax)
  addq $112, %rsp
  popq %rbx
  popq %r12
  popq %r13
  popq %r14
  popq %r15
  popq %rbp
  retq
_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt:
  .short 2831
_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail:
  .short 2831
anon_0:
  .quad 1
  .quad 32898
  .quad -9223372036854742902
  .quad -9223372034707259392
  .quad 32907
  .quad 2147483649
  .quad -9223372034707259263
  .quad -9223372036854743031
  .quad 138
  .quad 136
  .quad 2147516425
  .quad 2147483658
  .quad 2147516555
  .quad -9223372036854775669
  .quad -9223372036854742903
  .quad -9223372036854743037
  .quad -9223372036854743038
  .quad -9223372036854775680
  .quad 32778
  .quad -9223372034707292150
  .quad -9223372034707259263
  .quad -9223372036854742912
  .quad 2147483649
  .quad -9223372034707259384

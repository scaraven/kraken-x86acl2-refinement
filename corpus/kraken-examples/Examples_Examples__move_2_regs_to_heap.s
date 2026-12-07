# extracted from Kraken/X64/Examples/Examples.lean (def move_2_regs_to_heap)
movq %rax, (%rdi)
    movq %rcx, 8(%rdi)
    movq (%rdi), %r12
    movq 8(%rdi), %r13

# extracted from Kraken/X64/Examples/Examples.lean (def alu_mem_example)
movq $42, %rax
    movq %rax, 136(%rdx)
    movq $100, %rcx
    addq 136(%rdx), %rcx

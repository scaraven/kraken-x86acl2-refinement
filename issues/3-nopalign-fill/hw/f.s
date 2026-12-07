# f(buf): rax = buf; then `.align 16, 0` two bytes before a 16-byte boundary; ret.
# Kraken steps over the directive; the CPU executes its padding `00 00` = add %al,(%rax).
        .text
        .globl  f
        .p2align 4
f:
        movq    %rdi, %rax          # 3 bytes
        .fill   11, 1, 0x90         # 11 one-byte NOPs: offset 14
        .align  16, 0               # 2 bytes: 00 00
        ret
        .section .note.GNU-stack,"",@progbits

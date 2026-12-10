.intel_syntax noprefix
vmovdqu32 xmm17, xmm2
vmovdqu32 ymm3, ymm20
vmovdqu32 zmm25, zmm4
vmovdqa32 xmm5, xmm30
vmovdqa32 ymm22, ymm6
vmovdqa32 zmm7, zmm8
vprord xmm9, xmm2, 5
vprord ymm10, ymm20, 37
vprord zmm26, zmm4, 0
vpternlogd xmm11, xmm2, xmm4, 0x96
vpternlogd ymm27, ymm20, ymm30, 0xE8
vpternlogd zmm12, zmm8, zmm6, 0xCA
vpsrld zmm13, zmm4, 7
ret

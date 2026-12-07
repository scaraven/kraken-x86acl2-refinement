	.text
	.globl _start
_start:
	xorl %edi,%edi
	xorl %esi,%esi
	xorl %edx,%edx
	call xmss_verify
	hlt
	.section .note.GNU-stack,"",@progbits

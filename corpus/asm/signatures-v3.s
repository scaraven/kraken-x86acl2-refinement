	.att_syntax
	.file	"signatures.2a34a834e9d96c0-cgu.0"
	.section	.text._RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind,"ax",@progbits
	.p2align	4
	.type	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind,@function
_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind:
.Lfunc_begin0:
	.cfi_startproc
	#APP

	ud2

	#NO_APP
	ud2
.Lfunc_end0:
	.size	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind, .Lfunc_end0-_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	4
	.type	memcpy,@function
memcpy:
.Lfunc_begin1:
	.cfi_startproc
	movq	%rdi, %rax
	movl	%esi, %ecx
	orl	%eax, %ecx
	movl	%edx, %edi
	orl	%ecx, %edi
	testb	$7, %dil
	je	.LBB1_4
	testq	%rdx, %rdx
	je	.LBB1_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB1_3:
	movzbl	(%rsi,%rcx), %edi
	movb	%dil, (%rax,%rcx)
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB1_3
	jmp	.LBB1_7
.LBB1_4:
	testq	%rdx, %rdx
	je	.LBB1_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB1_6:
	movq	(%rsi,%rcx), %rdi
	movq	%rdi, (%rax,%rcx)
	addq	$8, %rcx
	#APP
	#NO_APP
	cmpq	%rdx, %rcx
	jb	.LBB1_6
.LBB1_7:
	retq
.Lfunc_end1:
	.size	memcpy, .Lfunc_end1-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	4
	.type	memset,@function
memset:
.Lfunc_begin2:
	.cfi_startproc
	movq	%rdi, %rax
	movl	%edx, %ecx
	orl	%eax, %ecx
	testb	$7, %cl
	je	.LBB2_4
	testq	%rdx, %rdx
	je	.LBB2_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB2_3:
	movb	%sil, (%rax,%rcx)
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB2_3
	jmp	.LBB2_7
.LBB2_4:
	testq	%rdx, %rdx
	je	.LBB2_7
	movzbl	%sil, %esi
	movabsq	$72340172838076673, %rcx
	imulq	%rsi, %rcx
	xorl	%esi, %esi
	.p2align	4
.LBB2_6:
	movq	%rcx, (%rax,%rsi)
	addq	$8, %rsi
	#APP
	#NO_APP
	cmpq	%rdx, %rsi
	jb	.LBB2_6
.LBB2_7:
	retq
.Lfunc_end2:
	.size	memset, .Lfunc_end2-memset
	.cfi_endproc

	.section	.rodata.cst32,"aM",@progbits,32
	.p2align	5, 0x0
.LCPI3_0:
	.zero	8
	.zero	8
	.quad	22
	.quad	32
.LCPI3_1:
	.zero	8
	.zero	8
	.quad	24
	.quad	34
.LCPI3_3:
	.quad	0
	.quad	16
	.quad	26
	.quad	36
.LCPI3_6:
	.short	4
	.short	16
	.short	64
	.short	256
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
.LCPI3_8:
	.short	16
	.short	64
	.short	256
	.short	4
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
.LCPI3_13:
	.short	64
	.short	256
	.short	4
	.short	16
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
	.zero	2
.LCPI3_25:
	.zero	32,3
	.section	.rodata.cst8,"aM",@progbits,8
	.p2align	3, 0x0
.LCPI3_2:
	.quad	6
.LCPI3_32:
	.short	4
	.short	16
	.short	64
	.short	256
	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4, 0x0
.LCPI3_4:
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_5:
	.byte	2
	.byte	2
	.byte	2
	.byte	2
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_7:
	.byte	3
	.byte	3
	.byte	3
	.byte	3
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_9:
	.byte	6
	.byte	6
	.byte	6
	.byte	6
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_10:
	.zero	16,15
.LCPI3_11:
	.zero	16,63
.LCPI3_12:
	.zero	16,127
.LCPI3_14:
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_15:
	.short	57568
	.short	57568
	.short	0
	.short	0
	.short	0
	.short	0
	.short	0
	.short	0
.LCPI3_16:
	.short	2
	.short	8
	.short	32
	.short	128
	.zero	2
	.zero	2
	.zero	2
	.zero	2
.LCPI3_17:
	.byte	1
	.byte	3
	.byte	5
	.byte	7
	.byte	9
	.byte	11
	.byte	13
	.byte	15
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_18:
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.byte	0
	.byte	8
.LCPI3_19:
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.byte	0
	.byte	8
	.zero	1
	.zero	1
.LCPI3_20:
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_21:
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_22:
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_23:
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_24:
	.zero	1
	.zero	1
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_33:
	.byte	1
	.byte	3
	.byte	5
	.byte	7
	.byte	9
	.byte	11
	.byte	13
	.byte	15
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
.LCPI3_36:
	.byte	0
	.byte	0
	.byte	0
	.byte	8
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.section	.rodata.cst4,"aM",@progbits,4
	.p2align	2, 0x0
.LCPI3_26:
	.zero	4,1
.LCPI3_27:
	.zero	4,2
.LCPI3_28:
	.zero	4,6
.LCPI3_29:
	.zero	4,15
.LCPI3_30:
	.zero	4,63
.LCPI3_31:
	.zero	4,127
.LCPI3_34:
	.byte	0
	.byte	0
	.byte	0
	.byte	8
.LCPI3_35:
	.byte	0
	.byte	8
	.byte	0
	.byte	0
.LCPI3_37:
	.zero	4,3
	.section	.text.sphincs_verify,"ax",@progbits
	.globl	sphincs_verify
	.p2align	4
	.type	sphincs_verify,@function
sphincs_verify:
.Lfunc_begin3:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$4096, %rsp
	.cfi_adjust_cfa_offset 4096
	movq	$0, (%rsp)
	subq	$856, %rsp
	.cfi_def_cfa_offset 21392
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	vmovups	16(%rdi), %xmm0
	vmovaps	%xmm0, 128(%rsp)
	movq	%rdx, %rbx
	movq	%rsi, 192(%rsp)
	vmovups	(%rdi), %xmm0
	vmovaps	%xmm0, 112(%rsp)
	leaq	336(%rsp), %rax
	movl	$176, %ecx
	leaq	12688(%rsp), %rdx
	.p2align	4
.LBB3_1:
	vmovups	-160(%rbx,%rcx), %xmm0
	vmovups	%xmm0, (%rdx)
	vmovups	-144(%rbx,%rcx), %xmm0
	vmovaps	%xmm0, 320(%rsp)
	vmovups	-128(%rbx,%rcx), %xmm0
	vmovups	%xmm0, (%rax)
	vmovups	-112(%rbx,%rcx), %xmm0
	vmovups	%xmm0, 16(%rax)
	vmovups	-96(%rbx,%rcx), %xmm0
	vmovups	%xmm0, 32(%rax)
	vmovups	-80(%rbx,%rcx), %xmm0
	vmovups	%xmm0, 48(%rax)
	vmovups	-64(%rbx,%rcx), %xmm0
	vmovups	%xmm0, 64(%rax)
	vmovups	-48(%rbx,%rcx), %xmm0
	vmovups	%xmm0, 80(%rax)
	vmovups	-32(%rbx,%rcx), %xmm0
	vmovups	%xmm0, 96(%rax)
	vmovups	-16(%rbx,%rcx), %xmm0
	vmovups	%xmm0, 112(%rax)
	vmovups	(%rbx,%rcx), %xmm0
	vmovups	%xmm0, 128(%rax)
	vmovups	448(%rsp), %ymm0
	vmovups	%ymm0, 12656(%rsp)
	vmovups	352(%rsp), %ymm1
	vmovdqu	384(%rsp), %ymm2
	vmovdqu	416(%rsp), %ymm3
	vmovdqu	%ymm3, 12624(%rsp)
	vmovdqu	%ymm2, 12592(%rsp)
	vmovups	%ymm1, 12560(%rsp)
	vmovups	320(%rsp), %ymm4
	vmovups	%ymm4, 12528(%rsp)
	vmovups	12672(%rsp), %ymm5
	vmovups	%ymm5, 464(%rsp)
	vmovups	%ymm0, 448(%rsp)
	vmovdqu	%ymm3, 416(%rsp)
	vmovdqu	%ymm2, 384(%rsp)
	vmovups	%ymm1, 352(%rsp)
	vmovups	%ymm4, 320(%rsp)
	vmovups	448(%rsp), %ymm0
	vmovups	464(%rsp), %ymm5
	vmovups	%ymm5, 2768(%rsp,%rcx)
	vmovups	%ymm0, 2752(%rsp,%rcx)
	vmovdqu	%ymm3, 2720(%rsp,%rcx)
	vmovdqu	%ymm2, 2688(%rsp,%rcx)
	vmovups	%ymm1, 2656(%rsp,%rcx)
	vmovups	%ymm4, 2624(%rsp,%rcx)
	addq	$176, %rcx
	cmpq	$4400, %rcx
	jne	.LBB3_1
	leaq	1472(%rsp), %rbp
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 1728(%rsp)
	vmovups	%ymm0, 1696(%rsp)
	vmovups	%ymm0, 1664(%rsp)
	vmovups	%ymm0, 1632(%rsp)
	vmovups	%ymm0, 1600(%rsp)
	vmovups	%ymm0, 1568(%rsp)
	vmovups	%ymm0, 1536(%rsp)
	vmovups	%ymm0, 1504(%rsp)
	vmovups	%ymm0, 1472(%rsp)
	movl	4240(%rbx), %eax
	movl	%eax, 80(%rsp)
	xorl	%eax, %eax
	.p2align	4
.LBB3_3:
	vmovups	4244(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12528(%rsp,%rax)
	vmovups	4260(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12544(%rsp,%rax)
	vmovups	4276(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12560(%rsp,%rax)
	vmovups	4292(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12576(%rsp,%rax)
	addq	$64, %rax
	cmpq	$1024, %rax
	jne	.LBB3_3
	leaq	320(%rsp), %r14
	leaq	12528(%rsp), %rsi
	movq	memcpy@GOTPCREL(%rip), %r12
	movl	$1024, %edx
	movq	%r14, %rdi
	vzeroupper
	callq	*%r12
	vmovups	5268(%rbx), %xmm0
	vmovaps	%xmm0, 1344(%rsp)
	vmovups	5284(%rbx), %xmm0
	vmovaps	%xmm0, 1360(%rsp)
	vmovups	5300(%rbx), %xmm0
	vmovaps	%xmm0, 1376(%rsp)
	vmovups	5316(%rbx), %xmm0
	vmovaps	%xmm0, 1392(%rsp)
	vmovups	5332(%rbx), %xmm0
	vmovaps	%xmm0, 1408(%rsp)
	vmovups	5348(%rbx), %xmm0
	vmovaps	%xmm0, 1424(%rsp)
	vmovups	5364(%rbx), %xmm0
	vmovaps	%xmm0, 1440(%rsp)
	vmovups	5380(%rbx), %xmm0
	vmovaps	%xmm0, 1456(%rsp)
	leaq	1760(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	7024(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	11120(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	9072(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	8048(%rsp), %rdi
	movl	$1024, %edx
	movq	%r14, %rsi
	callq	*%r12
	movl	5396(%rbx), %eax
	movl	%eax, (%rsp)
	xorl	%eax, %eax
	.p2align	4
.LBB3_5:
	vmovups	5400(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12528(%rsp,%rax)
	vmovups	5416(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12544(%rsp,%rax)
	vmovups	5432(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12560(%rsp,%rax)
	vmovups	5448(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12576(%rsp,%rax)
	addq	$64, %rax
	cmpq	$1024, %rax
	jne	.LBB3_5
	leaq	320(%rsp), %r14
	leaq	12528(%rsp), %rsi
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	memcpy@GOTPCREL(%rip), %r12
	callq	*%r12
	vmovups	6424(%rbx), %xmm0
	vmovups	%xmm0, (%rbp)
	vmovups	6440(%rbx), %xmm0
	vmovaps	%xmm0, 1488(%rsp)
	vmovups	6456(%rbx), %xmm0
	vmovaps	%xmm0, 1504(%rsp)
	vmovups	6472(%rbx), %xmm0
	vmovaps	%xmm0, 1520(%rsp)
	vmovups	6488(%rbx), %xmm0
	vmovaps	%xmm0, 1536(%rsp)
	vmovups	6504(%rbx), %xmm0
	vmovaps	%xmm0, 1552(%rsp)
	vmovups	6520(%rbx), %xmm0
	vmovaps	%xmm0, 1568(%rsp)
	vmovups	6536(%rbx), %xmm0
	vmovaps	%xmm0, 1584(%rsp)
	leaq	1760(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	7024(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	11120(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	9072(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	10096(%rsp), %rdi
	movl	$1024, %edx
	movq	%r14, %rsi
	callq	*%r12
	movl	6552(%rbx), %ebp
	xorl	%eax, %eax
	.p2align	4
.LBB3_7:
	vmovups	6556(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12528(%rsp,%rax)
	vmovups	6572(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12544(%rsp,%rax)
	vmovups	6588(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12560(%rsp,%rax)
	vmovups	6604(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12576(%rsp,%rax)
	addq	$64, %rax
	cmpq	$1024, %rax
	jne	.LBB3_7
	leaq	320(%rsp), %r14
	leaq	12528(%rsp), %rsi
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	memcpy@GOTPCREL(%rip), %r12
	callq	*%r12
	vmovups	7580(%rbx), %xmm0
	vmovaps	%xmm0, 1600(%rsp)
	vmovups	7596(%rbx), %xmm0
	vmovaps	%xmm0, 1616(%rsp)
	vmovups	7612(%rbx), %xmm0
	vmovaps	%xmm0, 1632(%rsp)
	vmovups	7628(%rbx), %xmm0
	vmovaps	%xmm0, 1648(%rsp)
	vmovups	7644(%rbx), %xmm0
	vmovaps	%xmm0, 1664(%rsp)
	vmovups	7660(%rbx), %xmm0
	vmovaps	%xmm0, 1680(%rsp)
	vmovups	7676(%rbx), %xmm0
	vmovaps	%xmm0, 1696(%rsp)
	vmovups	7692(%rbx), %xmm0
	vmovaps	%xmm0, 1712(%rsp)
	vmovups	7708(%rbx), %xmm0
	vmovaps	%xmm0, 1728(%rsp)
	vmovups	7724(%rbx), %xmm0
	vmovaps	%xmm0, 1744(%rsp)
	leaq	1760(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	7024(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	11120(%rsp), %r13
	movl	$1024, %edx
	movq	%r13, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	9072(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r13, %rsi
	callq	*%r12
	leaq	17168(%rsp), %r14
	vmovups	(%rbx), %xmm0
	vmovups	%xmm0, 17168(%rsp)
	leaq	12528(%rsp), %rdi
	leaq	2800(%rsp), %rsi
	movl	$4224, %edx
	callq	*%r12
	leaq	17184(%rsp), %rdi
	leaq	8048(%rsp), %rsi
	movl	$1024, %edx
	movq	%rdi, 56(%rsp)
	callq	*%r12
	movl	80(%rsp), %eax
	movbel	%eax, 18208(%rsp)
	leaq	18212(%rsp), %rdi
	leaq	10096(%rsp), %rsi
	movl	$1024, %edx
	callq	*%r12
	movl	(%rsp), %eax
	movbel	%eax, 19236(%rsp)
	leaq	19240(%rsp), %rdi
	movl	$1024, %edx
	movq	%r15, %rsi
	callq	*%r12
	movbel	%ebp, 20264(%rsp)
	leaq	16752(%rsp), %rdi
	leaq	1344(%rsp), %rsi
	movl	$416, %edx
	callq	*%r12
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 632(%rsp)
	vmovups	%ymm0, 608(%rsp)
	vmovups	%ymm0, 576(%rsp)
	vmovups	%ymm0, 544(%rsp)
	vmovups	%ymm0, 512(%rsp)
	vmovups	%ymm0, 480(%rsp)
	vmovups	%ymm0, 448(%rsp)
	vmovups	%ymm0, 416(%rsp)
	vmovups	%ymm0, 384(%rsp)
	vmovups	%ymm0, 352(%rsp)
	vmovups	%ymm0, 320(%rsp)
	leaq	320(%rsp), %rbx
	movl	$16, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	112(%rsp), %rsi
	movl	$16, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$16, %edx
	movq	%rbx, %rdi
	leaq	128(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%rbx, %rdi
	movq	192(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2800(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	*%r12
	movl	$0, 7024(%rsp)
	leaq	7024(%rsp), %r13
	movl	$4, %edx
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	9072(%rsp), %r15
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	vmovups	9072(%rsp), %ymm0
	vmovups	%ymm0, 1760(%rsp)
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	vzeroupper
	callq	*%r12
	movl	$16777216, 7024(%rsp)
	movl	$4, %edx
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	vmovups	9072(%rsp), %ymm0
	vmovups	%ymm0, 1792(%rsp)
	xorl	%eax, %eax
	movl	$10, %ecx
	vmovq	%rcx, %xmm0
	vpbroadcastq	.LCPI3_2(%rip), %xmm1
	vmovdqu	%ymm1, 192(%rsp)
	vpbroadcastd	.LCPI3_26(%rip), %xmm5
	vpbroadcastd	.LCPI3_27(%rip), %xmm6
	vpbroadcastd	.LCPI3_28(%rip), %xmm10
	vpbroadcastd	.LCPI3_29(%rip), %xmm11
	vpbroadcastd	.LCPI3_30(%rip), %xmm12
	vpbroadcastd	.LCPI3_31(%rip), %xmm13
	movl	$7, %ecx
	vpbroadcastq	.LCPI3_32(%rip), %ymm4
	.p2align	4
.LBB3_9:
	vmovq	%rax, %xmm1
	vpmuludq	%xmm0, %xmm1, %xmm2
	vpsrlq	$32, %xmm1, %xmm1
	vpmuludq	%xmm0, %xmm1, %xmm1
	vpsllq	$32, %xmm1, %xmm1
	vpaddq	%xmm1, %xmm2, %xmm1
	vpbroadcastq	%xmm1, %ymm2
	vmovq	%xmm1, %r9
	movq	%r9, %r10
	shrq	$3, %r10
	vpaddq	.LCPI3_0+16(%rip), %xmm2, %xmm1
	vmovq	%xmm1, %rdi
	shrq	$3, %rdi
	vpextrq	$1, %xmm1, %r8
	shrq	$3, %r8
	vpaddq	.LCPI3_1+16(%rip), %xmm2, %xmm1
	vmovq	%xmm1, %rdx
	vpextrq	$1, %xmm1, %rsi
	vpblendd	$3, 192(%rsp), %ymm2, %ymm1
	vpaddq	.LCPI3_3(%rip), %ymm1, %ymm9
	vextracti128	$1, %ymm9, %xmm8
	vmovq	%xmm8, %r11
	vpshufb	.LCPI3_14(%rip), %xmm9, %xmm1
	vpinsrb	$2, %r11d, %xmm1, %xmm1
	movq	%r11, %rbx
	vpextrq	$1, %xmm8, %r14
	shrq	$3, %rbx
	vpinsrb	$3, %r14d, %xmm1, %xmm15
	shrq	$3, %r14
	leaq	8(%r9), %r11
	movzwl	1760(%rsp,%r10), %ebp
	vmovd	%ebp, %xmm8
	leaq	23(%r9), %r15
	leaq	33(%r9), %r12
	leal	13(%r9), %ebp
	movl	%r9d, %r13d
	orb	$3, %r13b
	vmovd	%r13d, %xmm1
	vpinsrb	$1, %ebp, %xmm1, %xmm1
	vpinsrb	$2, %r15d, %xmm1, %xmm1
	shrq	$3, %r15
	vpinsrb	$3, %r12d, %xmm1, %xmm1
	shrq	$3, %r12
	vpinsrb	$2, 1760(%rsp,%r15), %xmm8, %xmm2
	vpinsrb	$3, 1760(%rsp,%r12), %xmm2, %xmm2
	vpandn	%xmm10, %xmm1, %xmm1
	vpsrlw	$4, %xmm2, %xmm9
	vpand	%xmm11, %xmm9, %xmm9
	vpsllw	$5, %xmm1, %xmm1
	vpblendvb	%xmm1, %xmm9, %xmm2, %xmm2
	vpsrlw	$2, %xmm2, %xmm9
	vpand	%xmm12, %xmm9, %xmm9
	vpaddb	%xmm1, %xmm1, %xmm1
	vpblendvb	%xmm1, %xmm9, %xmm2, %xmm2
	vpsrlw	$1, %xmm2, %xmm9
	vpand	%xmm13, %xmm9, %xmm9
	vpaddb	%xmm1, %xmm1, %xmm1
	vpblendvb	%xmm1, %xmm9, %xmm2, %xmm9
	vmovd	1760(%rsp,%r10), %xmm1
	leaq	25(%r9), %r15
	leaq	35(%r9), %r12
	leal	15(%r9), %ebp
	movl	%r9d, %r13d
	orb	$5, %r13b
	vmovd	%r13d, %xmm2
	vpinsrb	$1, %ebp, %xmm2, %xmm2
	vpinsrb	$2, %r15d, %xmm2, %xmm2
	vpinsrb	$3, %r12d, %xmm2, %xmm2
	shrq	$3, %r15
	shrq	$3, %r12
	vpinsrb	$2, 1760(%rsp,%r15), %xmm8, %xmm14
	vpinsrb	$3, 1760(%rsp,%r12), %xmm14, %xmm14
	vpandn	%xmm10, %xmm2, %xmm2
	vpsrlw	$4, %xmm14, %xmm7
	vpand	%xmm7, %xmm11, %xmm7
	vpsllw	$5, %xmm2, %xmm2
	vpblendvb	%xmm2, %xmm7, %xmm14, %xmm7
	vpmovzxbw	%xmm1, %ymm1
	vpsrlw	$2, %xmm7, %xmm14
	vpand	%xmm12, %xmm14, %xmm14
	vpaddb	%xmm2, %xmm2, %xmm2
	vpblendvb	%xmm2, %xmm14, %xmm7, %xmm7
	vpsrlw	$1, %xmm7, %xmm14
	vpand	%xmm13, %xmm14, %xmm14
	vpaddb	%xmm2, %xmm2, %xmm3
	vpbroadcastb	1760(%rsp,%r10), %xmm2
	vpblendvb	%xmm3, %xmm14, %xmm7, %xmm14
	vpinsrb	$1, 1762(%rsp,%r10), %xmm2, %xmm3
	vpinsrb	$2, 1760(%rsp,%rbx), %xmm3, %xmm3
	vpinsrb	$3, 1760(%rsp,%r14), %xmm3, %xmm3
	vpmullw	%ymm4, %ymm1, %ymm1
	vpand	%xmm10, %xmm15, %xmm7
	vpsrlw	$4, %xmm3, %xmm15
	vpand	%xmm11, %xmm15, %xmm15
	vpsllw	$5, %xmm7, %xmm7
	vpxor	.LCPI3_15(%rip), %xmm7, %xmm7
	vpblendvb	%xmm7, %xmm15, %xmm3, %xmm3
	vpsrlw	$8, %ymm1, %ymm1
	vpsrlw	$2, %xmm3, %xmm15
	vpand	%xmm12, %xmm15, %xmm15
	vpaddb	%xmm7, %xmm7, %xmm7
	vpblendvb	%xmm7, %xmm15, %xmm3, %xmm3
	vpsrlw	$1, %xmm3, %xmm15
	vpand	%xmm13, %xmm15, %xmm15
	vpaddb	%xmm7, %xmm7, %xmm7
	vpblendvb	%xmm7, %xmm15, %xmm3, %xmm15
	vextracti128	$1, %ymm1, %xmm3
	vpackuswb	%xmm3, %xmm1, %xmm1
	leaq	17(%r9), %r10
	leaq	27(%r9), %rbx
	addq	$37, %r9
	vmovd	%ecx, %xmm3
	vpinsrb	$1, %r10d, %xmm3, %xmm3
	shrq	$3, %r10
	vpinsrb	$2, %ebx, %xmm3, %xmm3
	vpinsrb	$3, %r9d, %xmm3, %xmm3
	shrq	$3, %rbx
	shrq	$3, %r9
	vpinsrb	$1, 1760(%rsp,%r10), %xmm2, %xmm2
	vpinsrb	$2, 1760(%rsp,%rbx), %xmm2, %xmm2
	vpinsrb	$3, 1760(%rsp,%r9), %xmm2, %xmm2
	vpandn	%xmm10, %xmm3, %xmm3
	vpsrlw	$4, %xmm2, %xmm7
	vpand	%xmm7, %xmm11, %xmm7
	vpsllw	$5, %xmm3, %xmm3
	vpblendvb	%xmm3, %xmm7, %xmm2, %xmm2
	vpsrlw	$2, %xmm2, %xmm7
	vpand	%xmm7, %xmm12, %xmm7
	vpaddb	%xmm3, %xmm3, %xmm3
	vpblendvb	%xmm3, %xmm7, %xmm2, %xmm2
	vpsrlw	$1, %xmm2, %xmm7
	vpand	%xmm7, %xmm13, %xmm7
	vpaddb	%xmm3, %xmm3, %xmm3
	vpblendvb	%xmm3, %xmm7, %xmm2, %xmm2
	vpinsrb	$2, 1760(%rsp,%rdi), %xmm8, %xmm3
	vpinsrb	$3, 1760(%rsp,%r8), %xmm3, %xmm3
	vpmovzxbw	%xmm3, %ymm3
	vpmullw	.LCPI3_8(%rip), %ymm3, %ymm3
	vpsrlw	$8, %ymm3, %ymm3
	vextracti128	$1, %ymm3, %xmm7
	vpackuswb	%xmm7, %xmm3, %xmm3
	vpand	.LCPI3_7(%rip), %xmm1, %xmm1
	vpaddb	%xmm1, %xmm1, %xmm1
	vpaddb	%xmm1, %xmm1, %xmm1
	vpand	%xmm5, %xmm9, %xmm7
	vpor	%xmm7, %xmm1, %xmm1
	shrq	$3, %rdx
	shrq	$3, %rsi
	vpand	%xmm6, %xmm3, %xmm3
	vpor	%xmm3, %xmm1, %xmm1
	vpinsrb	$2, 1760(%rsp,%rdx), %xmm8, %xmm3
	vpinsrb	$3, 1760(%rsp,%rsi), %xmm3, %xmm3
	vpmovzxbw	%xmm3, %ymm3
	vpmullw	.LCPI3_13(%rip), %ymm3, %ymm3
	vpsrlw	$8, %ymm3, %ymm3
	vextracti128	$1, %ymm3, %xmm7
	vpackuswb	%xmm7, %xmm3, %xmm3
	vpand	%xmm6, %xmm3, %xmm3
	vpand	%xmm5, %xmm14, %xmm7
	vpor	%xmm7, %xmm3, %xmm3
	shrq	$3, %r11
	vpaddb	%xmm1, %xmm1, %xmm1
	vpaddb	%xmm1, %xmm1, %xmm1
	vpor	%xmm3, %xmm1, %xmm1
	vpaddb	%xmm1, %xmm1, %xmm1
	vpand	%xmm5, %xmm15, %xmm3
	vpor	%xmm3, %xmm1, %xmm1
	vpaddb	%xmm2, %xmm2, %xmm2
	vpand	%xmm6, %xmm2, %xmm2
	vpmovzxbq	%xmm2, %ymm2
	vmovd	1760(%rsp,%r11), %xmm3
	vpmovzxbw	%xmm3, %xmm3
	vpmullw	.LCPI3_16(%rip), %xmm3, %xmm7
	vmovq	.LCPI3_33(%rip), %xmm8
	vpshufb	%xmm8, %xmm7, %xmm7
	vpand	%xmm5, %xmm7, %xmm7
	vpmovzxbq	%xmm7, %ymm7
	vpor	%ymm7, %ymm2, %ymm2
	vpmovzxbq	%xmm1, %ymm1
	vpsllq	$2, %ymm1, %ymm1
	vpor	%ymm2, %ymm1, %ymm1
	vpaddq	%ymm1, %ymm1, %ymm1
	vpmullw	%xmm4, %xmm3, %xmm2
	vpshufb	%xmm8, %xmm2, %xmm2
	vpand	%xmm5, %xmm2, %xmm2
	vpmovzxbq	%xmm2, %ymm2
	vpor	%ymm2, %ymm1, %ymm1
	vmovdqu	%ymm1, 2800(%rsp,%rax,8)
	addq	$4, %rax
	cmpq	$24, %rax
	jne	.LBB3_9
	movzbl	1790(%rsp), %eax
	movzbl	1791(%rsp), %edx
	movzbl	1792(%rsp), %ecx
	shll	$16, %eax
	shll	$8, %edx
	orl	%eax, %edx
	orl	%ecx, %edx
	shll	$8, %edx
	andl	$67108608, %edx
	movzbl	1793(%rsp), %ebp
	orl	%ebp, %edx
	movq	%rdx, 9072(%rsp)
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vmovups	%ymm0, 9080(%rsp)
	vmovdqu	%ymm1, 9112(%rsp)
	vmovdqu	%ymm2, 9144(%rsp)
	vmovdqu	%ymm3, 9176(%rsp)
	vmovups	2928(%rsp), %ymm0
	vmovups	%ymm0, 9208(%rsp)
	vmovdqu	2960(%rsp), %ymm0
	vmovdqu	%ymm0, 9240(%rsp)
	movq	%rdx, 248(%rsp)
	bswapq	%rdx
	shlq	$8, %rdx
	shll	$24, %ebp
	leaq	3000(%rsp), %r15
	xorl	%ecx, %ecx
	vpxor	%xmm0, %xmm0, %xmm0
	leaq	2800(%rsp), %r12
	leaq	112(%rsp), %rsi
	leaq	1760(%rsp), %rbx
	leaq	320(%rsp), %r14
	movl	%ebp, 144(%rsp)
	movq	%rdx, (%rsp)
.LBB3_11:
	movq	9080(%rsp,%rcx,8), %r8
	imulq	$176, %rcx, %rax
	movq	%rcx, 80(%rsp)
	shll	$10, %ecx
	movq	%r8, 32(%rsp)
	addl	%r8d, %ecx
	movq	$0, 1760(%rsp)
	movq	%rdx, 1768(%rsp)
	movl	$50331648, 1776(%rsp)
	movl	%ebp, 1780(%rsp)
	movl	$0, 1784(%rsp)
	movbel	%ecx, 1788(%rsp)
	leaq	12528(%rsp,%rax), %rcx
	movq	%rcx, 64(%rsp)
	leaq	12688(%rsp,%rax), %r13
	vmovdqu	%ymm0, 3112(%rsp)
	vmovdqu	%ymm0, 3088(%rsp)
	vmovdqu	%ymm0, 3056(%rsp)
	vmovdqu	%ymm0, 3024(%rsp)
	vmovdqu	%ymm0, 2992(%rsp)
	vmovdqu	%ymm0, 2960(%rsp)
	vmovdqu	%ymm0, 2928(%rsp)
	vmovdqu	%ymm0, 2896(%rsp)
	vmovdqu	%ymm0, 2864(%rsp)
	vmovdqu	%ymm0, 2832(%rsp)
	vmovdqu	%ymm0, 2800(%rsp)
	movl	$16, %edx
	movq	%r12, %rdi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%r12, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$16, %edx
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	10096(%rsp), %rdi
	movq	%r14, %r13
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	xorl	%r8d, %r8d
	.p2align	4
.LBB3_12:
	vmovups	10096(%rsp), %xmm0
	vmovaps	%xmm0, 8048(%rsp)
	movq	%r8, %rax
	shlq	$4, %rax
	addq	64(%rsp), %rax
	movl	%r8d, %ecx
	movq	32(%rsp), %rdi
	btq	%r8, %rdi
	movq	%rax, %rdx
	leaq	8048(%rsp), %rsi
	cmovaeq	%rsi, %rdx
	cmovbq	%rsi, %rax
	vmovups	(%rdx), %xmm0
	vmovaps	%xmm0, 11120(%rsp)
	vmovups	(%rax), %xmm0
	incq	%r8
	shrxq	%r8, %rdi, %rax
	movb	$9, %dl
	subb	%cl, %dl
	shlxl	%edx, 80(%rsp), %ecx
	movq	$0, 7024(%rsp)
	movq	(%rsp), %rdx
	movq	%rdx, 7032(%rsp)
	movl	$50331648, 7040(%rsp)
	movl	%ebp, 7044(%rsp)
	movq	%r8, 192(%rsp)
	movbel	%r8d, 7048(%rsp)
	addl	%ecx, %eax
	movbel	%eax, 7052(%rsp)
	leaq	11136(%rsp), %rax
	vmovups	%xmm0, (%rax)
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 3112(%rsp)
	vmovups	%ymm0, 3088(%rsp)
	vmovups	%ymm0, 3056(%rsp)
	vmovups	%ymm0, 3024(%rsp)
	vmovups	%ymm0, 2992(%rsp)
	vmovups	%ymm0, 2960(%rsp)
	vmovups	%ymm0, 2928(%rsp)
	vmovups	%ymm0, 2896(%rsp)
	vmovups	%ymm0, 2864(%rsp)
	vmovups	%ymm0, 2832(%rsp)
	vmovups	%ymm0, 2800(%rsp)
	vmovdqa	112(%rsp), %xmm0
	vmovdqu	%xmm0, (%r15)
	movq	3136(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 3136(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_14
	movq	3128(%rsp), %rax
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vxorps	3000(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2800(%rsp)
	vpxor	3032(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2832(%rsp)
	vpxor	3064(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2864(%rsp)
	vpxor	3096(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2896(%rsp)
	xorq	%rax, 2928(%rsp)
	movq	%r12, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3136(%rsp)
	xorl	%edi, %edi
.LBB3_14:
	movl	$32, %ebx
	leaq	7024(%rsp), %r14
	jmp	.LBB3_15
	.p2align	4
.LBB3_19:
	subq	%rbp, %rbx
	addq	%rbp, %r14
	testq	%rbx, %rbx
	je	.LBB3_20
.LBB3_15:
	movl	$136, %ebp
	subq	%rdi, %rbp
	cmpq	%rbp, %rbx
	cmovbq	%rbx, %rbp
	leaq	(%rdi,%rbp), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_76
	cmpq	$137, %rsi
	jae	.LBB3_76
	addq	%r15, %rdi
	movq	%r14, %rsi
	movq	%rbp, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	movq	3136(%rsp), %rdi
	addq	%rbp, %rdi
	movq	%rdi, 3136(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_19
	movq	3128(%rsp), %rax
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vxorps	3000(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2800(%rsp)
	vpxor	3032(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2832(%rsp)
	vpxor	3064(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2864(%rsp)
	vpxor	3096(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2896(%rsp)
	xorq	%rax, 2928(%rsp)
	movq	%r12, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3136(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_19
	.p2align	4
.LBB3_20:
	movl	$344, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$32, %ebx
	movq	656(%rsp), %r14
	leaq	11120(%rsp), %rbp
	jmp	.LBB3_21
	.p2align	4
.LBB3_25:
	subq	%r15, %rbx
	addq	%r15, %rbp
	testq	%rbx, %rbx
	je	.LBB3_26
.LBB3_21:
	movl	$136, %r15d
	subq	%r14, %r15
	cmpq	%r15, %rbx
	cmovbq	%rbx, %r15
	leaq	(%r15,%r14), %rsi
	cmpq	%r14, %rsi
	jb	.LBB3_77
	cmpq	$137, %rsi
	jae	.LBB3_77
	leaq	520(%rsp), %rax
	addq	%rax, %r14
	movq	%r14, %rdi
	movq	%rbp, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	656(%rsp), %r14
	addq	%r15, %r14
	movq	%r14, 656(%rsp)
	cmpq	$136, %r14
	jne	.LBB3_25
	movq	648(%rsp), %rax
	vmovups	320(%rsp), %ymm0
	vmovdqu	352(%rsp), %ymm1
	vmovdqu	384(%rsp), %ymm2
	vmovdqu	416(%rsp), %ymm3
	vxorps	520(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 320(%rsp)
	vpxor	552(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 352(%rsp)
	vpxor	584(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 384(%rsp)
	vpxor	616(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 416(%rsp)
	xorq	%rax, 448(%rsp)
	movq	%r13, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 656(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB3_25
	.p2align	4
.LBB3_26:
	movq	512(%rsp), %rax
	movq	%rax, 2992(%rsp)
	vmovups	480(%rsp), %ymm0
	vmovups	%ymm0, 2960(%rsp)
	vmovups	448(%rsp), %ymm0
	vmovups	%ymm0, 2928(%rsp)
	vmovups	352(%rsp), %ymm0
	vmovups	384(%rsp), %ymm1
	vmovups	416(%rsp), %ymm2
	vmovups	%ymm2, 2896(%rsp)
	vmovups	%ymm1, 2864(%rsp)
	vmovups	%ymm0, 2832(%rsp)
	vmovups	320(%rsp), %ymm0
	vmovups	%ymm0, 2800(%rsp)
	cmpq	$137, %r14
	movl	144(%rsp), %ebp
	jae	.LBB3_78
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 1856(%rsp)
	vmovups	%ymm0, 1824(%rsp)
	vmovups	%ymm0, 1792(%rsp)
	vmovups	%ymm0, 1760(%rsp)
	movq	$0, 1888(%rsp)
	leaq	1760(%rsp), %rdi
	leaq	520(%rsp), %rsi
	movq	%r14, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, 1760(%rsp,%r14)
	xorb	$-128, 1895(%rsp)
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vxorps	1760(%rsp), %ymm0, %ymm0
	vpxor	1792(%rsp), %ymm1, %ymm1
	vpxor	1824(%rsp), %ymm2, %ymm2
	vpxor	1856(%rsp), %ymm3, %ymm3
	vmovups	%ymm0, 2800(%rsp)
	vmovdqu	%ymm1, 2832(%rsp)
	vmovdqu	%ymm2, 2864(%rsp)
	vmovdqu	%ymm3, 2896(%rsp)
	movq	1888(%rsp), %rax
	xorq	%rax, 2928(%rsp)
	movq	%r12, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	vmovups	2800(%rsp), %ymm0
	vmovups	%ymm0, 1760(%rsp)
	vmovdqa	2800(%rsp), %xmm0
	vmovdqa	%xmm0, 10096(%rsp)
	movq	192(%rsp), %r8
	cmpq	$10, %r8
	leaq	3000(%rsp), %r15
	jne	.LBB3_12
	vmovdqa	10096(%rsp), %xmm0
	movq	80(%rsp), %rcx
	movq	%rcx, %rax
	shlq	$4, %rax
	vmovdqu	%xmm0, 12144(%rsp,%rax)
	incq	%rcx
	cmpq	$24, %rcx
	movq	(%rsp), %rdx
	vpxor	%xmm0, %xmm0, %xmm0
	leaq	112(%rsp), %rsi
	leaq	1760(%rsp), %rbx
	movq	%r13, %r14
	jne	.LBB3_11
	movq	$0, 1760(%rsp)
	movq	%rdx, 1768(%rsp)
	movl	$67108864, 1776(%rsp)
	movl	%ebp, 1780(%rsp)
	movq	$0, 1784(%rsp)
	vmovdqu	%ymm0, 3112(%rsp)
	vmovdqu	%ymm0, 3088(%rsp)
	vmovdqu	%ymm0, 3056(%rsp)
	vmovdqu	%ymm0, 3024(%rsp)
	vmovdqu	%ymm0, 2992(%rsp)
	vmovdqu	%ymm0, 2960(%rsp)
	vmovdqu	%ymm0, 2928(%rsp)
	vmovdqu	%ymm0, 2896(%rsp)
	vmovdqu	%ymm0, 2864(%rsp)
	vmovdqu	%ymm0, 2832(%rsp)
	vmovdqu	%ymm0, 2800(%rsp)
	leaq	2800(%rsp), %rbp
	leaq	112(%rsp), %r15
	movl	$16, %edx
	movq	%rbp, %rdi
	movq	%r15, %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1760(%rsp), %r12
	movl	$32, %edx
	movq	%rbp, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	320(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	leaq	12144(%rsp), %rsi
	movl	$384, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2800(%rsp), %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	vpxor	%xmm1, %xmm1, %xmm1
	vmovdqu	2800(%rsp), %xmm0
	vmovdqa	%xmm0, 160(%rsp)
	movl	$4656, %eax
	movq	%rax, 176(%rsp)
	xorl	%ecx, %ecx
	leaq	.Lanon.bee145f0cb2eac5728ff95be1b200579.2(%rip), %rdx
	leaq	160(%rsp), %r13
	xorl	%esi, %esi
.LBB3_30:
	movq	%rsi, 24(%rsp)
	cmpq	$1, %rsi
	setne	%al
	shlb	$3, %al
	addb	$8, %al
	testq	%rsi, %rsi
	movzbl	%al, %eax
	cmovel	%ecx, %eax
	movq	(%rdx,%rsi,8), %rdx
	shrxq	%rax, 248(%rsp), %rax
	shrxq	%rdx, %rax, %rdi
	movq	%rdx, %rcx
	movq	%rdx, 48(%rsp)
	andl	$63, %ecx
	bzhil	%ecx, %eax, %eax
	movbel	%esi, 1760(%rsp)
	movl	$0, 1764(%rsp)
	movq	%rdi, 192(%rsp)
	movbeq	%rdi, 1768(%rsp)
	movl	$117440512, 1776(%rsp)
	movq	%rax, 184(%rsp)
	movbel	%eax, 1780(%rsp)
	movq	56(%rsp), %rax
	movl	1024(%rax), %ebx
	movq	$0, 1784(%rsp)
	vmovdqu	%ymm1, 3112(%rsp)
	vmovdqu	%ymm1, 3088(%rsp)
	vmovdqu	%ymm1, 3056(%rsp)
	vmovdqu	%ymm1, 3024(%rsp)
	vmovdqu	%ymm1, 2992(%rsp)
	vmovdqu	%ymm1, 2960(%rsp)
	vmovdqu	%ymm1, 2928(%rsp)
	vmovdqu	%ymm1, 2896(%rsp)
	vmovdqu	%ymm1, 2864(%rsp)
	vmovdqu	%ymm1, 2832(%rsp)
	vmovdqu	%ymm1, 2800(%rsp)
	movl	$16, %edx
	movq	%rbp, %rdi
	movq	%r15, %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%rbp, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbp, %rsi
	movq	memcpy@GOTPCREL(%rip), %r15
	callq	*%r15
	movl	$16, %edx
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%rbp, %rdi
	movq	%r14, %rsi
	callq	*%r15
	movbel	%ebx, 1760(%rsp)
	movl	$4, %edx
	movq	%rbp, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movbeq	328(%rsp), %rcx
	movbeq	320(%rsp), %rax
	movq	%rcx, %r14
	movq	%rcx, %rbp
	movq	%rcx, %rsi
	movq	%rcx, %rdi
	movq	%rcx, %r8
	movq	%rcx, %r9
	movq	%rcx, %r10
	movq	%rcx, %r11
	movq	%rcx, %rbx
	movq	%rcx, %r15
	movq	%rcx, %r12
	movq	%rcx, %r13
	movq	%rcx, %rdx
	shrdq	$32, %rax, %rdx
	vmovq	%rdx, %xmm13
	movq	%rcx, %rdx
	shrdq	$34, %rax, %rdx
	vmovq	%rdx, %xmm15
	movq	%rcx, %rdx
	shrdq	$36, %rax, %rdx
	vmovq	%rdx, %xmm1
	movq	%rcx, %rdx
	shrdq	$38, %rax, %rdx
	vmovq	%rdx, %xmm14
	movq	%rcx, %rdx
	shrdq	$40, %rax, %rdx
	vmovq	%rdx, %xmm0
	vmovdqa	%xmm0, 80(%rsp)
	movq	%rcx, %rdx
	shrdq	$42, %rax, %rdx
	vmovq	%rdx, %xmm0
	movq	%rcx, %rdx
	shrdq	$44, %rax, %rdx
	vmovq	%rdx, %xmm5
	movq	%rcx, %rdx
	shrdq	$46, %rax, %rdx
	vmovq	%rdx, %xmm2
	movq	%rcx, %rdx
	shrdq	$48, %rax, %rdx
	vmovq	%rdx, %xmm3
	vmovdqa	%xmm3, 32(%rsp)
	movq	%rcx, %rdx
	shrdq	$50, %rax, %rdx
	vmovq	%rdx, %xmm4
	movq	%rcx, %rdx
	shrdq	$52, %rax, %rdx
	vmovq	%rdx, %xmm7
	movq	%rcx, %rdx
	shrdq	$54, %rax, %rdx
	vmovq	%rdx, %xmm3
	movq	%rcx, %rdx
	shrdq	$60, %rax, %rdx
	vmovq	%rdx, %xmm9
	movq	%rcx, %rdx
	shrdq	$62, %rax, %rdx
	vmovq	%rdx, %xmm10
	movq	%rcx, %rdx
	shrdq	$56, %rax, %rdx
	vmovq	%rdx, %xmm11
	movq	%rcx, %rdx
	shrdq	$58, %rax, %rdx
	vmovq	%rdx, %xmm12
	movq	%rcx, %rdx
	shrdq	$16, %rax, %rdx
	vpunpcklqdq	%xmm13, %xmm15, %xmm15
	vmovq	%rdx, %xmm13
	movq	%rcx, %rdx
	vpunpcklqdq	%xmm1, %xmm14, %xmm14
	vmovq	%rcx, %xmm1
	vmovdqa	%xmm1, (%rsp)
	shrdq	$2, %rax, %rcx
	shrdq	$6, %rax, %r14
	shrdq	$4, %rax, %rbp
	shrdq	$14, %rax, %rsi
	shrdq	$12, %rax, %rdi
	shrdq	$10, %rax, %r8
	shrdq	$8, %rax, %r9
	shrdq	$26, %rax, %r10
	shrdq	$24, %rax, %r11
	shrdq	$30, %rax, %rbx
	shrdq	$28, %rax, %r15
	shrdq	$22, %rax, %r12
	shrdq	$20, %rax, %r13
	shrdq	$18, %rax, %rdx
	vpbroadcastd	.LCPI3_34(%rip), %xmm8
	vpshufb	%xmm8, %xmm15, %xmm15
	vpbroadcastd	.LCPI3_35(%rip), %xmm6
	vpshufb	%xmm6, %xmm14, %xmm14
	vpblendw	$128, %xmm15, %xmm14, %xmm14
	vpunpcklqdq	80(%rsp), %xmm0, %xmm0
	vpbroadcastd	.LCPI3_34(%rip), %xmm1
	vpshufb	%xmm1, %xmm0, %xmm0
	vpunpcklqdq	%xmm5, %xmm2, %xmm2
	vpbroadcastd	.LCPI3_35(%rip), %xmm5
	vpshufb	%xmm5, %xmm2, %xmm2
	vpblendw	$32, %xmm0, %xmm2, %xmm0
	vpblendd	$8, %xmm14, %xmm0, %xmm0
	vpunpcklqdq	32(%rsp), %xmm4, %xmm2
	vpbroadcastd	.LCPI3_34(%rip), %xmm1
	vpshufb	%xmm1, %xmm2, %xmm2
	vpunpcklqdq	%xmm7, %xmm3, %xmm3
	vpbroadcastd	.LCPI3_35(%rip), %xmm15
	vpshufb	%xmm15, %xmm3, %xmm3
	vpblendw	$8, %xmm2, %xmm3, %xmm2
	vpunpcklbw	%xmm9, %xmm10, %xmm3
	vpunpcklqdq	%xmm11, %xmm12, %xmm4
	vmovd	.LCPI3_36(%rip), %xmm9
	vpshufb	%xmm9, %xmm4, %xmm4
	vpblendw	$2, %xmm4, %xmm3, %xmm3
	vpblendd	$2, %xmm2, %xmm3, %xmm2
	vpblendd	$12, %xmm0, %xmm2, %xmm0
	vmovdqu	%ymm0, 80(%rsp)
	vmovq	%rdx, %xmm2
	vpunpcklqdq	%xmm13, %xmm2, %xmm2
	vpshufb	%xmm1, %xmm2, %xmm2
	vmovq	%r13, %xmm3
	vmovq	%r12, %xmm4
	vpunpcklqdq	%xmm3, %xmm4, %xmm3
	vpshufb	%xmm15, %xmm3, %xmm3
	vpblendw	$8, %xmm2, %xmm3, %xmm1
	vmovq	%r15, %xmm12
	vmovq	%rbx, %xmm13
	vmovq	%r11, %xmm14
	vmovq	%r10, %xmm0
	vmovq	%r9, %xmm2
	vmovq	%r8, %xmm10
	vmovq	%rdi, %xmm4
	vmovq	%rsi, %xmm7
	vmovq	%rbp, %xmm3
	vmovdqa	%xmm3, 144(%rsp)
	vmovq	%r14, %xmm3
	vmovdqa	%xmm3, 224(%rsp)
	vmovq	%rcx, %xmm3
	vmovdqa	%xmm3, 64(%rsp)
	movq	%rax, %r14
	movq	%rax, %rbp
	movq	%rax, 32(%rsp)
	movq	%rax, %rdi
	movq	%rax, %r8
	movq	%rax, %r9
	movq	%rax, %r10
	movq	%rax, %r11
	movq	%rax, %rbx
	movq	%rax, %r15
	movq	%rax, %r12
	movq	%rax, %r13
	movq	%rax, %rsi
	movq	%rax, %rdx
	vmovq	%rax, %xmm3
	movq	%rax, %rcx
	shrq	$32, %rax
	vmovd	%eax, %xmm11
	vpunpcklbw	%xmm12, %xmm13, %xmm12
	vpunpcklqdq	%xmm14, %xmm0, %xmm13
	vpshufb	%xmm9, %xmm13, %xmm13
	vmovdqa	%xmm9, %xmm14
	vpblendw	$2, %xmm13, %xmm12, %xmm13
	shrq	$34, %rcx
	vmovd	%ecx, %xmm12
	vpblendd	$2, %xmm1, %xmm13, %xmm13
	shrq	$36, %rdx
	vmovd	%edx, %xmm0
	vmovdqa	%xmm0, 304(%rsp)
	vpunpcklqdq	%xmm2, %xmm10, %xmm10
	shrq	$38, %rsi
	vmovd	%esi, %xmm0
	vmovdqa	%xmm0, 288(%rsp)
	vpunpcklqdq	%xmm4, %xmm7, %xmm7
	shrq	$40, %r13
	vmovd	%r13d, %xmm0
	vmovdqa	%xmm0, 272(%rsp)
	vpbroadcastd	.LCPI3_34(%rip), %xmm0
	vpshufb	%xmm0, %xmm10, %xmm10
	vpshufb	%xmm5, %xmm7, %xmm7
	vpblendw	$32, %xmm10, %xmm7, %xmm10
	shrq	$42, %r12
	vmovd	%r12d, %xmm1
	vmovdqa	%xmm1, 256(%rsp)
	vmovdqa	224(%rsp), %xmm1
	vpunpcklqdq	144(%rsp), %xmm1, %xmm4
	shrq	$44, %r15
	vmovd	%r15d, %xmm7
	vpshufb	%xmm6, %xmm4, %xmm4
	vmovdqa	64(%rsp), %xmm1
	vpunpcklqdq	(%rsp), %xmm1, %xmm1
	vpshufb	%xmm8, %xmm1, %xmm1
	vpblendw	$128, %xmm1, %xmm4, %xmm1
	vpblendd	$8, %xmm1, %xmm10, %xmm1
	vpblendd	$12, %xmm1, %xmm13, %xmm4
	shrq	$46, %rbx
	vpsrlq	$2, %xmm3, %xmm1
	vpunpcklqdq	%xmm3, %xmm1, %xmm1
	vpshufb	%xmm8, %xmm1, %xmm1
	vpsrlq	$4, %xmm3, %xmm2
	vpsrlq	$6, %xmm3, %xmm10
	vpunpcklqdq	%xmm2, %xmm10, %xmm2
	vpshufb	%xmm6, %xmm2, %xmm2
	vpblendw	$128, %xmm1, %xmm2, %xmm1
	vpsrlq	$8, %xmm3, %xmm2
	vpsrlq	$10, %xmm3, %xmm10
	vpunpcklqdq	%xmm2, %xmm10, %xmm2
	vpshufb	%xmm0, %xmm2, %xmm2
	vpsrlq	$12, %xmm3, %xmm10
	vpsrlq	$14, %xmm3, %xmm13
	vpunpcklqdq	%xmm10, %xmm13, %xmm10
	vpshufb	%xmm5, %xmm10, %xmm10
	vpblendw	$32, %xmm2, %xmm10, %xmm2
	vpblendd	$8, %xmm1, %xmm2, %xmm1
	vpsrlq	$16, %xmm3, %xmm2
	vpsrlq	$18, %xmm3, %xmm10
	vpunpcklqdq	%xmm2, %xmm10, %xmm2
	vpbroadcastd	.LCPI3_34(%rip), %xmm9
	vpshufb	%xmm9, %xmm2, %xmm2
	vpsrlq	$20, %xmm3, %xmm10
	vpsrlq	$22, %xmm3, %xmm13
	vpunpcklqdq	%xmm10, %xmm13, %xmm10
	vpshufb	%xmm15, %xmm10, %xmm10
	vpblendw	$8, %xmm2, %xmm10, %xmm2
	vpsrlq	$28, %xmm3, %xmm10
	vpsrlq	$30, %xmm3, %xmm13
	vpunpcklbw	%xmm10, %xmm13, %xmm10
	vpsrlq	$24, %xmm3, %xmm13
	vpsrlq	$26, %xmm3, %xmm3
	vpunpcklqdq	%xmm13, %xmm3, %xmm13
	vmovd	%ebx, %xmm3
	shrq	$48, %r11
	vpshufb	%xmm14, %xmm13, %xmm13
	vpblendw	$2, %xmm13, %xmm10, %xmm10
	vmovd	%r11d, %xmm13
	shrq	$50, %r10
	vpblendd	$2, %xmm2, %xmm10, %xmm2
	vmovd	%r10d, %xmm10
	shrq	$52, %r9
	vpblendd	$12, %xmm1, %xmm2, %xmm2
	vmovd	%r9d, %xmm14
	vpunpcklqdq	%xmm11, %xmm12, %xmm11
	vmovdqu	80(%rsp), %ymm0
	vinserti128	$1, %xmm4, %ymm0, %ymm1
	vpbroadcastd	.LCPI3_37(%rip), %ymm12
	vpand	%ymm1, %ymm12, %ymm1
	shrq	$58, %r14
	shrq	$56, %rbp
	movq	32(%rsp), %rax
	shrq	$62, %rax
	shrq	$60, %rdi
	shrq	$54, %r8
	vpshufb	%xmm8, %xmm11, %xmm11
	vmovdqa	288(%rsp), %xmm8
	vpunpcklqdq	304(%rsp), %xmm8, %xmm8
	vpshufb	%xmm6, %xmm8, %xmm8
	vpblendw	$128, %xmm11, %xmm8, %xmm8
	vmovdqa	256(%rsp), %xmm6
	vpunpcklqdq	272(%rsp), %xmm6, %xmm6
	vpshufb	.LCPI3_20(%rip), %xmm6, %xmm6
	vpunpcklqdq	%xmm7, %xmm3, %xmm3
	vpshufb	%xmm5, %xmm3, %xmm3
	vpblendw	$32, %xmm6, %xmm3, %xmm3
	vpblendd	$8, %xmm8, %xmm3, %xmm3
	vpunpcklqdq	%xmm13, %xmm10, %xmm5
	vpshufb	%xmm9, %xmm5, %xmm5
	vmovd	%r8d, %xmm6
	vpunpcklqdq	%xmm14, %xmm6, %xmm6
	vpshufb	%xmm15, %xmm6, %xmm6
	vpblendw	$8, %xmm5, %xmm6, %xmm5
	vmovd	%edi, %xmm6
	vmovd	%eax, %xmm7
	vpunpcklbw	%xmm6, %xmm7, %xmm6
	vmovd	%ebp, %xmm7
	vmovd	%r14d, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpshufb	.LCPI3_24(%rip), %xmm7, %xmm7
	vpblendw	$2, %xmm7, %xmm6, %xmm6
	vpblendd	$2, %xmm5, %xmm6, %xmm5
	vpblendd	$12, %xmm3, %xmm5, %xmm3
	vinserti128	$1, %xmm2, %ymm3, %ymm2
	vpand	%ymm2, %ymm12, %ymm2
	vpand	%xmm6, %xmm12, %xmm3
	vpmovzxdq	%xmm3, %xmm3
	vpxor	%xmm5, %xmm5, %xmm5
	vpsadbw	%xmm5, %xmm3, %xmm3
	vmovd	%xmm3, %eax
	vperm2i128	$33, %ymm1, %ymm2, %ymm3
	vpalignr	$6, %ymm2, %ymm3, %ymm3
	vpand	%xmm0, %xmm12, %xmm5
	vpand	%xmm4, %xmm12, %xmm0
	vpalignr	$6, %xmm5, %xmm0, %xmm4
	vextracti128	$1, %ymm1, %xmm5
	vpextrb	$14, %xmm5, %ecx
	vpextrb	$15, %xmm5, %edx
	vextracti128	$1, %ymm3, %xmm5
	vpmovzxbw	%xmm5, %ymm6
	vextracti128	$1, %ymm6, %xmm7
	vpmovzxbw	%xmm3, %ymm8
	vextracti128	$1, %ymm8, %xmm9
	vpshufd	$238, %xmm9, %xmm10
	vpmovzxwq	%xmm10, %ymm10
	vpmovzxbw	%xmm4, %ymm11
	vextracti128	$1, %ymm11, %xmm12
	vpshufd	$238, %xmm12, %xmm13
	vpmovzxwq	%xmm13, %ymm13
	vpaddq	%ymm13, %ymm10, %ymm10
	vpshufd	$238, %xmm7, %xmm13
	vpmovzxwq	%xmm13, %ymm13
	vpaddq	%ymm13, %ymm10, %ymm10
	vpmovzxwq	%xmm9, %ymm9
	vpmovzxwq	%xmm12, %ymm12
	vpaddq	%ymm12, %ymm9, %ymm9
	vpmovzxwq	%xmm7, %ymm7
	vpshufd	$238, %xmm11, %xmm11
	vpmovzxwq	%xmm11, %ymm11
	vpaddq	%ymm7, %ymm9, %ymm7
	vpsrldq	$10, %xmm0, %xmm9
	vpmovzxbq	%xmm9, %ymm9
	vpaddq	%ymm9, %ymm11, %ymm9
	vpshufd	$238, %xmm8, %xmm8
	vpmovzxwq	%xmm8, %ymm8
	vpaddq	%ymm9, %ymm8, %ymm8
	vpshufd	$238, %xmm6, %xmm6
	vpmovzxwq	%xmm6, %ymm6
	vpaddq	%ymm6, %ymm8, %ymm6
	vpaddq	%ymm6, %ymm10, %ymm6
	vpsrldq	$6, %xmm0, %xmm0
	vpmovzxbq	%xmm4, %ymm4
	vpmovzxbq	%xmm0, %ymm0
	vpaddq	%ymm0, %ymm4, %ymm0
	vpmovzxbq	%xmm3, %ymm3
	vpaddq	%ymm0, %ymm3, %ymm0
	vpmovzxbq	%xmm5, %ymm3
	vpaddq	%ymm3, %ymm0, %ymm0
	vpaddq	%ymm7, %ymm0, %ymm0
	vpaddq	%ymm6, %ymm0, %ymm0
	vextracti128	$1, %ymm0, %xmm3
	vpaddq	%xmm3, %xmm0, %xmm0
	vpshufd	$238, %xmm0, %xmm3
	vpaddq	%xmm3, %xmm0, %xmm0
	vmovq	%xmm0, %rsi
	vpextrb	$4, %xmm2, %edi
	addb	%dil, %al
	vpextrb	$5, %xmm2, %edi
	addb	%dil, %al
	addb	%al, %dl
	movzbl	%dl, %eax
	addq	%rcx, %rax
	addq	%rsi, %rax
	cmpq	$128, %rax
	jne	.LBB3_74
	leaq	2800(%rsp), %rbp
	leaq	320(%rsp), %r14
	addq	$1028, 176(%rsp)
	movq	24(%rsp), %rcx
	leaq	1(%rcx), %rax
	movq	%rax, 224(%rsp)
	movl	%ecx, %eax
	bswapl	%eax
	movl	%eax, (%rsp)
	movq	192(%rsp), %rcx
	bswapq	%rcx
	movq	184(%rsp), %rax
	vmovdqu	%ymm2, 7024(%rsp)
	bswapl	%eax
	movl	%eax, 32(%rsp)
	vmovdqu	%ymm1, 7056(%rsp)
	xorl	%eax, %eax
	leaq	3000(%rsp), %rbx
	vpxor	%xmm1, %xmm1, %xmm1
	movq	%rcx, 192(%rsp)
	jmp	.LBB3_32
.LBB3_50:
	vmovdqa	1344(%rsp), %xmm0
	movq	144(%rsp), %rax
	vmovdqu	%xmm0, 20272(%rsp,%rax)
	movq	64(%rsp), %rax
	incq	%rax
	cmpq	$64, %rax
	je	.LBB3_51
.LBB3_32:
	movzbl	7024(%rsp,%rax), %r12d
	movq	%rax, 64(%rsp)
	movq	%rax, %rdx
	shlq	$4, %rdx
	movq	56(%rsp), %rax
	movq	%rdx, 144(%rsp)
	vmovdqu	(%rax,%rdx), %xmm0
	vmovdqa	%xmm0, 1344(%rsp)
	cmpq	$2, %r12
	ja	.LBB3_50
	movq	64(%rsp), %rax
	shll	$24, %eax
	movl	%eax, 80(%rsp)
	.p2align	4
.LBB3_34:
	vmovaps	1344(%rsp), %xmm0
	movl	(%rsp), %eax
	movl	%eax, 8048(%rsp)
	movl	$0, 8052(%rsp)
	movq	%rcx, 8056(%rsp)
	movl	$0, 8064(%rsp)
	movl	32(%rsp), %eax
	movl	%eax, 8068(%rsp)
	movl	80(%rsp), %eax
	movl	%eax, 8072(%rsp)
	movbel	%r12d, 8076(%rsp)
	vmovaps	%xmm0, 10096(%rsp)
	vmovdqu	%ymm1, 3112(%rsp)
	vmovdqu	%ymm1, 3088(%rsp)
	vmovdqu	%ymm1, 3056(%rsp)
	vmovdqu	%ymm1, 3024(%rsp)
	vmovdqu	%ymm1, 2992(%rsp)
	vmovdqu	%ymm1, 2960(%rsp)
	vmovdqu	%ymm1, 2928(%rsp)
	vmovdqu	%ymm1, 2896(%rsp)
	vmovdqu	%ymm1, 2864(%rsp)
	vmovdqu	%ymm1, 2832(%rsp)
	vmovdqu	%ymm1, 2800(%rsp)
	movq	%r12, 10112(%rsp)
	vmovdqa	112(%rsp), %xmm0
	vmovdqu	%xmm0, (%rbx)
	movq	3136(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 3136(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_36
	movq	3128(%rsp), %rax
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vxorps	3000(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2800(%rsp)
	vpxor	3032(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2832(%rsp)
	vpxor	3064(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2864(%rsp)
	vpxor	3096(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2896(%rsp)
	xorq	%rax, 2928(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3136(%rsp)
	xorl	%edi, %edi
.LBB3_36:
	incq	%r12
	movl	$32, %r13d
	leaq	8048(%rsp), %rbx
	jmp	.LBB3_37
	.p2align	4
.LBB3_41:
	subq	%r15, %r13
	addq	%r15, %rbx
	testq	%r13, %r13
	je	.LBB3_42
.LBB3_37:
	movl	$136, %r15d
	subq	%rdi, %r15
	cmpq	%r15, %r13
	cmovbq	%r13, %r15
	leaq	(%r15,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_76
	cmpq	$137, %rsi
	jae	.LBB3_76
	leaq	3000(%rsp), %rax
	addq	%rax, %rdi
	movq	%rbx, %rsi
	movq	%r15, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	movq	3136(%rsp), %rdi
	addq	%r15, %rdi
	movq	%rdi, 3136(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_41
	movq	3128(%rsp), %rax
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vxorps	3000(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2800(%rsp)
	vpxor	3032(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2832(%rsp)
	vpxor	3064(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2864(%rsp)
	vpxor	3096(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2896(%rsp)
	xorq	%rax, 2928(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3136(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_41
	.p2align	4
.LBB3_42:
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$16, %r13d
	movq	656(%rsp), %rdi
	leaq	10096(%rsp), %rbx
	jmp	.LBB3_43
	.p2align	4
.LBB3_47:
	subq	%r15, %r13
	addq	%r15, %rbx
	testq	%r13, %r13
	je	.LBB3_48
.LBB3_43:
	movl	$136, %r15d
	subq	%rdi, %r15
	cmpq	%r15, %r13
	cmovbq	%r13, %r15
	leaq	(%r15,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_76
	cmpq	$137, %rsi
	jae	.LBB3_76
	leaq	520(%rsp), %rax
	addq	%rax, %rdi
	movq	%rbx, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	656(%rsp), %rdi
	addq	%r15, %rdi
	movq	%rdi, 656(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_47
	movq	648(%rsp), %rax
	vmovups	320(%rsp), %ymm0
	vmovdqu	352(%rsp), %ymm1
	vmovdqu	384(%rsp), %ymm2
	vmovdqu	416(%rsp), %ymm3
	vxorps	520(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 320(%rsp)
	vpxor	552(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 352(%rsp)
	vpxor	584(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 384(%rsp)
	vpxor	616(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 416(%rsp)
	xorq	%rax, 448(%rsp)
	movq	%r14, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 656(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_47
	.p2align	4
.LBB3_48:
	movq	512(%rsp), %rax
	movq	%rax, 2992(%rsp)
	vmovups	480(%rsp), %ymm0
	vmovups	%ymm0, 2960(%rsp)
	vmovups	448(%rsp), %ymm0
	vmovups	%ymm0, 2928(%rsp)
	vmovups	352(%rsp), %ymm0
	vmovups	384(%rsp), %ymm1
	vmovups	416(%rsp), %ymm2
	vmovups	%ymm2, 2896(%rsp)
	vmovups	%ymm1, 2864(%rsp)
	vmovups	%ymm0, 2832(%rsp)
	vmovups	320(%rsp), %ymm0
	vmovups	%ymm0, 2800(%rsp)
	movq	%rdi, %rbx
	cmpq	$137, %rdi
	jae	.LBB3_79
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 1856(%rsp)
	vmovups	%ymm0, 1824(%rsp)
	vmovups	%ymm0, 1792(%rsp)
	vmovups	%ymm0, 1760(%rsp)
	movq	$0, 1888(%rsp)
	leaq	1760(%rsp), %rdi
	leaq	520(%rsp), %rsi
	movq	%rbx, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, 1760(%rsp,%rbx)
	xorb	$-128, 1895(%rsp)
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vxorps	1760(%rsp), %ymm0, %ymm0
	vpxor	1792(%rsp), %ymm1, %ymm1
	vpxor	1824(%rsp), %ymm2, %ymm2
	vpxor	1856(%rsp), %ymm3, %ymm3
	vmovups	%ymm0, 2800(%rsp)
	vmovdqu	%ymm1, 2832(%rsp)
	vmovdqu	%ymm2, 2864(%rsp)
	vmovdqu	%ymm3, 2896(%rsp)
	movq	1888(%rsp), %rax
	xorq	%rax, 2928(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	vpxor	%xmm1, %xmm1, %xmm1
	vmovups	2800(%rsp), %ymm0
	vmovups	%ymm0, 1760(%rsp)
	vmovdqa	2800(%rsp), %xmm0
	vmovdqa	%xmm0, 1344(%rsp)
	cmpq	$3, %r12
	leaq	3000(%rsp), %rbx
	movq	192(%rsp), %rcx
	jne	.LBB3_34
	jmp	.LBB3_50
.LBB3_51:
	movl	(%rsp), %eax
	movl	%eax, 1760(%rsp)
	movl	$0, 1764(%rsp)
	movq	%rcx, 1768(%rsp)
	movl	$16777216, 1776(%rsp)
	movl	32(%rsp), %eax
	movl	%eax, 1780(%rsp)
	movq	$0, 1784(%rsp)
	vmovdqu	%ymm1, 3112(%rsp)
	vmovdqu	%ymm1, 3088(%rsp)
	vmovdqu	%ymm1, 3056(%rsp)
	vmovdqu	%ymm1, 3024(%rsp)
	vmovdqu	%ymm1, 2992(%rsp)
	vmovdqu	%ymm1, 2960(%rsp)
	vmovdqu	%ymm1, 2928(%rsp)
	vmovdqu	%ymm1, 2896(%rsp)
	vmovdqu	%ymm1, 2864(%rsp)
	vmovdqu	%ymm1, 2832(%rsp)
	vmovdqu	%ymm1, 2800(%rsp)
	movl	$16, %edx
	movq	%rbp, %rdi
	leaq	112(%rsp), %r15
	movq	%r15, %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%rbp, %rdi
	leaq	1760(%rsp), %r12
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$1024, %edx
	movq	%r14, %rdi
	leaq	20272(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	11120(%rsp), %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	xorl	%eax, %eax
	movq	24(%rsp), %r8
	cmpq	$1, %r8
	setne	%al
	vmovups	11120(%rsp), %xmm0
	vmovaps	%xmm0, 2784(%rsp)
	testq	%r8, %r8
	vmovaps	%xmm0, 1344(%rsp)
	leaq	8(,%rax,8), %rcx
	cmoveq	%r8, %rcx
	movq	48(%rsp), %rax
	leaq	(%rcx,%rax), %rsi
	movq	%rcx, %rdi
	cmpq	%rcx, %rsi
	jb	.LBB3_80
	cmpq	$27, %rsi
	jae	.LBB3_80
	cmpq	$0, 48(%rsp)
	leaq	160(%rsp), %r13
	je	.LBB3_81
	shlq	$4, %rdi
	leaq	16752(%rsp), %rax
	addq	%rax, %rdi
	movq	%rdi, 80(%rsp)
	vmovaps	1344(%rsp), %xmm0
	vmovaps	%xmm0, 10096(%rsp)
	shll	$24, %r8d
	xorl	%r12d, %r12d
	vpxor	%xmm1, %xmm1, %xmm1
	movq	%r8, 24(%rsp)
.LBB3_55:
	vmovaps	10096(%rsp), %xmm0
	vmovaps	%xmm0, 8048(%rsp)
	movq	%r12, %rax
	shlq	$4, %rax
	addq	80(%rsp), %rax
	movl	$1, %ecx
	shlxq	%r12, %rcx, %rcx
	movq	184(%rsp), %rsi
	testl	%esi, %ecx
	movq	%rax, %rcx
	leaq	8048(%rsp), %rdx
	cmoveq	%rdx, %rcx
	cmovneq	%rdx, %rax
	vmovups	(%rcx), %xmm0
	vmovaps	%xmm0, 11120(%rsp)
	vmovups	(%rax), %xmm0
	incq	%r12
	movl	%r8d, 7024(%rsp)
	movl	$0, 7028(%rsp)
	movq	192(%rsp), %rax
	movq	%rax, 7032(%rsp)
	movq	$33554432, 7040(%rsp)
	movbel	%r12d, 7048(%rsp)
	shrxq	%r12, %rsi, %rax
	movbel	%eax, 7052(%rsp)
	leaq	11136(%rsp), %rax
	vmovups	%xmm0, (%rax)
	vmovdqu	%ymm1, 3112(%rsp)
	vmovdqu	%ymm1, 3088(%rsp)
	vmovdqu	%ymm1, 3056(%rsp)
	vmovdqu	%ymm1, 3024(%rsp)
	vmovdqu	%ymm1, 2992(%rsp)
	vmovdqu	%ymm1, 2960(%rsp)
	vmovdqu	%ymm1, 2928(%rsp)
	vmovdqu	%ymm1, 2896(%rsp)
	vmovdqu	%ymm1, 2864(%rsp)
	vmovdqu	%ymm1, 2832(%rsp)
	vmovdqu	%ymm1, 2800(%rsp)
	vmovdqa	112(%rsp), %xmm0
	vmovdqu	%xmm0, (%rbx)
	movq	3136(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 3136(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_57
	movq	3128(%rsp), %rax
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vxorps	3000(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2800(%rsp)
	vpxor	3032(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2832(%rsp)
	vpxor	3064(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2864(%rsp)
	vpxor	3096(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2896(%rsp)
	xorq	%rax, 2928(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3136(%rsp)
	xorl	%edi, %edi
.LBB3_57:
	movl	$32, %ebx
	leaq	7024(%rsp), %r15
	jmp	.LBB3_58
.LBB3_62:
	subq	%r13, %rbx
	addq	%r13, %r15
	testq	%rbx, %rbx
	je	.LBB3_63
.LBB3_58:
	movl	$136, %r13d
	subq	%rdi, %r13
	cmpq	%r13, %rbx
	cmovbq	%rbx, %r13
	leaq	(%rdi,%r13), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_76
	cmpq	$137, %rsi
	jae	.LBB3_76
	leaq	3000(%rsp), %rax
	addq	%rax, %rdi
	movq	%r15, %rsi
	movq	%r13, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	movq	3136(%rsp), %rdi
	addq	%r13, %rdi
	movq	%rdi, 3136(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_62
	movq	3128(%rsp), %rax
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vxorps	3000(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2800(%rsp)
	vpxor	3032(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2832(%rsp)
	vpxor	3064(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2864(%rsp)
	vpxor	3096(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2896(%rsp)
	xorq	%rax, 2928(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3136(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_62
.LBB3_63:
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$32, %ebx
	movq	656(%rsp), %rdi
	leaq	11120(%rsp), %r15
	jmp	.LBB3_64
.LBB3_68:
	subq	%r13, %rbx
	addq	%r13, %r15
	testq	%rbx, %rbx
	je	.LBB3_69
.LBB3_64:
	movl	$136, %r13d
	subq	%rdi, %r13
	cmpq	%r13, %rbx
	cmovbq	%rbx, %r13
	leaq	(%rdi,%r13), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_76
	cmpq	$137, %rsi
	jae	.LBB3_76
	leaq	520(%rsp), %rax
	addq	%rax, %rdi
	movq	%r15, %rsi
	movq	%r13, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	656(%rsp), %rdi
	addq	%r13, %rdi
	movq	%rdi, 656(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_68
	movq	648(%rsp), %rax
	vmovups	320(%rsp), %ymm0
	vmovdqu	352(%rsp), %ymm1
	vmovdqu	384(%rsp), %ymm2
	vmovdqu	416(%rsp), %ymm3
	vxorps	520(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 320(%rsp)
	vpxor	552(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 352(%rsp)
	vpxor	584(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 384(%rsp)
	vpxor	616(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 416(%rsp)
	xorq	%rax, 448(%rsp)
	movq	%r14, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 656(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_68
.LBB3_69:
	movq	512(%rsp), %rax
	movq	%rax, 2992(%rsp)
	vmovups	480(%rsp), %ymm0
	vmovups	%ymm0, 2960(%rsp)
	vmovups	448(%rsp), %ymm0
	vmovups	%ymm0, 2928(%rsp)
	vmovups	352(%rsp), %ymm0
	vmovups	384(%rsp), %ymm1
	vmovups	416(%rsp), %ymm2
	vmovups	%ymm2, 2896(%rsp)
	vmovups	%ymm1, 2864(%rsp)
	vmovups	%ymm0, 2832(%rsp)
	vmovups	320(%rsp), %ymm0
	vmovups	%ymm0, 2800(%rsp)
	movq	%rdi, %r15
	cmpq	$137, %rdi
	jae	.LBB3_82
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 1856(%rsp)
	vmovups	%ymm0, 1824(%rsp)
	vmovups	%ymm0, 1792(%rsp)
	vmovups	%ymm0, 1760(%rsp)
	movq	$0, 1888(%rsp)
	leaq	1760(%rsp), %rdi
	leaq	520(%rsp), %rsi
	movq	%r15, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, 1760(%rsp,%r15)
	xorb	$-128, 1895(%rsp)
	vmovups	2800(%rsp), %ymm0
	vmovdqu	2832(%rsp), %ymm1
	vmovdqu	2864(%rsp), %ymm2
	vmovdqu	2896(%rsp), %ymm3
	vxorps	1760(%rsp), %ymm0, %ymm0
	vpxor	1792(%rsp), %ymm1, %ymm1
	vpxor	1824(%rsp), %ymm2, %ymm2
	vpxor	1856(%rsp), %ymm3, %ymm3
	vmovups	%ymm0, 2800(%rsp)
	vmovdqu	%ymm1, 2832(%rsp)
	vmovdqu	%ymm2, 2864(%rsp)
	vmovdqu	%ymm3, 2896(%rsp)
	movq	1888(%rsp), %rax
	xorq	%rax, 2928(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	vpxor	%xmm1, %xmm1, %xmm1
	vmovups	2800(%rsp), %ymm0
	vmovups	%ymm0, 1760(%rsp)
	vmovdqa	2800(%rsp), %xmm0
	vmovdqa	%xmm0, 10096(%rsp)
	cmpq	48(%rsp), %r12
	leaq	3000(%rsp), %rbx
	leaq	160(%rsp), %r13
	movq	24(%rsp), %r8
	jne	.LBB3_55
	vmovaps	10096(%rsp), %xmm0
	vmovaps	%xmm0, 2800(%rsp)
	leaq	112(%rsp), %r15
	leaq	1760(%rsp), %r12
	jmp	.LBB3_72
.LBB3_81:
	vmovaps	1344(%rsp), %xmm0
	vmovaps	%xmm0, 2800(%rsp)
	vpxor	%xmm1, %xmm1, %xmm1
.LBB3_72:
	vmovdqa	2800(%rsp), %xmm0
	vmovdqa	%xmm0, 160(%rsp)
	movq	176(%rsp), %rcx
	leaq	(%rsp,%rcx), %rax
	addq	$12528, %rax
	movq	%rax, 56(%rsp)
	movq	224(%rsp), %rsi
	cmpq	$7740, %rcx
	movl	$0, %ecx
	leaq	.Lanon.bee145f0cb2eac5728ff95be1b200579.2(%rip), %rdx
	jne	.LBB3_30
	vmovdqa	160(%rsp), %xmm0
	vpxor	128(%rsp), %xmm0, %xmm0
	xorl	%eax, %eax
	vptest	%xmm0, %xmm0
	sete	%al
	jmp	.LBB3_75
.LBB3_76:
	movl	$136, %edx
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_77:
	movl	$136, %edx
	movq	%r14, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_78:
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%r14, %rsi
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_74:
	xorl	%eax, %eax
.LBB3_75:
	addq	$21336, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	vzeroupper
	retq
.LBB3_79:
	.cfi_def_cfa_offset 21392
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%rbx, %rsi
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_82:
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%r15, %rsi
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_80:
	movl	$26, %edx
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.Lfunc_end3:
	.size	sphincs_verify, .Lfunc_end3-sphincs_verify
	.cfi_endproc

	.section	.text.xmss_verify,"ax",@progbits
	.globl	xmss_verify
	.p2align	4
	.type	xmss_verify,@function
xmss_verify:
.Lfunc_begin4:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$3304, %rsp
	.cfi_def_cfa_offset 3360
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rsi, %rbx
	vmovups	16(%rdi), %xmm0
	vmovaps	%xmm0, 32(%rsp)
	leaq	32(%rsp), %rbp
	vmovups	(%rdi), %xmm0
	vmovaps	%xmm0, 16(%rsp)
	leaq	4(%rdx), %rax
	movq	%rax, 112(%rsp)
	movq	$2400, 120(%rsp)
	movl	(%rdx), %r15d
	leaq	900(%rsp), %r12
	leaq	112(%rsp), %r13
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read
	leaq	2100(%rsp), %rdi
	movq	%r13, %rsi
	callq	_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read
	movl	%r15d, 3300(%rsp)
	leaq	2084(%rsp), %rax
	leaq	1156(%rsp), %r10
	leaq	112(%rsp), %rdi
	movl	$32, %r9d
	movq	%rbp, %rsi
	xorl	%edx, %edx
	movl	%r15d, %ecx
	movq	%rbx, %r8
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf
	addq	$16, %rsp
	.cfi_adjust_cfa_offset -16
	cmpb	$1, 112(%rsp)
	jne	.LBB4_8
	vmovups	113(%rsp), %ymm0
	vmovups	145(%rsp), %ymm1
	vmovups	155(%rsp), %ymm2
	vmovups	%ymm2, 506(%rsp)
	vmovups	%ymm1, 496(%rsp)
	vmovups	%ymm0, 464(%rsp)
	xorl	%r13d, %r13d
	leaq	112(%rsp), %rbp
	movq	%r15, %rbx
	.p2align	4
.LBB4_2:
	leaq	522(%rsp), %r15
	vmovups	(%r15), %xmm0
	vmovaps	%xmm0, 80(%rsp)
	movl	$1, %eax
	shlxq	%r13, %rax, %rax
	testl	%ebx, %eax
	movq	%r12, %rax
	leaq	80(%rsp), %rcx
	cmoveq	%rcx, %rax
	cmoveq	%r12, %rcx
	vmovups	(%rax), %xmm0
	vmovaps	%xmm0, 48(%rsp)
	vmovups	(%rcx), %xmm0
	leaq	64(%rsp), %rax
	vmovups	%xmm0, (%rax)
	incq	%r13
	shrxq	%r13, %rbx, %rax
	movl	%eax, (%rsp)
	movl	%r13d, %eax
	shrl	$16, %eax
	movb	%al, 6(%rsp)
	movw	%r13w, 4(%rsp)
	movb	$3, 7(%rsp)
	movq	$0, 8(%rsp)
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 424(%rsp)
	vmovups	%ymm0, 400(%rsp)
	vmovups	%ymm0, 368(%rsp)
	vmovups	%ymm0, 336(%rsp)
	vmovups	%ymm0, 304(%rsp)
	vmovups	%ymm0, 272(%rsp)
	vmovups	%ymm0, 240(%rsp)
	vmovups	%ymm0, 208(%rsp)
	vmovups	%ymm0, 176(%rsp)
	vmovups	%ymm0, 144(%rsp)
	vmovups	%ymm0, 112(%rsp)
	movl	$16, %edx
	movq	%rbp, %rdi
	leaq	32(%rsp), %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$16, %edx
	movq	%rbp, %rdi
	movq	%rsp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	leaq	552(%rsp), %r14
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$32, %edx
	movq	%r14, %rdi
	leaq	48(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%rbp, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	vmovups	112(%rsp), %xmm0
	vmovups	%xmm0, (%r15)
	addq	$16, %r12
	cmpq	$16, %r13
	jne	.LBB4_2
	shrl	$16, %ebx
	leaq	3284(%rsp), %rax
	leaq	2356(%rsp), %r10
	leaq	112(%rsp), %rdi
	movl	$1, %edx
	movl	$16, %r9d
	leaq	32(%rsp), %rsi
	leaq	522(%rsp), %r8
	movl	%ebx, %ecx
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf
	addq	$16, %rsp
	.cfi_adjust_cfa_offset -16
	cmpb	$1, 112(%rsp)
	jne	.LBB4_8
	movq	171(%rsp), %rcx
	movq	179(%rsp), %rdx
	movl	%ebx, %ebx
	leaq	112(%rsp), %r15
	leaq	552(%rsp), %r13
	movl	$1, %r12d
	leaq	80(%rsp), %rbp
	leaq	2100(%rsp), %r14
	.p2align	4
.LBB4_5:
	movq	%rcx, 80(%rsp)
	movq	%rdx, 88(%rsp)
	leal	-1(%r12), %eax
	movl	$1, %ecx
	shlxq	%rax, %rcx, %rax
	testl	%ebx, %eax
	movq	%r14, %rax
	cmoveq	%rbp, %rax
	movq	%rbp, %rcx
	cmoveq	%r14, %rcx
	vmovups	(%rax), %xmm0
	vmovaps	%xmm0, 48(%rsp)
	vmovups	(%rcx), %xmm0
	leaq	64(%rsp), %rax
	vmovups	%xmm0, (%rax)
	shrxq	%r12, %rbx, %rax
	movl	%r12d, %ecx
	orl	$8388608, %ecx
	movl	%eax, (%rsp)
	shrl	$16, %ecx
	movb	%cl, 6(%rsp)
	movw	%r12w, 4(%rsp)
	movb	$3, 7(%rsp)
	movq	$0, 8(%rsp)
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 424(%rsp)
	vmovups	%ymm0, 400(%rsp)
	vmovups	%ymm0, 368(%rsp)
	vmovups	%ymm0, 336(%rsp)
	vmovups	%ymm0, 304(%rsp)
	vmovups	%ymm0, 272(%rsp)
	vmovups	%ymm0, 240(%rsp)
	vmovups	%ymm0, 208(%rsp)
	vmovups	%ymm0, 176(%rsp)
	vmovups	%ymm0, 144(%rsp)
	vmovups	%ymm0, 112(%rsp)
	movl	$16, %edx
	movq	%r15, %rdi
	leaq	32(%rsp), %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$16, %edx
	movq	%r15, %rdi
	movq	%rsp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%r13, %rdi
	movq	%r15, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$32, %edx
	movq	%r13, %rdi
	leaq	48(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%r15, %rdi
	movq	%r13, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	112(%rsp), %rcx
	movq	120(%rsp), %rdx
	incq	%r12
	addq	$16, %r14
	cmpq	$17, %r12
	jne	.LBB4_5
	xorq	16(%rsp), %rcx
	xorq	24(%rsp), %rdx
	xorl	%eax, %eax
	orq	%rcx, %rdx
	sete	%al
	jmp	.LBB4_7
.LBB4_8:
	xorl	%eax, %eax
.LBB4_7:
	addq	$3304, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end4:
	.size	xmss_verify, .Lfunc_end4-xmss_verify
	.cfi_endproc

	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt,"ax",@progbits
	.p2align	4
	.type	_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt,@function
_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt:
.Lfunc_begin5:
	.file	1 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/panicking.rs"
	.loc	1 60 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp0:
	.loc	1 80 14 prologue_end
	callq	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind
.Ltmp1:
.Lfunc_end5:
	.size	_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt, .Lfunc_end5-_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt
	.cfi_endproc

	.section	.text.unlikely._RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail,"ax",@progbits
	.p2align	4
	.type	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail,@function
_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail:
.Lfunc_begin6:
	.file	2 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/slice/index.rs"
	.loc	2 39 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp2:
	.file	3 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/panic.rs"
	.loc	3 177 9 prologue_end
	callq	_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt
.Ltmp3:
.Lfunc_end6:
	.size	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail, .Lfunc_end6-_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
	.cfi_endproc

	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core9panicking5panic,"ax",@progbits
	.p2align	4
	.type	_RNvNtCs1gUZZmupoa8_4core9panicking5panic,@function
_RNvNtCs1gUZZmupoa8_4core9panicking5panic:
.Lfunc_begin7:
	.loc	1 138 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp4:
	.loc	1 150 5 prologue_end
	callq	_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt
.Ltmp5:
.Lfunc_end7:
	.size	_RNvNtCs1gUZZmupoa8_4core9panicking5panic, .Lfunc_end7-_RNvNtCs1gUZZmupoa8_4core9panicking5panic
	.cfi_endproc

	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core6option13unwrap_failed,"ax",@progbits
	.p2align	4
	.type	_RNvNtCs1gUZZmupoa8_4core6option13unwrap_failed,@function
_RNvNtCs1gUZZmupoa8_4core6option13unwrap_failed:
.Lfunc_begin8:
	.file	4 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/option.rs"
	.loc	4 2247 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp6:
	.loc	4 2248 5 prologue_end
	callq	_RNvNtCs1gUZZmupoa8_4core9panicking5panic
.Ltmp7:
.Lfunc_end8:
	.size	_RNvNtCs1gUZZmupoa8_4core6option13unwrap_failed, .Lfunc_end8-_RNvNtCs1gUZZmupoa8_4core6option13unwrap_failed
	.cfi_endproc

	.section	.text._RNvCsndc0WgnAaH_9keccak2568keccak_f,"ax",@progbits
	.p2align	4
	.type	_RNvCsndc0WgnAaH_9keccak2568keccak_f,@function
_RNvCsndc0WgnAaH_9keccak2568keccak_f:
.Lfunc_begin9:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$104, %rsp
	.cfi_def_cfa_offset 160
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	(%rdi), %r12
	movq	8(%rdi), %rsi
	movq	40(%rdi), %rax
	movq	120(%rdi), %rcx
	movq	160(%rdi), %rdx
	movq	%rax, (%rsp)
	xorq	%r12, %rax
	movq	%rcx, -16(%rsp)
	movq	%rdx, -72(%rsp)
	xorq	%rdx, %rcx
	xorq	%rax, %rcx
	movq	48(%rdi), %rdx
	movq	88(%rdi), %rax
	movq	168(%rdi), %r8
	movq	%rdx, -128(%rsp)
	movq	%rsi, -8(%rsp)
	xorq	%rsi, %rdx
	movq	%rax, -80(%rsp)
	movq	%r8, -104(%rsp)
	xorq	%r8, %rax
	xorq	%rdx, %rax
	movq	16(%rdi), %rsi
	movq	56(%rdi), %rdx
	movq	96(%rdi), %r15
	movq	%rdx, -112(%rsp)
	movq	%rsi, 16(%rsp)
	xorq	%rsi, %rdx
	movq	136(%rdi), %r13
	movq	%r13, -56(%rsp)
	xorq	%r15, %r13
	xorq	%rdx, %r13
	movq	24(%rdi), %r10
	movq	64(%rdi), %rsi
	movq	%rsi, 8(%rsp)
	xorq	%r10, %rsi
	movq	104(%rdi), %r8
	movq	184(%rdi), %rdx
	movq	%rdx, -96(%rsp)
	movq	%r8, -88(%rsp)
	xorq	%r8, %rdx
	xorq	%rsi, %rdx
	movq	32(%rdi), %rsi
	movq	72(%rdi), %r8
	movq	%r8, -120(%rsp)
	movq	%rsi, -24(%rsp)
	xorq	%rsi, %r8
	movq	112(%rdi), %rsi
	movq	152(%rdi), %r9
	movq	%rsi, -32(%rsp)
	movq	%r9, -64(%rsp)
	xorq	%r9, %rsi
	xorq	%r8, %rsi
	movq	80(%rdi), %r8
	xorq	%r8, %rcx
	movq	128(%rdi), %r9
	xorq	%r9, %rax
	movq	176(%rdi), %r14
	xorq	%r14, %r13
	movq	144(%rdi), %r11
	xorq	%r11, %rdx
	movq	%rdi, 80(%rsp)
	movq	192(%rdi), %rbp
	xorq	%rbp, %rsi
	movl	$8, %edi
	movq	%rdi, 24(%rsp)
	.p2align	4
.LBB9_1:
	rorxq	$63, %rdx, %rbx
	xorq	%rax, %rbx
	rorxq	$63, %rax, %rax
	xorq	%rsi, %rax
	movq	%rax, 88(%rsp)
	rorxq	$63, %rsi, %rsi
	xorq	%r13, %rsi
	rorxq	$63, %r13, %r13
	xorq	%rcx, %r13
	rorxq	$63, %rcx, %rdi
	xorq	%rdx, %rdi
	xorq	%rax, %r12
	movq	-128(%rsp), %rax
	xorq	%r13, %rax
	rorxq	$20, %rax, %rax
	xorq	%rbx, %r15
	rorxq	$21, %r15, %rcx
	xorq	%rsi, %r11
	movq	%rsi, %r15
	rorxq	$43, %r11, %rdx
	xorq	%rdi, %rbp
	rorxq	$50, %rbp, %r11
	andnq	%r12, %r11, %rsi
	xorq	%rdx, %rsi
	movq	%rsi, -128(%rsp)
	andnq	%rdx, %rcx, %rsi
	andnq	%r11, %rdx, %rdx
	xorq	%rcx, %rdx
	movq	%rdx, 56(%rsp)
	andnq	%rcx, %rax, %rdx
	xorq	%rax, %rsi
	movq	%rsi, -40(%rsp)
	andnq	%rax, %r12, %rax
	xorq	%r11, %rax
	movq	%rax, 72(%rsp)
	leaq	.Lanon.209791f2b50441c1ef053a8e1f45ad98.9(%rip), %rcx
	movq	24(%rsp), %rax
	xorq	-8(%rax,%rcx), %rdx
	xorq	%r12, %rdx
	movq	%rdx, 96(%rsp)
	xorq	%r15, %r10
	rorxq	$36, %r10, %rax
	movq	-120(%rsp), %rcx
	xorq	%rdi, %rcx
	rorxq	$44, %rcx, %rcx
	movq	88(%rsp), %r10
	xorq	%r10, %r8
	rorxq	$61, %r8, %rdx
	xorq	%r13, %r9
	rorxq	$19, %r9, %r8
	xorq	%rbx, %r14
	rorxq	$3, %r14, %r9
	andnq	%rax, %r9, %rsi
	xorq	%r8, %rsi
	movq	%rsi, 48(%rsp)
	andnq	%r8, %rdx, %r11
	andnq	%r9, %r8, %rsi
	xorq	%rdx, %rsi
	movq	%rsi, 40(%rsp)
	andnq	%rdx, %rcx, %rdx
	xorq	%rax, %rdx
	movq	%rdx, 64(%rsp)
	xorq	%rcx, %r11
	movq	%r11, -48(%rsp)
	andnq	%rcx, %rax, %rax
	xorq	%r9, %rax
	movq	%rax, -120(%rsp)
	movq	-8(%rsp), %rax
	xorq	%r13, %rax
	rorxq	$63, %rax, %rax
	movq	-112(%rsp), %rcx
	xorq	%rbx, %rcx
	movq	%rbx, 32(%rsp)
	rorxq	$58, %rcx, %rcx
	movq	-88(%rsp), %rdx
	xorq	%r15, %rdx
	rorxq	$39, %rdx, %rdx
	movq	-64(%rsp), %rsi
	xorq	%rdi, %rsi
	rorxq	$56, %rsi, %r8
	movq	-72(%rsp), %rsi
	xorq	%r10, %rsi
	rorxq	$46, %rsi, %r9
	andnq	%rax, %r9, %r12
	xorq	%r8, %r12
	movq	%r12, -88(%rsp)
	andnq	%r8, %rdx, %r14
	andnq	%r9, %r8, %r11
	xorq	%rdx, %r11
	andnq	%rdx, %rcx, %rdx
	xorq	%rax, %rdx
	movq	%rdx, -112(%rsp)
	xorq	%rcx, %r14
	movq	%r14, -72(%rsp)
	andnq	%rcx, %rax, %rbp
	xorq	%r9, %rbp
	movq	%rbp, -64(%rsp)
	movq	-24(%rsp), %rax
	xorq	%rdi, %rax
	rorxq	$37, %rax, %rax
	movq	(%rsp), %rcx
	xorq	%r10, %rcx
	rorxq	$28, %rcx, %rcx
	movq	-80(%rsp), %rdx
	xorq	%r13, %rdx
	rorxq	$54, %rdx, %rdx
	movq	-56(%rsp), %rsi
	xorq	%rbx, %rsi
	rorxq	$49, %rsi, %r9
	movq	-96(%rsp), %rsi
	xorq	%r15, %rsi
	rorxq	$8, %rsi, %rsi
	andnq	%rax, %rsi, %r8
	xorq	%r9, %r8
	andnq	%r9, %rdx, %rbx
	andnq	%rsi, %r9, %r9
	xorq	%rdx, %r9
	movq	%r9, -56(%rsp)
	andnq	%rdx, %rcx, %rdx
	xorq	%rax, %rdx
	movq	%rdx, -96(%rsp)
	xorq	%rcx, %rbx
	andnq	%rcx, %rax, %rax
	xorq	%rsi, %rax
	movq	%rax, %rdx
	movq	%rax, -80(%rsp)
	movq	-40(%rsp), %rax
	xorq	-48(%rsp), %rax
	xorq	%rbx, %r14
	xorq	%rax, %r14
	movq	56(%rsp), %rax
	xorq	40(%rsp), %rax
	movq	%r11, %rsi
	xorq	%r9, %rsi
	xorq	%rax, %rsi
	movq	-128(%rsp), %rax
	xorq	48(%rsp), %rax
	movq	%r12, %rcx
	xorq	%r8, %rcx
	xorq	%rax, %rcx
	movq	72(%rsp), %rax
	xorq	-120(%rsp), %rax
	xorq	%rdx, %rbp
	xorq	%rax, %rbp
	movq	32(%rsp), %rax
	xorq	16(%rsp), %rax
	xorq	8(%rsp), %r15
	xorq	-32(%rsp), %rdi
	xorq	-16(%rsp), %r10
	xorq	-104(%rsp), %r13
	rorxq	$2, %rax, %rax
	rorxq	$9, %r15, %rdx
	rorxq	$25, %rdi, %r9
	rorxq	$23, %r10, %rdi
	rorxq	$62, %r13, %r10
	andnq	%rax, %r10, %r13
	xorq	%rdi, %r13
	andnq	%rdi, %r9, %r15
	andnq	%r10, %rdi, %rdi
	xorq	%r9, %rdi
	andnq	%r9, %rdx, %r9
	xorq	%rax, %r9
	xorq	%rdx, %r15
	movq	%r15, 32(%rsp)
	andnq	%rdx, %rax, %rax
	xorq	%r10, %rax
	movq	64(%rsp), %rdx
	xorq	-112(%rsp), %rdx
	xorq	-96(%rsp), %rdx
	xorq	%r9, %rdx
	movq	96(%rsp), %r12
	xorq	%r12, %rdx
	xorq	%r15, %r14
	xorq	%rdi, %rsi
	xorq	%r13, %rcx
	xorq	%rax, %rbp
	rorxq	$63, %rcx, %r10
	xorq	%r14, %r10
	movq	%r10, %r15
	movq	%r10, -104(%rsp)
	rorxq	$63, %r14, %r14
	xorq	%rbp, %r14
	rorxq	$63, %rbp, %rbp
	xorq	%rsi, %rbp
	rorxq	$63, %rsi, %r10
	xorq	%rdx, %r10
	rorxq	$63, %rdx, %rsi
	xorq	%rcx, %rsi
	movq	%r12, %rdx
	xorq	%r14, %rdx
	movq	-48(%rsp), %rcx
	xorq	%r10, %rcx
	rorxq	$20, %rcx, %rcx
	xorq	%r15, %r11
	rorxq	$21, %r11, %r11
	xorq	%rbp, %r8
	rorxq	$43, %r8, %r8
	xorq	%rsi, %rax
	rorxq	$50, %rax, %rax
	andnq	%rdx, %rax, %r15
	xorq	%r8, %r15
	movq	%r15, -48(%rsp)
	andnq	%r8, %r11, %r15
	andnq	%rax, %r8, %r8
	xorq	%r11, %r8
	movq	%r8, 16(%rsp)
	andnq	%r11, %rcx, %r12
	xorq	%rcx, %r15
	movq	%r15, -8(%rsp)
	andnq	%rcx, %rdx, %r11
	movq	24(%rsp), %rcx
	leaq	.Lanon.209791f2b50441c1ef053a8e1f45ad98.9(%rip), %r8
	xorq	(%rcx,%r8), %r12
	xorq	%rax, %r11
	movq	%r11, -24(%rsp)
	xorq	%rdx, %r12
	movq	-128(%rsp), %rax
	xorq	%rbp, %rax
	rorxq	$36, %rax, %rax
	movq	-120(%rsp), %rcx
	xorq	%rsi, %rcx
	rorxq	$44, %rcx, %rcx
	movq	-112(%rsp), %r8
	xorq	%r14, %r8
	rorxq	$61, %r8, %r8
	xorq	%r10, %rbx
	rorxq	$19, %rbx, %r11
	movq	-104(%rsp), %rbx
	xorq	%rbx, %rdi
	rorxq	$3, %rdi, %rdi
	andnq	%rax, %rdi, %rdx
	xorq	%r11, %rdx
	movq	%rdx, 8(%rsp)
	andnq	%r11, %r8, %r15
	andnq	%rdi, %r11, %rdx
	xorq	%r8, %rdx
	movq	%rdx, -112(%rsp)
	andnq	%r8, %rcx, %rdx
	xorq	%rax, %rdx
	movq	%rdx, (%rsp)
	xorq	%rcx, %r15
	movq	%r15, -128(%rsp)
	andnq	%rcx, %rax, %rax
	xorq	%rdi, %rax
	movq	%rax, -120(%rsp)
	movq	-40(%rsp), %rax
	xorq	%r10, %rax
	rorxq	$63, %rax, %rax
	movq	40(%rsp), %rcx
	xorq	%rbx, %rcx
	rorxq	$58, %rcx, %rcx
	movq	-88(%rsp), %rdi
	xorq	%rbp, %rdi
	rorxq	$39, %rdi, %rdi
	movq	-80(%rsp), %r8
	xorq	%rsi, %r8
	rorxq	$56, %r8, %r8
	xorq	%r14, %r9
	rorxq	$46, %r9, %r9
	andnq	%rax, %r9, %rdx
	xorq	%r8, %rdx
	movq	%rdx, -88(%rsp)
	andnq	%r8, %rdi, %r11
	andnq	%r9, %r8, %rdx
	xorq	%rdi, %rdx
	movq	%rdx, -40(%rsp)
	andnq	%rdi, %rcx, %r8
	xorq	%rax, %r8
	xorq	%rcx, %r11
	movq	%r11, -80(%rsp)
	andnq	%rcx, %rax, %rax
	xorq	%r9, %rax
	movq	%rax, -32(%rsp)
	movq	72(%rsp), %rax
	xorq	%rsi, %rax
	rorxq	$37, %rax, %rax
	movq	64(%rsp), %rcx
	xorq	%r14, %rcx
	rorxq	$28, %rcx, %rcx
	movq	-72(%rsp), %rdi
	xorq	%r10, %rdi
	rorxq	$54, %rdi, %rdi
	movq	-56(%rsp), %r9
	xorq	%rbx, %r9
	rorxq	$49, %r9, %rbx
	xorq	%rbp, %r13
	rorxq	$8, %r13, %r13
	andnq	%rax, %r13, %r11
	xorq	%rbx, %r11
	andnq	%rbx, %rdi, %r9
	andnq	%r13, %rbx, %rbx
	xorq	%rdi, %rbx
	andnq	%rdi, %rcx, %rdi
	xorq	%rax, %rdi
	movq	%rdi, -16(%rsp)
	xorq	%rcx, %r9
	andnq	%rcx, %rax, %r15
	xorq	%r13, %r15
	movq	16(%rsp), %rax
	xorq	-112(%rsp), %rax
	movq	%rdx, %r13
	movq	%rbx, -56(%rsp)
	xorq	%rbx, %r13
	xorq	%rax, %r13
	movq	-104(%rsp), %rax
	xorq	56(%rsp), %rax
	xorq	48(%rsp), %rbp
	xorq	-64(%rsp), %rsi
	xorq	-96(%rsp), %r14
	xorq	32(%rsp), %r10
	rorxq	$2, %rax, %rax
	rorxq	$9, %rbp, %rcx
	rorxq	$25, %rsi, %rdx
	rorxq	$23, %r14, %rdi
	rorxq	$62, %r10, %rsi
	andnq	%rax, %rsi, %rbx
	xorq	%rdi, %rbx
	andnq	%rdi, %rdx, %r10
	andnq	%rsi, %rdi, %r14
	xorq	%rdx, %r14
	andnq	%rdx, %rcx, %rdi
	xorq	%rax, %rdi
	xorq	%rcx, %r10
	andnq	%rcx, %rax, %rbp
	xorq	%rsi, %rbp
	movq	-8(%rsp), %rcx
	xorq	-128(%rsp), %rcx
	xorq	-80(%rsp), %rcx
	movq	%r9, %rax
	movq	%r10, -104(%rsp)
	xorq	%r10, %rax
	movq	-48(%rsp), %r10
	xorq	%rcx, %rax
	movq	8(%rsp), %rcx
	xorq	-88(%rsp), %rcx
	xorq	%r10, %rcx
	movq	%r11, %rdx
	movq	%rbx, -96(%rsp)
	xorq	%rbx, %rdx
	xorq	%rcx, %rdx
	movq	-24(%rsp), %rcx
	xorq	-32(%rsp), %rcx
	xorq	-120(%rsp), %rcx
	movq	%r15, -64(%rsp)
	movq	%r15, %rsi
	movq	-40(%rsp), %r15
	xorq	%rbp, %rsi
	xorq	%rcx, %rsi
	movq	(%rsp), %rcx
	xorq	%r8, %rcx
	xorq	-16(%rsp), %rcx
	movq	%rdi, -72(%rsp)
	xorq	%rdi, %rcx
	xorq	%r12, %rcx
	xorq	%r14, %r13
	movq	24(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 24(%rsp)
	cmpq	$200, %rdi
	jne	.LBB9_1
	movq	80(%rsp), %rax
	movq	%r12, (%rax)
	movq	-128(%rsp), %rcx
	movq	%rcx, 48(%rax)
	movq	%r10, 24(%rax)
	movq	-120(%rsp), %rcx
	movq	%rcx, 72(%rax)
	movq	-8(%rsp), %rcx
	movq	%rcx, 8(%rax)
	movq	-112(%rsp), %rcx
	movq	%rcx, 56(%rax)
	movq	-72(%rsp), %rcx
	movq	%rcx, 160(%rax)
	movq	-24(%rsp), %rcx
	movq	%rcx, 32(%rax)
	movq	(%rsp), %rcx
	movq	%rcx, 40(%rax)
	movq	-80(%rsp), %rcx
	movq	%rcx, 88(%rax)
	movq	-56(%rsp), %rcx
	movq	%rcx, 136(%rax)
	movq	-96(%rsp), %rcx
	movq	%rcx, 184(%rax)
	movq	16(%rsp), %rcx
	movq	%rcx, 16(%rax)
	movq	8(%rsp), %rcx
	movq	%rcx, 64(%rax)
	movq	-32(%rsp), %rcx
	movq	%rcx, 112(%rax)
	movq	-16(%rsp), %rcx
	movq	%rcx, 120(%rax)
	movq	-104(%rsp), %rcx
	movq	%rcx, 168(%rax)
	movq	%r8, 80(%rax)
	movq	%r15, 96(%rax)
	movq	-88(%rsp), %rcx
	movq	%rcx, 104(%rax)
	movq	%r9, 128(%rax)
	movq	%r11, 144(%rax)
	movq	-64(%rsp), %rcx
	movq	%rcx, 152(%rax)
	movq	%r14, 176(%rax)
	movq	%rbp, 192(%rax)
	addq	$104, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end9:
	.size	_RNvCsndc0WgnAaH_9keccak2568keccak_f, .Lfunc_end9-_RNvCsndc0WgnAaH_9keccak2568keccak_f
	.cfi_endproc

	.section	.text._RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update,"ax",@progbits
	.p2align	4
	.type	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update,@function
_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update:
.Lfunc_begin10:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	pushq	%rax
	.cfi_def_cfa_offset 64
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %rbx
	movq	%rsi, %r15
	movq	%rdi, %r14
	leaq	200(%rdi), %r13
	movq	336(%rdi), %rdi
	movq	memcpy@GOTPCREL(%rip), %rbp
	jmp	.LBB10_1
	.p2align	4
.LBB10_5:
	subq	%r12, %rbx
	addq	%r12, %r15
	testq	%rbx, %rbx
	je	.LBB10_6
.LBB10_1:
	movl	$136, %r12d
	subq	%rdi, %r12
	cmpq	%r12, %rbx
	cmovbq	%rbx, %r12
	leaq	(%r12,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB10_7
	cmpq	$137, %rsi
	jae	.LBB10_7
	addq	%r13, %rdi
	movq	%r15, %rsi
	movq	%r12, %rdx
	callq	*%rbp
	movq	336(%r14), %rdi
	addq	%r12, %rdi
	movq	%rdi, 336(%r14)
	cmpq	$136, %rdi
	jne	.LBB10_5
	movq	328(%r14), %rax
	vmovups	(%r14), %ymm0
	vmovups	32(%r14), %ymm1
	vmovups	64(%r14), %ymm2
	vmovups	96(%r14), %ymm3
	vxorps	200(%r14), %ymm0, %ymm0
	vmovups	%ymm0, (%r14)
	vxorps	232(%r14), %ymm1, %ymm0
	vmovups	%ymm0, 32(%r14)
	vxorps	264(%r14), %ymm2, %ymm0
	vmovups	%ymm0, 64(%r14)
	vxorps	296(%r14), %ymm3, %ymm0
	vmovups	%ymm0, 96(%r14)
	xorq	%rax, 128(%r14)
	movq	%r14, %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 336(%r14)
	xorl	%edi, %edi
	jmp	.LBB10_5
.LBB10_6:
	movq	%r14, %rax
	addq	$8, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.LBB10_7:
	.cfi_def_cfa_offset 64
	movl	$136, %edx
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.Lfunc_end10:
	.size	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update, .Lfunc_end10-_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	.cfi_endproc

	.section	.text._RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize,"ax",@progbits
	.p2align	4
	.type	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize,@function
_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize:
.Lfunc_begin11:
	.cfi_startproc
	pushq	%r14
	.cfi_def_cfa_offset 16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	subq	$344, %rsp
	.cfi_def_cfa_offset 368
	.cfi_offset %rbx, -24
	.cfi_offset %r14, -16
	movq	192(%rsi), %rax
	movq	%rax, 336(%rsp)
	vmovups	160(%rsi), %ymm0
	vmovups	%ymm0, 304(%rsp)
	vmovups	128(%rsi), %ymm0
	vmovups	%ymm0, 272(%rsp)
	vmovups	(%rsi), %ymm0
	vmovups	32(%rsi), %ymm1
	vmovups	64(%rsi), %ymm2
	vmovups	96(%rsi), %ymm3
	vmovups	%ymm3, 240(%rsp)
	vmovups	%ymm2, 208(%rsp)
	vmovups	%ymm1, 176(%rsp)
	vmovups	%ymm0, 144(%rsp)
	movq	336(%rsi), %r14
	cmpq	$137, %r14
	jae	.LBB11_3
	cmpq	$136, %r14
	je	.LBB11_4
	movq	%rdi, %rbx
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 96(%rsp)
	vmovups	%ymm0, 64(%rsp)
	vmovups	%ymm0, 32(%rsp)
	addq	$200, %rsi
	vmovups	%ymm0, (%rsp)
	movq	$0, 128(%rsp)
	movq	%rsp, %rdi
	movq	%r14, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, (%rsp,%r14)
	xorb	$-128, 135(%rsp)
	vmovups	144(%rsp), %ymm0
	vmovups	176(%rsp), %ymm1
	vmovups	208(%rsp), %ymm2
	vmovups	240(%rsp), %ymm3
	vxorps	(%rsp), %ymm0, %ymm0
	vxorps	32(%rsp), %ymm1, %ymm1
	vxorps	64(%rsp), %ymm2, %ymm2
	vxorps	96(%rsp), %ymm3, %ymm3
	vmovups	%ymm0, 144(%rsp)
	vmovups	%ymm1, 176(%rsp)
	vmovups	%ymm2, 208(%rsp)
	vmovups	%ymm3, 240(%rsp)
	movq	128(%rsp), %rax
	xorq	%rax, 272(%rsp)
	leaq	144(%rsp), %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	vmovups	144(%rsp), %ymm0
	vmovups	%ymm0, (%rbx)
	addq	$344, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	vzeroupper
	retq
.LBB11_3:
	.cfi_def_cfa_offset 368
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%r14, %rsi
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB11_4:
	vzeroupper
	callq	_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt
.Lfunc_end11:
	.size	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize, .Lfunc_end11-_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	.cfi_endproc

	.section	.text._RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read,"ax",@progbits
	.p2align	4
	.type	_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read,@function
_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read:
.Lfunc_begin12:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$1880, %rsp
	.cfi_def_cfa_offset 1936
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	8(%rsi), %r12
	cmpq	$15, %r12
	jbe	.LBB12_22
	movq	%rsi, %r14
	leaq	16(%rsp), %rsi
	movq	(%r14), %r11
	leaq	-16(%r12), %rax
	shrq	$4, %rax
	xorl	%ecx, %ecx
	movq	%rax, %rdx
	xorl	%r10d, %r10d
	.p2align	4
.LBB12_2:
	testq	%rdx, %rdx
	je	.LBB12_22
	movq	%r12, %rbx
	leaq	(%r11,%rcx), %r13
	addq	$16, %r13
	leaq	32(%r11,%rcx), %r8
	addq	$-32, %r12
	movq	%r8, (%r14)
	movq	%r12, 8(%r14)
	vmovups	(%r13), %xmm0
	vmovups	%xmm0, (%rsi,%rcx)
	leaq	1(%r10), %r9
	cmpq	%rax, %r9
	je	.LBB12_22
	leaq	(%r11,%rcx), %r15
	addq	$48, %r15
	leaq	-48(%rbx), %rbp
	movq	%r15, (%r14)
	movq	%rbp, 8(%r14)
	vmovups	(%r8), %xmm0
	vmovups	%xmm0, 16(%rsi,%rcx)
	addq	$2, %r10
	addq	$32, %rcx
	addq	$-2, %rdx
	cmpq	$58, %r10
	jne	.LBB12_2
	movq	%r11, (%rsp)
	movq	%rdi, 8(%rsp)
	leaq	952(%rsp), %rdi
	movl	$928, %edx
	callq	*memcpy@GOTPCREL(%rip)
	cmpq	$15, %rbp
	jbe	.LBB12_22
	vmovups	(%r15), %xmm0
	vmovaps	%xmm0, 16(%rsp)
	andq	$-16, %rbp
	cmpq	$16, %rbp
	je	.LBB12_22
	vmovups	48(%r13), %xmm0
	vmovaps	%xmm0, 32(%rsp)
	cmpq	$32, %rbp
	je	.LBB12_22
	vmovups	64(%r13), %xmm0
	vmovaps	%xmm0, 48(%rsp)
	cmpq	$48, %rbp
	je	.LBB12_22
	vmovups	80(%r13), %xmm0
	vmovaps	%xmm0, 64(%rsp)
	cmpq	$64, %rbp
	je	.LBB12_22
	vmovups	96(%r13), %xmm0
	vmovaps	%xmm0, 80(%rsp)
	cmpq	$80, %rbp
	je	.LBB12_22
	vmovups	112(%r13), %xmm0
	vmovaps	%xmm0, 96(%rsp)
	cmpq	$96, %rbp
	je	.LBB12_22
	vmovups	128(%r13), %xmm0
	vmovaps	%xmm0, 112(%rsp)
	cmpq	$112, %rbp
	je	.LBB12_22
	vmovups	144(%r13), %xmm0
	vmovaps	%xmm0, 128(%rsp)
	andq	$-16, %r12
	cmpq	$144, %r12
	je	.LBB12_22
	vmovups	160(%r13), %xmm0
	vmovaps	%xmm0, 144(%rsp)
	cmpq	$144, %rbp
	je	.LBB12_22
	vmovups	176(%r13), %xmm0
	vmovaps	%xmm0, 160(%rsp)
	cmpq	$160, %rbp
	je	.LBB12_22
	vmovups	192(%r13), %xmm0
	vmovaps	%xmm0, 176(%rsp)
	cmpq	$176, %rbp
	je	.LBB12_22
	vmovups	208(%r13), %xmm0
	vmovaps	%xmm0, 192(%rsp)
	cmpq	$192, %rbp
	je	.LBB12_22
	vmovups	224(%r13), %xmm0
	vmovaps	%xmm0, 208(%rsp)
	cmpq	$208, %rbp
	je	.LBB12_22
	vmovups	240(%r13), %xmm0
	vmovaps	%xmm0, 224(%rsp)
	cmpq	$224, %rbp
	je	.LBB12_22
	vmovups	256(%r13), %xmm0
	vmovaps	%xmm0, 240(%rsp)
	cmpq	$240, %rbp
	je	.LBB12_22
	addq	$-16, %rbx
	leaq	288(%r13), %rax
	addq	$-288, %rbx
	movq	%rax, (%r14)
	movq	%rbx, 8(%r14)
	vmovups	272(%r13), %xmm0
	vmovaps	%xmm0, 256(%rsp)
	vmovups	208(%rsp), %ymm0
	movq	8(%rsp), %rdi
	vmovups	%ymm0, 192(%rdi)
	vmovups	176(%rsp), %ymm0
	vmovups	%ymm0, 160(%rdi)
	vmovups	144(%rsp), %ymm0
	vmovups	%ymm0, 128(%rdi)
	vmovups	16(%rsp), %ymm0
	vmovups	48(%rsp), %ymm1
	vmovups	80(%rsp), %ymm2
	vmovups	112(%rsp), %ymm3
	vmovups	%ymm3, 96(%rdi)
	vmovups	%ymm2, 64(%rdi)
	vmovups	%ymm1, 32(%rdi)
	vmovups	%ymm0, (%rdi)
	vmovups	240(%rsp), %xmm0
	vmovups	%xmm0, 224(%rdi)
	vmovups	256(%rsp), %xmm0
	vmovups	%xmm0, 240(%rdi)
	movq	(%rsp), %rax
	vmovups	(%rax), %xmm0
	vmovups	%xmm0, 1184(%rdi)
	addq	$256, %rdi
	leaq	952(%rsp), %rsi
	movl	$928, %edx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	addq	$1880, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.LBB12_22:
	.cfi_def_cfa_offset 1936
	callq	_RNvNtCs1gUZZmupoa8_4core6option13unwrap_failed
.Lfunc_end12:
	.size	_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read, .Lfunc_end12-_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read
	.cfi_endproc

	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4, 0x0
.LCPI13_0:
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI13_1:
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI13_2:
	.zero	1
	.zero	1
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI13_6:
	.byte	0
	.byte	0
	.byte	0
	.byte	8
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.section	.rodata.cst8,"aM",@progbits,8
	.p2align	3, 0x0
.LCPI13_3:
	.quad	217020518514230019
	.section	.rodata.cst4,"aM",@progbits,4
	.p2align	2, 0x0
.LCPI13_4:
	.byte	0
	.byte	0
	.byte	0
	.byte	8
.LCPI13_5:
	.byte	0
	.byte	8
	.byte	0
	.byte	0
	.section	.text._RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf,"ax",@progbits
	.p2align	4
	.type	_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf,@function
_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf:
.Lfunc_begin13:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$3288, %rsp
	.cfi_def_cfa_offset 3344
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r14
	movq	%r8, %r15
	movq	%rdi, %r13
	movq	3344(%rsp), %rbx
	movl	%ecx, 12(%rsp)
	movl	%ecx, 2336(%rsp)
	movq	%rdx, %rbp
	movl	%edx, %eax
	shll	$7, %eax
	movb	%al, 2342(%rsp)
	movw	$0, 2340(%rsp)
	movb	$12, 2343(%rsp)
	movq	$0, 2344(%rsp)
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 1632(%rsp)
	vmovups	%ymm0, 1664(%rsp)
	vmovups	%ymm0, 1696(%rsp)
	vmovups	%ymm0, 1728(%rsp)
	vmovups	%ymm0, 1760(%rsp)
	vmovups	%ymm0, 1792(%rsp)
	vmovups	%ymm0, 1824(%rsp)
	vmovups	%ymm0, 1856(%rsp)
	vmovups	%ymm0, 1888(%rsp)
	vmovups	%ymm0, 1920(%rsp)
	vmovups	%ymm0, 1944(%rsp)
	leaq	1632(%rsp), %r12
	movl	$16, %edx
	movq	%r12, %rdi
	movq	%rsi, 24(%rsp)
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2336(%rsp), %rsi
	movl	$16, %edx
	movq	%r12, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%r12, %rdi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$16, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2336(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	2344(%rsp), %rax
	movq	%rax, %rcx
	shrq	$52, %rcx
	jne	.LBB13_23
	movq	2336(%rsp), %rcx
	movabsq	$1501199875790165, %rdx
	andq	%rax, %rdx
	movabsq	$6148914691236517205, %rsi
	andq	%rcx, %rsi
	popcntq	%rsi, %rsi
	popcntq	%rdx, %rdx
	addl	%esi, %edx
	movabsq	$3002399751580330, %rsi
	andq	%rax, %rsi
	movabsq	$-6148914691236517206, %rdi
	andq	%rcx, %rdi
	popcntq	%rdi, %rdi
	popcntq	%rsi, %rsi
	addl	%edi, %esi
	leal	(%rdx,%rsi,2), %edx
	cmpl	$106, %edx
	jne	.LBB13_23
	movq	%r13, 48(%rsp)
	movq	3352(%rsp), %r15
	movq	%rcx, %rdx
	shrdq	$2, %rax, %rdx
	movq	%rcx, %rsi
	shrdq	$4, %rax, %rsi
	movq	%rcx, %rdi
	shrdq	$6, %rax, %rdi
	movq	%rcx, %r8
	shrdq	$8, %rax, %r8
	movq	%rcx, %r9
	shrdq	$10, %rax, %r9
	movq	%rcx, %r10
	shrdq	$12, %rax, %r10
	movq	%rcx, %r11
	shrdq	$14, %rax, %r11
	vmovq	%r11, %xmm0
	vmovq	%r10, %xmm1
	vpunpcklqdq	%xmm0, %xmm1, %xmm0
	vpbroadcastd	.LCPI13_4(%rip), %xmm2
	vpshufb	%xmm2, %xmm0, %xmm0
	vmovq	%r9, %xmm1
	vmovq	%r8, %xmm3
	vpunpcklqdq	%xmm1, %xmm3, %xmm3
	vpbroadcastd	.LCPI13_5(%rip), %xmm1
	vpshufb	%xmm1, %xmm3, %xmm3
	vpblendw	$8, %xmm0, %xmm3, %xmm3
	vmovq	%rdi, %xmm0
	vmovq	%rsi, %xmm4
	vpunpcklqdq	%xmm0, %xmm4, %xmm4
	vmovd	.LCPI13_6(%rip), %xmm0
	vpshufb	%xmm0, %xmm4, %xmm4
	vmovq	%rdx, %xmm5
	vmovq	%rcx, %xmm6
	vpunpcklbw	%xmm5, %xmm6, %xmm5
	vpblendw	$2, %xmm4, %xmm5, %xmm4
	vpblendd	$2, %xmm3, %xmm4, %xmm3
	movq	%rcx, %rdx
	shrdq	$36, %rax, %rdx
	movq	%rcx, %rsi
	shrdq	$38, %rax, %rsi
	movq	%rcx, %rdi
	shrdq	$32, %rax, %rdi
	movq	%rcx, %r8
	shrdq	$34, %rax, %r8
	movq	%rcx, %r9
	shrdq	$40, %rax, %r9
	movq	%rcx, %r10
	shrdq	$42, %rax, %r10
	movq	%rcx, %r11
	shrdq	$44, %rax, %r11
	movq	%rcx, %rbx
	shrdq	$46, %rax, %rbx
	vmovq	%rbx, %xmm4
	vmovq	%r11, %xmm5
	vpunpcklqdq	%xmm4, %xmm5, %xmm4
	vpshufb	%xmm2, %xmm4, %xmm4
	vmovq	%r10, %xmm5
	vmovq	%r9, %xmm6
	vpunpcklqdq	%xmm5, %xmm6, %xmm5
	vpshufb	%xmm1, %xmm5, %xmm5
	vpblendw	$8, %xmm4, %xmm5, %xmm4
	vmovq	%r8, %xmm5
	vmovq	%rdi, %xmm6
	vpunpcklbw	%xmm5, %xmm6, %xmm5
	vmovq	%rsi, %xmm6
	vmovq	%rdx, %xmm7
	vpunpcklqdq	%xmm6, %xmm7, %xmm6
	vpshufb	%xmm0, %xmm6, %xmm6
	vpblendw	$2, %xmm6, %xmm5, %xmm5
	vpblendd	$2, %xmm4, %xmm5, %xmm4
	movq	%rcx, %rdx
	shrdq	$52, %rax, %rdx
	movq	%rcx, %rsi
	shrdq	$54, %rax, %rsi
	movq	%rcx, %rdi
	shrdq	$48, %rax, %rdi
	movq	%rcx, %r8
	shrdq	$50, %rax, %r8
	movq	%rcx, %r9
	shrdq	$56, %rax, %r9
	movq	%rcx, %r10
	shrdq	$58, %rax, %r10
	movq	%rcx, %r11
	shrdq	$60, %rax, %r11
	movq	%rcx, %rbx
	shrdq	$62, %rax, %rbx
	vmovq	%rbx, %xmm5
	vmovq	%r11, %xmm6
	vpunpcklqdq	%xmm5, %xmm6, %xmm5
	vpshufb	%xmm2, %xmm5, %xmm5
	vmovq	%r10, %xmm6
	vmovq	%r9, %xmm7
	vpunpcklqdq	%xmm6, %xmm7, %xmm6
	vpshufb	%xmm1, %xmm6, %xmm6
	vpblendw	$8, %xmm5, %xmm6, %xmm5
	vmovq	%r8, %xmm6
	vmovq	%rdi, %xmm7
	vpunpcklbw	%xmm6, %xmm7, %xmm6
	vmovq	%rsi, %xmm7
	vmovq	%rdx, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpshufb	%xmm0, %xmm7, %xmm7
	vpblendw	$2, %xmm7, %xmm6, %xmm6
	vpblendd	$2, %xmm5, %xmm6, %xmm5
	vinserti128	$1, %xmm5, %ymm4, %ymm4
	movq	%rcx, %rdx
	shrdq	$20, %rax, %rdx
	movq	%rcx, %rsi
	shrdq	$22, %rax, %rsi
	movq	%rcx, %rdi
	shrdq	$16, %rax, %rdi
	movq	%rcx, %r8
	shrdq	$18, %rax, %r8
	movq	%rcx, %r9
	shrdq	$24, %rax, %r9
	movq	%rcx, %r10
	shrdq	$26, %rax, %r10
	movq	%rcx, %r11
	shrdq	$28, %rax, %r11
	shrdq	$30, %rax, %rcx
	vmovq	%rcx, %xmm5
	vmovq	%r11, %xmm6
	vpunpcklqdq	%xmm5, %xmm6, %xmm5
	vpshufb	%xmm2, %xmm5, %xmm5
	vmovq	%r10, %xmm6
	vmovq	%r9, %xmm7
	vpunpcklqdq	%xmm6, %xmm7, %xmm6
	vpshufb	%xmm1, %xmm6, %xmm6
	vpblendw	$8, %xmm5, %xmm6, %xmm5
	vmovq	%r8, %xmm6
	vmovq	%rdi, %xmm7
	vpunpcklbw	%xmm6, %xmm7, %xmm6
	vmovq	%rsi, %xmm7
	vmovq	%rdx, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpshufb	%xmm0, %xmm7, %xmm7
	vpblendw	$2, %xmm7, %xmm6, %xmm6
	vpblendd	$2, %xmm5, %xmm6, %xmm5
	vinserti128	$1, %xmm5, %ymm3, %ymm3
	vpunpcklqdq	%ymm4, %ymm3, %ymm3
	vpermq	$216, %ymm3, %ymm4
	vpbroadcastq	.LCPI13_3(%rip), %ymm3
	vpand	%ymm3, %ymm4, %ymm4
	vmovdqu	%ymm4, 224(%rsp)
	vmovq	%rax, %xmm4
	vpsrlq	$14, %xmm4, %xmm5
	vpsrlq	$12, %xmm4, %xmm6
	vpunpcklqdq	%xmm5, %xmm6, %xmm5
	vpshufb	%xmm2, %xmm5, %xmm5
	vpsrlq	$10, %xmm4, %xmm6
	vpsrlq	$8, %xmm4, %xmm7
	vpunpcklqdq	%xmm6, %xmm7, %xmm6
	vpshufb	%xmm1, %xmm6, %xmm6
	vpblendw	$8, %xmm5, %xmm6, %xmm5
	vpsrlq	$2, %xmm4, %xmm6
	vpunpcklbw	%xmm6, %xmm4, %xmm6
	vpsrlq	$6, %xmm4, %xmm7
	vpsrlq	$4, %xmm4, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpshufb	%xmm0, %xmm7, %xmm7
	vpblendw	$2, %xmm7, %xmm6, %xmm6
	vpblendd	$2, %xmm5, %xmm6, %xmm5
	vpsrlq	$30, %xmm4, %xmm6
	vpsrlq	$28, %xmm4, %xmm7
	vpunpcklqdq	%xmm6, %xmm7, %xmm6
	vpshufb	%xmm2, %xmm6, %xmm6
	vpsrlq	$26, %xmm4, %xmm7
	vpsrlq	$24, %xmm4, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpshufb	%xmm1, %xmm7, %xmm7
	vpblendw	$8, %xmm6, %xmm7, %xmm6
	vpsrlq	$18, %xmm4, %xmm7
	vpsrlq	$16, %xmm4, %xmm8
	vpunpcklbw	%xmm7, %xmm8, %xmm7
	vpsrlq	$22, %xmm4, %xmm8
	vpsrlq	$20, %xmm4, %xmm4
	vpunpcklqdq	%xmm8, %xmm4, %xmm4
	vpshufb	%xmm0, %xmm4, %xmm4
	vpblendw	$2, %xmm4, %xmm7, %xmm4
	vpblendd	$2, %xmm6, %xmm4, %xmm4
	vpunpcklqdq	%xmm4, %xmm5, %xmm4
	vpand	%xmm3, %xmm4, %xmm4
	vmovdqu	%xmm4, 256(%rsp)
	movq	%rax, %rcx
	shrq	$36, %rcx
	movq	%rax, %rdx
	shrq	$38, %rdx
	movq	%rax, %rsi
	shrq	$32, %rsi
	movq	%rax, %rdi
	shrq	$34, %rdi
	movq	%rax, %r8
	shrq	$40, %r8
	movq	%rax, %r9
	shrq	$42, %r9
	movq	%rax, %r10
	shrq	$44, %r10
	movq	%rax, %r11
	shrq	$46, %r11
	vmovd	%r11d, %xmm4
	vmovd	%r10d, %xmm5
	vpunpcklqdq	%xmm4, %xmm5, %xmm4
	vpshufb	%xmm2, %xmm4, %xmm2
	vmovd	%r9d, %xmm4
	vmovd	%r8d, %xmm5
	vpunpcklqdq	%xmm4, %xmm5, %xmm4
	vpshufb	%xmm1, %xmm4, %xmm1
	vpblendw	$8, %xmm2, %xmm1, %xmm1
	vmovd	%edi, %xmm2
	vmovd	%esi, %xmm4
	vpunpcklbw	%xmm2, %xmm4, %xmm2
	vmovd	%edx, %xmm4
	vmovd	%ecx, %xmm5
	vpunpcklqdq	%xmm4, %xmm5, %xmm4
	vpshufb	%xmm0, %xmm4, %xmm0
	vpblendw	$2, %xmm0, %xmm2, %xmm0
	vpblendd	$2, %xmm1, %xmm0, %xmm0
	vpand	%xmm3, %xmm0, %xmm0
	vmovq	%xmm0, 272(%rsp)
	shll	$23, %ebp
	movq	%rax, %rcx
	shrq	$48, %rcx
	andb	$3, %cl
	movb	%cl, 280(%rsp)
	shrq	$50, %rax
	movb	%al, 281(%rsp)
	leaq	872(%rsp), %r14
	xorl	%r12d, %r12d
	movq	%rbp, 16(%rsp)
	movl	%ebp, %eax
	shrl	$16, %eax
	movl	%eax, 8(%rsp)
	vpxor	%xmm1, %xmm1, %xmm1
	movq	memcpy@GOTPCREL(%rip), %r13
	jmp	.LBB13_3
.LBB13_23:
	movb	$0, (%r13)
.LBB13_24:
	addq	$3288, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	vzeroupper
	retq
	.p2align	4
.LBB13_21:
	.cfi_def_cfa_offset 3344
	vmovdqa	32(%rsp), %xmm0
	movq	56(%rsp), %rax
	vmovdqu	%xmm0, 2336(%rsp,%rax)
	incq	%r12
	cmpq	$58, %r12
	movq	3352(%rsp), %r15
	je	.LBB13_22
.LBB13_3:
	movzbl	224(%rsp,%r12), %ebx
	movq	%r12, %rax
	shlq	$4, %rax
	movq	%rax, 56(%rsp)
	vmovdqu	(%r15,%rax), %xmm0
	vmovdqa	%xmm0, 32(%rsp)
	cmpq	$2, %rbx
	ja	.LBB13_21
	movq	%r12, 64(%rsp)
	.p2align	4
.LBB13_5:
	vmovaps	32(%rsp), %xmm0
	vmovaps	%xmm0, 288(%rsp)
	movq	%r12, 304(%rsp)
	movq	$0, 312(%rsp)
	movl	%ebx, %eax
	shlb	$5, %al
	incb	%al
	movl	12(%rsp), %ecx
	movl	%ecx, 80(%rsp)
	movl	8(%rsp), %ecx
	movb	%cl, 86(%rsp)
	movq	16(%rsp), %rcx
	movw	%cx, 84(%rsp)
	movb	%al, 87(%rsp)
	vmovdqu	%ymm1, 984(%rsp)
	vmovdqu	%ymm1, 960(%rsp)
	vmovdqu	%ymm1, 928(%rsp)
	vmovdqu	%ymm1, 896(%rsp)
	vmovdqu	%ymm1, 864(%rsp)
	vmovdqu	%ymm1, 832(%rsp)
	vmovdqu	%ymm1, 800(%rsp)
	vmovdqu	%ymm1, 768(%rsp)
	vmovdqu	%ymm1, 736(%rsp)
	vmovdqu	%ymm1, 704(%rsp)
	vmovdqu	%ymm1, 672(%rsp)
	movq	$0, 88(%rsp)
	movq	24(%rsp), %rax
	vmovdqu	(%rax), %xmm0
	vmovdqu	%xmm0, (%r14)
	movq	1008(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 1008(%rsp)
	cmpq	$136, %rdi
	jne	.LBB13_7
	movq	1000(%rsp), %rax
	vmovups	672(%rsp), %ymm0
	vmovdqu	704(%rsp), %ymm1
	vmovdqu	736(%rsp), %ymm2
	vmovdqu	768(%rsp), %ymm3
	vxorps	872(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 672(%rsp)
	vpxor	904(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 704(%rsp)
	vpxor	936(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 736(%rsp)
	vpxor	968(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 768(%rsp)
	xorq	%rax, 800(%rsp)
	leaq	672(%rsp), %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1008(%rsp)
	xorl	%edi, %edi
.LBB13_7:
	incq	%rbx
	movq	%rbx, 72(%rsp)
	movl	$16, %ebx
	leaq	80(%rsp), %rbp
	jmp	.LBB13_8
	.p2align	4
.LBB13_12:
	subq	%r15, %rbx
	addq	%r15, %rbp
	testq	%rbx, %rbx
	je	.LBB13_13
.LBB13_8:
	movl	$136, %r15d
	subq	%rdi, %r15
	cmpq	%r15, %rbx
	cmovbq	%rbx, %r15
	leaq	(%r15,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB13_25
	cmpq	$137, %rsi
	jae	.LBB13_25
	addq	%r14, %rdi
	movq	%rbp, %rsi
	movq	%r15, %rdx
	vzeroupper
	callq	*%r13
	movq	1008(%rsp), %rdi
	addq	%r15, %rdi
	movq	%rdi, 1008(%rsp)
	cmpq	$136, %rdi
	jne	.LBB13_12
	movq	1000(%rsp), %rax
	vmovups	672(%rsp), %ymm0
	vmovdqu	704(%rsp), %ymm1
	vmovdqu	736(%rsp), %ymm2
	vmovdqu	768(%rsp), %ymm3
	vxorps	872(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 672(%rsp)
	vpxor	904(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 704(%rsp)
	vpxor	936(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 736(%rsp)
	vpxor	968(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 768(%rsp)
	xorq	%rax, 800(%rsp)
	leaq	672(%rsp), %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1008(%rsp)
	xorl	%edi, %edi
	jmp	.LBB13_12
	.p2align	4
.LBB13_13:
	movl	$344, %edx
	leaq	328(%rsp), %rdi
	leaq	672(%rsp), %rsi
	callq	*%r13
	movl	$32, %r12d
	movq	664(%rsp), %rbp
	leaq	288(%rsp), %r15
	jmp	.LBB13_14
	.p2align	4
.LBB13_18:
	subq	%rbx, %r12
	addq	%rbx, %r15
	testq	%r12, %r12
	je	.LBB13_19
.LBB13_14:
	movl	$136, %ebx
	subq	%rbp, %rbx
	cmpq	%rbx, %r12
	cmovbq	%r12, %rbx
	leaq	(%rbx,%rbp), %rsi
	cmpq	%rbp, %rsi
	jb	.LBB13_26
	cmpq	$137, %rsi
	jae	.LBB13_26
	leaq	528(%rsp), %rax
	addq	%rax, %rbp
	movq	%rbp, %rdi
	movq	%r15, %rsi
	movq	%rbx, %rdx
	callq	*%r13
	movq	664(%rsp), %rbp
	addq	%rbx, %rbp
	movq	%rbp, 664(%rsp)
	cmpq	$136, %rbp
	jne	.LBB13_18
	movq	656(%rsp), %rax
	vmovups	328(%rsp), %ymm0
	vmovdqu	360(%rsp), %ymm1
	vmovdqu	392(%rsp), %ymm2
	vmovdqu	424(%rsp), %ymm3
	vxorps	528(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 328(%rsp)
	vpxor	560(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 360(%rsp)
	vpxor	592(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 392(%rsp)
	vpxor	624(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 424(%rsp)
	xorq	%rax, 456(%rsp)
	leaq	328(%rsp), %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 664(%rsp)
	xorl	%ebp, %ebp
	jmp	.LBB13_18
	.p2align	4
.LBB13_19:
	movq	520(%rsp), %rax
	movq	%rax, 864(%rsp)
	vmovups	488(%rsp), %ymm0
	vmovups	%ymm0, 832(%rsp)
	vmovups	456(%rsp), %ymm0
	vmovups	%ymm0, 800(%rsp)
	vmovups	360(%rsp), %ymm0
	vmovups	392(%rsp), %ymm1
	vmovups	424(%rsp), %ymm2
	vmovups	%ymm2, 768(%rsp)
	vmovups	%ymm1, 736(%rsp)
	vmovups	%ymm0, 704(%rsp)
	vmovups	328(%rsp), %ymm0
	vmovups	%ymm0, 672(%rsp)
	cmpq	$137, %rbp
	movq	64(%rsp), %r12
	jae	.LBB13_27
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 176(%rsp)
	vmovups	%ymm0, 144(%rsp)
	vmovups	%ymm0, 112(%rsp)
	vmovups	%ymm0, 80(%rsp)
	movq	$0, 208(%rsp)
	leaq	80(%rsp), %rdi
	leaq	528(%rsp), %rsi
	movq	%rbp, %rdx
	vzeroupper
	callq	*%r13
	xorb	$1, 80(%rsp,%rbp)
	xorb	$-128, 215(%rsp)
	vmovups	672(%rsp), %ymm0
	vmovdqu	704(%rsp), %ymm1
	vmovdqu	736(%rsp), %ymm2
	vmovdqu	768(%rsp), %ymm3
	vxorps	80(%rsp), %ymm0, %ymm0
	vpxor	112(%rsp), %ymm1, %ymm1
	vpxor	144(%rsp), %ymm2, %ymm2
	vpxor	176(%rsp), %ymm3, %ymm3
	vmovups	%ymm0, 672(%rsp)
	vmovdqu	%ymm1, 704(%rsp)
	vmovdqu	%ymm2, 736(%rsp)
	vmovdqu	%ymm3, 768(%rsp)
	movq	208(%rsp), %rax
	xorq	%rax, 800(%rsp)
	leaq	672(%rsp), %rdi
	vzeroupper
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	vpxor	%xmm1, %xmm1, %xmm1
	vmovups	672(%rsp), %ymm0
	vmovups	%ymm0, 80(%rsp)
	vmovdqa	672(%rsp), %xmm0
	vmovdqa	%xmm0, 32(%rsp)
	movq	72(%rsp), %rbx
	cmpq	$3, %rbx
	jne	.LBB13_5
	jmp	.LBB13_21
.LBB13_25:
	movl	$136, %edx
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB13_26:
	movl	$136, %edx
	movq	%rbp, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB13_22:
	leaq	672(%rsp), %rbx
	leaq	2336(%rsp), %rsi
	movl	$928, %edx
	movq	%rbx, %rdi
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	movl	12(%rsp), %eax
	movl	%eax, 2336(%rsp)
	movl	8(%rsp), %eax
	movb	%al, 2342(%rsp)
	movq	16(%rsp), %rax
	movw	%ax, 2340(%rsp)
	movb	$2, 2343(%rsp)
	movq	$0, 2344(%rsp)
	vpxor	%xmm0, %xmm0, %xmm0
	vmovdqu	%ymm0, 1984(%rsp)
	vmovdqu	%ymm0, 2016(%rsp)
	vmovdqu	%ymm0, 2048(%rsp)
	vmovdqu	%ymm0, 2080(%rsp)
	vmovdqu	%ymm0, 2112(%rsp)
	vmovdqu	%ymm0, 2144(%rsp)
	vmovdqu	%ymm0, 2176(%rsp)
	vmovdqu	%ymm0, 2208(%rsp)
	vmovdqu	%ymm0, 2240(%rsp)
	vmovdqu	%ymm0, 2272(%rsp)
	vmovdqu	%ymm0, 2296(%rsp)
	leaq	1984(%rsp), %r14
	movl	$16, %edx
	movq	%r14, %rdi
	movq	24(%rsp), %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2336(%rsp), %rsi
	movl	$16, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$928, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1600(%rsp), %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	vmovups	224(%rsp), %ymm0
	vmovups	250(%rsp), %ymm1
	vmovups	%ymm1, 2362(%rsp)
	vmovups	%ymm0, 2336(%rsp)
	vmovups	1600(%rsp), %xmm0
	vmovups	%xmm0, 2394(%rsp)
	vmovups	2368(%rsp), %ymm0
	vmovups	2378(%rsp), %xmm1
	vmovups	2394(%rsp), %xmm2
	movq	48(%rsp), %rax
	vmovups	%ymm0, 33(%rax)
	vmovups	%xmm1, 43(%rax)
	vmovups	%xmm2, 59(%rax)
	vmovups	2336(%rsp), %ymm0
	vmovups	%ymm0, 1(%rax)
	movb	$1, (%rax)
	jmp	.LBB13_24
.LBB13_27:
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%rbp, %rsi
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.Lfunc_end13:
	.size	_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf, .Lfunc_end13-_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf
	.cfi_endproc

	.type	.Lanon.209791f2b50441c1ef053a8e1f45ad98.9,@object
	.section	.rodata..Lanon.209791f2b50441c1ef053a8e1f45ad98.9,"a",@progbits
	.p2align	3, 0x0
.Lanon.209791f2b50441c1ef053a8e1f45ad98.9:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.209791f2b50441c1ef053a8e1f45ad98.9, 192

	.type	.Lanon.bee145f0cb2eac5728ff95be1b200579.2,@object
	.section	.rodata..Lanon.bee145f0cb2eac5728ff95be1b200579.2,"a",@progbits
	.p2align	3, 0x0
.Lanon.bee145f0cb2eac5728ff95be1b200579.2:
	.asciz	"\b\000\000\000\000\000\000\000\b\000\000\000\000\000\000\000\n\000\000\000\000\000\000"
	.size	.Lanon.bee145f0cb2eac5728ff95be1b200579.2, 24

	.section	.debug_abbrev,"",@progbits
	.byte	1
	.byte	17
	.byte	1
	.byte	37
	.byte	14
	.byte	19
	.byte	5
	.byte	3
	.byte	14
	.byte	16
	.byte	23
	.byte	27
	.byte	14
	.byte	17
	.byte	1
	.byte	85
	.byte	23
	.byte	0
	.byte	0
	.byte	2
	.byte	57
	.byte	1
	.byte	3
	.byte	14
	.byte	0
	.byte	0
	.byte	3
	.byte	46
	.byte	0
	.byte	17
	.byte	1
	.byte	18
	.byte	6
	.byte	64
	.byte	24
	.byte	110
	.byte	14
	.byte	3
	.byte	14
	.byte	58
	.byte	11
	.byte	59
	.byte	11
	.byte	54
	.byte	11
	.byte	63
	.byte	25
	.ascii	"\207\001"
	.byte	25
	.byte	0
	.byte	0
	.byte	4
	.byte	46
	.byte	0
	.byte	17
	.byte	1
	.byte	18
	.byte	6
	.byte	64
	.byte	24
	.byte	110
	.byte	14
	.byte	3
	.byte	14
	.byte	58
	.byte	11
	.byte	59
	.byte	5
	.byte	54
	.byte	11
	.byte	63
	.byte	25
	.ascii	"\207\001"
	.byte	25
	.byte	0
	.byte	0
	.byte	0
	.section	.debug_info,"",@progbits
.Lcu_begin0:
	.long	.Ldebug_info_end0-.Ldebug_info_start0
.Ldebug_info_start0:
	.short	4
	.long	.debug_abbrev
	.byte	8
	.byte	1
	.long	.Linfo_string0
	.short	28
	.long	.Linfo_string1
	.long	.Lline_table_start0
	.long	.Linfo_string2
	.quad	0
	.long	.Ldebug_ranges0
	.byte	2
	.long	.Linfo_string3
	.byte	2
	.long	.Linfo_string4
	.byte	3
	.quad	.Lfunc_begin5
	.long	.Lfunc_end5-.Lfunc_begin5
	.byte	1
	.byte	86
	.long	.Linfo_string8
	.long	.Linfo_string9
	.byte	1
	.byte	60
	.byte	3


	.byte	3
	.quad	.Lfunc_begin7
	.long	.Lfunc_end7-.Lfunc_begin7
	.byte	1
	.byte	86
	.long	.Linfo_string12
	.long	.Linfo_string13
	.byte	1
	.byte	138
	.byte	3


	.byte	0
	.byte	2
	.long	.Linfo_string5
	.byte	2
	.long	.Linfo_string6
	.byte	3
	.quad	.Lfunc_begin6
	.long	.Lfunc_end6-.Lfunc_begin6
	.byte	1
	.byte	86
	.long	.Linfo_string10
	.long	.Linfo_string11
	.byte	2
	.byte	39
	.byte	3


	.byte	0
	.byte	0
	.byte	2
	.long	.Linfo_string7
	.byte	4
	.quad	.Lfunc_begin8
	.long	.Lfunc_end8-.Lfunc_begin8
	.byte	1
	.byte	86
	.long	.Linfo_string14
	.long	.Linfo_string15
	.byte	4
	.short	2247
	.byte	3


	.byte	0
	.byte	0
	.byte	0
.Ldebug_info_end0:
	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt,"ax",@progbits
.Lsec_end0:
	.section	.text.unlikely._RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail,"ax",@progbits
.Lsec_end1:
	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core9panicking5panic,"ax",@progbits
.Lsec_end2:
	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core6option13unwrap_failed,"ax",@progbits
.Lsec_end3:
	.section	.debug_aranges,"",@progbits
	.long	92
	.short	2
	.long	.Lcu_begin0
	.byte	8
	.byte	0
	.zero	4,255
	.quad	.Lfunc_begin5
	.quad	.Lsec_end0-.Lfunc_begin5
	.quad	.Lfunc_begin6
	.quad	.Lsec_end1-.Lfunc_begin6
	.quad	.Lfunc_begin7
	.quad	.Lsec_end2-.Lfunc_begin7
	.quad	.Lfunc_begin8
	.quad	.Lsec_end3-.Lfunc_begin8
	.quad	0
	.quad	0
	.section	.debug_ranges,"",@progbits
.Ldebug_ranges0:
	.quad	.Lfunc_begin5
	.quad	.Lfunc_end5
	.quad	.Lfunc_begin6
	.quad	.Lfunc_end6
	.quad	.Lfunc_begin7
	.quad	.Lfunc_end7
	.quad	.Lfunc_begin8
	.quad	.Lfunc_end8
	.quad	0
	.quad	0
	.section	.debug_str,"MS",@progbits,1
.Linfo_string0:
	.asciz	"clang LLVM (rustc version 1.99.1 (58cf8f9c3 2026-10-13))"
.Linfo_string1:
	.asciz	"/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/lib.rs/@/core.ed37fd7903368ee-cgu.0"
.Linfo_string2:
	.asciz	"/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67"
.Linfo_string3:
	.asciz	"core"
.Linfo_string4:
	.asciz	"panicking"
.Linfo_string5:
	.asciz	"slice"
.Linfo_string6:
	.asciz	"index"
.Linfo_string7:
	.asciz	"option"
.Linfo_string8:
	.asciz	"_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt"
.Linfo_string9:
	.asciz	"panic_fmt"
.Linfo_string10:
	.asciz	"_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail"
.Linfo_string11:
	.asciz	"slice_index_fail"
.Linfo_string12:
	.asciz	"_RNvNtCs1gUZZmupoa8_4core9panicking5panic"
.Linfo_string13:
	.asciz	"panic"
.Linfo_string14:
	.asciz	"_RNvNtCs1gUZZmupoa8_4core6option13unwrap_failed"
.Linfo_string15:
	.asciz	"unwrap_failed"
	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
	.section	.debug_line,"",@progbits
.Lline_table_start0:

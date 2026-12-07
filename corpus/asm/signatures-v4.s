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
	.quad	0
	.quad	1
	.quad	2
	.quad	3
.LCPI3_15:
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
.LCPI3_16:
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
.LCPI3_17:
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
.LCPI3_18:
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
	.zero	32,3
.LCPI3_23:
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
	.byte	0
	.byte	8
	.byte	0
	.byte	8
.LCPI3_24:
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
	.byte	0
	.byte	8
	.byte	0
	.byte	8
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI3_25:
	.short	3
	.short	4
	.short	5
	.short	6
	.short	7
	.short	8
	.short	9
	.short	10
	.short	11
	.short	12
	.short	13
	.short	14
	.short	15
	.short	16
	.short	17
	.short	18
	.section	.rodata.cst8,"aM",@progbits,8
	.p2align	3, 0x0
.LCPI3_1:
	.quad	10
.LCPI3_2:
	.quad	2
.LCPI3_3:
	.quad	4
.LCPI3_4:
	.quad	6
.LCPI3_5:
	.quad	8
.LCPI3_6:
	.quad	9
.LCPI3_11:
	.quad	3
.LCPI3_12:
	.quad	5
.LCPI3_13:
	.quad	7
	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4, 0x0
.LCPI3_7:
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
.LCPI3_8:
	.byte	7
	.byte	7
	.byte	7
	.byte	7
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
.LCPI3_10:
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
.LCPI3_14:
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	1
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
	.byte	0
.LCPI3_19:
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
.LCPI3_20:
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
.LCPI3_21:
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
.LCPI3_32:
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
	.zero	4,6
.LCPI3_27:
	.zero	4,7
.LCPI3_28:
	.zero	4,1
.LCPI3_29:
	.zero	4,2
.LCPI3_30:
	.byte	0
	.byte	0
	.byte	0
	.byte	8
.LCPI3_31:
	.byte	0
	.byte	8
	.byte	0
	.byte	0
.LCPI3_33:
	.byte	0
	.byte	8
	.byte	0
	.byte	8
.LCPI3_34:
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
	subq	$776, %rsp
	.cfi_def_cfa_offset 21312
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %rbx
	movq	%rsi, 16(%rsp)
	vmovups	16(%rdi), %xmm0
	vmovaps	%xmm0, 112(%rsp)
	vmovups	(%rdi), %xmm0
	vmovaps	%xmm0, 96(%rsp)
	leaq	256(%rsp), %rax
	movl	$176, %ecx
	leaq	12608(%rsp), %rdx
	.p2align	4
.LBB3_1:
	vmovups	-160(%rbx,%rcx), %xmm0
	vmovups	%xmm0, (%rdx)
	vmovups	-144(%rbx,%rcx), %xmm0
	vmovaps	%xmm0, 240(%rsp)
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
	vmovups	368(%rsp), %ymm0
	vmovups	%ymm0, 12576(%rsp)
	vmovups	240(%rsp), %ymm1
	vmovups	272(%rsp), %ymm2
	vmovups	304(%rsp), %ymm3
	vmovups	336(%rsp), %ymm4
	vmovups	%ymm4, 12544(%rsp)
	vmovups	%ymm3, 12512(%rsp)
	vmovups	%ymm2, 12480(%rsp)
	vmovups	%ymm1, 12448(%rsp)
	vmovups	12592(%rsp), %ymm5
	vmovups	%ymm5, 384(%rsp)
	vmovups	%ymm0, 368(%rsp)
	vmovups	%ymm4, 336(%rsp)
	vmovups	%ymm3, 304(%rsp)
	vmovups	%ymm2, 272(%rsp)
	vmovups	%ymm1, 240(%rsp)
	vmovups	368(%rsp), %ymm0
	vmovups	384(%rsp), %ymm5
	vmovups	%ymm5, 2688(%rsp,%rcx)
	vmovups	%ymm0, 2672(%rsp,%rcx)
	vmovups	%ymm4, 2640(%rsp,%rcx)
	vmovups	%ymm3, 2608(%rsp,%rcx)
	vmovups	%ymm2, 2576(%rsp,%rcx)
	vmovups	%ymm1, 2544(%rsp,%rcx)
	addq	$176, %rcx
	cmpq	$4400, %rcx
	jne	.LBB3_1
	leaq	2416(%rsp), %rbp
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 2672(%rsp)
	vmovups	%ymm0, 2640(%rsp)
	vmovups	%ymm0, 2608(%rsp)
	vmovups	%ymm0, 2576(%rsp)
	vmovups	%ymm0, 2544(%rsp)
	vmovups	%ymm0, 2512(%rsp)
	vmovups	%ymm0, 2480(%rsp)
	vmovups	%ymm0, 2448(%rsp)
	vmovups	%ymm0, 2416(%rsp)
	movl	4240(%rbx), %eax
	movl	%eax, 32(%rsp)
	xorl	%eax, %eax
	.p2align	4
.LBB3_3:
	vmovups	4244(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12448(%rsp,%rax)
	vmovups	4260(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12464(%rsp,%rax)
	vmovups	4276(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12480(%rsp,%rax)
	vmovups	4292(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12496(%rsp,%rax)
	addq	$64, %rax
	cmpq	$1024, %rax
	jne	.LBB3_3
	leaq	240(%rsp), %r14
	leaq	12448(%rsp), %rsi
	movq	memcpy@GOTPCREL(%rip), %r12
	movl	$1024, %edx
	movq	%r14, %rdi
	vzeroupper
	callq	*%r12
	vmovups	5268(%rbx), %xmm0
	vmovaps	%xmm0, 2288(%rsp)
	vmovups	5284(%rbx), %xmm0
	vmovaps	%xmm0, 2304(%rsp)
	vmovups	5300(%rbx), %xmm0
	vmovaps	%xmm0, 2320(%rsp)
	vmovups	5316(%rbx), %xmm0
	vmovaps	%xmm0, 2336(%rsp)
	vmovups	5332(%rbx), %xmm0
	vmovaps	%xmm0, 2352(%rsp)
	vmovups	5348(%rbx), %xmm0
	vmovaps	%xmm0, 2368(%rsp)
	vmovups	5364(%rbx), %xmm0
	vmovaps	%xmm0, 2384(%rsp)
	vmovups	5380(%rbx), %xmm0
	vmovaps	%xmm0, 2400(%rsp)
	leaq	1264(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	6944(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	11040(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	8992(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	7968(%rsp), %rdi
	movl	$1024, %edx
	movq	%r14, %rsi
	callq	*%r12
	movl	5396(%rbx), %eax
	movl	%eax, 8(%rsp)
	xorl	%eax, %eax
	.p2align	4
.LBB3_5:
	vmovups	5400(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12448(%rsp,%rax)
	vmovups	5416(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12464(%rsp,%rax)
	vmovups	5432(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12480(%rsp,%rax)
	vmovups	5448(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12496(%rsp,%rax)
	addq	$64, %rax
	cmpq	$1024, %rax
	jne	.LBB3_5
	leaq	240(%rsp), %r14
	leaq	12448(%rsp), %rsi
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	memcpy@GOTPCREL(%rip), %r12
	callq	*%r12
	vmovups	6424(%rbx), %xmm0
	vmovups	%xmm0, (%rbp)
	vmovups	6440(%rbx), %xmm0
	vmovaps	%xmm0, 2432(%rsp)
	vmovups	6456(%rbx), %xmm0
	vmovaps	%xmm0, 2448(%rsp)
	vmovups	6472(%rbx), %xmm0
	vmovaps	%xmm0, 2464(%rsp)
	vmovups	6488(%rbx), %xmm0
	vmovaps	%xmm0, 2480(%rsp)
	vmovups	6504(%rbx), %xmm0
	vmovaps	%xmm0, 2496(%rsp)
	vmovups	6520(%rbx), %xmm0
	vmovaps	%xmm0, 2512(%rsp)
	vmovups	6536(%rbx), %xmm0
	vmovaps	%xmm0, 2528(%rsp)
	leaq	1264(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	6944(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	11040(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	8992(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	10016(%rsp), %rdi
	movl	$1024, %edx
	movq	%r14, %rsi
	callq	*%r12
	movl	6552(%rbx), %ebp
	xorl	%eax, %eax
	.p2align	4
.LBB3_7:
	vmovups	6556(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12448(%rsp,%rax)
	vmovups	6572(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12464(%rsp,%rax)
	vmovups	6588(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12480(%rsp,%rax)
	vmovups	6604(%rbx,%rax), %xmm0
	vmovups	%xmm0, 12496(%rsp,%rax)
	addq	$64, %rax
	cmpq	$1024, %rax
	jne	.LBB3_7
	leaq	240(%rsp), %r14
	leaq	12448(%rsp), %rsi
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	memcpy@GOTPCREL(%rip), %r12
	callq	*%r12
	vmovups	7580(%rbx), %xmm0
	vmovaps	%xmm0, 2544(%rsp)
	vmovups	7596(%rbx), %xmm0
	vmovaps	%xmm0, 2560(%rsp)
	vmovups	7612(%rbx), %xmm0
	vmovaps	%xmm0, 2576(%rsp)
	vmovups	7628(%rbx), %xmm0
	vmovaps	%xmm0, 2592(%rsp)
	vmovups	7644(%rbx), %xmm0
	vmovaps	%xmm0, 2608(%rsp)
	vmovups	7660(%rbx), %xmm0
	vmovaps	%xmm0, 2624(%rsp)
	vmovups	7676(%rbx), %xmm0
	vmovaps	%xmm0, 2640(%rsp)
	vmovups	7692(%rbx), %xmm0
	vmovaps	%xmm0, 2656(%rsp)
	vmovups	7708(%rbx), %xmm0
	vmovaps	%xmm0, 2672(%rsp)
	vmovups	7724(%rbx), %xmm0
	vmovaps	%xmm0, 2688(%rsp)
	leaq	1264(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	6944(%rsp), %r14
	movl	$1024, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	*%r12
	leaq	11040(%rsp), %r13
	movl	$1024, %edx
	movq	%r13, %rdi
	movq	%r14, %rsi
	callq	*%r12
	leaq	8992(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r13, %rsi
	callq	*%r12
	leaq	17088(%rsp), %r14
	vmovups	(%rbx), %xmm0
	vmovups	%xmm0, 17088(%rsp)
	leaq	12448(%rsp), %rdi
	leaq	2720(%rsp), %rsi
	movl	$4224, %edx
	callq	*%r12
	leaq	17104(%rsp), %rdi
	leaq	7968(%rsp), %rsi
	movl	$1024, %edx
	movq	%rdi, 56(%rsp)
	callq	*%r12
	movl	32(%rsp), %eax
	movbel	%eax, 18128(%rsp)
	leaq	18132(%rsp), %rdi
	leaq	10016(%rsp), %rsi
	movl	$1024, %edx
	callq	*%r12
	movl	8(%rsp), %eax
	movbel	%eax, 19156(%rsp)
	leaq	19160(%rsp), %rdi
	movl	$1024, %edx
	movq	%r15, %rsi
	callq	*%r12
	movbel	%ebp, 20184(%rsp)
	leaq	16672(%rsp), %rdi
	leaq	2288(%rsp), %rsi
	movl	$416, %edx
	callq	*%r12
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 552(%rsp)
	vmovups	%ymm0, 528(%rsp)
	vmovups	%ymm0, 496(%rsp)
	vmovups	%ymm0, 464(%rsp)
	vmovups	%ymm0, 432(%rsp)
	vmovups	%ymm0, 400(%rsp)
	vmovups	%ymm0, 368(%rsp)
	vmovups	%ymm0, 336(%rsp)
	vmovups	%ymm0, 304(%rsp)
	vmovups	%ymm0, 272(%rsp)
	vmovups	%ymm0, 240(%rsp)
	leaq	240(%rsp), %rbx
	movl	$16, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	96(%rsp), %rsi
	movl	$16, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$16, %edx
	movq	%rbx, %rdi
	leaq	112(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%rbx, %rdi
	movq	16(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2720(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	*%r12
	movl	$0, 6944(%rsp)
	leaq	6944(%rsp), %r13
	movl	$4, %edx
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	8992(%rsp), %r15
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	vmovups	8992(%rsp), %ymm0
	vmovups	%ymm0, 1264(%rsp)
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	vzeroupper
	callq	*%r12
	movl	$16777216, 6944(%rsp)
	movl	$4, %edx
	movq	%r14, %rdi
	movq	%r13, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%r15, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	vmovups	8992(%rsp), %ymm0
	vmovups	%ymm0, 1296(%rsp)
	vmovdqa	.LCPI3_0(%rip), %ymm0
	xorl	%eax, %eax
	vpbroadcastq	.LCPI3_1(%rip), %ymm1
	vpbroadcastq	.LCPI3_2(%rip), %ymm2
	vpbroadcastq	.LCPI3_3(%rip), %ymm3
	vpbroadcastq	.LCPI3_4(%rip), %ymm4
	vpbroadcastq	.LCPI3_5(%rip), %ymm5
	vpbroadcastq	.LCPI3_6(%rip), %ymm6
	vpbroadcastd	.LCPI3_26(%rip), %xmm7
	vpbroadcastd	.LCPI3_27(%rip), %xmm8
	vpbroadcastd	.LCPI3_28(%rip), %xmm9
	vpbroadcastd	.LCPI3_29(%rip), %xmm10
	vpbroadcastq	.LCPI3_11(%rip), %ymm11
	vpbroadcastq	.LCPI3_12(%rip), %ymm12
	vpbroadcastq	.LCPI3_13(%rip), %ymm13
	.p2align	4
.LBB3_9:
	vpmullq	%ymm1, %ymm0, %ymm18
	vpsrlq	$3, %ymm18, %ymm17
	vpaddq	%ymm2, %ymm18, %ymm24
	vpsrlq	$3, %ymm24, %ymm25
	vpaddq	%ymm3, %ymm18, %ymm21
	vpaddq	%ymm4, %ymm18, %ymm19
	vpsrlq	$3, %ymm21, %ymm22
	vpsrlq	$3, %ymm19, %ymm20
	vpaddq	%ymm5, %ymm18, %ymm14
	vpsrlq	$3, %ymm14, %ymm16
	vpaddq	%ymm6, %ymm18, %ymm14
	vmovq	%xmm17, %rsi
	vpsrlq	$3, %ymm14, %ymm15
	vpextrq	$1, %xmm17, %rdi
	vextracti32x4	$1, %ymm17, %xmm17
	vmovq	%xmm17, %rdx
	vpextrq	$1, %xmm17, %rcx
	movzbl	1264(%rsp,%rsi), %esi
	vpmovqb	%ymm18, %xmm17
	vpandq	%xmm7, %xmm17, %xmm23
	vpxorq	%xmm8, %xmm23, %xmm17
	vmovd	%esi, %xmm26
	vpmovzxbw	%xmm17, %ymm17
	vpxorq	%xmm7, %xmm23, %xmm23
	vpmovzxbw	%xmm23, %ymm23
	vmovq	%xmm25, %r8
	vpinsrb	$1, 1264(%rsp,%rdi), %xmm26, %xmm26
	vpextrq	$1, %xmm25, %rdi
	vextracti32x4	$1, %ymm25, %xmm25
	vmovq	%xmm25, %rsi
	vpinsrb	$2, 1264(%rsp,%rdx), %xmm26, %xmm26
	vpextrq	$1, %xmm25, %rdx
	movzbl	1264(%rsp,%r8), %r8d
	vpmovqb	%ymm24, %xmm24
	vmovd	%r8d, %xmm25
	vpternlogq	$108, %xmm7, %xmm8, %xmm24
	vpaddq	%ymm11, %ymm18, %ymm27
	vpsrlq	$3, %ymm27, %ymm28
	vmovq	%xmm28, %r8
	vpinsrb	$1, 1264(%rsp,%rdi), %xmm25, %xmm25
	vpextrq	$1, %xmm28, %rdi
	vextracti32x4	$1, %ymm28, %xmm28
	vmovq	%xmm28, %r9
	vpinsrb	$3, 1264(%rsp,%rcx), %xmm26, %xmm26
	movzbl	1264(%rsp,%r8), %ecx
	vmovd	%ecx, %xmm29
	vpextrq	$1, %xmm28, %rcx
	vpinsrb	$2, 1264(%rsp,%rsi), %xmm25, %xmm25
	vpinsrb	$1, 1264(%rsp,%rdi), %xmm29, %xmm28
	vpinsrb	$2, 1264(%rsp,%r9), %xmm28, %xmm28
	vpinsrb	$3, 1264(%rsp,%rdx), %xmm25, %xmm25
	vpmovzxbw	%xmm24, %ymm24
	vpinsrb	$3, 1264(%rsp,%rcx), %xmm28, %xmm28
	vpmovqb	%ymm27, %xmm27
	vpmovzxbw	%xmm26, %ymm26
	vpandnq	%xmm7, %xmm27, %xmm27
	vpmovzxbw	%xmm27, %ymm27
	vmovq	%xmm22, %rcx
	vpextrq	$1, %xmm22, %rdx
	vpmovzxbw	%xmm25, %ymm25
	vextracti32x4	$1, %ymm22, %xmm22
	vmovq	%xmm22, %rsi
	vpextrq	$1, %xmm22, %rdi
	movzbl	1264(%rsp,%rcx), %ecx
	vpsrlvw	%ymm17, %ymm26, %ymm22
	vmovd	%ecx, %xmm29
	vpinsrb	$1, 1264(%rsp,%rdx), %xmm29, %xmm29
	vpinsrb	$2, 1264(%rsp,%rsi), %xmm29, %xmm29
	vpsrlvw	%ymm23, %ymm26, %ymm23
	vpmovzxbw	%xmm28, %ymm26
	vpinsrb	$3, 1264(%rsp,%rdi), %xmm29, %xmm28
	vpmovqb	%ymm21, %xmm21
	vpsrlvw	%ymm24, %ymm25, %ymm24
	vpternlogq	$108, %xmm7, %xmm8, %xmm21
	vpmovzxbw	%xmm28, %ymm25
	vpmovzxbw	%xmm21, %ymm21
	vpaddq	%ymm12, %ymm18, %ymm28
	vpsrlq	$3, %ymm28, %ymm29
	vpsrlvw	%ymm27, %ymm26, %ymm26
	vmovq	%xmm29, %rcx
	vpextrq	$1, %xmm29, %rdx
	vextracti32x4	$1, %ymm29, %xmm27
	vmovq	%xmm27, %rsi
	vpsrlvw	%ymm21, %ymm25, %ymm21
	vpextrq	$1, %xmm27, %rdi
	movzbl	1264(%rsp,%rcx), %ecx
	vmovd	%ecx, %xmm25
	vpmovwb	%ymm22, %xmm22
	vpinsrb	$1, 1264(%rsp,%rdx), %xmm25, %xmm25
	vpinsrb	$2, 1264(%rsp,%rsi), %xmm25, %xmm25
	vpmovwb	%ymm23, %xmm23
	vpinsrb	$3, 1264(%rsp,%rdi), %xmm25, %xmm25
	vpmovqb	%ymm28, %xmm27
	vpmovwb	%ymm24, %xmm24
	vpandnq	%xmm7, %xmm27, %xmm27
	vpmovzxbw	%xmm27, %ymm27
	vpmovzxbw	%xmm25, %ymm25
	vpsrlvw	%ymm27, %ymm25, %ymm25
	vpmovwb	%ymm26, %xmm26
	vmovq	%xmm20, %rcx
	vpextrq	$1, %xmm20, %rdx
	vextracti32x4	$1, %ymm20, %xmm20
	vpmovwb	%ymm21, %xmm21
	vmovq	%xmm20, %rsi
	vpextrq	$1, %xmm20, %rdi
	movzbl	1264(%rsp,%rcx), %ecx
	vpmovwb	%ymm25, %xmm20
	vmovd	%ecx, %xmm25
	vpinsrb	$1, 1264(%rsp,%rdx), %xmm25, %xmm25
	vpinsrb	$2, 1264(%rsp,%rsi), %xmm25, %xmm25
	vpaddb	%xmm22, %xmm22, %xmm22
	vpinsrb	$3, 1264(%rsp,%rdi), %xmm25, %xmm25
	vpmovqb	%ymm19, %xmm19
	vpternlogq	$108, %xmm7, %xmm8, %xmm19
	vpandq	%xmm10, %xmm22, %xmm22
	vpmovzxbw	%xmm19, %ymm19
	vpmovzxbw	%xmm25, %ymm25
	vpsrlvw	%ymm19, %ymm25, %ymm19
	vpmovwb	%ymm19, %xmm19
	vpaddb	%xmm24, %xmm24, %xmm24
	vpaddq	%ymm13, %ymm18, %ymm18
	vpsrlq	$3, %ymm18, %ymm25
	vmovq	%xmm25, %rcx
	vpextrq	$1, %xmm25, %rdx
	vpternlogq	$236, %xmm9, %xmm22, %xmm23
	vextracti32x4	$1, %ymm25, %xmm22
	vmovq	%xmm22, %rsi
	vpextrq	$1, %xmm22, %rdi
	movzbl	1264(%rsp,%rcx), %ecx
	vpaddb	%xmm23, %xmm23, %xmm22
	vmovd	%ecx, %xmm23
	vpinsrb	$1, 1264(%rsp,%rdx), %xmm23, %xmm23
	vpinsrb	$2, 1264(%rsp,%rsi), %xmm23, %xmm23
	vpaddb	%xmm22, %xmm22, %xmm22
	vpinsrb	$3, 1264(%rsp,%rdi), %xmm23, %xmm23
	vpmovqb	%ymm18, %xmm18
	vpandnq	%xmm7, %xmm18, %xmm18
	vpternlogq	$236, %xmm10, %xmm22, %xmm24
	vpmovzxbw	%xmm18, %ymm18
	vpmovzxbw	%xmm23, %ymm22
	vpsrlvw	%ymm18, %ymm22, %ymm18
	vpmovwb	%ymm18, %xmm18
	vpternlogq	$236, %xmm9, %xmm24, %xmm26
	vpaddb	%xmm21, %xmm21, %xmm21
	vpaddb	%xmm18, %xmm18, %xmm18
	vpandq	%xmm10, %xmm18, %xmm18
	vpmovzxbq	%xmm18, %ymm18
	vmovq	%xmm16, %rcx
	vpaddb	%xmm26, %xmm26, %xmm22
	vpextrq	$1, %xmm16, %rdx
	vextracti32x4	$1, %ymm16, %xmm16
	vpextrq	$1, %xmm16, %rsi
	vpaddb	%xmm22, %xmm22, %xmm22
	vmovq	%xmm16, %rdi
	movzbl	1264(%rsp,%rcx), %ecx
	vmovd	%ecx, %xmm16
	vpinsrb	$1, 1264(%rsp,%rdx), %xmm16, %xmm16
	vpternlogq	$236, %xmm10, %xmm22, %xmm21
	vpinsrb	$2, 1264(%rsp,%rdi), %xmm16, %xmm16
	vpinsrb	$3, 1264(%rsp,%rsi), %xmm16, %xmm16
	vpmovzxbw	%xmm16, %ymm16
	vpternlogq	$236, %xmm9, %xmm21, %xmm20
	vpsrlvw	%ymm17, %ymm16, %ymm16
	vpmovwb	%ymm16, %xmm16
	vpandq	%xmm9, %xmm16, %xmm16
	vpmovzxbq	%xmm16, %ymm16
	vpaddb	%xmm20, %xmm20, %xmm17
	vpextrq	$1, %xmm15, %rcx
	vextracti32x4	$1, %ymm15, %xmm20
	vpextrq	$1, %xmm20, %rdx
	vpternlogq	$236, %xmm9, %xmm17, %xmm19
	vmovq	%xmm15, %rsi
	movzbl	1264(%rsp,%rsi), %esi
	vmovd	%esi, %xmm15
	vpinsrb	$1, 1264(%rsp,%rcx), %xmm15, %xmm15
	vpmovzxbq	%xmm19, %ymm17
	vmovq	%xmm20, %rcx
	vpinsrb	$2, 1264(%rsp,%rcx), %xmm15, %xmm15
	vpinsrb	$3, 1264(%rsp,%rdx), %xmm15, %xmm15
	vpsllq	$2, %ymm17, %ymm17
	vpmovqb	%ymm14, %xmm14
	vpandn	%xmm7, %xmm14, %xmm14
	vpmovzxbw	%xmm14, %ymm14
	vpmovzxbw	%xmm15, %ymm15
	vpternlogq	$254, %ymm18, %ymm17, %ymm16
	vpsrlvw	%ymm14, %ymm15, %ymm14
	vpmovwb	%ymm14, %xmm14
	vpand	%xmm9, %xmm14, %xmm14
	vpmovzxbq	%xmm14, %ymm14
	vpaddq	%ymm16, %ymm16, %ymm15
	vpor	%ymm14, %ymm15, %ymm14
	vmovdqu	%ymm14, 2720(%rsp,%rax,8)
	addq	$4, %rax
	vpaddq	%ymm3, %ymm0, %ymm0
	cmpq	$24, %rax
	jne	.LBB3_9
	movzbl	1294(%rsp), %eax
	movzbl	1295(%rsp), %edx
	movzbl	1296(%rsp), %ecx
	shll	$16, %eax
	shll	$8, %edx
	orl	%eax, %edx
	orl	%ecx, %edx
	shll	$8, %edx
	andl	$67108608, %edx
	movzbl	1297(%rsp), %ebp
	orl	%ebp, %edx
	movq	%rdx, 8992(%rsp)
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vmovups	%ymm0, 9000(%rsp)
	vmovdqu	%ymm1, 9032(%rsp)
	vmovdqu	%ymm2, 9064(%rsp)
	vmovdqu	%ymm3, 9096(%rsp)
	vmovups	2848(%rsp), %ymm0
	vmovups	%ymm0, 9128(%rsp)
	vmovdqu	2880(%rsp), %ymm0
	vmovdqu	%ymm0, 9160(%rsp)
	movq	%rdx, 184(%rsp)
	bswapq	%rdx
	shlq	$8, %rdx
	shll	$24, %ebp
	leaq	2920(%rsp), %r15
	xorl	%ecx, %ecx
	vpxor	%xmm0, %xmm0, %xmm0
	leaq	2720(%rsp), %r12
	leaq	96(%rsp), %rsi
	leaq	1264(%rsp), %rbx
	leaq	240(%rsp), %r14
	movl	%ebp, 24(%rsp)
	movq	%rdx, 8(%rsp)
.LBB3_11:
	movq	9000(%rsp,%rcx,8), %r8
	imulq	$176, %rcx, %rax
	movq	%rcx, 32(%rsp)
	shll	$10, %ecx
	movq	%r8, 64(%rsp)
	addl	%r8d, %ecx
	movq	$0, 1264(%rsp)
	movq	%rdx, 1272(%rsp)
	movl	$50331648, 1280(%rsp)
	movl	%ebp, 1284(%rsp)
	movl	$0, 1288(%rsp)
	movbel	%ecx, 1292(%rsp)
	leaq	12448(%rsp,%rax), %rcx
	movq	%rcx, 128(%rsp)
	leaq	12608(%rsp,%rax), %r13
	vmovdqu	%ymm0, 3032(%rsp)
	vmovdqu	%ymm0, 3008(%rsp)
	vmovdqu	%ymm0, 2976(%rsp)
	vmovdqu	%ymm0, 2944(%rsp)
	vmovdqu	%ymm0, 2912(%rsp)
	vmovdqu	%ymm0, 2880(%rsp)
	vmovdqu	%ymm0, 2848(%rsp)
	vmovdqu	%ymm0, 2816(%rsp)
	vmovdqu	%ymm0, 2784(%rsp)
	vmovdqu	%ymm0, 2752(%rsp)
	vmovdqu	%ymm0, 2720(%rsp)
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
	leaq	10016(%rsp), %rdi
	movq	%r14, %r13
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	xorl	%r8d, %r8d
	.p2align	4
.LBB3_12:
	vmovups	10016(%rsp), %xmm0
	vmovaps	%xmm0, 7968(%rsp)
	movq	%r8, %rax
	shlq	$4, %rax
	addq	128(%rsp), %rax
	movl	%r8d, %ecx
	movq	64(%rsp), %rdi
	btq	%r8, %rdi
	movq	%rax, %rdx
	leaq	7968(%rsp), %rsi
	cmovaeq	%rsi, %rdx
	cmovbq	%rsi, %rax
	vmovups	(%rdx), %xmm0
	vmovaps	%xmm0, 11040(%rsp)
	vmovups	(%rax), %xmm0
	leaq	11056(%rsp), %rax
	vmovups	%xmm0, (%rax)
	incq	%r8
	shrxq	%r8, %rdi, %rax
	movb	$9, %dl
	subb	%cl, %dl
	shlxl	%edx, 32(%rsp), %ecx
	addl	%ecx, %eax
	movq	$0, 6944(%rsp)
	movq	8(%rsp), %rcx
	movq	%rcx, 6952(%rsp)
	movl	$50331648, 6960(%rsp)
	movl	%ebp, 6964(%rsp)
	movq	%r8, 16(%rsp)
	movbel	%r8d, 6968(%rsp)
	movbel	%eax, 6972(%rsp)
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 3032(%rsp)
	vmovups	%ymm0, 3008(%rsp)
	vmovups	%ymm0, 2976(%rsp)
	vmovups	%ymm0, 2944(%rsp)
	vmovups	%ymm0, 2912(%rsp)
	vmovups	%ymm0, 2880(%rsp)
	vmovups	%ymm0, 2848(%rsp)
	vmovups	%ymm0, 2816(%rsp)
	vmovups	%ymm0, 2784(%rsp)
	vmovups	%ymm0, 2752(%rsp)
	vmovups	%ymm0, 2720(%rsp)
	vmovdqa	96(%rsp), %xmm0
	vmovdqu	%xmm0, (%r15)
	movq	3056(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 3056(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_14
	movq	3048(%rsp), %rax
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vxorps	2920(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2720(%rsp)
	vpxor	2952(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2752(%rsp)
	vpxor	2984(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2784(%rsp)
	vpxor	3016(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2816(%rsp)
	xorq	%rax, 2848(%rsp)
	movq	%r12, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 3056(%rsp)
	xorl	%edi, %edi
.LBB3_14:
	movl	$32, %ebx
	leaq	6944(%rsp), %r14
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
	jb	.LBB3_82
	cmpq	$137, %rsi
	jae	.LBB3_82
	addq	%r15, %rdi
	movq	%r14, %rsi
	movq	%rbp, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	movq	3056(%rsp), %rdi
	addq	%rbp, %rdi
	movq	%rdi, 3056(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_19
	movq	3048(%rsp), %rax
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vxorps	2920(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2720(%rsp)
	vpxor	2952(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2752(%rsp)
	vpxor	2984(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2784(%rsp)
	vpxor	3016(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2816(%rsp)
	xorq	%rax, 2848(%rsp)
	movq	%r12, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 3056(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_19
	.p2align	4
.LBB3_20:
	movl	$344, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$32, %ebx
	movq	576(%rsp), %r14
	leaq	11040(%rsp), %rbp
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
	jb	.LBB3_83
	cmpq	$137, %rsi
	jae	.LBB3_83
	leaq	440(%rsp), %rax
	addq	%rax, %r14
	movq	%r14, %rdi
	movq	%rbp, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	576(%rsp), %r14
	addq	%r15, %r14
	movq	%r14, 576(%rsp)
	cmpq	$136, %r14
	jne	.LBB3_25
	movq	568(%rsp), %rax
	vmovups	240(%rsp), %ymm0
	vmovdqu	272(%rsp), %ymm1
	vmovdqu	304(%rsp), %ymm2
	vmovdqu	336(%rsp), %ymm3
	vxorps	440(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 240(%rsp)
	vpxor	472(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 272(%rsp)
	vpxor	504(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 304(%rsp)
	vpxor	536(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 336(%rsp)
	xorq	%rax, 368(%rsp)
	movq	%r13, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 576(%rsp)
	xorl	%r14d, %r14d
	jmp	.LBB3_25
	.p2align	4
.LBB3_26:
	movq	432(%rsp), %rax
	vmovups	400(%rsp), %ymm0
	vmovups	%ymm0, 2880(%rsp)
	vmovups	368(%rsp), %ymm0
	vmovups	%ymm0, 2848(%rsp)
	vmovups	240(%rsp), %ymm0
	vmovups	272(%rsp), %ymm1
	vmovups	304(%rsp), %ymm2
	vmovups	336(%rsp), %ymm3
	vmovups	%ymm3, 2816(%rsp)
	vmovups	%ymm2, 2784(%rsp)
	movq	%rax, 2912(%rsp)
	vmovups	%ymm1, 2752(%rsp)
	vmovups	%ymm0, 2720(%rsp)
	cmpq	$137, %r14
	movl	24(%rsp), %ebp
	jae	.LBB3_84
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 1360(%rsp)
	vmovups	%ymm0, 1328(%rsp)
	vmovups	%ymm0, 1296(%rsp)
	vmovups	%ymm0, 1264(%rsp)
	movq	$0, 1392(%rsp)
	leaq	1264(%rsp), %rdi
	leaq	440(%rsp), %rsi
	movq	%r14, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, 1264(%rsp,%r14)
	xorb	$-128, 1399(%rsp)
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vxorps	1264(%rsp), %ymm0, %ymm0
	vpxor	1296(%rsp), %ymm1, %ymm1
	vpxor	1328(%rsp), %ymm2, %ymm2
	vpxor	1360(%rsp), %ymm3, %ymm3
	vmovups	%ymm0, 2720(%rsp)
	vmovdqu	%ymm1, 2752(%rsp)
	vmovdqu	%ymm2, 2784(%rsp)
	movq	1392(%rsp), %rax
	vmovdqu	%ymm3, 2816(%rsp)
	xorq	%rax, 2848(%rsp)
	movq	%r12, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	vmovups	2720(%rsp), %ymm0
	vmovups	%ymm0, 1264(%rsp)
	vmovdqa	2720(%rsp), %xmm0
	vmovdqa	%xmm0, 10016(%rsp)
	movq	16(%rsp), %r8
	cmpq	$10, %r8
	leaq	2920(%rsp), %r15
	jne	.LBB3_12
	vmovdqa	10016(%rsp), %xmm0
	movq	32(%rsp), %rcx
	movq	%rcx, %rax
	shlq	$4, %rax
	vmovdqu	%xmm0, 12064(%rsp,%rax)
	incq	%rcx
	cmpq	$24, %rcx
	movq	8(%rsp), %rdx
	vpxor	%xmm0, %xmm0, %xmm0
	leaq	96(%rsp), %rsi
	leaq	1264(%rsp), %rbx
	movq	%r13, %r14
	jne	.LBB3_11
	movq	$0, 1264(%rsp)
	movq	%rdx, 1272(%rsp)
	movl	$67108864, 1280(%rsp)
	movl	%ebp, 1284(%rsp)
	movq	$0, 1288(%rsp)
	vmovdqu	%ymm0, 3032(%rsp)
	vmovdqu	%ymm0, 3008(%rsp)
	vmovdqu	%ymm0, 2976(%rsp)
	vmovdqu	%ymm0, 2944(%rsp)
	vmovdqu	%ymm0, 2912(%rsp)
	vmovdqu	%ymm0, 2880(%rsp)
	vmovdqu	%ymm0, 2848(%rsp)
	vmovdqu	%ymm0, 2816(%rsp)
	vmovdqu	%ymm0, 2784(%rsp)
	vmovdqu	%ymm0, 2752(%rsp)
	vmovdqu	%ymm0, 2720(%rsp)
	leaq	2720(%rsp), %rbp
	leaq	96(%rsp), %r15
	movl	$16, %edx
	movq	%rbp, %rdi
	movq	%r15, %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1264(%rsp), %rsi
	movl	$32, %edx
	movq	%rbp, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	240(%rsp), %rbx
	movl	$344, %edx
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	leaq	12064(%rsp), %rsi
	movl	$384, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2720(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	vmovdqu	2720(%rsp), %xmm0
	vmovdqa	%xmm0, 80(%rsp)
	movl	$4656, %eax
	movq	%rax, 144(%rsp)
	xorl	%esi, %esi
	leaq	.Lanon.bee145f0cb2eac5728ff95be1b200579.2(%rip), %rcx
	leaq	80(%rsp), %r13
	vmovdqa	.LCPI3_14(%rip), %xmm1
.LBB3_30:
	testq	%rsi, %rsi
	je	.LBB3_31
	leaq	-1(%rsi), %rax
	vpbroadcastq	%rax, %xmm0
	vpcmpnltuq	%xmm1, %xmm0, %k1
	vpbroadcastq	.LCPI3_5(%rip), %xmm0 {%k1} {z}
	vpshufd	$238, %xmm0, %xmm1
	vpaddq	%xmm1, %xmm0, %xmm0
	vmovd	%xmm0, %eax
	jmp	.LBB3_33
.LBB3_31:
	xorl	%eax, %eax
.LBB3_33:
	movq	(%rcx,%rsi,8), %rdx
	movbel	%esi, 1264(%rsp)
	shrxq	%rax, 184(%rsp), %rax
	shrxq	%rdx, %rax, %rdi
	movq	%rdx, %rcx
	movq	%rdx, 48(%rsp)
	movl	$0, 1268(%rsp)
	movq	%rdi, 16(%rsp)
	movbeq	%rdi, 1272(%rsp)
	andl	$63, %ecx
	bzhil	%ecx, %eax, %eax
	movl	$117440512, 1280(%rsp)
	movq	%rax, 152(%rsp)
	movbel	%eax, 1284(%rsp)
	movq	56(%rsp), %rax
	movl	1024(%rax), %ebx
	movq	$0, 1288(%rsp)
	vpxor	%xmm0, %xmm0, %xmm0
	vmovdqu	%ymm0, 3032(%rsp)
	vmovdqu	%ymm0, 3008(%rsp)
	vmovdqu	%ymm0, 2976(%rsp)
	vmovdqu	%ymm0, 2944(%rsp)
	vmovdqu	%ymm0, 2912(%rsp)
	vmovdqu	%ymm0, 2880(%rsp)
	vmovdqu	%ymm0, 2848(%rsp)
	vmovdqu	%ymm0, 2816(%rsp)
	vmovdqu	%ymm0, 2784(%rsp)
	vmovdqu	%ymm0, 2752(%rsp)
	vmovdqu	%ymm0, 2720(%rsp)
	movl	$16, %edx
	movq	%rsi, 24(%rsp)
	movq	%rbp, %rdi
	movq	%r15, %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%rbp, %rdi
	leaq	1264(%rsp), %r12
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	leaq	240(%rsp), %r14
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
	movbel	%ebx, 1264(%rsp)
	movl	$4, %edx
	movq	%rbp, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movbeq	248(%rsp), %r15
	movbeq	240(%rsp), %rax
	movq	%r15, %r10
	movq	%r15, %r9
	movq	%r15, %r8
	movq	%r15, %rdi
	movq	%r15, %rsi
	movq	%r15, %rdx
	movq	%r15, %rbp
	movq	%r15, 8(%rsp)
	movq	%r15, %r14
	movq	%r15, %r12
	movq	%r15, %r13
	movq	%r15, %rbx
	movq	%r15, %rcx
	shrdq	$32, %rax, %rcx
	vmovq	%rcx, %xmm10
	movq	%r15, %rcx
	shrdq	$34, %rax, %rcx
	vmovq	%rcx, %xmm11
	movq	%r15, %rcx
	shrdq	$36, %rax, %rcx
	vmovq	%rcx, %xmm12
	movq	%r15, %rcx
	shrdq	$38, %rax, %rcx
	vmovq	%rcx, %xmm13
	movq	%r15, %rcx
	shrdq	$40, %rax, %rcx
	vmovq	%rcx, %xmm25
	movq	%r15, %rcx
	shrdq	$42, %rax, %rcx
	vmovq	%rcx, %xmm27
	movq	%r15, %rcx
	shrdq	$44, %rax, %rcx
	vmovq	%rcx, %xmm26
	movq	%r15, %rcx
	shrdq	$46, %rax, %rcx
	vmovq	%rcx, %xmm28
	movq	%r15, %rcx
	shrdq	$48, %rax, %rcx
	vmovq	%rcx, %xmm7
	movq	%r15, %rcx
	shrdq	$50, %rax, %rcx
	vmovq	%rcx, %xmm9
	movq	%r15, %rcx
	shrdq	$52, %rax, %rcx
	vmovq	%rcx, %xmm6
	movq	%r15, %rcx
	shrdq	$54, %rax, %rcx
	vmovq	%rcx, %xmm8
	movq	%r15, %rcx
	shrdq	$60, %rax, %rcx
	vmovq	%rcx, %xmm0
	vmovdqa	%xmm0, 64(%rsp)
	movq	%r15, %rcx
	shrdq	$62, %rax, %rcx
	vmovq	%rcx, %xmm2
	movq	%r15, %rcx
	shrdq	$56, %rax, %rcx
	vmovq	%rcx, %xmm31
	movq	%r15, %rcx
	shrdq	$58, %rax, %rcx
	vmovq	%rcx, %xmm4
	movq	%r15, %rcx
	shrdq	$16, %rax, %rcx
	vmovq	%rcx, %xmm0
	vmovdqa	%xmm0, 32(%rsp)
	movq	%r15, %r11
	vmovq	%r15, %xmm0
	vmovdqa	%xmm0, 128(%rsp)
	shrdq	$2, %rax, %r15
	shrdq	$6, %rax, %r10
	shrdq	$4, %rax, %r9
	shrdq	$14, %rax, %r8
	shrdq	$12, %rax, %rdi
	shrdq	$10, %rax, %rsi
	shrdq	$8, %rax, %rdx
	movq	%rbp, %rcx
	shrdq	$26, %rax, %rcx
	movq	8(%rsp), %rbp
	shrdq	$24, %rax, %rbp
	shrdq	$30, %rax, %r14
	shrdq	$28, %rax, %r12
	shrdq	$22, %rax, %r13
	shrdq	$20, %rax, %rbx
	shrdq	$18, %rax, %r11
	vpunpcklqdq	%xmm10, %xmm11, %xmm0
	vpunpcklqdq	%xmm12, %xmm13, %xmm5
	vmovq	%r11, %xmm21
	vmovq	%rbx, %xmm3
	vmovq	%r13, %xmm24
	vmovq	%r12, %xmm15
	vmovq	%r14, %xmm18
	vmovq	%rbp, %xmm19
	vmovq	%rcx, %xmm23
	vmovq	%rdx, %xmm1
	vmovdqa	%xmm1, 224(%rsp)
	vmovq	%rsi, %xmm12
	vmovq	%rdi, %xmm17
	vmovq	%r8, %xmm20
	vmovq	%r9, %xmm1
	vmovdqa	%xmm1, 160(%rsp)
	vmovq	%r10, %xmm1
	vmovdqa	%xmm1, 208(%rsp)
	vmovq	%r15, %xmm1
	vmovdqa	%xmm1, 192(%rsp)
	movq	%rax, %r14
	movq	%rax, 8(%rsp)
	movq	%rax, %rbp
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
	vmovq	%rax, %xmm10
	movq	%rax, %rcx
	shrq	$32, %rax
	vmovd	%eax, %xmm29
	vpbroadcastd	.LCPI3_30(%rip), %xmm1
	vpshufb	%xmm1, %xmm0, %xmm0
	vpbroadcastd	.LCPI3_31(%rip), %xmm1
	vpshufb	%xmm1, %xmm5, %xmm5
	vpblendw	$128, %xmm0, %xmm5, %xmm0
	shrq	$34, %rcx
	vmovd	%ecx, %xmm30
	vpunpcklqdq	%xmm25, %xmm27, %xmm5
	shrq	$36, %rdx
	vmovd	%edx, %xmm25
	vpunpcklqdq	%xmm26, %xmm28, %xmm27
	shrq	$38, %rsi
	vmovd	%esi, %xmm26
	vpbroadcastd	.LCPI3_30(%rip), %xmm11
	vpshufb	%xmm11, %xmm5, %xmm5
	vpbroadcastd	.LCPI3_31(%rip), %xmm16
	vpshufb	%xmm16, %xmm27, %xmm1
	vpblendw	$32, %xmm5, %xmm1, %xmm1
	shrq	$40, %r13
	vmovd	%r13d, %xmm27
	vpblendd	$8, %xmm0, %xmm1, %xmm0
	shrq	$42, %r12
	vmovd	%r12d, %xmm28
	vpunpcklqdq	%xmm7, %xmm9, %xmm1
	shrq	$44, %r15
	vmovd	%r15d, %xmm7
	vpunpcklqdq	%xmm6, %xmm8, %xmm5
	shrq	$46, %rbx
	vmovd	%ebx, %xmm6
	vpbroadcastd	.LCPI3_30(%rip), %xmm22
	vpshufb	%xmm22, %xmm1, %xmm1
	vpbroadcastd	.LCPI3_31(%rip), %xmm14
	vpshufb	%xmm14, %xmm5, %xmm5
	vpblendw	$8, %xmm1, %xmm5, %xmm9
	shrq	$48, %r11
	vmovd	%r11d, %xmm8
	vpunpcklbw	64(%rsp), %xmm2, %xmm1
	shrq	$50, %r10
	vmovd	%r10d, %xmm5
	vpunpcklqdq	%xmm31, %xmm4, %xmm2
	shrq	$52, %r9
	vmovd	%r9d, %xmm4
	vmovd	.LCPI3_32(%rip), %xmm13
	vpshufb	%xmm13, %xmm2, %xmm2
	vpblendw	$2, %xmm2, %xmm1, %xmm1
	shrq	$54, %r8
	vmovd	%r8d, %xmm31
	vpblendd	$2, %xmm9, %xmm1, %xmm1
	shrq	$56, %rdi
	vmovd	%edi, %xmm9
	vpblendd	$12, %xmm0, %xmm1, %xmm1
	shrq	$58, %rbp
	vmovd	%ebp, %xmm2
	vpunpcklqdq	32(%rsp), %xmm21, %xmm0
	vpunpcklqdq	%xmm3, %xmm24, %xmm21
	vpshufb	%xmm22, %xmm0, %xmm0
	vpshufb	%xmm14, %xmm21, %xmm3
	vpblendw	$8, %xmm0, %xmm3, %xmm0
	vpunpcklbw	%xmm15, %xmm18, %xmm3
	vpunpcklqdq	%xmm19, %xmm23, %xmm15
	vpshufb	%xmm13, %xmm15, %xmm15
	vpblendw	$2, %xmm15, %xmm3, %xmm3
	vpblendd	$2, %xmm0, %xmm3, %xmm0
	vpunpcklqdq	224(%rsp), %xmm12, %xmm3
	vpunpcklqdq	%xmm17, %xmm20, %xmm12
	vpshufb	%xmm11, %xmm3, %xmm3
	vpshufb	%xmm16, %xmm12, %xmm12
	vpblendw	$32, %xmm3, %xmm12, %xmm3
	vmovdqa	208(%rsp), %xmm11
	vpunpcklqdq	160(%rsp), %xmm11, %xmm11
	vmovdqa	192(%rsp), %xmm12
	vpunpcklqdq	128(%rsp), %xmm12, %xmm12
	vpshufb	.LCPI3_16(%rip), %xmm11, %xmm11
	vpshufb	.LCPI3_15(%rip), %xmm12, %xmm12
	vpblendw	$128, %xmm12, %xmm11, %xmm11
	vpblendd	$8, %xmm11, %xmm3, %xmm3
	vpblendd	$12, %xmm3, %xmm0, %xmm3
	vpunpcklqdq	%xmm29, %xmm30, %xmm0
	vpsrlq	$2, %xmm10, %xmm11
	vpunpcklqdq	%xmm10, %xmm11, %xmm11
	vinserti128	$1, %xmm11, %ymm0, %ymm0
	vpsrlq	$4, %xmm10, %xmm11
	vinserti32x4	$1, %xmm11, %ymm25, %ymm11
	vpsrlq	$6, %xmm10, %xmm12
	vinserti32x4	$1, %xmm12, %ymm26, %ymm12
	vpunpcklqdq	%ymm11, %ymm12, %ymm11
	vpbroadcastd	.LCPI3_33(%rip), %ymm12
	vpshufb	%ymm12, %ymm0, %ymm0
	vpshufb	%ymm12, %ymm11, %ymm11
	vpblendw	$128, %ymm0, %ymm11, %ymm0
	vpsrlq	$8, %xmm10, %xmm11
	vinserti32x4	$1, %xmm11, %ymm27, %ymm11
	vpsrlq	$10, %xmm10, %xmm12
	vinserti32x4	$1, %xmm12, %ymm28, %ymm12
	vpunpcklqdq	%ymm11, %ymm12, %ymm11
	vpsrlq	$12, %xmm10, %xmm12
	vinserti128	$1, %xmm12, %ymm7, %ymm7
	vpsrlq	$14, %xmm10, %xmm12
	vinserti128	$1, %xmm12, %ymm6, %ymm6
	vpbroadcastd	.LCPI3_33(%rip), %ymm12
	vpshufb	%ymm12, %ymm11, %ymm11
	vpunpcklqdq	%ymm7, %ymm6, %ymm6
	vpshufb	%ymm12, %ymm6, %ymm6
	vpblendw	$32, %ymm11, %ymm6, %ymm6
	vpblendd	$136, %ymm0, %ymm6, %ymm6
	vpsrlq	$16, %xmm10, %xmm0
	vpsrlq	$18, %xmm10, %xmm7
	vpunpcklqdq	%xmm0, %xmm7, %xmm0
	vpshufb	%xmm22, %xmm0, %xmm0
	vpsrlq	$20, %xmm10, %xmm7
	vpsrlq	$22, %xmm10, %xmm11
	vpunpcklqdq	%xmm7, %xmm11, %xmm7
	vpshufb	%xmm14, %xmm7, %xmm7
	vpblendw	$8, %xmm0, %xmm7, %xmm0
	vpsrlq	$24, %xmm10, %xmm7
	vpsrlq	$26, %xmm10, %xmm11
	vpunpcklqdq	%xmm7, %xmm11, %xmm7
	vpsrlq	$28, %xmm10, %xmm11
	vpsrlq	$30, %xmm10, %xmm10
	vpunpcklqdq	%xmm11, %xmm10, %xmm10
	vpmovqb	%xmm10, %xmm10
	vpshufb	%xmm13, %xmm7, %xmm7
	vpblendw	$2, %xmm7, %xmm10, %xmm7
	vpblendd	$2, %xmm0, %xmm7, %xmm7
	vpunpcklqdq	%xmm8, %xmm5, %xmm5
	vpunpcklqdq	%xmm4, %xmm31, %xmm4
	vinserti128	$1, %xmm3, %ymm1, %ymm0
	vpbroadcastd	.LCPI3_34(%rip), %ymm10
	vpand	%ymm0, %ymm10, %ymm0
	shrq	$62, %r14
	movq	8(%rsp), %rax
	shrq	$60, %rax
	vpshufb	%xmm22, %xmm5, %xmm5
	vpshufb	%xmm14, %xmm4, %xmm4
	vpblendw	$8, %xmm5, %xmm4, %xmm4
	vpunpcklqdq	%xmm9, %xmm2, %xmm2
	vmovd	%eax, %xmm5
	vmovd	%r14d, %xmm8
	vpunpcklqdq	%xmm5, %xmm8, %xmm5
	vpmovqb	%xmm5, %xmm5
	vpshufb	%xmm13, %xmm2, %xmm2
	vpblendw	$2, %xmm2, %xmm5, %xmm2
	vpblendd	$2, %xmm4, %xmm2, %xmm4
	vinserti128	$1, %xmm7, %ymm4, %ymm2
	vpblendd	$204, %ymm6, %ymm2, %ymm2
	vpand	%ymm2, %ymm10, %ymm2
	vpextrb	$4, %xmm2, %eax
	vpand	%xmm4, %xmm10, %xmm4
	vpmovzxdq	%xmm4, %xmm4
	vpxor	%xmm5, %xmm5, %xmm5
	vpsadbw	%xmm5, %xmm4, %xmm4
	vmovd	%xmm4, %ecx
	addb	%al, %cl
	vpextrb	$5, %xmm2, %eax
	vmovdqa	%ymm2, %ymm4
	vmovdqa	.LCPI3_25(%rip), %ymm5
	vpermt2w	%ymm0, %ymm5, %ymm4
	addb	%al, %cl
	vpand	%xmm1, %xmm10, %xmm1
	vpand	%xmm3, %xmm10, %xmm3
	vpalignr	$6, %xmm1, %xmm3, %xmm1
	vpsrldq	$6, %xmm3, %xmm3
	vextracti128	$1, %ymm0, %xmm5
	vpextrb	$15, %xmm5, %eax
	addb	%cl, %al
	vpextrb	$14, %xmm5, %ecx
	vextracti128	$1, %ymm4, %xmm5
	vpmovzxbw	%xmm5, %ymm5
	vpmovzxwq	%xmm5, %zmm6
	vextracti128	$1, %ymm5, %xmm5
	vpmovzxwq	%xmm5, %zmm5
	vpmovzxbw	%xmm4, %ymm4
	vpmovzxwq	%xmm4, %zmm7
	vextracti128	$1, %ymm4, %xmm4
	vpmovzxwq	%xmm4, %zmm4
	vpmovzxbw	%xmm1, %ymm1
	vpmovzxwq	%xmm1, %zmm8
	vextracti128	$1, %ymm1, %xmm1
	vpmovzxwq	%xmm1, %zmm1
	vpaddq	%zmm1, %zmm4, %zmm1
	vpaddq	%zmm5, %zmm1, %zmm1
	vpmovzxbq	%xmm3, %zmm3
	vpaddq	%zmm3, %zmm8, %zmm3
	vpaddq	%zmm3, %zmm7, %zmm3
	vpaddq	%zmm6, %zmm3, %zmm3
	vpaddq	%zmm1, %zmm3, %zmm1
	vextracti64x4	$1, %zmm1, %ymm3
	vpaddq	%zmm3, %zmm1, %zmm1
	vextracti128	$1, %ymm1, %xmm3
	vpaddq	%xmm3, %xmm1, %xmm1
	vpshufd	$238, %xmm1, %xmm3
	vpaddq	%xmm3, %xmm1, %xmm1
	movzbl	%al, %eax
	addq	%rcx, %rax
	vmovq	%xmm1, %rcx
	addq	%rcx, %rax
	cmpq	$128, %rax
	jne	.LBB3_80
	addq	$1028, 144(%rsp)
	movq	24(%rsp), %rcx
	leaq	1(%rcx), %rax
	movq	%rax, 160(%rsp)
	movl	%ecx, %eax
	bswapl	%eax
	movl	%eax, 32(%rsp)
	movq	16(%rsp), %rcx
	bswapq	%rcx
	movq	152(%rsp), %rax
	bswapl	%eax
	movl	%eax, 8(%rsp)
	vmovdqu	%ymm2, 6944(%rsp)
	vmovdqu	%ymm0, 6976(%rsp)
	xorl	%eax, %eax
	leaq	2920(%rsp), %rbx
	vpxor	%xmm1, %xmm1, %xmm1
	leaq	2720(%rsp), %rbp
	jmp	.LBB3_35
.LBB3_53:
	vmovdqa	2288(%rsp), %xmm0
	movq	128(%rsp), %rax
	vmovdqu	%xmm0, 20192(%rsp,%rax)
	movq	64(%rsp), %rax
	incq	%rax
	cmpq	$64, %rax
	je	.LBB3_54
.LBB3_35:
	movzbl	6944(%rsp,%rax), %r12d
	movq	%rax, 64(%rsp)
	movq	%rax, %rdx
	shlq	$4, %rdx
	movq	56(%rsp), %rax
	movq	%rdx, 128(%rsp)
	vmovdqu	(%rax,%rdx), %xmm0
	vmovdqa	%xmm0, 2288(%rsp)
	cmpq	$2, %r12
	ja	.LBB3_53
	movq	64(%rsp), %rax
	shll	$24, %eax
	movl	%eax, 16(%rsp)
	.p2align	4
.LBB3_37:
	vmovaps	2288(%rsp), %xmm0
	vmovaps	%xmm0, 10016(%rsp)
	movq	%r12, 10032(%rsp)
	movl	32(%rsp), %eax
	movl	%eax, 7968(%rsp)
	movl	$0, 7972(%rsp)
	movq	%rcx, %r14
	movq	%rcx, 7976(%rsp)
	movl	$0, 7984(%rsp)
	movl	8(%rsp), %eax
	movl	%eax, 7988(%rsp)
	movl	16(%rsp), %eax
	movl	%eax, 7992(%rsp)
	movbel	%r12d, 7996(%rsp)
	vmovdqu	%ymm1, 3032(%rsp)
	vmovdqu	%ymm1, 3008(%rsp)
	vmovdqu	%ymm1, 2976(%rsp)
	vmovdqu	%ymm1, 2944(%rsp)
	vmovdqu	%ymm1, 2912(%rsp)
	vmovdqu	%ymm1, 2880(%rsp)
	vmovdqu	%ymm1, 2848(%rsp)
	vmovdqu	%ymm1, 2816(%rsp)
	vmovdqu	%ymm1, 2784(%rsp)
	vmovdqu	%ymm1, 2752(%rsp)
	vmovdqu	%ymm1, 2720(%rsp)
	vmovdqa	96(%rsp), %xmm0
	vmovdqu	%xmm0, (%rbx)
	movq	3056(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 3056(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_39
	movq	3048(%rsp), %rax
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vxorps	2920(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2720(%rsp)
	vpxor	2952(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2752(%rsp)
	vpxor	2984(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2784(%rsp)
	vpxor	3016(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2816(%rsp)
	xorq	%rax, 2848(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 3056(%rsp)
	xorl	%edi, %edi
.LBB3_39:
	incq	%r12
	movl	$32, %r13d
	leaq	7968(%rsp), %rbx
	jmp	.LBB3_40
	.p2align	4
.LBB3_44:
	subq	%r15, %r13
	addq	%r15, %rbx
	testq	%r13, %r13
	je	.LBB3_45
.LBB3_40:
	movl	$136, %r15d
	subq	%rdi, %r15
	cmpq	%r15, %r13
	cmovbq	%r13, %r15
	leaq	(%r15,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_82
	cmpq	$137, %rsi
	jae	.LBB3_82
	leaq	2920(%rsp), %rax
	addq	%rax, %rdi
	movq	%rbx, %rsi
	movq	%r15, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	movq	3056(%rsp), %rdi
	addq	%r15, %rdi
	movq	%rdi, 3056(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_44
	movq	3048(%rsp), %rax
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vxorps	2920(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2720(%rsp)
	vpxor	2952(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2752(%rsp)
	vpxor	2984(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2784(%rsp)
	vpxor	3016(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2816(%rsp)
	xorq	%rax, 2848(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 3056(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_44
	.p2align	4
.LBB3_45:
	movl	$344, %edx
	leaq	240(%rsp), %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$16, %r13d
	movq	576(%rsp), %rdi
	leaq	10016(%rsp), %rbx
	jmp	.LBB3_46
	.p2align	4
.LBB3_50:
	subq	%r15, %r13
	addq	%r15, %rbx
	testq	%r13, %r13
	je	.LBB3_51
.LBB3_46:
	movl	$136, %r15d
	subq	%rdi, %r15
	cmpq	%r15, %r13
	cmovbq	%r13, %r15
	leaq	(%r15,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_82
	cmpq	$137, %rsi
	jae	.LBB3_82
	leaq	440(%rsp), %rax
	addq	%rax, %rdi
	movq	%rbx, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	576(%rsp), %rdi
	addq	%r15, %rdi
	movq	%rdi, 576(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_50
	movq	568(%rsp), %rax
	vmovups	240(%rsp), %ymm0
	vmovdqu	272(%rsp), %ymm1
	vmovdqu	304(%rsp), %ymm2
	vmovdqu	336(%rsp), %ymm3
	vxorps	440(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 240(%rsp)
	vpxor	472(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 272(%rsp)
	vpxor	504(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 304(%rsp)
	vpxor	536(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 336(%rsp)
	xorq	%rax, 368(%rsp)
	leaq	240(%rsp), %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 576(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_50
	.p2align	4
.LBB3_51:
	movq	432(%rsp), %rax
	vmovups	400(%rsp), %ymm0
	vmovups	%ymm0, 2880(%rsp)
	vmovups	368(%rsp), %ymm0
	vmovups	%ymm0, 2848(%rsp)
	vmovups	240(%rsp), %ymm0
	vmovups	272(%rsp), %ymm1
	vmovups	304(%rsp), %ymm2
	vmovups	336(%rsp), %ymm3
	vmovups	%ymm3, 2816(%rsp)
	vmovups	%ymm2, 2784(%rsp)
	movq	%rax, 2912(%rsp)
	vmovups	%ymm1, 2752(%rsp)
	vmovups	%ymm0, 2720(%rsp)
	movq	%rdi, %rbx
	cmpq	$137, %rdi
	jae	.LBB3_85
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 1360(%rsp)
	vmovups	%ymm0, 1328(%rsp)
	vmovups	%ymm0, 1296(%rsp)
	vmovups	%ymm0, 1264(%rsp)
	movq	$0, 1392(%rsp)
	leaq	1264(%rsp), %rdi
	leaq	440(%rsp), %rsi
	movq	%rbx, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, 1264(%rsp,%rbx)
	xorb	$-128, 1399(%rsp)
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vxorps	1264(%rsp), %ymm0, %ymm0
	vpxor	1296(%rsp), %ymm1, %ymm1
	vpxor	1328(%rsp), %ymm2, %ymm2
	vpxor	1360(%rsp), %ymm3, %ymm3
	vmovups	%ymm0, 2720(%rsp)
	vmovdqu	%ymm1, 2752(%rsp)
	vmovdqu	%ymm2, 2784(%rsp)
	movq	1392(%rsp), %rax
	vmovdqu	%ymm3, 2816(%rsp)
	xorq	%rax, 2848(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	vpxor	%xmm1, %xmm1, %xmm1
	vmovups	2720(%rsp), %ymm0
	vmovups	%ymm0, 1264(%rsp)
	vmovdqa	2720(%rsp), %xmm0
	vmovdqa	%xmm0, 2288(%rsp)
	cmpq	$3, %r12
	leaq	2920(%rsp), %rbx
	movq	%r14, %rcx
	jne	.LBB3_37
	jmp	.LBB3_53
.LBB3_54:
	movl	32(%rsp), %eax
	movl	%eax, 1264(%rsp)
	movl	$0, 1268(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rcx, 1272(%rsp)
	movl	$16777216, 1280(%rsp)
	movl	8(%rsp), %eax
	movl	%eax, 1284(%rsp)
	movq	$0, 1288(%rsp)
	vmovdqu	%ymm1, 3032(%rsp)
	vmovdqu	%ymm1, 3008(%rsp)
	vmovdqu	%ymm1, 2976(%rsp)
	vmovdqu	%ymm1, 2944(%rsp)
	vmovdqu	%ymm1, 2912(%rsp)
	vmovdqu	%ymm1, 2880(%rsp)
	vmovdqu	%ymm1, 2848(%rsp)
	vmovdqu	%ymm1, 2816(%rsp)
	vmovdqu	%ymm1, 2784(%rsp)
	vmovdqu	%ymm1, 2752(%rsp)
	vmovdqu	%ymm1, 2720(%rsp)
	movl	$16, %edx
	movq	%rbp, %rdi
	leaq	96(%rsp), %r15
	movq	%r15, %rsi
	vzeroupper
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%rbp, %rdi
	leaq	1264(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	leaq	240(%rsp), %r14
	movq	%r14, %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$1024, %edx
	movq	%r14, %rdi
	leaq	20192(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	11040(%rsp), %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	vmovdqu	11040(%rsp), %xmm0
	vmovdqa	%xmm0, 2704(%rsp)
	vmovdqa	%xmm0, 2288(%rsp)
	movq	24(%rsp), %r8
	testq	%r8, %r8
	je	.LBB3_55
	movq	%r8, %rax
	decq	%rax
	vpbroadcastq	%rax, %xmm0
	vpcmpnltuq	.LCPI3_14(%rip), %xmm0, %k1
	vpbroadcastq	.LCPI3_5(%rip), %xmm0 {%k1} {z}
	vpshufd	$238, %xmm0, %xmm1
	vpaddq	%xmm1, %xmm0, %xmm0
	vmovd	%xmm0, %edi
	jmp	.LBB3_57
.LBB3_55:
	xorl	%edi, %edi
.LBB3_57:
	leaq	80(%rsp), %r13
	movq	48(%rsp), %rax
	leaq	(%rdi,%rax), %rsi
	cmpq	%rdi, %rsi
	vpxor	%xmm1, %xmm1, %xmm1
	movq	152(%rsp), %r14
	jb	.LBB3_86
	cmpq	$27, %rsi
	jae	.LBB3_86
	cmpq	$0, 48(%rsp)
	je	.LBB3_87
	shlq	$4, %rdi
	leaq	16672(%rsp), %rax
	addq	%rax, %rdi
	vmovaps	2288(%rsp), %xmm0
	vmovaps	%xmm0, 10016(%rsp)
	shll	$24, %r8d
	xorl	%r12d, %r12d
	movq	%r8, 24(%rsp)
	movq	%rdi, 32(%rsp)
.LBB3_61:
	vmovaps	10016(%rsp), %xmm0
	vmovaps	%xmm0, 7968(%rsp)
	movq	%r12, %rax
	shlq	$4, %rax
	addq	%rdi, %rax
	movl	$1, %ecx
	shlxq	%r12, %rcx, %rcx
	testl	%r14d, %ecx
	movq	%rax, %rcx
	leaq	7968(%rsp), %rdx
	cmoveq	%rdx, %rcx
	cmovneq	%rdx, %rax
	vmovups	(%rcx), %xmm0
	vmovaps	%xmm0, 11040(%rsp)
	vmovups	(%rax), %xmm0
	leaq	11056(%rsp), %rax
	vmovups	%xmm0, (%rax)
	incq	%r12
	shrxq	%r12, %r14, %rax
	movl	%r8d, 6944(%rsp)
	movl	$0, 6948(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 6952(%rsp)
	movq	$33554432, 6960(%rsp)
	movbel	%r12d, 6968(%rsp)
	movbel	%eax, 6972(%rsp)
	vmovdqu	%ymm1, 3032(%rsp)
	vmovdqu	%ymm1, 3008(%rsp)
	vmovdqu	%ymm1, 2976(%rsp)
	vmovdqu	%ymm1, 2944(%rsp)
	vmovdqu	%ymm1, 2912(%rsp)
	vmovdqu	%ymm1, 2880(%rsp)
	vmovdqu	%ymm1, 2848(%rsp)
	vmovdqu	%ymm1, 2816(%rsp)
	vmovdqu	%ymm1, 2784(%rsp)
	vmovdqu	%ymm1, 2752(%rsp)
	vmovdqu	%ymm1, 2720(%rsp)
	vmovdqa	96(%rsp), %xmm0
	vmovdqu	%xmm0, (%rbx)
	movq	3056(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 3056(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_63
	movq	3048(%rsp), %rax
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vxorps	2920(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2720(%rsp)
	vpxor	2952(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2752(%rsp)
	vpxor	2984(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2784(%rsp)
	vpxor	3016(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2816(%rsp)
	xorq	%rax, 2848(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 3056(%rsp)
	xorl	%edi, %edi
.LBB3_63:
	movl	$32, %ebx
	leaq	6944(%rsp), %r15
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
	jb	.LBB3_82
	cmpq	$137, %rsi
	jae	.LBB3_82
	leaq	2920(%rsp), %rax
	addq	%rax, %rdi
	movq	%r15, %rsi
	movq	%r13, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	movq	3056(%rsp), %rdi
	addq	%r13, %rdi
	movq	%rdi, 3056(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_68
	movq	3048(%rsp), %rax
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vxorps	2920(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 2720(%rsp)
	vpxor	2952(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 2752(%rsp)
	vpxor	2984(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 2784(%rsp)
	vpxor	3016(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 2816(%rsp)
	xorq	%rax, 2848(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 3056(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_68
.LBB3_69:
	movl	$344, %edx
	leaq	240(%rsp), %rdi
	movq	%rbp, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$32, %ebx
	movq	576(%rsp), %rdi
	leaq	11040(%rsp), %r15
	jmp	.LBB3_70
.LBB3_74:
	subq	%r13, %rbx
	addq	%r13, %r15
	testq	%rbx, %rbx
	je	.LBB3_75
.LBB3_70:
	movl	$136, %r13d
	subq	%rdi, %r13
	cmpq	%r13, %rbx
	cmovbq	%rbx, %r13
	leaq	(%rdi,%r13), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_82
	cmpq	$137, %rsi
	jae	.LBB3_82
	leaq	440(%rsp), %rax
	addq	%rax, %rdi
	movq	%r15, %rsi
	movq	%r13, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	576(%rsp), %rdi
	addq	%r13, %rdi
	movq	%rdi, 576(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_74
	movq	568(%rsp), %rax
	vmovups	240(%rsp), %ymm0
	vmovdqu	272(%rsp), %ymm1
	vmovdqu	304(%rsp), %ymm2
	vmovdqu	336(%rsp), %ymm3
	vxorps	440(%rsp), %ymm0, %ymm0
	vmovups	%ymm0, 240(%rsp)
	vpxor	472(%rsp), %ymm1, %ymm0
	vmovdqu	%ymm0, 272(%rsp)
	vpxor	504(%rsp), %ymm2, %ymm0
	vmovdqu	%ymm0, 304(%rsp)
	vpxor	536(%rsp), %ymm3, %ymm0
	vmovdqu	%ymm0, 336(%rsp)
	xorq	%rax, 368(%rsp)
	leaq	240(%rsp), %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 576(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_74
.LBB3_75:
	movq	432(%rsp), %rax
	vmovups	400(%rsp), %ymm0
	vmovups	%ymm0, 2880(%rsp)
	vmovups	368(%rsp), %ymm0
	vmovups	%ymm0, 2848(%rsp)
	vmovups	240(%rsp), %ymm0
	vmovups	272(%rsp), %ymm1
	vmovups	304(%rsp), %ymm2
	vmovups	336(%rsp), %ymm3
	vmovups	%ymm3, 2816(%rsp)
	vmovups	%ymm2, 2784(%rsp)
	movq	%rax, 2912(%rsp)
	vmovups	%ymm1, 2752(%rsp)
	vmovups	%ymm0, 2720(%rsp)
	movq	%rdi, %r15
	cmpq	$137, %rdi
	jae	.LBB3_88
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 1360(%rsp)
	vmovups	%ymm0, 1328(%rsp)
	vmovups	%ymm0, 1296(%rsp)
	vmovups	%ymm0, 1264(%rsp)
	movq	$0, 1392(%rsp)
	leaq	1264(%rsp), %rdi
	leaq	440(%rsp), %rsi
	movq	%r15, %rdx
	vzeroupper
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, 1264(%rsp,%r15)
	xorb	$-128, 1399(%rsp)
	vmovups	2720(%rsp), %ymm0
	vmovdqu	2752(%rsp), %ymm1
	vmovdqu	2784(%rsp), %ymm2
	vmovdqu	2816(%rsp), %ymm3
	vxorps	1264(%rsp), %ymm0, %ymm0
	vpxor	1296(%rsp), %ymm1, %ymm1
	vpxor	1328(%rsp), %ymm2, %ymm2
	vpxor	1360(%rsp), %ymm3, %ymm3
	vmovups	%ymm0, 2720(%rsp)
	vmovdqu	%ymm1, 2752(%rsp)
	vmovdqu	%ymm2, 2784(%rsp)
	movq	1392(%rsp), %rax
	vmovdqu	%ymm3, 2816(%rsp)
	xorq	%rax, 2848(%rsp)
	movq	%rbp, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	vpxor	%xmm1, %xmm1, %xmm1
	vmovups	2720(%rsp), %ymm0
	vmovups	%ymm0, 1264(%rsp)
	vmovdqa	2720(%rsp), %xmm0
	vmovdqa	%xmm0, 10016(%rsp)
	cmpq	48(%rsp), %r12
	leaq	2920(%rsp), %rbx
	leaq	80(%rsp), %r13
	movq	24(%rsp), %r8
	movq	32(%rsp), %rdi
	jne	.LBB3_61
	vmovaps	10016(%rsp), %xmm0
	vmovaps	%xmm0, 2720(%rsp)
	leaq	96(%rsp), %r15
	jmp	.LBB3_78
.LBB3_87:
	vmovaps	2288(%rsp), %xmm0
	vmovaps	%xmm0, 2720(%rsp)
.LBB3_78:
	vmovdqa	2720(%rsp), %xmm0
	vmovdqa	%xmm0, 80(%rsp)
	movq	144(%rsp), %rcx
	leaq	(%rsp,%rcx), %rax
	addq	$12448, %rax
	movq	%rax, 56(%rsp)
	movq	160(%rsp), %rsi
	cmpq	$7740, %rcx
	leaq	.Lanon.bee145f0cb2eac5728ff95be1b200579.2(%rip), %rcx
	vmovdqa	.LCPI3_14(%rip), %xmm1
	jne	.LBB3_30
	vmovdqa	80(%rsp), %xmm0
	vpxor	112(%rsp), %xmm0, %xmm0
	xorl	%eax, %eax
	vptest	%xmm0, %xmm0
	sete	%al
	jmp	.LBB3_81
.LBB3_82:
	movl	$136, %edx
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_83:
	movl	$136, %edx
	movq	%r14, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_84:
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%r14, %rsi
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_80:
	xorl	%eax, %eax
.LBB3_81:
	addq	$21256, %rsp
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
.LBB3_85:
	.cfi_def_cfa_offset 21312
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%rbx, %rsi
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_88:
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%r15, %rsi
	vzeroupper
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_86:
	movl	$26, %edx
	vzeroupper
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
	leaq	32(%rsp), %rbp
	vmovups	16(%rdi), %xmm0
	vmovaps	%xmm0, 32(%rsp)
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

	.section	.rodata,"a",@progbits
	.p2align	6, 0x0
.LCPI9_0:
	.quad	4
	.quad	0
	.quad	1
	.quad	2
	.quad	3
	.quad	5
	.quad	6
	.quad	7
.LCPI9_1:
	.quad	1
	.quad	2
	.quad	3
	.quad	4
	.quad	0
	.quad	5
	.quad	6
	.quad	7
.LCPI9_2:
	.quad	0
	.quad	1
	.quad	62
	.quad	28
	.quad	27
	.quad	0
	.quad	0
	.quad	0
.LCPI9_3:
	.quad	44
	.quad	6
	.quad	55
	.quad	20
	.quad	36
	.quad	0
	.quad	0
	.quad	0
.LCPI9_4:
	.quad	2
	.quad	3
	.quad	4
	.quad	0
	.quad	1
	.quad	5
	.quad	6
	.quad	7
.LCPI9_5:
	.quad	43
	.quad	25
	.quad	39
	.quad	3
	.quad	10
	.quad	0
	.quad	0
	.quad	0
.LCPI9_6:
	.quad	3
	.quad	4
	.quad	0
	.quad	1
	.quad	2
	.quad	5
	.quad	6
	.quad	7
.LCPI9_7:
	.quad	21
	.quad	8
	.quad	41
	.quad	45
	.quad	15
	.quad	0
	.quad	0
	.quad	0
.LCPI9_8:
	.quad	14
	.quad	18
	.quad	2
	.quad	61
	.quad	56
	.quad	0
	.quad	0
	.quad	0
.LCPI9_10:
	.quad	0
	.quad	3
	.quad	18
	.quad	36
	.quad	41
	.quad	0
	.quad	0
	.quad	0
.LCPI9_11:
	.quad	21
	.quad	28
	.quad	25
	.quad	56
	.quad	55
	.quad	0
	.quad	0
	.quad	0
.LCPI9_12:
	.quad	44
	.quad	45
	.quad	1
	.quad	10
	.quad	2
	.quad	0
	.quad	0
	.quad	0
.LCPI9_13:
	.quad	14
	.quad	20
	.quad	8
	.quad	27
	.quad	39
	.quad	0
	.quad	0
	.quad	0
.LCPI9_14:
	.quad	43
	.quad	61
	.quad	6
	.quad	15
	.quad	62
	.quad	0
	.quad	0
	.quad	0
.LCPI9_16:
	.quad	0
	.quad	6
	.quad	39
	.quad	45
	.quad	56
	.quad	0
	.quad	0
	.quad	0
.LCPI9_17:
	.quad	43
	.quad	8
	.quad	2
	.quad	28
	.quad	36
	.quad	0
	.quad	0
	.quad	0
.LCPI9_18:
	.quad	14
	.quad	1
	.quad	55
	.quad	3
	.quad	15
	.quad	0
	.quad	0
	.quad	0
.LCPI9_19:
	.quad	44
	.quad	25
	.quad	41
	.quad	61
	.quad	27
	.quad	0
	.quad	0
	.quad	0
.LCPI9_20:
	.quad	21
	.quad	18
	.quad	62
	.quad	20
	.quad	10
	.quad	0
	.quad	0
	.quad	0
.LCPI9_22:
	.quad	0
	.quad	10
	.quad	61
	.quad	55
	.quad	8
	.quad	0
	.quad	0
	.quad	0
.LCPI9_23:
	.quad	44
	.quad	15
	.quad	28
	.quad	39
	.quad	18
	.quad	0
	.quad	0
	.quad	0
.LCPI9_24:
	.quad	43
	.quad	56
	.quad	20
	.quad	41
	.quad	1
	.quad	0
	.quad	0
	.quad	0
.LCPI9_25:
	.quad	21
	.quad	27
	.quad	3
	.quad	2
	.quad	6
	.quad	0
	.quad	0
	.quad	0
.LCPI9_26:
	.quad	14
	.quad	36
	.quad	45
	.quad	62
	.quad	25
	.quad	0
	.quad	0
	.quad	0
.LCPI9_28:
	.quad	0
	.quad	15
	.quad	20
	.quad	2
	.quad	25
	.quad	0
	.quad	0
	.quad	0
.LCPI9_29:
	.quad	14
	.quad	10
	.quad	28
	.quad	41
	.quad	6
	.quad	0
	.quad	0
	.quad	0
.LCPI9_30:
	.quad	21
	.quad	36
	.quad	61
	.quad	39
	.quad	1
	.quad	0
	.quad	0
	.quad	0
.LCPI9_31:
	.quad	43
	.quad	27
	.quad	45
	.quad	55
	.quad	18
	.quad	0
	.quad	0
	.quad	0
.LCPI9_32:
	.quad	44
	.quad	56
	.quad	3
	.quad	62
	.quad	8
	.quad	0
	.quad	0
	.quad	0
.LCPI9_34:
	.quad	0
	.quad	21
	.quad	44
	.quad	14
	.quad	43
	.quad	0
	.quad	0
	.quad	0
.LCPI9_35:
	.quad	36
	.quad	56
	.quad	10
	.quad	27
	.quad	15
	.quad	0
	.quad	0
	.quad	0
.LCPI9_36:
	.quad	3
	.quad	28
	.quad	45
	.quad	20
	.quad	61
	.quad	0
	.quad	0
	.quad	0
.LCPI9_37:
	.quad	41
	.quad	55
	.quad	2
	.quad	39
	.quad	62
	.quad	0
	.quad	0
	.quad	0
.LCPI9_38:
	.quad	18
	.quad	25
	.quad	1
	.quad	8
	.quad	6
	.quad	0
	.quad	0
	.quad	0
.LCPI9_40:
	.quad	0
	.quad	28
	.quad	1
	.quad	27
	.quad	62
	.quad	0
	.quad	0
	.quad	0
.LCPI9_41:
	.quad	44
	.quad	20
	.quad	6
	.quad	36
	.quad	55
	.quad	0
	.quad	0
	.quad	0
.LCPI9_42:
	.quad	43
	.quad	3
	.quad	25
	.quad	10
	.quad	39
	.quad	0
	.quad	0
	.quad	0
.LCPI9_43:
	.quad	21
	.quad	45
	.quad	8
	.quad	15
	.quad	41
	.quad	0
	.quad	0
	.quad	0
.LCPI9_44:
	.quad	14
	.quad	61
	.quad	18
	.quad	56
	.quad	2
	.quad	0
	.quad	0
	.quad	0
.LCPI9_46:
	.quad	0
	.quad	36
	.quad	3
	.quad	41
	.quad	18
	.quad	0
	.quad	0
	.quad	0
.LCPI9_47:
	.quad	21
	.quad	56
	.quad	28
	.quad	55
	.quad	25
	.quad	0
	.quad	0
	.quad	0
.LCPI9_48:
	.quad	44
	.quad	10
	.quad	45
	.quad	2
	.quad	1
	.quad	0
	.quad	0
	.quad	0
.LCPI9_49:
	.quad	14
	.quad	27
	.quad	20
	.quad	39
	.quad	8
	.quad	0
	.quad	0
	.quad	0
.LCPI9_50:
	.quad	43
	.quad	15
	.quad	61
	.quad	62
	.quad	6
	.quad	0
	.quad	0
	.quad	0
.LCPI9_52:
	.quad	0
	.quad	45
	.quad	6
	.quad	56
	.quad	39
	.quad	0
	.quad	0
	.quad	0
.LCPI9_53:
	.quad	43
	.quad	28
	.quad	8
	.quad	36
	.quad	2
	.quad	0
	.quad	0
	.quad	0
.LCPI9_54:
	.quad	14
	.quad	3
	.quad	1
	.quad	15
	.quad	55
	.quad	0
	.quad	0
	.quad	0
.LCPI9_55:
	.quad	44
	.quad	61
	.quad	25
	.quad	27
	.quad	41
	.quad	0
	.quad	0
	.quad	0
.LCPI9_56:
	.quad	21
	.quad	20
	.quad	18
	.quad	10
	.quad	62
	.quad	0
	.quad	0
	.quad	0
.LCPI9_58:
	.quad	0
	.quad	55
	.quad	10
	.quad	8
	.quad	61
	.quad	0
	.quad	0
	.quad	0
.LCPI9_59:
	.quad	44
	.quad	39
	.quad	15
	.quad	18
	.quad	28
	.quad	0
	.quad	0
	.quad	0
.LCPI9_60:
	.quad	43
	.quad	41
	.quad	56
	.quad	1
	.quad	20
	.quad	0
	.quad	0
	.quad	0
.LCPI9_61:
	.quad	21
	.quad	2
	.quad	27
	.quad	6
	.quad	3
	.quad	0
	.quad	0
	.quad	0
.LCPI9_62:
	.quad	14
	.quad	62
	.quad	36
	.quad	25
	.quad	45
	.quad	0
	.quad	0
	.quad	0
.LCPI9_64:
	.quad	0
	.quad	2
	.quad	15
	.quad	25
	.quad	20
	.quad	0
	.quad	0
	.quad	0
.LCPI9_65:
	.quad	14
	.quad	41
	.quad	10
	.quad	6
	.quad	28
	.quad	0
	.quad	0
	.quad	0
.LCPI9_66:
	.quad	21
	.quad	39
	.quad	36
	.quad	1
	.quad	61
	.quad	0
	.quad	0
	.quad	0
.LCPI9_67:
	.quad	43
	.quad	55
	.quad	27
	.quad	18
	.quad	45
	.quad	0
	.quad	0
	.quad	0
.LCPI9_68:
	.quad	44
	.quad	62
	.quad	56
	.quad	8
	.quad	3
	.quad	0
	.quad	0
	.quad	0
.LCPI9_70:
	.quad	0
	.quad	14
	.quad	21
	.quad	43
	.quad	44
	.quad	0
	.quad	0
	.quad	0
.LCPI9_71:
	.quad	36
	.quad	27
	.quad	56
	.quad	15
	.quad	10
	.quad	0
	.quad	0
	.quad	0
.LCPI9_72:
	.quad	3
	.quad	20
	.quad	28
	.quad	61
	.quad	45
	.quad	0
	.quad	0
	.quad	0
.LCPI9_73:
	.quad	41
	.quad	39
	.quad	55
	.quad	62
	.quad	2
	.quad	0
	.quad	0
	.quad	0
.LCPI9_74:
	.quad	18
	.quad	8
	.quad	25
	.quad	6
	.quad	1
	.quad	0
	.quad	0
	.quad	0
.LCPI9_76:
	.quad	0
	.quad	27
	.quad	28
	.quad	62
	.quad	1
	.quad	0
	.quad	0
	.quad	0
.LCPI9_77:
	.quad	44
	.quad	36
	.quad	20
	.quad	55
	.quad	6
	.quad	0
	.quad	0
	.quad	0
.LCPI9_78:
	.quad	43
	.quad	10
	.quad	3
	.quad	39
	.quad	25
	.quad	0
	.quad	0
	.quad	0
.LCPI9_79:
	.quad	21
	.quad	15
	.quad	45
	.quad	41
	.quad	8
	.quad	0
	.quad	0
	.quad	0
.LCPI9_80:
	.quad	14
	.quad	56
	.quad	61
	.quad	2
	.quad	18
	.quad	0
	.quad	0
	.quad	0
.LCPI9_82:
	.quad	0
	.quad	41
	.quad	36
	.quad	18
	.quad	3
	.quad	0
	.quad	0
	.quad	0
.LCPI9_83:
	.quad	21
	.quad	55
	.quad	56
	.quad	25
	.quad	28
	.quad	0
	.quad	0
	.quad	0
.LCPI9_84:
	.quad	44
	.quad	2
	.quad	10
	.quad	1
	.quad	45
	.quad	0
	.quad	0
	.quad	0
.LCPI9_85:
	.quad	14
	.quad	39
	.quad	27
	.quad	8
	.quad	20
	.quad	0
	.quad	0
	.quad	0
.LCPI9_86:
	.quad	43
	.quad	62
	.quad	15
	.quad	6
	.quad	61
	.quad	0
	.quad	0
	.quad	0
.LCPI9_88:
	.quad	0
	.quad	56
	.quad	45
	.quad	39
	.quad	6
	.quad	0
	.quad	0
	.quad	0
.LCPI9_89:
	.quad	43
	.quad	36
	.quad	28
	.quad	2
	.quad	8
	.quad	0
	.quad	0
	.quad	0
.LCPI9_90:
	.quad	14
	.quad	15
	.quad	3
	.quad	55
	.quad	1
	.quad	0
	.quad	0
	.quad	0
.LCPI9_91:
	.quad	44
	.quad	27
	.quad	61
	.quad	41
	.quad	25
	.quad	0
	.quad	0
	.quad	0
.LCPI9_92:
	.quad	21
	.quad	10
	.quad	20
	.quad	62
	.quad	18
	.quad	0
	.quad	0
	.quad	0
.LCPI9_94:
	.quad	0
	.quad	8
	.quad	55
	.quad	61
	.quad	10
	.quad	0
	.quad	0
	.quad	0
.LCPI9_95:
	.quad	44
	.quad	18
	.quad	39
	.quad	28
	.quad	15
	.quad	0
	.quad	0
	.quad	0
.LCPI9_96:
	.quad	43
	.quad	1
	.quad	41
	.quad	20
	.quad	56
	.quad	0
	.quad	0
	.quad	0
.LCPI9_97:
	.quad	21
	.quad	6
	.quad	2
	.quad	3
	.quad	27
	.quad	0
	.quad	0
	.quad	0
.LCPI9_98:
	.quad	14
	.quad	25
	.quad	62
	.quad	45
	.quad	36
	.quad	0
	.quad	0
	.quad	0
.LCPI9_100:
	.quad	0
	.quad	25
	.quad	2
	.quad	20
	.quad	15
	.quad	0
	.quad	0
	.quad	0
.LCPI9_101:
	.quad	14
	.quad	6
	.quad	41
	.quad	28
	.quad	10
	.quad	0
	.quad	0
	.quad	0
.LCPI9_102:
	.quad	21
	.quad	1
	.quad	39
	.quad	61
	.quad	36
	.quad	0
	.quad	0
	.quad	0
.LCPI9_103:
	.quad	43
	.quad	18
	.quad	55
	.quad	45
	.quad	27
	.quad	0
	.quad	0
	.quad	0
.LCPI9_104:
	.quad	44
	.quad	8
	.quad	62
	.quad	3
	.quad	56
	.quad	0
	.quad	0
	.quad	0
.LCPI9_106:
	.quad	0
	.quad	43
	.quad	14
	.quad	44
	.quad	21
	.quad	0
	.quad	0
	.quad	0
.LCPI9_107:
	.quad	36
	.quad	15
	.quad	27
	.quad	10
	.quad	56
	.quad	0
	.quad	0
	.quad	0
.LCPI9_108:
	.quad	3
	.quad	61
	.quad	20
	.quad	45
	.quad	28
	.quad	0
	.quad	0
	.quad	0
.LCPI9_109:
	.quad	41
	.quad	62
	.quad	39
	.quad	2
	.quad	55
	.quad	0
	.quad	0
	.quad	0
.LCPI9_110:
	.quad	18
	.quad	6
	.quad	8
	.quad	1
	.quad	25
	.quad	0
	.quad	0
	.quad	0
.LCPI9_112:
	.quad	0
	.quad	62
	.quad	27
	.quad	1
	.quad	28
	.quad	0
	.quad	0
	.quad	0
.LCPI9_113:
	.quad	44
	.quad	55
	.quad	36
	.quad	6
	.quad	20
	.quad	0
	.quad	0
	.quad	0
.LCPI9_114:
	.quad	43
	.quad	39
	.quad	10
	.quad	25
	.quad	3
	.quad	0
	.quad	0
	.quad	0
.LCPI9_115:
	.quad	21
	.quad	41
	.quad	15
	.quad	8
	.quad	45
	.quad	0
	.quad	0
	.quad	0
.LCPI9_116:
	.quad	14
	.quad	2
	.quad	56
	.quad	18
	.quad	61
	.quad	0
	.quad	0
	.quad	0
.LCPI9_118:
	.quad	0
	.quad	18
	.quad	41
	.quad	3
	.quad	36
	.quad	0
	.quad	0
	.quad	0
.LCPI9_119:
	.quad	21
	.quad	25
	.quad	55
	.quad	28
	.quad	56
	.quad	0
	.quad	0
	.quad	0
.LCPI9_120:
	.quad	44
	.quad	1
	.quad	2
	.quad	45
	.quad	10
	.quad	0
	.quad	0
	.quad	0
.LCPI9_121:
	.quad	14
	.quad	8
	.quad	39
	.quad	20
	.quad	27
	.quad	0
	.quad	0
	.quad	0
.LCPI9_122:
	.quad	43
	.quad	6
	.quad	62
	.quad	61
	.quad	15
	.quad	0
	.quad	0
	.quad	0
.LCPI9_124:
	.quad	0
	.quad	39
	.quad	56
	.quad	6
	.quad	45
	.quad	0
	.quad	0
	.quad	0
.LCPI9_125:
	.quad	43
	.quad	2
	.quad	36
	.quad	8
	.quad	28
	.quad	0
	.quad	0
	.quad	0
.LCPI9_126:
	.quad	14
	.quad	55
	.quad	15
	.quad	1
	.quad	3
	.quad	0
	.quad	0
	.quad	0
.LCPI9_127:
	.quad	44
	.quad	41
	.quad	27
	.quad	25
	.quad	61
	.quad	0
	.quad	0
	.quad	0
.LCPI9_128:
	.quad	21
	.quad	62
	.quad	10
	.quad	18
	.quad	20
	.quad	0
	.quad	0
	.quad	0
.LCPI9_129:
	.quad	0
	.quad	61
	.quad	8
	.quad	10
	.quad	55
	.quad	0
	.quad	0
	.quad	0
.LCPI9_130:
	.quad	44
	.quad	28
	.quad	18
	.quad	15
	.quad	39
	.quad	0
	.quad	0
	.quad	0
.LCPI9_131:
	.quad	43
	.quad	20
	.quad	1
	.quad	56
	.quad	41
	.quad	0
	.quad	0
	.quad	0
.LCPI9_132:
	.quad	21
	.quad	3
	.quad	6
	.quad	27
	.quad	2
	.quad	0
	.quad	0
	.quad	0
.LCPI9_133:
	.quad	14
	.quad	45
	.quad	25
	.quad	36
	.quad	62
	.quad	0
	.quad	0
	.quad	0
.LCPI9_135:
	.quad	0
	.quad	20
	.quad	25
	.quad	15
	.quad	2
	.quad	0
	.quad	0
	.quad	0
.LCPI9_136:
	.quad	14
	.quad	28
	.quad	6
	.quad	10
	.quad	41
	.quad	0
	.quad	0
	.quad	0
.LCPI9_137:
	.quad	21
	.quad	61
	.quad	1
	.quad	36
	.quad	39
	.quad	0
	.quad	0
	.quad	0
.LCPI9_138:
	.quad	43
	.quad	45
	.quad	18
	.quad	27
	.quad	55
	.quad	0
	.quad	0
	.quad	0
.LCPI9_139:
	.quad	44
	.quad	3
	.quad	8
	.quad	56
	.quad	62
	.quad	0
	.quad	0
	.quad	0
.LCPI9_140:
	.quad	0
	.quad	44
	.quad	43
	.quad	21
	.quad	14
	.quad	0
	.quad	0
	.quad	0
.LCPI9_141:
	.quad	36
	.quad	10
	.quad	15
	.quad	56
	.quad	27
	.quad	0
	.quad	0
	.quad	0
.LCPI9_142:
	.quad	3
	.quad	45
	.quad	61
	.quad	28
	.quad	20
	.quad	0
	.quad	0
	.quad	0
.LCPI9_143:
	.quad	18
	.quad	1
	.quad	6
	.quad	25
	.quad	8
	.quad	0
	.quad	0
	.quad	0
.LCPI9_145:
	.quad	41
	.quad	2
	.quad	62
	.quad	55
	.quad	39
	.quad	0
	.quad	0
	.quad	0
	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4, 0x0
.LCPI9_9:
	.long	1
	.long	0
	.long	0
	.long	0
.LCPI9_15:
	.long	32898
	.long	0
	.long	0
	.long	0
.LCPI9_21:
	.quad	-9223372036854742902
	.quad	0
.LCPI9_27:
	.quad	-9223372034707259392
	.quad	0
.LCPI9_33:
	.long	32907
	.long	0
	.long	0
	.long	0
.LCPI9_39:
	.long	2147483649
	.long	0
	.long	0
	.long	0
.LCPI9_45:
	.quad	-9223372034707259263
	.quad	0
.LCPI9_51:
	.quad	-9223372036854743031
	.quad	0
.LCPI9_57:
	.long	138
	.long	0
	.long	0
	.long	0
.LCPI9_63:
	.long	136
	.long	0
	.long	0
	.long	0
.LCPI9_69:
	.long	2147516425
	.long	0
	.long	0
	.long	0
.LCPI9_75:
	.long	2147483658
	.long	0
	.long	0
	.long	0
.LCPI9_81:
	.long	2147516555
	.long	0
	.long	0
	.long	0
.LCPI9_87:
	.quad	-9223372036854775669
	.quad	0
.LCPI9_93:
	.quad	-9223372036854742903
	.quad	0
.LCPI9_99:
	.quad	-9223372036854743037
	.quad	0
.LCPI9_105:
	.quad	-9223372036854743038
	.quad	0
.LCPI9_111:
	.quad	-9223372036854775680
	.quad	0
.LCPI9_117:
	.long	32778
	.long	0
	.long	0
	.long	0
.LCPI9_123:
	.quad	-9223372034707292150
	.quad	0
.LCPI9_134:
	.quad	-9223372036854742912
	.quad	0
.LCPI9_144:
	.quad	-9223372034707259384
	.quad	0
	.section	.rodata.cst4,"aM",@progbits,4
	.p2align	2, 0x0
.LCPI9_146:
	.long	1
.LCPI9_147:
	.long	32898
.LCPI9_150:
	.long	32907
.LCPI9_151:
	.long	2147483649
.LCPI9_154:
	.long	138
.LCPI9_155:
	.long	136
.LCPI9_156:
	.long	2147516425
.LCPI9_157:
	.long	2147483658
.LCPI9_158:
	.long	2147516555
.LCPI9_164:
	.long	32778
	.section	.rodata.cst8,"aM",@progbits,8
	.p2align	3, 0x0
.LCPI9_148:
	.quad	-9223372036854742902
.LCPI9_149:
	.quad	-9223372034707259392
.LCPI9_152:
	.quad	-9223372034707259263
.LCPI9_153:
	.quad	-9223372036854743031
.LCPI9_159:
	.quad	-9223372036854775669
.LCPI9_160:
	.quad	-9223372036854742903
.LCPI9_161:
	.quad	-9223372036854743037
.LCPI9_162:
	.quad	-9223372036854743038
.LCPI9_163:
	.quad	-9223372036854775680
.LCPI9_165:
	.quad	-9223372034707292150
.LCPI9_166:
	.quad	-9223372036854742912
.LCPI9_167:
	.quad	-9223372034707259384
	.section	.text._RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute,"ax",@progbits
	.p2align	4
	.type	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute,@function
_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute:
.Lfunc_begin9:
	.cfi_startproc
	movb	$31, %al
	kmovd	%eax, %k1
	vmovdqu64	(%rdi), %zmm2 {%k1} {z}
	vmovdqu64	40(%rdi), %zmm3 {%k1} {z}
	vmovdqu64	80(%rdi), %zmm4 {%k1} {z}
	vmovdqu64	120(%rdi), %zmm5 {%k1} {z}
	vmovdqu64	160(%rdi), %zmm6 {%k1} {z}
	vmovdqa64	%zmm2, %zmm7
	vpternlogq	$150, %zmm4, %zmm3, %zmm7
	vmovdqa64	.LCPI9_0(%rip), %zmm0
	vpternlogq	$150, %zmm6, %zmm5, %zmm7
	vpermq	%zmm7, %zmm0, %zmm8
	vmovdqa64	.LCPI9_1(%rip), %zmm1
	vpermq	%zmm7, %zmm1, %zmm7
	vprolq	$1, %zmm7, %zmm7
	vpternlogq	$150, %zmm7, %zmm8, %zmm2
	vpternlogq	$150, %zmm7, %zmm8, %zmm3
	vpternlogq	$150, %zmm7, %zmm8, %zmm4
	vpternlogq	$150, %zmm7, %zmm8, %zmm5
	vprolvq	.LCPI9_2(%rip), %zmm2, %zmm9
	vpternlogq	$150, %zmm7, %zmm8, %zmm6
	vpermq	%zmm3, %zmm1, %zmm2
	vprolvq	.LCPI9_3(%rip), %zmm2, %zmm7
	vmovdqa64	.LCPI9_4(%rip), %zmm2
	vpermq	%zmm4, %zmm2, %zmm3
	vprolvq	.LCPI9_5(%rip), %zmm3, %zmm4
	vmovdqa64	.LCPI9_6(%rip), %zmm3
	vpermq	%zmm5, %zmm3, %zmm5
	vprolvq	.LCPI9_7(%rip), %zmm5, %zmm5
	vpermq	%zmm6, %zmm0, %zmm6
	vprolvq	.LCPI9_8(%rip), %zmm6, %zmm6
	vmovdqa64	%zmm9, %zmm8
	vpternlogq	$210, %zmm4, %zmm7, %zmm8
	vmovdqa64	%zmm7, %zmm10
	vpternlogq	$210, %zmm5, %zmm4, %zmm10
	vpternlogq	$210, %zmm6, %zmm5, %zmm4
	vpternlogq	$210, %zmm9, %zmm6, %zmm5
	vpternlogq	$210, %zmm7, %zmm9, %zmm6
	vmovd	.LCPI9_146(%rip), %xmm7
	vpxorq	%zmm7, %zmm8, %zmm7
	vpermq	%zmm7, %zmm1, %zmm8
	vpxorq	%zmm7, %zmm8, %zmm8
	vpermq	%zmm8, %zmm2, %zmm9
	vpermq	%zmm7, %zmm0, %zmm11
	vpternlogq	$150, %zmm9, %zmm8, %zmm11
	vpermq	%zmm10, %zmm1, %zmm8
	vpxorq	%zmm10, %zmm8, %zmm8
	vpermq	%zmm8, %zmm2, %zmm9
	vpermq	%zmm10, %zmm0, %zmm12
	vpternlogq	$150, %zmm9, %zmm8, %zmm12
	vpermq	%zmm4, %zmm1, %zmm8
	vpxorq	%zmm4, %zmm8, %zmm8
	vpermq	%zmm8, %zmm2, %zmm9
	vpermq	%zmm4, %zmm0, %zmm13
	vpternlogq	$150, %zmm9, %zmm8, %zmm13
	vpermq	%zmm5, %zmm1, %zmm8
	vpxorq	%zmm5, %zmm8, %zmm8
	vpermq	%zmm8, %zmm2, %zmm9
	vpermq	%zmm5, %zmm0, %zmm14
	vpternlogq	$150, %zmm9, %zmm8, %zmm14
	vpermq	%zmm6, %zmm1, %zmm8
	vpxorq	%zmm6, %zmm8, %zmm8
	vpermq	%zmm8, %zmm2, %zmm9
	vpermq	%zmm6, %zmm0, %zmm15
	vpternlogq	$150, %zmm9, %zmm8, %zmm15
	vprolq	$1, %zmm12, %zmm8
	vpternlogq	$150, %zmm7, %zmm15, %zmm8
	vprolq	$1, %zmm13, %zmm7
	vpternlogq	$150, %zmm10, %zmm11, %zmm7
	vprolq	$1, %zmm14, %zmm9
	vpternlogq	$150, %zmm12, %zmm4, %zmm9
	vprolq	$1, %zmm15, %zmm4
	vpternlogq	$150, %zmm13, %zmm5, %zmm4
	vprolq	$1, %zmm11, %zmm5
	vpternlogq	$150, %zmm14, %zmm6, %zmm5
	vprolvq	.LCPI9_10(%rip), %zmm8, %zmm6
	vpermq	%zmm4, %zmm0, %zmm4
	vprolvq	.LCPI9_11(%rip), %zmm4, %zmm4
	vpermq	%zmm7, %zmm3, %zmm7
	vprolvq	.LCPI9_12(%rip), %zmm7, %zmm7
	vpermq	%zmm5, %zmm2, %zmm5
	vprolvq	.LCPI9_13(%rip), %zmm5, %zmm5
	vpermq	%zmm9, %zmm1, %zmm8
	vprolvq	.LCPI9_14(%rip), %zmm8, %zmm8
	vmovdqa64	%zmm6, %zmm9
	vpternlogq	$210, %zmm8, %zmm7, %zmm9
	vmovdqa64	%zmm4, %zmm10
	vpternlogq	$210, %zmm6, %zmm5, %zmm10
	vpternlogq	$198, %zmm7, %zmm5, %zmm6
	vpternlogq	$210, %zmm4, %zmm8, %zmm7
	vpternlogq	$210, %zmm5, %zmm4, %zmm8
	vmovd	.LCPI9_147(%rip), %xmm4
	vpxorq	%zmm4, %zmm9, %zmm4
	vpermq	%zmm10, %zmm1, %zmm5
	vpermq	%zmm7, %zmm2, %zmm7
	vpermq	%zmm6, %zmm3, %zmm6
	vpermq	%zmm8, %zmm0, %zmm8
	vmovdqa64	%zmm4, %zmm9
	vpternlogq	$150, %zmm7, %zmm5, %zmm9
	vpternlogq	$150, %zmm8, %zmm6, %zmm9
	vpermq	%zmm9, %zmm2, %zmm10
	vpermq	%zmm9, %zmm3, %zmm9
	vprolq	$1, %zmm9, %zmm9
	vpternlogq	$150, %zmm9, %zmm10, %zmm4
	vpternlogq	$150, %zmm9, %zmm10, %zmm5
	vpternlogq	$150, %zmm9, %zmm10, %zmm7
	vpternlogq	$150, %zmm9, %zmm10, %zmm6
	vpternlogq	$150, %zmm9, %zmm10, %zmm8
	vprolvq	.LCPI9_16(%rip), %zmm4, %zmm4
	vpermq	%zmm5, %zmm1, %zmm5
	vprolvq	.LCPI9_17(%rip), %zmm5, %zmm5
	vpermq	%zmm7, %zmm2, %zmm7
	vprolvq	.LCPI9_18(%rip), %zmm7, %zmm7
	vpermq	%zmm6, %zmm3, %zmm6
	vprolvq	.LCPI9_19(%rip), %zmm6, %zmm6
	vpermq	%zmm8, %zmm0, %zmm8
	vprolvq	.LCPI9_20(%rip), %zmm8, %zmm8
	vmovdqa64	%zmm4, %zmm9
	vpternlogq	$210, %zmm5, %zmm6, %zmm9
	vmovdqa64	%zmm7, %zmm10
	vpternlogq	$210, %zmm6, %zmm4, %zmm10
	vpternlogq	$210, %zmm8, %zmm5, %zmm6
	vpternlogq	$210, %zmm7, %zmm8, %zmm5
	vpternlogq	$210, %zmm4, %zmm7, %zmm8
	vmovq	.LCPI9_148(%rip), %xmm4
	vpxorq	%zmm4, %zmm9, %zmm4
	vpermq	%zmm5, %zmm3, %zmm5
	vpermq	%zmm10, %zmm1, %zmm7
	vpermq	%zmm6, %zmm0, %zmm6
	vpermq	%zmm8, %zmm2, %zmm8
	vmovdqa64	%zmm4, %zmm9
	vpternlogq	$150, %zmm7, %zmm5, %zmm9
	vpternlogq	$150, %zmm8, %zmm6, %zmm9
	vpermq	%zmm9, %zmm0, %zmm10
	vpermq	%zmm9, %zmm1, %zmm9
	vprolq	$1, %zmm9, %zmm9
	vpternlogq	$150, %zmm9, %zmm10, %zmm4
	vpternlogq	$150, %zmm9, %zmm10, %zmm5
	vpternlogq	$150, %zmm9, %zmm10, %zmm7
	vpternlogq	$150, %zmm9, %zmm10, %zmm6
	vpternlogq	$150, %zmm9, %zmm10, %zmm8
	vprolvq	.LCPI9_22(%rip), %zmm4, %zmm4
	vpermq	%zmm8, %zmm1, %zmm8
	vprolvq	.LCPI9_23(%rip), %zmm8, %zmm8
	vpermq	%zmm6, %zmm2, %zmm6
	vprolvq	.LCPI9_24(%rip), %zmm6, %zmm6
	vpermq	%zmm7, %zmm3, %zmm7
	vprolvq	.LCPI9_25(%rip), %zmm7, %zmm7
	vpermq	%zmm5, %zmm0, %zmm5
	vprolvq	.LCPI9_26(%rip), %zmm5, %zmm5
	vmovdqa64	%zmm4, %zmm9
	vpternlogq	$210, %zmm6, %zmm8, %zmm9
	vmovdqa64	%zmm8, %zmm10
	vpternlogq	$210, %zmm7, %zmm6, %zmm10
	vpternlogq	$210, %zmm5, %zmm7, %zmm6
	vpternlogq	$210, %zmm4, %zmm5, %zmm7
	vpternlogq	$210, %zmm8, %zmm4, %zmm5
	vmovq	.LCPI9_149(%rip), %xmm4
	vpxorq	%zmm4, %zmm9, %zmm4
	vpermq	%zmm10, %zmm2, %zmm8
	vpermq	%zmm6, %zmm0, %zmm6
	vpermq	%zmm7, %zmm1, %zmm7
	vpermq	%zmm5, %zmm3, %zmm5
	vmovdqa64	%zmm4, %zmm9
	vpternlogq	$150, %zmm6, %zmm8, %zmm9
	vpternlogq	$150, %zmm5, %zmm7, %zmm9
	vpermq	%zmm9, %zmm2, %zmm10
	vpermq	%zmm9, %zmm3, %zmm9
	vprolq	$1, %zmm9, %zmm9
	vpternlogq	$150, %zmm9, %zmm10, %zmm4
	vpternlogq	$150, %zmm9, %zmm10, %zmm8
	vpternlogq	$150, %zmm9, %zmm10, %zmm6
	vpternlogq	$150, %zmm9, %zmm10, %zmm7
	vpternlogq	$150, %zmm9, %zmm10, %zmm5
	vprolvq	.LCPI9_28(%rip), %zmm4, %zmm4
	vpermq	%zmm7, %zmm2, %zmm7
	vprolvq	.LCPI9_29(%rip), %zmm7, %zmm7
	vpermq	%zmm8, %zmm0, %zmm8
	vprolvq	.LCPI9_30(%rip), %zmm8, %zmm8
	vpermq	%zmm5, %zmm1, %zmm5
	vprolvq	.LCPI9_31(%rip), %zmm5, %zmm5
	vpermq	%zmm6, %zmm3, %zmm6
	vprolvq	.LCPI9_32(%rip), %zmm6, %zmm6
	vmovdqa64	%zmm4, %zmm9
	vpternlogq	$210, %zmm5, %zmm6, %zmm9
	vmovdqa64	%zmm7, %zmm10
	vpternlogq	$210, %zmm6, %zmm4, %zmm10
	vpternlogq	$154, %zmm8, %zmm7, %zmm4
	vpternlogq	$154, %zmm5, %zmm8, %zmm7
	vpternlogq	$210, %zmm8, %zmm5, %zmm6
	vmovd	.LCPI9_150(%rip), %xmm5
	vpxorq	%zmm5, %zmm9, %zmm5
	vpermq	%zmm10, %zmm2, %zmm8
	vpermq	%zmm4, %zmm0, %zmm4
	vpermq	%zmm7, %zmm1, %zmm7
	vpermq	%zmm6, %zmm3, %zmm6
	vmovdqa64	%zmm5, %zmm9
	vpternlogq	$150, %zmm4, %zmm8, %zmm9
	vpternlogq	$150, %zmm6, %zmm7, %zmm9
	vpermq	%zmm9, %zmm3, %zmm10
	vpermq	%zmm9, %zmm2, %zmm9
	vprolq	$1, %zmm9, %zmm9
	vpternlogq	$150, %zmm9, %zmm10, %zmm5
	vpternlogq	$150, %zmm9, %zmm10, %zmm8
	vpternlogq	$150, %zmm9, %zmm10, %zmm4
	vpternlogq	$150, %zmm9, %zmm10, %zmm7
	vpternlogq	$150, %zmm9, %zmm10, %zmm6
	vprolvq	.LCPI9_34(%rip), %zmm5, %zmm5
	vprolvq	.LCPI9_35(%rip), %zmm8, %zmm8
	vprolvq	.LCPI9_36(%rip), %zmm4, %zmm4
	vprolvq	.LCPI9_37(%rip), %zmm7, %zmm7
	vprolvq	.LCPI9_38(%rip), %zmm6, %zmm6
	vpermq	%zmm4, %zmm1, %zmm9
	vpermq	%zmm6, %zmm2, %zmm10
	vpermq	%zmm8, %zmm3, %zmm11
	vpermq	%zmm7, %zmm0, %zmm12
	vpermq	%zmm5, %zmm2, %zmm13
	vpermq	%zmm5, %zmm0, %zmm14
	vpternlogq	$156, %zmm13, %zmm5, %zmm14
	vpermq	%zmm4, %zmm3, %zmm5
	vpternlogq	$198, %zmm4, %zmm9, %zmm5
	vpermq	%zmm6, %zmm0, %zmm4
	vpermq	%zmm6, %zmm1, %zmm6
	vpternlogq	$156, %zmm4, %zmm10, %zmm6
	vpermq	%zmm8, %zmm2, %zmm9
	vpternlogq	$154, %zmm11, %zmm8, %zmm9
	vpermq	%zmm7, %zmm1, %zmm4
	vpermq	%zmm7, %zmm3, %zmm7
	vpternlogq	$156, %zmm4, %zmm12, %zmm7
	vmovd	.LCPI9_151(%rip), %xmm4
	vpxorq	%zmm4, %zmm14, %zmm8
	vmovdqa64	%zmm8, %zmm10
	vpternlogq	$150, %zmm6, %zmm5, %zmm10
	vpternlogq	$150, %zmm7, %zmm9, %zmm10
	vpermq	%zmm10, %zmm3, %zmm11
	vpermq	%zmm10, %zmm2, %zmm10
	vprolq	$1, %zmm10, %zmm10
	vpternlogq	$150, %zmm10, %zmm11, %zmm8
	vpternlogq	$150, %zmm10, %zmm11, %zmm5
	vpternlogq	$150, %zmm10, %zmm11, %zmm6
	vpternlogq	$150, %zmm10, %zmm11, %zmm9
	vpternlogq	$150, %zmm10, %zmm11, %zmm7
	vprolvq	.LCPI9_40(%rip), %zmm8, %zmm8
	vpermq	%zmm5, %zmm2, %zmm5
	vprolvq	.LCPI9_41(%rip), %zmm5, %zmm5
	vpermq	%zmm6, %zmm0, %zmm6
	vprolvq	.LCPI9_42(%rip), %zmm6, %zmm6
	vpermq	%zmm9, %zmm1, %zmm9
	vprolvq	.LCPI9_43(%rip), %zmm9, %zmm9
	vpermq	%zmm7, %zmm3, %zmm7
	vprolvq	.LCPI9_44(%rip), %zmm7, %zmm7
	vmovdqa64	%zmm8, %zmm10
	vpternlogq	$210, %zmm6, %zmm5, %zmm10
	vmovdqa64	%zmm5, %zmm11
	vpternlogq	$210, %zmm9, %zmm6, %zmm11
	vpternlogq	$210, %zmm7, %zmm9, %zmm6
	vpternlogq	$210, %zmm8, %zmm7, %zmm9
	vpternlogq	$210, %zmm5, %zmm8, %zmm7
	vmovq	.LCPI9_152(%rip), %xmm5
	vpxorq	%zmm5, %zmm10, %zmm8
	vpermq	%zmm8, %zmm1, %zmm10
	vpxorq	%zmm8, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm12
	vpermq	%zmm8, %zmm0, %zmm13
	vpternlogq	$150, %zmm12, %zmm10, %zmm13
	vpermq	%zmm11, %zmm1, %zmm10
	vpxorq	%zmm11, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm12
	vpermq	%zmm11, %zmm0, %zmm14
	vpternlogq	$150, %zmm12, %zmm10, %zmm14
	vpermq	%zmm6, %zmm1, %zmm10
	vpxorq	%zmm6, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm12
	vpermq	%zmm6, %zmm0, %zmm15
	vpternlogq	$150, %zmm12, %zmm10, %zmm15
	vpermq	%zmm9, %zmm1, %zmm10
	vpxorq	%zmm9, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm12
	vpermq	%zmm9, %zmm0, %zmm16
	vpternlogq	$150, %zmm12, %zmm10, %zmm16
	vpermq	%zmm7, %zmm1, %zmm10
	vpxorq	%zmm7, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm12
	vpermq	%zmm7, %zmm0, %zmm17
	vpternlogq	$150, %zmm12, %zmm10, %zmm17
	vprolq	$1, %zmm14, %zmm10
	vpternlogq	$150, %zmm8, %zmm17, %zmm10
	vprolq	$1, %zmm15, %zmm8
	vpternlogq	$150, %zmm11, %zmm13, %zmm8
	vprolq	$1, %zmm16, %zmm11
	vprolq	$1, %zmm17, %zmm12
	vpternlogq	$150, %zmm15, %zmm9, %zmm12
	vprolq	$1, %zmm13, %zmm9
	vpternlogq	$150, %zmm16, %zmm7, %zmm9
	vprolvq	.LCPI9_46(%rip), %zmm10, %zmm7
	vpermq	%zmm12, %zmm3, %zmm10
	vprolvq	.LCPI9_47(%rip), %zmm10, %zmm10
	vpermq	%zmm8, %zmm1, %zmm8
	vprolvq	.LCPI9_48(%rip), %zmm8, %zmm8
	vpermq	%zmm9, %zmm0, %zmm9
	vprolvq	.LCPI9_49(%rip), %zmm9, %zmm9
	vpternlogq	$150, %zmm14, %zmm6, %zmm11
	vpermq	%zmm11, %zmm2, %zmm6
	vprolvq	.LCPI9_50(%rip), %zmm6, %zmm6
	vmovdqa64	%zmm7, %zmm11
	vpternlogq	$210, %zmm6, %zmm8, %zmm11
	vmovdqa64	%zmm10, %zmm12
	vpternlogq	$210, %zmm7, %zmm9, %zmm12
	vpternlogq	$198, %zmm8, %zmm9, %zmm7
	vpternlogq	$210, %zmm10, %zmm6, %zmm8
	vpternlogq	$210, %zmm9, %zmm10, %zmm6
	vmovq	.LCPI9_153(%rip), %xmm9
	vpxorq	%zmm9, %zmm11, %zmm9
	vpermq	%zmm12, %zmm2, %zmm10
	vpermq	%zmm8, %zmm0, %zmm8
	vpermq	%zmm7, %zmm1, %zmm7
	vpermq	%zmm6, %zmm3, %zmm6
	vmovdqa64	%zmm9, %zmm11
	vpternlogq	$150, %zmm8, %zmm10, %zmm11
	vpternlogq	$150, %zmm6, %zmm7, %zmm11
	vpermq	%zmm11, %zmm0, %zmm12
	vpermq	%zmm11, %zmm1, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vprolvq	.LCPI9_52(%rip), %zmm9, %zmm9
	vpermq	%zmm10, %zmm2, %zmm10
	vprolvq	.LCPI9_53(%rip), %zmm10, %zmm10
	vpermq	%zmm8, %zmm0, %zmm8
	vprolvq	.LCPI9_54(%rip), %zmm8, %zmm8
	vpermq	%zmm7, %zmm1, %zmm7
	vprolvq	.LCPI9_55(%rip), %zmm7, %zmm7
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpermq	%zmm6, %zmm3, %zmm6
	vprolvq	.LCPI9_56(%rip), %zmm6, %zmm6
	vmovdqa64	%zmm9, %zmm11
	vpternlogq	$210, %zmm10, %zmm7, %zmm11
	vmovdqa64	%zmm8, %zmm12
	vpternlogq	$210, %zmm7, %zmm9, %zmm12
	vpternlogq	$210, %zmm6, %zmm10, %zmm7
	vpternlogq	$210, %zmm8, %zmm6, %zmm10
	vpternlogq	$210, %zmm9, %zmm8, %zmm6
	vmovd	.LCPI9_154(%rip), %xmm8
	vpxorq	%zmm8, %zmm11, %zmm8
	vpermq	%zmm10, %zmm1, %zmm9
	vpermq	%zmm12, %zmm2, %zmm10
	vpermq	%zmm7, %zmm3, %zmm7
	vpermq	%zmm6, %zmm0, %zmm6
	vmovdqa64	%zmm8, %zmm11
	vpternlogq	$150, %zmm10, %zmm9, %zmm11
	vpternlogq	$150, %zmm6, %zmm7, %zmm11
	vpermq	%zmm11, %zmm3, %zmm12
	vpermq	%zmm11, %zmm2, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vprolvq	.LCPI9_58(%rip), %zmm8, %zmm8
	vpermq	%zmm6, %zmm2, %zmm6
	vprolvq	.LCPI9_59(%rip), %zmm6, %zmm6
	vpermq	%zmm7, %zmm0, %zmm7
	vprolvq	.LCPI9_60(%rip), %zmm7, %zmm7
	vpermq	%zmm10, %zmm1, %zmm10
	vprolvq	.LCPI9_61(%rip), %zmm10, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vpermq	%zmm9, %zmm3, %zmm9
	vprolvq	.LCPI9_62(%rip), %zmm9, %zmm9
	vmovdqa64	%zmm8, %zmm11
	vpternlogq	$210, %zmm7, %zmm6, %zmm11
	vmovdqa64	%zmm6, %zmm12
	vpternlogq	$210, %zmm10, %zmm7, %zmm12
	vpternlogq	$210, %zmm9, %zmm10, %zmm7
	vpternlogq	$210, %zmm8, %zmm9, %zmm10
	vpternlogq	$210, %zmm6, %zmm8, %zmm9
	vmovd	.LCPI9_155(%rip), %xmm6
	vpxorq	%zmm6, %zmm11, %zmm6
	vpermq	%zmm12, %zmm0, %zmm8
	vpermq	%zmm7, %zmm3, %zmm7
	vpermq	%zmm10, %zmm2, %zmm10
	vpermq	%zmm9, %zmm1, %zmm9
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$150, %zmm7, %zmm8, %zmm11
	vpternlogq	$150, %zmm9, %zmm10, %zmm11
	vpermq	%zmm11, %zmm0, %zmm12
	vpermq	%zmm11, %zmm1, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vprolvq	.LCPI9_64(%rip), %zmm6, %zmm6
	vpermq	%zmm10, %zmm0, %zmm10
	vprolvq	.LCPI9_65(%rip), %zmm10, %zmm10
	vpermq	%zmm8, %zmm3, %zmm8
	vprolvq	.LCPI9_66(%rip), %zmm8, %zmm8
	vpermq	%zmm9, %zmm2, %zmm9
	vprolvq	.LCPI9_67(%rip), %zmm9, %zmm9
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vpermq	%zmm7, %zmm1, %zmm7
	vprolvq	.LCPI9_68(%rip), %zmm7, %zmm7
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$210, %zmm9, %zmm7, %zmm11
	vmovdqa64	%zmm10, %zmm12
	vpternlogq	$210, %zmm7, %zmm6, %zmm12
	vpternlogq	$154, %zmm8, %zmm10, %zmm6
	vpternlogq	$154, %zmm9, %zmm8, %zmm10
	vpternlogq	$210, %zmm8, %zmm9, %zmm7
	vmovd	.LCPI9_156(%rip), %xmm8
	vpxorq	%zmm8, %zmm11, %zmm8
	vpermq	%zmm12, %zmm0, %zmm9
	vpermq	%zmm6, %zmm3, %zmm6
	vpermq	%zmm10, %zmm2, %zmm10
	vpermq	%zmm7, %zmm1, %zmm7
	vmovdqa64	%zmm8, %zmm11
	vpternlogq	$150, %zmm6, %zmm9, %zmm11
	vpternlogq	$150, %zmm7, %zmm10, %zmm11
	vpermq	%zmm11, %zmm1, %zmm12
	vpermq	%zmm11, %zmm0, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vprolvq	.LCPI9_70(%rip), %zmm8, %zmm8
	vprolvq	.LCPI9_71(%rip), %zmm9, %zmm9
	vprolvq	.LCPI9_72(%rip), %zmm6, %zmm6
	vprolvq	.LCPI9_73(%rip), %zmm10, %zmm10
	vprolvq	.LCPI9_74(%rip), %zmm7, %zmm7
	vpermq	%zmm6, %zmm2, %zmm11
	vpermq	%zmm7, %zmm0, %zmm12
	vpermq	%zmm9, %zmm1, %zmm13
	vpermq	%zmm10, %zmm3, %zmm14
	vpermq	%zmm8, %zmm0, %zmm15
	vpermq	%zmm8, %zmm3, %zmm16
	vpternlogq	$156, %zmm15, %zmm8, %zmm16
	vpermq	%zmm6, %zmm1, %zmm8
	vpternlogq	$198, %zmm6, %zmm11, %zmm8
	vpermq	%zmm7, %zmm3, %zmm6
	vpermq	%zmm7, %zmm2, %zmm7
	vpternlogq	$156, %zmm6, %zmm12, %zmm7
	vpermq	%zmm9, %zmm0, %zmm6
	vpternlogq	$154, %zmm13, %zmm9, %zmm6
	vpermq	%zmm10, %zmm2, %zmm9
	vpermq	%zmm10, %zmm1, %zmm10
	vpternlogq	$156, %zmm9, %zmm14, %zmm10
	vmovd	.LCPI9_157(%rip), %xmm9
	vpxorq	%zmm9, %zmm16, %zmm9
	vmovdqa64	%zmm9, %zmm11
	vpternlogq	$150, %zmm7, %zmm8, %zmm11
	vpternlogq	$150, %zmm10, %zmm6, %zmm11
	vpermq	%zmm11, %zmm1, %zmm12
	vpermq	%zmm11, %zmm0, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vprolvq	.LCPI9_76(%rip), %zmm9, %zmm9
	vpermq	%zmm8, %zmm0, %zmm8
	vprolvq	.LCPI9_77(%rip), %zmm8, %zmm8
	vpermq	%zmm7, %zmm3, %zmm7
	vprolvq	.LCPI9_78(%rip), %zmm7, %zmm7
	vpermq	%zmm6, %zmm2, %zmm6
	vprolvq	.LCPI9_79(%rip), %zmm6, %zmm6
	vpermq	%zmm10, %zmm1, %zmm10
	vprolvq	.LCPI9_80(%rip), %zmm10, %zmm10
	vmovdqa64	%zmm9, %zmm11
	vpternlogq	$210, %zmm7, %zmm8, %zmm11
	vmovdqa64	%zmm8, %zmm12
	vpternlogq	$210, %zmm6, %zmm7, %zmm12
	vpternlogq	$210, %zmm10, %zmm6, %zmm7
	vpternlogq	$210, %zmm9, %zmm10, %zmm6
	vpternlogq	$210, %zmm8, %zmm9, %zmm10
	vmovd	.LCPI9_158(%rip), %xmm8
	vpxorq	%zmm8, %zmm11, %zmm8
	vpermq	%zmm8, %zmm1, %zmm9
	vpxorq	%zmm8, %zmm9, %zmm9
	vpermq	%zmm9, %zmm2, %zmm11
	vpermq	%zmm8, %zmm0, %zmm13
	vpternlogq	$150, %zmm11, %zmm9, %zmm13
	vpermq	%zmm12, %zmm1, %zmm9
	vpxorq	%zmm12, %zmm9, %zmm9
	vpermq	%zmm9, %zmm2, %zmm11
	vpermq	%zmm12, %zmm0, %zmm14
	vpternlogq	$150, %zmm11, %zmm9, %zmm14
	vpermq	%zmm7, %zmm1, %zmm9
	vpxorq	%zmm7, %zmm9, %zmm9
	vpermq	%zmm9, %zmm2, %zmm11
	vpermq	%zmm7, %zmm0, %zmm15
	vpternlogq	$150, %zmm11, %zmm9, %zmm15
	vpermq	%zmm6, %zmm1, %zmm9
	vpxorq	%zmm6, %zmm9, %zmm9
	vpermq	%zmm9, %zmm2, %zmm11
	vpermq	%zmm6, %zmm0, %zmm16
	vpternlogq	$150, %zmm11, %zmm9, %zmm16
	vpermq	%zmm10, %zmm1, %zmm9
	vpxorq	%zmm10, %zmm9, %zmm9
	vpermq	%zmm9, %zmm2, %zmm11
	vpermq	%zmm10, %zmm0, %zmm17
	vpternlogq	$150, %zmm11, %zmm9, %zmm17
	vprolq	$1, %zmm14, %zmm9
	vpternlogq	$150, %zmm8, %zmm17, %zmm9
	vprolq	$1, %zmm15, %zmm8
	vpternlogq	$150, %zmm12, %zmm13, %zmm8
	vprolq	$1, %zmm16, %zmm11
	vpternlogq	$150, %zmm14, %zmm7, %zmm11
	vprolq	$1, %zmm17, %zmm7
	vpternlogq	$150, %zmm15, %zmm6, %zmm7
	vprolq	$1, %zmm13, %zmm6
	vpternlogq	$150, %zmm16, %zmm10, %zmm6
	vprolvq	.LCPI9_82(%rip), %zmm9, %zmm9
	vpermq	%zmm7, %zmm1, %zmm7
	vprolvq	.LCPI9_83(%rip), %zmm7, %zmm7
	vpermq	%zmm8, %zmm2, %zmm8
	vprolvq	.LCPI9_84(%rip), %zmm8, %zmm8
	vpermq	%zmm6, %zmm3, %zmm6
	vprolvq	.LCPI9_85(%rip), %zmm6, %zmm6
	vpermq	%zmm11, %zmm0, %zmm10
	vprolvq	.LCPI9_86(%rip), %zmm10, %zmm10
	vmovdqa64	%zmm9, %zmm11
	vpternlogq	$210, %zmm10, %zmm8, %zmm11
	vmovdqa64	%zmm7, %zmm12
	vpternlogq	$210, %zmm9, %zmm6, %zmm12
	vpternlogq	$198, %zmm8, %zmm6, %zmm9
	vpternlogq	$210, %zmm7, %zmm10, %zmm8
	vmovq	.LCPI9_159(%rip), %xmm13
	vpternlogq	$210, %zmm6, %zmm7, %zmm10
	vpxorq	%zmm13, %zmm11, %zmm6
	vpermq	%zmm12, %zmm0, %zmm7
	vpermq	%zmm8, %zmm3, %zmm8
	vpermq	%zmm9, %zmm2, %zmm9
	vpermq	%zmm10, %zmm1, %zmm10
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$150, %zmm8, %zmm7, %zmm11
	vpternlogq	$150, %zmm10, %zmm9, %zmm11
	vpermq	%zmm11, %zmm3, %zmm12
	vpermq	%zmm11, %zmm2, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vprolvq	.LCPI9_88(%rip), %zmm6, %zmm6
	vpermq	%zmm7, %zmm0, %zmm7
	vprolvq	.LCPI9_89(%rip), %zmm7, %zmm7
	vpermq	%zmm8, %zmm3, %zmm8
	vprolvq	.LCPI9_90(%rip), %zmm8, %zmm8
	vpermq	%zmm9, %zmm2, %zmm9
	vprolvq	.LCPI9_91(%rip), %zmm9, %zmm9
	vpermq	%zmm10, %zmm1, %zmm10
	vprolvq	.LCPI9_92(%rip), %zmm10, %zmm10
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$210, %zmm7, %zmm9, %zmm11
	vmovdqa64	%zmm8, %zmm12
	vpternlogq	$210, %zmm9, %zmm6, %zmm12
	vpternlogq	$210, %zmm10, %zmm7, %zmm9
	vpternlogq	$210, %zmm8, %zmm10, %zmm7
	vmovq	.LCPI9_160(%rip), %xmm13
	vpternlogq	$210, %zmm6, %zmm8, %zmm10
	vpxorq	%zmm13, %zmm11, %zmm6
	vpermq	%zmm7, %zmm2, %zmm7
	vpermq	%zmm12, %zmm0, %zmm8
	vpermq	%zmm9, %zmm1, %zmm9
	vpermq	%zmm10, %zmm3, %zmm10
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$150, %zmm8, %zmm7, %zmm11
	vpternlogq	$150, %zmm10, %zmm9, %zmm11
	vpermq	%zmm11, %zmm1, %zmm12
	vpermq	%zmm11, %zmm0, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vprolvq	.LCPI9_94(%rip), %zmm6, %zmm6
	vpermq	%zmm10, %zmm0, %zmm10
	vprolvq	.LCPI9_95(%rip), %zmm10, %zmm10
	vpermq	%zmm9, %zmm3, %zmm9
	vprolvq	.LCPI9_96(%rip), %zmm9, %zmm9
	vpermq	%zmm8, %zmm2, %zmm8
	vprolvq	.LCPI9_97(%rip), %zmm8, %zmm8
	vpermq	%zmm7, %zmm1, %zmm7
	vprolvq	.LCPI9_98(%rip), %zmm7, %zmm7
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$210, %zmm9, %zmm10, %zmm11
	vmovdqa64	%zmm10, %zmm12
	vpternlogq	$210, %zmm8, %zmm9, %zmm12
	vpternlogq	$210, %zmm7, %zmm8, %zmm9
	vpternlogq	$210, %zmm6, %zmm7, %zmm8
	vmovq	.LCPI9_161(%rip), %xmm13
	vpternlogq	$210, %zmm10, %zmm6, %zmm7
	vpxorq	%zmm13, %zmm11, %zmm6
	vpermq	%zmm12, %zmm3, %zmm10
	vpermq	%zmm9, %zmm1, %zmm9
	vpermq	%zmm8, %zmm0, %zmm8
	vpermq	%zmm7, %zmm2, %zmm7
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$150, %zmm9, %zmm10, %zmm11
	vpternlogq	$150, %zmm7, %zmm8, %zmm11
	vpermq	%zmm11, %zmm3, %zmm12
	vpermq	%zmm11, %zmm2, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vprolvq	.LCPI9_100(%rip), %zmm6, %zmm6
	vpermq	%zmm8, %zmm3, %zmm8
	vprolvq	.LCPI9_101(%rip), %zmm8, %zmm8
	vpermq	%zmm10, %zmm1, %zmm10
	vprolvq	.LCPI9_102(%rip), %zmm10, %zmm10
	vpermq	%zmm7, %zmm0, %zmm7
	vprolvq	.LCPI9_103(%rip), %zmm7, %zmm7
	vpermq	%zmm9, %zmm2, %zmm9
	vprolvq	.LCPI9_104(%rip), %zmm9, %zmm9
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$210, %zmm7, %zmm9, %zmm11
	vmovdqa64	%zmm8, %zmm12
	vpternlogq	$210, %zmm9, %zmm6, %zmm12
	vpternlogq	$154, %zmm10, %zmm8, %zmm6
	vpternlogq	$154, %zmm7, %zmm10, %zmm8
	vpternlogq	$210, %zmm10, %zmm7, %zmm9
	vmovq	.LCPI9_162(%rip), %xmm7
	vpxorq	%zmm7, %zmm11, %zmm7
	vpermq	%zmm12, %zmm3, %zmm10
	vpermq	%zmm6, %zmm1, %zmm6
	vpermq	%zmm8, %zmm0, %zmm8
	vpermq	%zmm9, %zmm2, %zmm9
	vmovdqa64	%zmm7, %zmm11
	vpternlogq	$150, %zmm6, %zmm10, %zmm11
	vpternlogq	$150, %zmm9, %zmm8, %zmm11
	vpermq	%zmm11, %zmm2, %zmm12
	vpermq	%zmm11, %zmm3, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vprolvq	.LCPI9_106(%rip), %zmm7, %zmm7
	vprolvq	.LCPI9_107(%rip), %zmm10, %zmm10
	vprolvq	.LCPI9_108(%rip), %zmm6, %zmm6
	vprolvq	.LCPI9_109(%rip), %zmm8, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vprolvq	.LCPI9_110(%rip), %zmm9, %zmm9
	vpermq	%zmm6, %zmm0, %zmm11
	vpermq	%zmm9, %zmm3, %zmm12
	vpermq	%zmm10, %zmm2, %zmm13
	vpermq	%zmm8, %zmm1, %zmm14
	vpermq	%zmm7, %zmm3, %zmm15
	vpermq	%zmm7, %zmm1, %zmm16
	vpternlogq	$156, %zmm15, %zmm7, %zmm16
	vpermq	%zmm6, %zmm2, %zmm7
	vpternlogq	$198, %zmm6, %zmm11, %zmm7
	vpermq	%zmm9, %zmm1, %zmm6
	vpermq	%zmm9, %zmm0, %zmm9
	vpternlogq	$156, %zmm6, %zmm12, %zmm9
	vpermq	%zmm10, %zmm3, %zmm6
	vpternlogq	$154, %zmm13, %zmm10, %zmm6
	vpermq	%zmm8, %zmm0, %zmm10
	vpermq	%zmm8, %zmm2, %zmm8
	vpternlogq	$156, %zmm10, %zmm14, %zmm8
	vmovq	.LCPI9_163(%rip), %xmm10
	vpxorq	%zmm10, %zmm16, %zmm10
	vmovdqa64	%zmm10, %zmm11
	vpternlogq	$150, %zmm9, %zmm7, %zmm11
	vpternlogq	$150, %zmm8, %zmm6, %zmm11
	vpermq	%zmm11, %zmm2, %zmm12
	vpermq	%zmm11, %zmm3, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vprolvq	.LCPI9_112(%rip), %zmm10, %zmm10
	vpermq	%zmm7, %zmm3, %zmm7
	vprolvq	.LCPI9_113(%rip), %zmm7, %zmm7
	vpermq	%zmm9, %zmm1, %zmm9
	vprolvq	.LCPI9_114(%rip), %zmm9, %zmm9
	vpermq	%zmm6, %zmm0, %zmm6
	vprolvq	.LCPI9_115(%rip), %zmm6, %zmm6
	vpermq	%zmm8, %zmm2, %zmm8
	vprolvq	.LCPI9_116(%rip), %zmm8, %zmm8
	vmovdqa64	%zmm10, %zmm11
	vpternlogq	$210, %zmm9, %zmm7, %zmm11
	vmovdqa64	%zmm7, %zmm12
	vpternlogq	$210, %zmm6, %zmm9, %zmm12
	vpternlogq	$210, %zmm8, %zmm6, %zmm9
	vpternlogq	$210, %zmm10, %zmm8, %zmm6
	vpternlogq	$210, %zmm7, %zmm10, %zmm8
	vmovd	.LCPI9_164(%rip), %xmm7
	vpxorq	%zmm7, %zmm11, %zmm7
	vpermq	%zmm7, %zmm1, %zmm10
	vpxorq	%zmm7, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm11
	vpermq	%zmm7, %zmm0, %zmm13
	vpternlogq	$150, %zmm11, %zmm10, %zmm13
	vpermq	%zmm12, %zmm1, %zmm10
	vpxorq	%zmm12, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm11
	vpermq	%zmm12, %zmm0, %zmm14
	vpternlogq	$150, %zmm11, %zmm10, %zmm14
	vpermq	%zmm9, %zmm1, %zmm10
	vpxorq	%zmm9, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm11
	vpermq	%zmm9, %zmm0, %zmm15
	vpternlogq	$150, %zmm11, %zmm10, %zmm15
	vpermq	%zmm6, %zmm1, %zmm10
	vpxorq	%zmm6, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm11
	vpermq	%zmm6, %zmm0, %zmm16
	vpternlogq	$150, %zmm11, %zmm10, %zmm16
	vpermq	%zmm8, %zmm1, %zmm10
	vpxorq	%zmm8, %zmm10, %zmm10
	vpermq	%zmm10, %zmm2, %zmm11
	vpermq	%zmm8, %zmm0, %zmm17
	vpternlogq	$150, %zmm11, %zmm10, %zmm17
	vprolq	$1, %zmm14, %zmm10
	vpternlogq	$150, %zmm7, %zmm17, %zmm10
	vprolq	$1, %zmm15, %zmm7
	vpternlogq	$150, %zmm12, %zmm13, %zmm7
	vprolq	$1, %zmm16, %zmm11
	vpternlogq	$150, %zmm14, %zmm9, %zmm11
	vprolq	$1, %zmm17, %zmm9
	vpternlogq	$150, %zmm15, %zmm6, %zmm9
	vprolq	$1, %zmm13, %zmm6
	vpternlogq	$150, %zmm16, %zmm8, %zmm6
	vprolvq	.LCPI9_118(%rip), %zmm10, %zmm8
	vpermq	%zmm9, %zmm2, %zmm9
	vprolvq	.LCPI9_119(%rip), %zmm9, %zmm9
	vpermq	%zmm7, %zmm0, %zmm7
	vprolvq	.LCPI9_120(%rip), %zmm7, %zmm7
	vpermq	%zmm6, %zmm1, %zmm6
	vprolvq	.LCPI9_121(%rip), %zmm6, %zmm6
	vpermq	%zmm11, %zmm3, %zmm10
	vprolvq	.LCPI9_122(%rip), %zmm10, %zmm10
	vmovdqa64	%zmm8, %zmm11
	vpternlogq	$210, %zmm10, %zmm7, %zmm11
	vmovdqa64	%zmm9, %zmm12
	vpternlogq	$210, %zmm8, %zmm6, %zmm12
	vpternlogq	$198, %zmm7, %zmm6, %zmm8
	vpternlogq	$210, %zmm9, %zmm10, %zmm7
	vpternlogq	$210, %zmm6, %zmm9, %zmm10
	vmovq	.LCPI9_165(%rip), %xmm6
	vpxorq	%zmm6, %zmm11, %zmm6
	vpermq	%zmm12, %zmm3, %zmm9
	vpermq	%zmm7, %zmm1, %zmm7
	vpermq	%zmm8, %zmm0, %zmm8
	vpermq	%zmm10, %zmm2, %zmm10
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$150, %zmm7, %zmm9, %zmm11
	vpternlogq	$150, %zmm10, %zmm8, %zmm11
	vpermq	%zmm11, %zmm1, %zmm12
	vpermq	%zmm11, %zmm0, %zmm11
	vprolq	$1, %zmm11, %zmm11
	vpternlogq	$150, %zmm11, %zmm12, %zmm6
	vpternlogq	$150, %zmm11, %zmm12, %zmm9
	vpternlogq	$150, %zmm11, %zmm12, %zmm7
	vpternlogq	$150, %zmm11, %zmm12, %zmm8
	vpternlogq	$150, %zmm11, %zmm12, %zmm10
	vprolvq	.LCPI9_124(%rip), %zmm6, %zmm6
	vpermq	%zmm9, %zmm3, %zmm9
	vprolvq	.LCPI9_125(%rip), %zmm9, %zmm9
	vpermq	%zmm7, %zmm1, %zmm7
	vprolvq	.LCPI9_126(%rip), %zmm7, %zmm7
	vpermq	%zmm8, %zmm0, %zmm8
	vprolvq	.LCPI9_127(%rip), %zmm8, %zmm8
	vpermq	%zmm10, %zmm2, %zmm10
	vprolvq	.LCPI9_128(%rip), %zmm10, %zmm10
	vmovdqa64	%zmm6, %zmm11
	vpternlogq	$210, %zmm9, %zmm8, %zmm11
	vmovdqa64	%zmm7, %zmm12
	vpternlogq	$210, %zmm8, %zmm6, %zmm12
	vpternlogq	$210, %zmm10, %zmm9, %zmm8
	vpternlogq	$210, %zmm7, %zmm10, %zmm9
	vpternlogq	$210, %zmm6, %zmm7, %zmm10
	vpxorq	%zmm5, %zmm11, %zmm5
	vpermq	%zmm9, %zmm0, %zmm6
	vpermq	%zmm12, %zmm3, %zmm7
	vpermq	%zmm8, %zmm2, %zmm8
	vpermq	%zmm10, %zmm1, %zmm9
	vmovdqa64	%zmm5, %zmm10
	vpternlogq	$150, %zmm7, %zmm6, %zmm10
	vpternlogq	$150, %zmm9, %zmm8, %zmm10
	vpermq	%zmm10, %zmm2, %zmm11
	vpermq	%zmm10, %zmm3, %zmm10
	vprolq	$1, %zmm10, %zmm10
	vpternlogq	$150, %zmm10, %zmm11, %zmm5
	vpternlogq	$150, %zmm10, %zmm11, %zmm6
	vpternlogq	$150, %zmm10, %zmm11, %zmm7
	vpternlogq	$150, %zmm10, %zmm11, %zmm8
	vpternlogq	$150, %zmm10, %zmm11, %zmm9
	vprolvq	.LCPI9_129(%rip), %zmm5, %zmm5
	vpermq	%zmm9, %zmm3, %zmm9
	vprolvq	.LCPI9_130(%rip), %zmm9, %zmm9
	vpermq	%zmm8, %zmm1, %zmm8
	vprolvq	.LCPI9_131(%rip), %zmm8, %zmm8
	vpermq	%zmm7, %zmm0, %zmm7
	vprolvq	.LCPI9_132(%rip), %zmm7, %zmm7
	vpermq	%zmm6, %zmm2, %zmm6
	vprolvq	.LCPI9_133(%rip), %zmm6, %zmm6
	vmovdqa64	%zmm5, %zmm10
	vpternlogq	$210, %zmm8, %zmm9, %zmm10
	vmovdqa64	%zmm9, %zmm11
	vpternlogq	$210, %zmm7, %zmm8, %zmm11
	vpternlogq	$210, %zmm6, %zmm7, %zmm8
	vpternlogq	$210, %zmm5, %zmm6, %zmm7
	vmovq	.LCPI9_166(%rip), %xmm12
	vpternlogq	$210, %zmm9, %zmm5, %zmm6
	vpxorq	%zmm12, %zmm10, %zmm5
	vpermq	%zmm11, %zmm1, %zmm9
	vpermq	%zmm8, %zmm2, %zmm8
	vpermq	%zmm7, %zmm3, %zmm7
	vpermq	%zmm6, %zmm0, %zmm6
	vmovdqa64	%zmm5, %zmm10
	vpternlogq	$150, %zmm8, %zmm9, %zmm10
	vpternlogq	$150, %zmm6, %zmm7, %zmm10
	vpermq	%zmm10, %zmm1, %zmm11
	vpermq	%zmm10, %zmm0, %zmm10
	vprolq	$1, %zmm10, %zmm10
	vpternlogq	$150, %zmm10, %zmm11, %zmm5
	vpternlogq	$150, %zmm10, %zmm11, %zmm9
	vpternlogq	$150, %zmm10, %zmm11, %zmm8
	vpternlogq	$150, %zmm10, %zmm11, %zmm7
	vpternlogq	$150, %zmm10, %zmm11, %zmm6
	vprolvq	.LCPI9_135(%rip), %zmm5, %zmm5
	vpermq	%zmm7, %zmm1, %zmm7
	vprolvq	.LCPI9_136(%rip), %zmm7, %zmm7
	vpermq	%zmm9, %zmm2, %zmm9
	vprolvq	.LCPI9_137(%rip), %zmm9, %zmm9
	vpermq	%zmm6, %zmm3, %zmm6
	vprolvq	.LCPI9_138(%rip), %zmm6, %zmm6
	vpermq	%zmm8, %zmm0, %zmm8
	vprolvq	.LCPI9_139(%rip), %zmm8, %zmm8
	vmovdqa64	%zmm5, %zmm10
	vpternlogq	$210, %zmm6, %zmm8, %zmm10
	vmovdqa64	%zmm7, %zmm11
	vpternlogq	$210, %zmm8, %zmm5, %zmm11
	vpternlogq	$154, %zmm9, %zmm7, %zmm5
	vpternlogq	$154, %zmm6, %zmm9, %zmm7
	vpternlogq	$210, %zmm9, %zmm6, %zmm8
	vpxorq	%zmm4, %zmm10, %zmm4
	vpermq	%zmm11, %zmm1, %zmm6
	vpermq	%zmm5, %zmm2, %zmm5
	vpermq	%zmm7, %zmm3, %zmm7
	vpermq	%zmm8, %zmm0, %zmm8
	vmovdqa64	%zmm4, %zmm9
	vpternlogq	$150, %zmm5, %zmm6, %zmm9
	vpternlogq	$150, %zmm8, %zmm7, %zmm9
	vpermq	%zmm9, %zmm0, %zmm10
	vpermq	%zmm9, %zmm1, %zmm9
	vprolq	$1, %zmm9, %zmm9
	vpternlogq	$150, %zmm9, %zmm10, %zmm4
	vpternlogq	$150, %zmm9, %zmm10, %zmm6
	vpternlogq	$150, %zmm9, %zmm10, %zmm5
	vprolvq	.LCPI9_140(%rip), %zmm4, %zmm4
	vprolvq	.LCPI9_141(%rip), %zmm6, %zmm6
	vprolvq	.LCPI9_142(%rip), %zmm5, %zmm5
	vpternlogq	$150, %zmm9, %zmm10, %zmm8
	vprolvq	.LCPI9_143(%rip), %zmm8, %zmm8
	vpermq	%zmm5, %zmm3, %zmm11
	vpermq	%zmm8, %zmm1, %zmm12
	vpermq	%zmm6, %zmm0, %zmm13
	vpermq	%zmm4, %zmm1, %zmm14
	vpermq	%zmm4, %zmm2, %zmm15
	vpternlogq	$156, %zmm14, %zmm4, %zmm15
	vpermq	%zmm5, %zmm0, %zmm4
	vpternlogq	$198, %zmm5, %zmm11, %zmm4
	vpermq	%zmm8, %zmm2, %zmm5
	vpermq	%zmm8, %zmm3, %zmm8
	vpternlogq	$156, %zmm5, %zmm12, %zmm8
	vpermq	%zmm6, %zmm1, %zmm1
	vmovq	.LCPI9_167(%rip), %xmm5
	vpxorq	%zmm5, %zmm15, %zmm5
	vmovdqu64	%zmm5, (%rdi) {%k1}
	vmovdqu64	%zmm4, 40(%rdi) {%k1}
	vmovdqu64	%zmm8, 80(%rdi) {%k1}
	vpternlogq	$154, %zmm13, %zmm6, %zmm1
	vmovdqu64	%zmm1, 120(%rdi) {%k1}
	vpternlogq	$150, %zmm9, %zmm10, %zmm7
	vprolvq	.LCPI9_145(%rip), %zmm7, %zmm1
	vpermq	%zmm1, %zmm2, %zmm2
	vpermq	%zmm1, %zmm3, %zmm3
	vpermq	%zmm1, %zmm0, %zmm0
	vpternlogq	$156, %zmm3, %zmm2, %zmm0
	vmovdqu64	%zmm0, 160(%rdi) {%k1}
	vzeroupper
	retq
.Lfunc_end9:
	.size	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute, .Lfunc_end9-_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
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
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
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
	addq	$200, %rsi
	vmovups	%ymm0, 32(%rsp)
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
	movq	128(%rsp), %rax
	vmovups	%ymm3, 240(%rsp)
	xorq	%rax, 272(%rsp)
	leaq	144(%rsp), %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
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

	.section	.rodata.cst8,"aM",@progbits,8
	.p2align	3, 0x0
.LCPI13_0:
	.quad	217020518514230019
	.section	.rodata.cst32,"aM",@progbits,32
	.p2align	5, 0x0
.LCPI13_1:
	.quad	0
	.quad	1
	.quad	0
	.quad	4
.LCPI13_9:
	.quad	4
	.quad	14
	.quad	0
	.quad	10
	.section	.rodata,"a",@progbits
	.p2align	6, 0x0
.LCPI13_2:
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
	.zero	1
	.zero	1
	.byte	16
	.byte	24
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	128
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
	.byte	48
	.byte	56
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI13_3:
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
	.zero	1
	.zero	1
	.byte	128
	.byte	128
	.byte	16
	.byte	24
	.byte	128
	.byte	128
	.byte	128
	.byte	128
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
	.byte	128
	.byte	128
	.byte	48
	.byte	56
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI13_4:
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
	.zero	1
	.zero	1
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	16
	.byte	24
	.byte	128
	.byte	128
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
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	48
	.byte	56
	.byte	128
	.byte	128
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
.LCPI13_5:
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
	.zero	1
	.zero	1
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	16
	.byte	24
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
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	128
	.byte	48
	.byte	56
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4, 0x0
.LCPI13_6:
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
.LCPI13_7:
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
.LCPI13_8:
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
.LCPI13_12:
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
.LCPI13_10:
	.byte	0
	.byte	0
	.byte	0
	.byte	8
.LCPI13_11:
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
	movq	3352(%rsp), %r12
	movq	%rbp, %r15
	shll	$23, %r15d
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
	vpbroadcastq	.LCPI13_0(%rip), %ymm0
	movq	%rcx, %rbx
	shrdq	$18, %rax, %rbx
	vmovq	%rbx, %xmm2
	movq	%rcx, %rbx
	shrdq	$16, %rax, %rbx
	vmovq	%rbx, %xmm3
	vmovdqa	.LCPI13_1(%rip), %ymm1
	vpermt2q	%ymm2, %ymm1, %ymm3
	movq	%rcx, %rbx
	shrdq	$50, %rax, %rbx
	vmovq	%rbx, %xmm2
	movq	%rcx, %rbx
	shrdq	$48, %rax, %rbx
	vmovq	%rbx, %xmm4
	vpermt2q	%ymm2, %ymm1, %ymm4
	vinserti64x4	$1, %ymm3, %zmm4, %zmm2
	vpshufb	.LCPI13_2(%rip), %zmm2, %zmm2
	movq	%rcx, %rbx
	shrdq	$22, %rax, %rbx
	vmovq	%rbx, %xmm3
	movq	%rcx, %rbx
	shrdq	$20, %rax, %rbx
	vmovq	%rbx, %xmm4
	vpermt2q	%ymm3, %ymm1, %ymm4
	movq	%rcx, %rbx
	shrdq	$54, %rax, %rbx
	vmovq	%rbx, %xmm3
	movq	%rcx, %rbx
	shrdq	$52, %rax, %rbx
	vmovq	%rbx, %xmm5
	vpermt2q	%ymm3, %ymm1, %ymm5
	vinserti64x4	$1, %ymm4, %zmm5, %zmm3
	vpshufb	.LCPI13_3(%rip), %zmm3, %zmm3
	shrdq	$14, %rax, %r11
	vporq	%zmm2, %zmm3, %zmm2
	movq	%rcx, %rbx
	shrdq	$26, %rax, %rbx
	vmovq	%rbx, %xmm3
	movq	%rcx, %rbx
	shrdq	$24, %rax, %rbx
	vmovq	%rbx, %xmm4
	vpermt2q	%ymm3, %ymm1, %ymm4
	movq	%rcx, %rbx
	shrdq	$58, %rax, %rbx
	vmovq	%rbx, %xmm3
	movq	%rcx, %rbx
	shrdq	$56, %rax, %rbx
	vmovq	%rbx, %xmm5
	vpermt2q	%ymm3, %ymm1, %ymm5
	vinserti64x4	$1, %ymm4, %zmm5, %zmm3
	vpshufb	.LCPI13_4(%rip), %zmm3, %zmm3
	movq	%rcx, %rbx
	shrdq	$30, %rax, %rbx
	vmovq	%rbx, %xmm4
	movq	%rcx, %rbx
	shrdq	$28, %rax, %rbx
	vmovq	%rbx, %xmm5
	vpermt2q	%ymm4, %ymm1, %ymm5
	movq	%rcx, %rbx
	shrdq	$62, %rax, %rbx
	vmovq	%rbx, %xmm4
	movq	%rcx, %rbx
	shrdq	$60, %rax, %rbx
	vmovq	%rbx, %xmm6
	vpermt2q	%ymm4, %ymm1, %ymm6
	vinserti64x4	$1, %ymm5, %zmm6, %zmm1
	vpshufb	.LCPI13_5(%rip), %zmm1, %zmm4
	vpternlogq	$254, %zmm3, %zmm2, %zmm4
	movq	%rcx, %rbx
	shrdq	$46, %rax, %rbx
	vmovq	%rbx, %xmm1
	movq	%rcx, %rbx
	shrdq	$44, %rax, %rbx
	vmovq	%rbx, %xmm2
	vpunpcklqdq	%xmm1, %xmm2, %xmm2
	vpbroadcastd	.LCPI13_10(%rip), %xmm1
	vpshufb	%xmm1, %xmm2, %xmm3
	movq	%rcx, %rbx
	shrdq	$42, %rax, %rbx
	vmovq	%rbx, %xmm2
	movq	%rcx, %rbx
	shrdq	$40, %rax, %rbx
	vmovq	%rbx, %xmm5
	vpunpcklqdq	%xmm2, %xmm5, %xmm5
	vpbroadcastd	.LCPI13_11(%rip), %xmm2
	vpshufb	%xmm2, %xmm5, %xmm5
	vpblendw	$8, %xmm3, %xmm5, %xmm5
	movq	%rcx, %rbx
	shrdq	$38, %rax, %rbx
	vmovq	%rbx, %xmm3
	movq	%rcx, %rbx
	shrdq	$36, %rax, %rbx
	vmovq	%rbx, %xmm6
	vpunpcklqdq	%xmm3, %xmm6, %xmm6
	vmovd	.LCPI13_12(%rip), %xmm3
	movq	%rcx, %rbx
	shrdq	$34, %rax, %rbx
	vmovq	%rbx, %xmm7
	movq	%rcx, %rbx
	shrdq	$32, %rax, %rbx
	vmovq	%rbx, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpmovqb	%xmm7, %xmm7
	vpshufb	%xmm3, %xmm6, %xmm6
	vpblendw	$2, %xmm6, %xmm7, %xmm6
	vpblendd	$2, %xmm5, %xmm6, %xmm5
	vmovq	%r11, %xmm6
	vmovq	%r10, %xmm7
	vpunpcklqdq	%xmm6, %xmm7, %xmm6
	vpshufb	%xmm1, %xmm6, %xmm6
	vmovq	%r9, %xmm7
	vmovq	%r8, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpshufb	%xmm2, %xmm7, %xmm7
	vpblendw	$8, %xmm6, %xmm7, %xmm6
	vmovq	%rdi, %xmm7
	vmovq	%rsi, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpshufb	%xmm3, %xmm7, %xmm7
	vmovq	%rdx, %xmm8
	vmovq	%rcx, %xmm9
	vpunpcklqdq	%xmm8, %xmm9, %xmm8
	vpmovqb	%xmm8, %xmm8
	vpblendw	$2, %xmm7, %xmm8, %xmm7
	vpblendd	$2, %xmm6, %xmm7, %xmm6
	vinserti32x4	$2, %xmm6, %zmm5, %zmm5
	vmovdqa	.LCPI13_9(%rip), %ymm6
	vpermi2q	%zmm4, %zmm5, %zmm6
	vpand	%ymm0, %ymm6, %ymm4
	vmovdqu	%ymm4, 224(%rsp)
	vmovq	%rax, %xmm4
	vpsrlq	$14, %xmm4, %xmm5
	vpsrlq	$12, %xmm4, %xmm6
	vpunpcklqdq	%xmm5, %xmm6, %xmm5
	vpshufb	%xmm1, %xmm5, %xmm5
	vpsrlq	$10, %xmm4, %xmm6
	vpsrlq	$8, %xmm4, %xmm7
	vpunpcklqdq	%xmm6, %xmm7, %xmm6
	vpshufb	%xmm2, %xmm6, %xmm6
	vpblendw	$8, %xmm5, %xmm6, %xmm5
	vpsrlq	$6, %xmm4, %xmm6
	vpsrlq	$4, %xmm4, %xmm7
	vpunpcklqdq	%xmm6, %xmm7, %xmm6
	vpshufb	%xmm3, %xmm6, %xmm6
	vpsrlq	$2, %xmm4, %xmm7
	vpunpcklqdq	%xmm7, %xmm4, %xmm7
	vpmovqb	%xmm7, %xmm7
	vpblendw	$2, %xmm6, %xmm7, %xmm6
	vpblendd	$2, %xmm5, %xmm6, %xmm5
	vpsrlq	$30, %xmm4, %xmm6
	vpsrlq	$28, %xmm4, %xmm7
	vpunpcklqdq	%xmm6, %xmm7, %xmm6
	vpshufb	%xmm1, %xmm6, %xmm6
	vpsrlq	$26, %xmm4, %xmm7
	vpsrlq	$24, %xmm4, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpshufb	%xmm2, %xmm7, %xmm7
	vpblendw	$8, %xmm6, %xmm7, %xmm6
	vpsrlq	$22, %xmm4, %xmm7
	vpsrlq	$20, %xmm4, %xmm8
	vpunpcklqdq	%xmm7, %xmm8, %xmm7
	vpshufb	%xmm3, %xmm7, %xmm7
	vpsrlq	$18, %xmm4, %xmm8
	vpsrlq	$16, %xmm4, %xmm4
	vpunpcklqdq	%xmm8, %xmm4, %xmm4
	vpmovqb	%xmm4, %xmm4
	vpblendw	$2, %xmm7, %xmm4, %xmm4
	vpblendd	$2, %xmm6, %xmm4, %xmm4
	vpunpcklqdq	%xmm4, %xmm5, %xmm4
	vpand	%xmm0, %xmm4, %xmm4
	vmovdqu	%xmm4, 256(%rsp)
	movq	%rax, %rcx
	shrq	$32, %rcx
	movq	%rax, %rdx
	shrq	$34, %rdx
	movq	%rax, %rsi
	shrq	$36, %rsi
	movq	%rax, %rdi
	shrq	$38, %rdi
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
	vpshufb	%xmm1, %xmm4, %xmm1
	vmovd	%r9d, %xmm4
	vmovd	%r8d, %xmm5
	vpunpcklqdq	%xmm4, %xmm5, %xmm4
	vpshufb	%xmm2, %xmm4, %xmm2
	vpblendw	$8, %xmm1, %xmm2, %xmm1
	vmovd	%edi, %xmm2
	vmovd	%esi, %xmm4
	vpunpcklqdq	%xmm2, %xmm4, %xmm2
	vpshufb	%xmm3, %xmm2, %xmm2
	vmovd	%edx, %xmm3
	vmovd	%ecx, %xmm4
	vpunpcklqdq	%xmm3, %xmm4, %xmm3
	vpmovqb	%xmm3, %xmm3
	vpblendw	$2, %xmm2, %xmm3, %xmm2
	vpblendd	$2, %xmm1, %xmm2, %xmm1
	vpand	%xmm0, %xmm1, %xmm0
	vmovq	%xmm0, 272(%rsp)
	movq	%rax, %rcx
	shrq	$48, %rcx
	andb	$3, %cl
	movb	%cl, 280(%rsp)
	shrq	$50, %rax
	movb	%al, 281(%rsp)
	leaq	872(%rsp), %r14
	xorl	%ecx, %ecx
	movq	%r15, 16(%rsp)
	movl	%r15d, %eax
	shrl	$16, %eax
	movl	%eax, 8(%rsp)
	vpxor	%xmm1, %xmm1, %xmm1
	leaq	80(%rsp), %r15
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
	incq	%rcx
	cmpq	$58, %rcx
	je	.LBB13_22
.LBB13_3:
	movzbl	224(%rsp,%rcx), %ebx
	movq	%rcx, %rax
	shlq	$4, %rax
	movq	%rax, 56(%rsp)
	vmovdqu	(%r12,%rax), %xmm0
	vmovdqa	%xmm0, 32(%rsp)
	cmpq	$2, %rbx
	ja	.LBB13_21
	movq	%rcx, 64(%rsp)
	.p2align	4
.LBB13_5:
	vmovaps	32(%rsp), %xmm0
	vmovaps	%xmm0, 288(%rsp)
	movq	%rcx, 304(%rsp)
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
	movq	$0, 88(%rsp)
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
	movq	24(%rsp), %rax
	vmovdqu	(%rax), %xmm0
	vmovdqu	%xmm0, (%r14)
	movq	1008(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 1008(%rsp)
	cmpq	$136, %rdi
	leaq	672(%rsp), %r12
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
	movq	%r12, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 1008(%rsp)
	xorl	%edi, %edi
.LBB13_7:
	incq	%rbx
	movq	%rbx, 72(%rsp)
	movl	$16, %ebx
	movq	%r15, %rbp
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
	movq	%r12, %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 1008(%rsp)
	xorl	%edi, %edi
	jmp	.LBB13_12
	.p2align	4
.LBB13_13:
	movl	$344, %edx
	leaq	328(%rsp), %rdi
	movq	%r12, %rsi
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
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	movq	$0, 664(%rsp)
	xorl	%ebp, %ebp
	jmp	.LBB13_18
	.p2align	4
.LBB13_19:
	movq	520(%rsp), %rax
	vmovups	488(%rsp), %ymm0
	vmovups	%ymm0, 832(%rsp)
	vmovups	456(%rsp), %ymm0
	vmovups	%ymm0, 800(%rsp)
	vmovups	328(%rsp), %ymm0
	vmovups	360(%rsp), %ymm1
	vmovups	392(%rsp), %ymm2
	vmovups	424(%rsp), %ymm3
	vmovups	%ymm3, 768(%rsp)
	vmovups	%ymm2, 736(%rsp)
	movq	%rax, 864(%rsp)
	vmovups	%ymm1, 704(%rsp)
	vmovups	%ymm0, 672(%rsp)
	cmpq	$137, %rbp
	jae	.LBB13_27
	vxorps	%xmm0, %xmm0, %xmm0
	vmovups	%ymm0, 176(%rsp)
	vmovups	%ymm0, 144(%rsp)
	vmovups	%ymm0, 112(%rsp)
	vmovups	%ymm0, 80(%rsp)
	movq	$0, 208(%rsp)
	leaq	80(%rsp), %r15
	movq	%r15, %rdi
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
	movq	208(%rsp), %rax
	vmovdqu	%ymm3, 768(%rsp)
	xorq	%rax, 800(%rsp)
	leaq	672(%rsp), %rdi
	vzeroupper
	callq	_RNvNtCsndc0WgnAaH_9keccak25613single_avx5127permute
	vpxor	%xmm1, %xmm1, %xmm1
	vmovups	672(%rsp), %ymm0
	vmovups	%ymm0, 80(%rsp)
	vmovdqa	672(%rsp), %xmm0
	vmovdqa	%xmm0, 32(%rsp)
	movq	72(%rsp), %rbx
	cmpq	$3, %rbx
	movq	3352(%rsp), %r12
	movq	64(%rsp), %rcx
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

	.type	.Lanon.bee145f0cb2eac5728ff95be1b200579.2,@object
	.section	.rodata..Lanon.bee145f0cb2eac5728ff95be1b200579.2,"a",@progbits
	.p2align	4, 0x0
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

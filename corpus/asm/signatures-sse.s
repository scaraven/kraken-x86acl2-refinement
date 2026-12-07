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

	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4, 0x0
.LCPI3_0:
	.short	65535
	.short	0
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	65535
.LCPI3_1:
	.short	65535
	.short	65535
	.short	65535
	.short	0
	.short	65535
	.short	65535
	.short	65535
	.short	65535
.LCPI3_2:
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	0
.LCPI3_3:
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	0
	.short	65535
	.short	65535
.LCPI3_4:
	.zero	16,3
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
	subq	$808, %rsp
	.cfi_def_cfa_offset 21344
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r14
	movq	%rsi, 8(%rsp)
	movups	16(%rdi), %xmm0
	movaps	%xmm0, 96(%rsp)
	movups	(%rdi), %xmm0
	movaps	%xmm0, 80(%rsp)
	leaq	288(%rsp), %rbx
	movl	$176, %r15d
	leaq	12484(%rsp), %r12
	leaq	272(%rsp), %r13
	movq	memcpy@GOTPCREL(%rip), %rbp
	.p2align	4
.LBB3_1:
	movups	-160(%r14,%r15), %xmm0
	leaq	12644(%rsp), %rax
	movups	%xmm0, (%rax)
	movups	-144(%r14,%r15), %xmm0
	movaps	%xmm0, 272(%rsp)
	movups	-128(%r14,%r15), %xmm0
	movups	%xmm0, (%rbx)
	movups	-112(%r14,%r15), %xmm0
	movups	%xmm0, 16(%rbx)
	movups	-96(%r14,%r15), %xmm0
	movups	%xmm0, 32(%rbx)
	movups	-80(%r14,%r15), %xmm0
	movups	%xmm0, 48(%rbx)
	movups	-64(%r14,%r15), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-48(%r14,%r15), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-32(%r14,%r15), %xmm0
	movups	%xmm0, 96(%rbx)
	movups	-16(%r14,%r15), %xmm0
	movups	%xmm0, 112(%rbx)
	movups	(%r14,%r15), %xmm0
	movups	%xmm0, 128(%rbx)
	movl	$160, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	*%rbp
	movl	$176, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*%rbp
	leaq	(%rsp,%r15), %rdi
	addq	$2576, %rdi
	movl	$176, %edx
	movq	%r13, %rsi
	callq	*%rbp
	addq	$176, %r15
	cmpq	$4400, %r15
	jne	.LBB3_1
	leaq	2448(%rsp), %r12
	xorl	%ebx, %ebx
	movl	$288, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	4240(%r14), %r15d
	.p2align	4
.LBB3_3:
	movups	4244(%r14,%rbx), %xmm0
	movups	%xmm0, 12484(%rsp,%rbx)
	movups	4260(%r14,%rbx), %xmm0
	movups	%xmm0, 12500(%rsp,%rbx)
	addq	$32, %rbx
	cmpq	$1024, %rbx
	jne	.LBB3_3
	leaq	272(%rsp), %r13
	leaq	12484(%rsp), %rsi
	movl	$1024, %edx
	movq	%r13, %rdi
	movq	memcpy@GOTPCREL(%rip), %rbx
	callq	*%rbx
	movups	5268(%r14), %xmm0
	movaps	%xmm0, 2320(%rsp)
	movups	5284(%r14), %xmm0
	movaps	%xmm0, 2336(%rsp)
	movups	5300(%r14), %xmm0
	movaps	%xmm0, 2352(%rsp)
	movups	5316(%r14), %xmm0
	movaps	%xmm0, 2368(%rsp)
	movups	5332(%r14), %xmm0
	movaps	%xmm0, 2384(%rsp)
	movups	5348(%r14), %xmm0
	movaps	%xmm0, 2400(%rsp)
	movups	5364(%r14), %xmm0
	movaps	%xmm0, 2416(%rsp)
	movups	5380(%r14), %xmm0
	movaps	%xmm0, 2432(%rsp)
	leaq	1296(%rsp), %rbp
	movl	$1024, %edx
	movq	%rbp, %rdi
	movq	%r13, %rsi
	callq	*%rbx
	leaq	6976(%rsp), %r13
	movl	$1024, %edx
	movq	%r13, %rdi
	movq	%rbp, %rsi
	callq	*%rbx
	leaq	10048(%rsp), %rbp
	movl	$1024, %edx
	movq	%rbp, %rdi
	movq	%r13, %rsi
	callq	*%rbx
	leaq	11072(%rsp), %r13
	movl	$1024, %edx
	movq	%r13, %rdi
	movq	%rbp, %rsi
	callq	*%rbx
	leaq	8000(%rsp), %rdi
	movl	$1024, %edx
	movq	%r13, %rsi
	callq	*%rbx
	movl	5396(%r14), %eax
	movl	%eax, (%rsp)
	xorl	%eax, %eax
	.p2align	4
.LBB3_5:
	movups	5400(%r14,%rax), %xmm0
	movups	%xmm0, 12484(%rsp,%rax)
	movups	5416(%r14,%rax), %xmm0
	movups	%xmm0, 12500(%rsp,%rax)
	addq	$32, %rax
	cmpq	$1024, %rax
	jne	.LBB3_5
	leaq	272(%rsp), %r13
	leaq	12484(%rsp), %rsi
	movl	$1024, %edx
	movq	%r13, %rdi
	movq	memcpy@GOTPCREL(%rip), %rbx
	callq	*%rbx
	movups	6424(%r14), %xmm0
	movups	%xmm0, (%r12)
	movups	6440(%r14), %xmm0
	movaps	%xmm0, 2464(%rsp)
	movups	6456(%r14), %xmm0
	movaps	%xmm0, 2480(%rsp)
	movups	6472(%r14), %xmm0
	movaps	%xmm0, 2496(%rsp)
	movups	6488(%r14), %xmm0
	movaps	%xmm0, 2512(%rsp)
	movups	6504(%r14), %xmm0
	movaps	%xmm0, 2528(%rsp)
	movups	6520(%r14), %xmm0
	movaps	%xmm0, 2544(%rsp)
	movups	6536(%r14), %xmm0
	movaps	%xmm0, 2560(%rsp)
	leaq	1296(%rsp), %r12
	movl	$1024, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	*%rbx
	leaq	6976(%rsp), %r13
	movl	$1024, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*%rbx
	leaq	10048(%rsp), %r12
	movl	$1024, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	*%rbx
	leaq	11072(%rsp), %r13
	movl	$1024, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*%rbx
	leaq	9024(%rsp), %rdi
	movl	$1024, %edx
	movq	%r13, %rsi
	callq	*%rbx
	movl	6552(%r14), %r13d
	xorl	%eax, %eax
	.p2align	4
.LBB3_7:
	movups	6556(%r14,%rax), %xmm0
	movups	%xmm0, 12484(%rsp,%rax)
	movups	6572(%r14,%rax), %xmm0
	movups	%xmm0, 12500(%rsp,%rax)
	addq	$32, %rax
	cmpq	$1024, %rax
	jne	.LBB3_7
	leaq	272(%rsp), %r12
	leaq	12484(%rsp), %rsi
	movl	$1024, %edx
	movq	%r12, %rdi
	movq	memcpy@GOTPCREL(%rip), %rbp
	callq	*%rbp
	movups	7580(%r14), %xmm0
	movaps	%xmm0, 2576(%rsp)
	movups	7596(%r14), %xmm0
	movaps	%xmm0, 2592(%rsp)
	movups	7612(%r14), %xmm0
	movaps	%xmm0, 2608(%rsp)
	movups	7628(%r14), %xmm0
	movaps	%xmm0, 2624(%rsp)
	movups	7644(%r14), %xmm0
	movaps	%xmm0, 2640(%rsp)
	movups	7660(%r14), %xmm0
	movaps	%xmm0, 2656(%rsp)
	movups	7676(%r14), %xmm0
	movaps	%xmm0, 2672(%rsp)
	movups	7692(%r14), %xmm0
	movaps	%xmm0, 2688(%rsp)
	movups	7708(%r14), %xmm0
	movaps	%xmm0, 2704(%rsp)
	movl	(%rsp), %ebx
	bswapl	%ebx
	bswapl	%r15d
	movups	7724(%r14), %xmm0
	movaps	%xmm0, 2720(%rsp)
	bswapl	%r13d
	movl	%r13d, (%rsp)
	leaq	1296(%rsp), %r13
	movl	$1024, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	*%rbp
	leaq	6976(%rsp), %r12
	movl	$1024, %edx
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	*%rbp
	movl	%r15d, %r13d
	leaq	10048(%rsp), %r15
	movl	$1024, %edx
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	*%rbp
	leaq	11072(%rsp), %r12
	movl	$1024, %edx
	movq	%r12, %rdi
	movq	%r15, %rsi
	callq	*%rbp
	leaq	17124(%rsp), %r15
	movups	(%r14), %xmm0
	movups	%xmm0, 17124(%rsp)
	leaq	12484(%rsp), %rdi
	leaq	2752(%rsp), %rsi
	movl	$4224, %edx
	callq	*%rbp
	leaq	17140(%rsp), %rdi
	leaq	8000(%rsp), %rsi
	movl	$1024, %edx
	callq	*%rbp
	movl	%r13d, 18164(%rsp)
	leaq	18168(%rsp), %rdi
	leaq	9024(%rsp), %rsi
	movl	$1024, %edx
	callq	*%rbp
	movl	%ebx, 19192(%rsp)
	leaq	19196(%rsp), %rdi
	movl	$1024, %edx
	movq	%r12, %rsi
	callq	*%rbp
	movl	(%rsp), %eax
	movl	%eax, 20220(%rsp)
	leaq	16708(%rsp), %rdi
	leaq	2320(%rsp), %rsi
	movl	$416, %edx
	callq	*%rbp
	leaq	272(%rsp), %r14
	xorl	%r13d, %r13d
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$16, %edx
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	80(%rsp), %rsi
	movl	$16, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$16, %edx
	movq	%r14, %rdi
	leaq	96(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%r14, %rdi
	movq	8(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2752(%rsp), %r12
	movl	$344, %edx
	movq	%r12, %rdi
	movq	%r14, %rsi
	callq	*%rbp
	movl	$0, 6976(%rsp)
	leaq	6976(%rsp), %rbx
	movl	$4, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	11072(%rsp), %r15
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movups	11072(%rsp), %xmm0
	movups	11088(%rsp), %xmm1
	movaps	%xmm1, 1312(%rsp)
	movaps	%xmm0, 1296(%rsp)
	movl	$344, %edx
	movq	%r12, %rdi
	movq	%r14, %rsi
	callq	*%rbp
	movl	$16777216, 6976(%rsp)
	movl	$4, %edx
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movdqu	11072(%rsp), %xmm0
	movdqu	11088(%rsp), %xmm1
	movdqa	%xmm1, 1344(%rsp)
	movdqa	%xmm0, 1328(%rsp)
	.p2align	4
.LBB3_9:
	movq	%r13, %rax
	shrq	$3, %rax
	leaq	2(%r13), %rsi
	movq	%rsi, %r15
	shrq	$3, %r15
	leaq	4(%r13), %rdx
	movq	%rdx, %r14
	shrq	$3, %r14
	leaq	6(%r13), %r10
	movq	%r10, %r11
	shrq	$3, %r11
	leaq	8(%r13), %r9
	shrq	$3, %r9
	leaq	9(%r13), %r8
	movq	%r8, %rcx
	shrq	$3, %rcx
	movq	%rcx, 8(%rsp)
	movzbl	1296(%rsp,%rax), %ebp
	movq	%r12, %rax
	movl	%r13d, %r12d
	andb	$6, %r12b
	movl	%r12d, %edi
	xorb	$7, %dil
	movl	%ebp, %ebx
	movl	%edi, %ecx
	shrb	%cl, %bl
	addb	%bl, %bl
	andb	$2, %bl
	xorb	$6, %r12b
	movzbl	%r12b, %ecx
	movq	%rax, %r12
	btl	%ecx, %ebp
	setb	%bpl
	movzbl	1296(%rsp,%r15), %r15d
	andb	$6, %sil
	xorb	$7, %sil
	movl	%esi, %ecx
	shrb	%cl, %r15b
	orb	%bl, %bpl
	shlb	$2, %bpl
	addb	%r15b, %r15b
	andb	$2, %r15b
	orb	%bpl, %r15b
	leaq	3(%r13), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	notb	%cl
	movzbl	1296(%rsp,%rsi), %esi
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %esi
	setb	%sil
	orb	%r15b, %sil
	shlb	$2, %sil
	movzbl	1296(%rsp,%r14), %ebx
	andb	$6, %dl
	xorb	$7, %dl
	movl	%edx, %ecx
	shrb	%cl, %bl
	addb	%bl, %bl
	andb	$2, %bl
	orb	%sil, %bl
	leaq	5(%r13), %rcx
	movq	%rcx, %rdx
	shrq	$3, %rdx
	notb	%cl
	movzbl	1296(%rsp,%rdx), %edx
	movzbl	%cl, %ecx
	andl	$6, %ecx
	btl	%ecx, %edx
	setb	%cl
	orb	%bl, %cl
	addb	%cl, %cl
	andb	$6, %r10b
	xorb	$7, %r10b
	movzbl	1296(%rsp,%r11), %edx
	movzbl	%r10b, %esi
	btl	%esi, %edx
	setb	%dl
	orb	%cl, %dl
	movzbl	%dl, %edx
	leaq	7(%r13), %rcx
	movq	%rcx, %rsi
	shrq	$3, %rsi
	movzbl	1296(%rsp,%rsi), %esi
	notb	%cl
	andb	$6, %cl
	shrq	%cl, %rsi
	andl	$1, %esi
	addl	%esi, %esi
	leal	(%rsi,%rdx,4), %ecx
	movzbl	1296(%rsp,%r9), %edx
	movzbl	%dil, %eax
	xorl	%esi, %esi
	btl	%eax, %edx
	setb	%sil
	orl	%ecx, %esi
	movq	8(%rsp), %rax
	movzbl	1296(%rsp,%rax), %eax
	notb	%r8b
	movzbl	%r8b, %ecx
	andl	$6, %ecx
	xorl	%edx, %edx
	btl	%ecx, %eax
	setb	%dl
	leaq	(%rdx,%rsi,2), %rax
	movq	%rax, (%r12)
	addq	$10, %r13
	addq	$8, %r12
	cmpq	$240, %r13
	jne	.LBB3_9
	leaq	11080(%rsp), %rdi
	movzbl	1326(%rsp), %eax
	movzbl	1327(%rsp), %ebx
	movzbl	1328(%rsp), %ecx
	shll	$16, %eax
	shll	$8, %ebx
	orl	%eax, %ebx
	orl	%ecx, %ebx
	shll	$8, %ebx
	andl	$67108608, %ebx
	movzbl	1329(%rsp), %ebp
	orl	%ebp, %ebx
	movq	%rbx, 11072(%rsp)
	leaq	2752(%rsp), %r13
	movl	$192, %edx
	movq	%r13, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movq	%rbx, 216(%rsp)
	movq	%rbx, %rcx
	bswapq	%rcx
	shlq	$8, %rcx
	shll	$24, %ebp
	xorl	%edx, %edx
	leaq	80(%rsp), %r14
	leaq	1296(%rsp), %r12
	leaq	272(%rsp), %rbx
	movq	memcpy@GOTPCREL(%rip), %r15
	movl	%ebp, 24(%rsp)
	movq	%rcx, 16(%rsp)
.LBB3_11:
	movq	11080(%rsp,%rdx,8), %rsi
	imulq	$176, %rdx, %rax
	leaq	(%rsp,%rax), %rdi
	addq	$12484, %rdi
	movq	%rdi, 48(%rsp)
	leaq	12644(%rsp,%rax), %rax
	movq	%rax, 8(%rsp)
	movq	%rdx, (%rsp)
	movl	%edx, %eax
	shll	$10, %eax
	movq	%rsi, 32(%rsp)
	addl	%esi, %eax
	bswapl	%eax
	movq	$0, 1296(%rsp)
	movq	%rcx, 1304(%rsp)
	movl	$50331648, 1312(%rsp)
	movl	%ebp, 1316(%rsp)
	movl	$0, 1320(%rsp)
	movl	%eax, 1324(%rsp)
	movl	$344, %edx
	movq	%r13, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$16, %edx
	movq	%r13, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%r13, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%rbx, %rdi
	movq	%r13, %rsi
	callq	*%r15
	movl	$16, %edx
	movq	%rbx, %rdi
	movq	8(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	9024(%rsp), %rdi
	movq	%rbx, %r12
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	memset@GOTPCREL(%rip), %r8
	xorl	%ecx, %ecx
	.p2align	4
.LBB3_12:
	movups	9024(%rsp), %xmm0
	movaps	%xmm0, 8000(%rsp)
	movq	%rcx, %rax
	shlq	$4, %rax
	addq	48(%rsp), %rax
	movq	32(%rsp), %rsi
	btq	%rcx, %rsi
	movq	%rax, %rdi
	leaq	8000(%rsp), %rdx
	cmovaeq	%rdx, %rdi
	cmovbq	%rdx, %rax
	movl	%ecx, %edx
	movups	(%rdi), %xmm0
	movaps	%xmm0, 10048(%rsp)
	movups	(%rax), %xmm0
	leaq	10064(%rsp), %rax
	movups	%xmm0, (%rax)
	incq	%rcx
	movq	%rsi, %rax
	shrq	%cl, %rax
	movq	%rcx, 8(%rsp)
	movl	%ecx, %esi
	bswapl	%esi
	movb	$9, %cl
	subb	%dl, %cl
	movq	(%rsp), %rdx
	shll	%cl, %edx
	addl	%edx, %eax
	bswapl	%eax
	movq	$0, 6976(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 6984(%rsp)
	movl	$50331648, 6992(%rsp)
	movl	%ebp, 6996(%rsp)
	movl	%esi, 7000(%rsp)
	movl	%eax, 7004(%rsp)
	movl	$344, %edx
	movq	%r13, %rdi
	xorl	%esi, %esi
	callq	*%r8
	movdqa	80(%rsp), %xmm0
	leaq	2952(%rsp), %rax
	movdqu	%xmm0, (%rax)
	movq	3088(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 3088(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_14
	movq	3080(%rsp), %rax
	movups	2952(%rsp), %xmm0
	movdqu	2968(%rsp), %xmm1
	movdqu	2984(%rsp), %xmm2
	xorps	2752(%rsp), %xmm0
	movups	3000(%rsp), %xmm3
	movaps	%xmm0, 2752(%rsp)
	pxor	2768(%rsp), %xmm1
	movdqa	%xmm1, 2768(%rsp)
	pxor	2784(%rsp), %xmm2
	movdqa	%xmm2, 2784(%rsp)
	xorps	2800(%rsp), %xmm3
	movaps	%xmm3, 2800(%rsp)
	movups	3016(%rsp), %xmm0
	xorps	2816(%rsp), %xmm0
	movaps	%xmm0, 2816(%rsp)
	movups	3032(%rsp), %xmm0
	xorps	2832(%rsp), %xmm0
	movaps	%xmm0, 2832(%rsp)
	movups	3048(%rsp), %xmm0
	xorps	2848(%rsp), %xmm0
	movaps	%xmm0, 2848(%rsp)
	movdqu	3064(%rsp), %xmm0
	pxor	2864(%rsp), %xmm0
	movdqa	%xmm0, 2864(%rsp)
	xorq	%rax, 2880(%rsp)
	movq	%r13, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3088(%rsp)
	xorl	%edi, %edi
.LBB3_14:
	movq	%r13, %r14
	movl	$32, %ebx
	leaq	6976(%rsp), %rbp
	jmp	.LBB3_15
	.p2align	4
.LBB3_19:
	subq	%r13, %rbx
	addq	%r13, %rbp
	testq	%rbx, %rbx
	je	.LBB3_20
.LBB3_15:
	movl	$136, %r13d
	subq	%rdi, %r13
	cmpq	%r13, %rbx
	cmovbq	%rbx, %r13
	leaq	(%rdi,%r13), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_76
	cmpq	$137, %rsi
	jae	.LBB3_76
	leaq	2952(%rsp), %rax
	addq	%rax, %rdi
	movq	%rbp, %rsi
	movq	%r13, %rdx
	callq	*%r15
	movq	3088(%rsp), %rdi
	addq	%r13, %rdi
	movq	%rdi, 3088(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_19
	movq	3080(%rsp), %rax
	movups	2952(%rsp), %xmm0
	movdqu	2968(%rsp), %xmm1
	movdqu	2984(%rsp), %xmm2
	xorps	2752(%rsp), %xmm0
	movups	3000(%rsp), %xmm3
	movaps	%xmm0, 2752(%rsp)
	pxor	2768(%rsp), %xmm1
	movdqa	%xmm1, 2768(%rsp)
	pxor	2784(%rsp), %xmm2
	movdqa	%xmm2, 2784(%rsp)
	xorps	2800(%rsp), %xmm3
	movaps	%xmm3, 2800(%rsp)
	movups	3016(%rsp), %xmm0
	xorps	2816(%rsp), %xmm0
	movaps	%xmm0, 2816(%rsp)
	movups	3032(%rsp), %xmm0
	xorps	2832(%rsp), %xmm0
	movaps	%xmm0, 2832(%rsp)
	movups	3048(%rsp), %xmm0
	xorps	2848(%rsp), %xmm0
	movaps	%xmm0, 2848(%rsp)
	movdqu	3064(%rsp), %xmm0
	pxor	2864(%rsp), %xmm0
	movdqa	%xmm0, 2864(%rsp)
	xorq	%rax, 2880(%rsp)
	movq	%r14, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3088(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_19
	.p2align	4
.LBB3_20:
	movl	$344, %edx
	movq	%r12, %rdi
	movq	%r14, %rsi
	callq	*%r15
	movl	$32, %ebx
	movq	608(%rsp), %r13
	leaq	10048(%rsp), %rbp
	jmp	.LBB3_21
	.p2align	4
.LBB3_25:
	subq	%r15, %rbx
	addq	%r15, %rbp
	testq	%rbx, %rbx
	je	.LBB3_26
.LBB3_21:
	movl	$136, %r15d
	subq	%r13, %r15
	cmpq	%r15, %rbx
	cmovbq	%rbx, %r15
	leaq	(%r15,%r13), %rsi
	cmpq	%r13, %rsi
	jb	.LBB3_77
	cmpq	$137, %rsi
	jae	.LBB3_77
	leaq	472(%rsp), %rax
	addq	%rax, %r13
	movq	%r13, %rdi
	movq	%rbp, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	608(%rsp), %r13
	addq	%r15, %r13
	movq	%r13, 608(%rsp)
	cmpq	$136, %r13
	jne	.LBB3_25
	movq	600(%rsp), %rax
	movups	472(%rsp), %xmm0
	movdqu	488(%rsp), %xmm1
	movdqu	504(%rsp), %xmm2
	xorps	272(%rsp), %xmm0
	movups	520(%rsp), %xmm3
	movaps	%xmm0, 272(%rsp)
	pxor	288(%rsp), %xmm1
	movdqa	%xmm1, 288(%rsp)
	pxor	304(%rsp), %xmm2
	movdqa	%xmm2, 304(%rsp)
	xorps	320(%rsp), %xmm3
	movaps	%xmm3, 320(%rsp)
	movups	536(%rsp), %xmm0
	xorps	336(%rsp), %xmm0
	movaps	%xmm0, 336(%rsp)
	movups	552(%rsp), %xmm0
	xorps	352(%rsp), %xmm0
	movaps	%xmm0, 352(%rsp)
	movups	568(%rsp), %xmm0
	xorps	368(%rsp), %xmm0
	movaps	%xmm0, 368(%rsp)
	movdqu	584(%rsp), %xmm0
	pxor	384(%rsp), %xmm0
	movdqa	%xmm0, 384(%rsp)
	xorq	%rax, 400(%rsp)
	movq	%r12, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 608(%rsp)
	xorl	%r13d, %r13d
	jmp	.LBB3_25
	.p2align	4
.LBB3_26:
	movl	$200, %edx
	movq	%r14, %rdi
	movq	%r12, %rsi
	movq	memcpy@GOTPCREL(%rip), %r15
	callq	*%r15
	cmpq	$137, %r13
	jae	.LBB3_78
	pxor	%xmm0, %xmm0
	movdqa	%xmm0, 1408(%rsp)
	movdqa	%xmm0, 1392(%rsp)
	movdqa	%xmm0, 1376(%rsp)
	movdqa	%xmm0, 1360(%rsp)
	movdqa	%xmm0, 1344(%rsp)
	movdqa	%xmm0, 1328(%rsp)
	movdqa	%xmm0, 1312(%rsp)
	movdqa	%xmm0, 1296(%rsp)
	movq	$0, 1424(%rsp)
	leaq	1296(%rsp), %rbx
	movq	%rbx, %rdi
	leaq	472(%rsp), %rsi
	movq	%r13, %rdx
	callq	*%r15
	xorb	$1, 1296(%rsp,%r13)
	xorb	$-128, 1431(%rsp)
	movq	1424(%rsp), %rax
	movaps	1328(%rsp), %xmm0
	movaps	2752(%rsp), %xmm1
	movdqa	2768(%rsp), %xmm2
	xorps	1296(%rsp), %xmm1
	pxor	1312(%rsp), %xmm2
	movaps	%xmm1, 2752(%rsp)
	movdqa	%xmm2, 2768(%rsp)
	xorps	2784(%rsp), %xmm0
	movaps	1344(%rsp), %xmm1
	movaps	%xmm0, 2784(%rsp)
	xorps	2800(%rsp), %xmm1
	movaps	1360(%rsp), %xmm0
	movaps	%xmm1, 2800(%rsp)
	xorps	2816(%rsp), %xmm0
	movaps	1376(%rsp), %xmm1
	movaps	%xmm0, 2816(%rsp)
	xorps	2832(%rsp), %xmm1
	movaps	1392(%rsp), %xmm0
	movaps	%xmm1, 2832(%rsp)
	xorps	2848(%rsp), %xmm0
	movdqa	1408(%rsp), %xmm1
	movaps	%xmm0, 2848(%rsp)
	pxor	2864(%rsp), %xmm1
	movdqa	%xmm1, 2864(%rsp)
	xorq	%rax, 2880(%rsp)
	movq	%r14, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movdqa	2752(%rsp), %xmm0
	movdqa	%xmm0, 1296(%rsp)
	movdqa	%xmm0, 9024(%rsp)
	movq	8(%rsp), %rcx
	cmpq	$10, %rcx
	movq	memset@GOTPCREL(%rip), %r8
	movq	%r14, %r13
	movl	24(%rsp), %ebp
	jne	.LBB3_12
	movdqa	9024(%rsp), %xmm0
	movq	(%rsp), %rdx
	movq	%rdx, %rax
	shlq	$4, %rax
	movdqu	%xmm0, 12100(%rsp,%rax)
	incq	%rdx
	cmpq	$24, %rdx
	movq	%rbx, %rax
	movq	16(%rsp), %rcx
	leaq	80(%rsp), %r14
	movq	%r12, %rbx
	movq	%rax, %r12
	jne	.LBB3_11
	movq	$0, 1296(%rsp)
	movq	%rcx, 1304(%rsp)
	movl	$67108864, 1312(%rsp)
	movl	%ebp, 1316(%rsp)
	movq	$0, 1320(%rsp)
	leaq	2752(%rsp), %r14
	xorl	%ebp, %ebp
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	movq	%r8, %r13
	callq	*memset@GOTPCREL(%rip)
	leaq	80(%rsp), %rsi
	movl	$16, %edx
	movq	%r14, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1296(%rsp), %r12
	movl	$32, %edx
	movq	%r14, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	272(%rsp), %rbx
	movl	$344, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	leaq	12100(%rsp), %rsi
	movl	$384, %edx
	movq	%rbx, %rdi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	2752(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movdqu	2752(%rsp), %xmm0
	movdqa	%xmm0, 192(%rsp)
	movl	$4656, %eax
	movq	%rax, 128(%rsp)
	leaq	.Lanon.bee145f0cb2eac5728ff95be1b200579.2(%rip), %rsi
	xorl	%edi, %edi
	leaq	17140(%rsp), %rdx
.LBB3_30:
	movq	%rdi, 136(%rsp)
	cmpq	$1, %rdi
	setne	%al
	shlb	$3, %al
	addb	$8, %al
	testq	%rdi, %rdi
	movzbl	%al, %ecx
	cmovel	%ebp, %ecx
	movq	216(%rsp), %r8
	shrq	%cl, %r8
	movq	(%rsi,%rdi,8), %rcx
	movq	%r8, %r9
	shrq	%cl, %r9
	movq	$-1, %rax
	movq	%rcx, 72(%rsp)
	shlq	%cl, %rax
	notl	%eax
	andl	%eax, %r8d
	movq	%rdx, 24(%rsp)
	movl	1024(%rdx), %ebp
	movl	%edi, %eax
	bswapl	%eax
	bswapq	%r9
	movq	%r8, 208(%rsp)
	movl	%r8d, %ecx
	bswapl	%ecx
	movl	%eax, (%rsp)
	movl	%eax, 1296(%rsp)
	movl	$0, 1300(%rsp)
	movq	%r9, 8(%rsp)
	movq	%r9, 1304(%rsp)
	movl	$117440512, 1312(%rsp)
	movl	%ecx, 16(%rsp)
	movl	%ecx, 1316(%rsp)
	movq	$0, 1320(%rsp)
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*%r13
	movl	$16, %edx
	movq	%r14, %rdi
	leaq	80(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%r14, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	*%r15
	movl	$16, %edx
	movq	%rbx, %rdi
	leaq	192(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	*%r15
	bswapl	%ebp
	movl	%ebp, 1296(%rsp)
	movl	$4, %edx
	movq	%r14, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	272(%rsp), %rdx
	movq	280(%rsp), %rcx
	bswapq	%rdx
	bswapq	%rcx
	movq	%rcx, %rax
	shrdq	$18, %rdx, %rax
	movq	%rcx, %rsi
	shrdq	$16, %rdx, %rsi
	movq	%rcx, %rdi
	shrdq	$26, %rdx, %rdi
	movq	%rcx, %r8
	shrdq	$24, %rdx, %r8
	movq	%rcx, %r9
	shrdq	$30, %rdx, %r9
	movq	%rcx, %r10
	shrdq	$28, %rdx, %r10
	movq	%r10, %xmm0
	movq	%r9, %xmm2
	punpcklbw	%xmm0, %xmm2
	movdqa	.LCPI3_0(%rip), %xmm12
	pand	%xmm12, %xmm2
	movq	%r8, %xmm0
	movq	%rdi, %xmm3
	punpcklbw	%xmm0, %xmm3
	pslld	$16, %xmm3
	movdqa	%xmm12, %xmm1
	pandn	%xmm3, %xmm1
	por	%xmm2, %xmm1
	movq	%rsi, %xmm0
	movq	%rax, %xmm2
	punpcklbw	%xmm0, %xmm2
	psllq	$48, %xmm2
	movdqa	.LCPI3_1(%rip), %xmm0
	movdqa	%xmm0, %xmm3
	movdqa	%xmm0, %xmm5
	pandn	%xmm2, %xmm3
	movq	%rcx, %xmm0
	movdqa	%xmm0, %xmm2
	psrlq	$20, %xmm2
	movdqa	%xmm0, %xmm4
	psrlq	$22, %xmm4
	punpcklbw	%xmm2, %xmm4
	pshufd	$80, %xmm4, %xmm2
	pand	%xmm5, %xmm2
	movdqa	%xmm5, %xmm11
	por	%xmm3, %xmm2
	pshufd	$85, %xmm2, %xmm2
	punpckldq	%xmm2, %xmm1
	movd	%ecx, %xmm3
	movdqa	%xmm3, %xmm2
	psrld	$4, %xmm2
	movdqa	%xmm3, %xmm4
	psrld	$6, %xmm4
	punpcklbw	%xmm2, %xmm4
	pshufd	$0, %xmm4, %xmm4
	movdqa	.LCPI3_2(%rip), %xmm8
	pand	%xmm8, %xmm4
	movdqa	%xmm3, %xmm2
	psrld	$2, %xmm2
	punpcklbw	%xmm0, %xmm2
	pslldq	$14, %xmm2
	por	%xmm4, %xmm2
	movdqa	%xmm0, %xmm4
	psrlq	$12, %xmm4
	movdqa	%xmm0, %xmm5
	psrlq	$14, %xmm5
	punpcklbw	%xmm4, %xmm5
	pshufd	$68, %xmm5, %xmm4
	movdqa	.LCPI3_3(%rip), %xmm15
	pand	%xmm15, %xmm4
	psrlq	$10, %xmm0
	movq	%rcx, %rbp
	shrdq	$42, %rdx, %rbp
	psrld	$8, %xmm3
	movq	%rcx, %rsi
	shrdq	$46, %rdx, %rsi
	punpcklbw	%xmm3, %xmm0
	movq	%rcx, %rdi
	shrdq	$44, %rdx, %rdi
	pslldq	$10, %xmm0
	movq	%rcx, %r9
	shrdq	$54, %rdx, %r9
	movdqa	%xmm15, %xmm3
	movq	%rcx, %r11
	shrdq	$52, %rdx, %r11
	pandn	%xmm0, %xmm3
	movq	%rcx, %r15
	shrdq	$50, %rdx, %r15
	por	%xmm4, %xmm3
	movq	%rcx, %r12
	shrdq	$48, %rdx, %r12
	pshufd	$170, %xmm3, %xmm0
	movq	%rcx, %rax
	shrdq	$58, %rdx, %rax
	punpckhdq	%xmm2, %xmm0
	movq	%rcx, %r14
	shrdq	$56, %rdx, %r14
	movsd	%xmm1, %xmm0
	movapd	%xmm0, 32(%rsp)
	movq	%rcx, %r13
	shrdq	$62, %rdx, %r13
	movq	%rcx, %rbx
	shrdq	$60, %rdx, %rbx
	movq	%rcx, %r8
	shrq	$40, %r8
	movq	%rcx, %r10
	shrq	$34, %r10
	movq	%rbx, %xmm0
	movq	%rcx, %rbx
	shrq	$32, %rbx
	movq	%r13, %xmm1
	movq	%rcx, %r13
	shrq	$38, %r13
	shrq	$36, %rcx
	punpcklbw	%xmm0, %xmm1
	pand	%xmm12, %xmm1
	movq	%r14, %xmm0
	movq	%rax, %xmm3
	punpcklbw	%xmm0, %xmm3
	pslld	$16, %xmm3
	movdqa	%xmm12, %xmm2
	pandn	%xmm3, %xmm2
	por	%xmm1, %xmm2
	movq	%r12, %xmm0
	movq	%r15, %xmm1
	punpcklbw	%xmm0, %xmm1
	psllq	$48, %xmm1
	pandn	%xmm1, %xmm11
	movq	%r11, %xmm14
	movq	%r9, %xmm13
	movd	%ecx, %xmm6
	movd	%r13d, %xmm1
	movd	%ebx, %xmm10
	movd	%r10d, %xmm4
	movq	%rdi, %xmm0
	movdqa	%xmm0, 112(%rsp)
	movq	%rsi, %xmm9
	movq	%rbp, %xmm7
	movd	%r8d, %xmm0
	movdqa	%xmm0, 176(%rsp)
	movq	%rdx, %xmm3
	movd	%edx, %xmm5
	movq	%rdx, %rbp
	movq	%rdx, 48(%rsp)
	movq	%rdx, %rsi
	movq	%rdx, %rdi
	movq	%rdx, %r8
	movq	%rdx, %r9
	movq	%rdx, %r10
	movq	%rdx, %r11
	movq	%rdx, %rbx
	movq	%rdx, %r15
	movq	%rdx, %r12
	movq	%rdx, %r13
	movq	%rdx, %r14
	movq	%rdx, %rcx
	movq	%rdx, %rax
	shrq	$60, %rdx
	movd	%edx, %xmm0
	movdqa	%xmm0, 160(%rsp)
	punpcklbw	%xmm14, %xmm13
	shrq	$62, %rax
	movd	%eax, %xmm14
	pshufd	$80, %xmm13, %xmm0
	pand	.LCPI3_1(%rip), %xmm0
	por	%xmm11, %xmm0
	shrq	$56, %rcx
	movd	%ecx, %xmm11
	movdqa	%xmm11, 144(%rsp)
	pshufd	$85, %xmm0, %xmm0
	punpckldq	%xmm0, %xmm2
	shrq	$58, %r14
	movd	%r14d, %xmm13
	punpcklbw	%xmm6, %xmm1
	shrq	$48, %r13
	movd	%r13d, %xmm0
	movdqa	%xmm0, 256(%rsp)
	punpcklbw	%xmm10, %xmm4
	shrq	$50, %r12
	movd	%r12d, %xmm6
	pshufd	$0, %xmm1, %xmm0
	pand	%xmm8, %xmm0
	pslldq	$14, %xmm4
	por	%xmm0, %xmm4
	shrq	$52, %r15
	movd	%r15d, %xmm0
	movdqa	%xmm0, 240(%rsp)
	punpcklbw	112(%rsp), %xmm9
	shrq	$54, %rbx
	movd	%ebx, %xmm11
	pshufd	$68, %xmm9, %xmm0
	movdqa	%xmm15, %xmm1
	pand	%xmm15, %xmm0
	punpcklbw	176(%rsp), %xmm7
	pslldq	$10, %xmm7
	pandn	%xmm7, %xmm1
	por	%xmm0, %xmm1
	pshufd	$170, %xmm1, %xmm10
	punpckhdq	%xmm4, %xmm10
	movsd	%xmm2, %xmm10
	movdqa	%xmm3, %xmm0
	psrlq	$28, %xmm0
	movdqa	%xmm3, %xmm2
	psrlq	$30, %xmm2
	punpcklbw	%xmm0, %xmm2
	pand	%xmm12, %xmm2
	movdqa	%xmm3, %xmm0
	psrlq	$24, %xmm0
	movdqa	%xmm3, %xmm7
	psrlq	$26, %xmm7
	punpcklbw	%xmm0, %xmm7
	pslld	$16, %xmm7
	movdqa	%xmm12, %xmm4
	pandn	%xmm7, %xmm4
	por	%xmm2, %xmm4
	movdqa	%xmm3, %xmm0
	psrlq	$16, %xmm0
	movdqa	%xmm3, %xmm2
	psrlq	$18, %xmm2
	punpcklbw	%xmm0, %xmm2
	psllq	$48, %xmm2
	movdqa	.LCPI3_1(%rip), %xmm1
	movdqa	%xmm1, %xmm0
	pandn	%xmm2, %xmm0
	movdqa	%xmm3, %xmm2
	psrlq	$20, %xmm2
	movdqa	%xmm3, %xmm7
	psrlq	$22, %xmm7
	punpcklbw	%xmm2, %xmm7
	pshufd	$80, %xmm7, %xmm2
	pand	%xmm1, %xmm2
	por	%xmm0, %xmm2
	pshufd	$85, %xmm2, %xmm0
	punpckldq	%xmm0, %xmm4
	movdqa	%xmm5, %xmm0
	psrld	$4, %xmm0
	movdqa	%xmm5, %xmm2
	psrld	$6, %xmm2
	punpcklbw	%xmm0, %xmm2
	pshufd	$0, %xmm2, %xmm0
	pand	%xmm8, %xmm0
	movdqa	%xmm5, %xmm8
	psrld	$2, %xmm8
	punpcklbw	%xmm3, %xmm8
	pslldq	$14, %xmm8
	por	%xmm0, %xmm8
	movdqa	%xmm3, %xmm0
	psrlq	$12, %xmm0
	movdqa	%xmm3, %xmm2
	psrlq	$14, %xmm2
	punpcklbw	%xmm0, %xmm2
	shrq	$36, %r11
	movd	%r11d, %xmm15
	psrlq	$10, %xmm3
	psrld	$8, %xmm5
	punpcklbw	%xmm5, %xmm3
	pslldq	$10, %xmm3
	movdqa	.LCPI3_3(%rip), %xmm1
	movdqa	%xmm1, %xmm5
	pandn	%xmm3, %xmm5
	shrq	$38, %r10
	movd	%r10d, %xmm3
	pshufd	$68, %xmm2, %xmm0
	pand	%xmm1, %xmm0
	por	%xmm0, %xmm5
	shrq	$32, %r9
	movd	%r9d, %xmm0
	pshufd	$170, %xmm5, %xmm7
	punpckhdq	%xmm8, %xmm7
	shrq	$34, %r8
	movd	%r8d, %xmm5
	movsd	%xmm4, %xmm7
	shrq	$40, %rdi
	movd	%edi, %xmm2
	shrq	$42, %rsi
	punpcklbw	160(%rsp), %xmm14
	movd	%esi, %xmm9
	movapd	.LCPI3_4(%rip), %xmm1
	movapd	32(%rsp), %xmm8
	andpd	%xmm1, %xmm8
	andpd	%xmm1, %xmm10
	andpd	%xmm1, %xmm7
	shrq	$46, %rbp
	movq	48(%rsp), %rax
	shrq	$44, %rax
	pand	%xmm12, %xmm14
	punpcklbw	144(%rsp), %xmm13
	pslld	$16, %xmm13
	movdqa	%xmm12, %xmm4
	pandn	%xmm13, %xmm4
	por	%xmm14, %xmm4
	punpcklbw	256(%rsp), %xmm6
	psllq	$48, %xmm6
	movdqa	.LCPI3_1(%rip), %xmm13
	movdqa	%xmm13, %xmm12
	pandn	%xmm6, %xmm12
	punpcklbw	240(%rsp), %xmm11
	pshufd	$80, %xmm11, %xmm6
	pand	%xmm13, %xmm6
	por	%xmm12, %xmm6
	pshufd	$85, %xmm6, %xmm6
	punpckldq	%xmm6, %xmm4
	punpcklbw	%xmm15, %xmm3
	pshufd	$0, %xmm3, %xmm3
	pand	.LCPI3_2(%rip), %xmm3
	punpcklbw	%xmm0, %xmm5
	pslldq	$14, %xmm5
	por	%xmm3, %xmm5
	punpcklbw	%xmm2, %xmm9
	pslldq	$10, %xmm9
	movdqa	.LCPI3_3(%rip), %xmm2
	movdqa	%xmm2, %xmm0
	pandn	%xmm9, %xmm0
	movd	%eax, %xmm3
	movd	%ebp, %xmm6
	punpcklbw	%xmm3, %xmm6
	pshufd	$68, %xmm6, %xmm3
	pand	%xmm2, %xmm3
	por	%xmm0, %xmm3
	pshufd	$170, %xmm3, %xmm3
	punpckhdq	%xmm5, %xmm3
	movsd	%xmm4, %xmm3
	andpd	%xmm1, %xmm3
	pxor	%xmm0, %xmm0
	movss	%xmm3, %xmm0
	pxor	%xmm2, %xmm2
	psadbw	%xmm2, %xmm0
	movd	%xmm0, %eax
	movaps	%xmm3, %xmm14
	psrldq	$6, %xmm14
	movapd	%xmm7, %xmm11
	pslldq	$10, %xmm11
	por	%xmm14, %xmm11
	movapd	%xmm7, 144(%rsp)
	psrldq	$6, %xmm7
	movapd	%xmm10, %xmm13
	pslldq	$10, %xmm13
	por	%xmm7, %xmm13
	movapd	%xmm10, 160(%rsp)
	psrldq	$6, %xmm10
	movapd	%xmm8, %xmm1
	movapd	%xmm8, 32(%rsp)
	movapd	%xmm8, %xmm4
	pslldq	$10, %xmm4
	por	%xmm10, %xmm4
	punpckhbw	%xmm2, %xmm13
	movdqa	%xmm13, %xmm12
	punpckhwd	%xmm2, %xmm12
	punpcklwd	%xmm2, %xmm13
	movdqa	%xmm13, 48(%rsp)
	punpckhdq	%xmm2, %xmm13
	punpckhbw	%xmm2, %xmm11
	movdqa	%xmm11, %xmm0
	punpcklwd	%xmm2, %xmm0
	movdqa	%xmm0, 112(%rsp)
	punpckhdq	%xmm2, %xmm0
	punpckhwd	%xmm2, %xmm11
	punpckhbw	%xmm2, %xmm4
	movdqa	%xmm4, %xmm15
	punpcklwd	%xmm2, %xmm15
	movdqa	%xmm15, 176(%rsp)
	punpckhdq	%xmm2, %xmm15
	paddq	%xmm0, %xmm15
	movdqa	%xmm11, %xmm0
	punpckhdq	%xmm2, %xmm0
	paddq	%xmm13, %xmm15
	punpckhwd	%xmm2, %xmm4
	movdqa	%xmm4, %xmm13
	punpckhdq	%xmm2, %xmm13
	paddq	%xmm0, %xmm13
	movdqa	%xmm12, %xmm0
	punpckldq	%xmm2, %xmm0
	punpckhdq	%xmm2, %xmm12
	punpckldq	%xmm2, %xmm11
	punpcklbw	%xmm2, %xmm14
	paddq	%xmm12, %xmm13
	movdqa	%xmm14, %xmm8
	punpcklwd	%xmm2, %xmm14
	punpckldq	%xmm2, %xmm4
	paddq	%xmm11, %xmm4
	movdqa	%xmm14, %xmm5
	punpckhdq	%xmm2, %xmm14
	paddq	%xmm0, %xmm4
	movapd	%xmm1, %xmm11
	punpckhbw	%xmm2, %xmm11
	movdqa	%xmm11, %xmm6
	punpcklwd	%xmm2, %xmm6
	movdqa	%xmm6, %xmm12
	punpckldq	%xmm2, %xmm12
	paddq	%xmm14, %xmm12
	punpcklbw	%xmm2, %xmm10
	movdqa	%xmm10, %xmm1
	punpcklwd	%xmm2, %xmm10
	movdqa	%xmm10, %xmm14
	punpckhdq	%xmm2, %xmm10
	paddq	%xmm10, %xmm12
	punpcklbw	%xmm2, %xmm7
	movdqa	%xmm7, %xmm0
	punpcklwd	%xmm2, %xmm7
	movdqa	%xmm7, %xmm10
	punpckhdq	%xmm2, %xmm7
	paddq	%xmm7, %xmm12
	paddq	%xmm15, %xmm12
	punpckhwd	%xmm2, %xmm8
	movdqa	%xmm8, %xmm15
	punpckhdq	%xmm2, %xmm8
	punpckhwd	%xmm2, %xmm11
	movdqa	%xmm11, %xmm7
	punpckldq	%xmm2, %xmm7
	paddq	%xmm8, %xmm7
	punpckhwd	%xmm2, %xmm1
	movdqa	%xmm1, %xmm9
	punpckhdq	%xmm2, %xmm1
	paddq	%xmm1, %xmm7
	punpckhwd	%xmm2, %xmm0
	movdqa	%xmm0, %xmm1
	punpckhdq	%xmm2, %xmm0
	paddq	%xmm0, %xmm7
	paddq	%xmm13, %xmm7
	paddq	%xmm12, %xmm7
	movdqa	32(%rsp), %xmm12
	punpckldq	%xmm2, %xmm5
	movdqa	%xmm12, %xmm8
	punpcklbw	%xmm2, %xmm8
	punpckhwd	%xmm2, %xmm8
	punpckhdq	%xmm2, %xmm8
	paddq	%xmm5, %xmm8
	punpckldq	%xmm2, %xmm14
	paddq	%xmm14, %xmm8
	punpckldq	%xmm2, %xmm10
	paddq	%xmm10, %xmm8
	punpckldq	%xmm2, %xmm15
	punpckhdq	%xmm2, %xmm6
	paddq	%xmm15, %xmm6
	punpckldq	%xmm2, %xmm9
	paddq	%xmm9, %xmm6
	punpckldq	%xmm2, %xmm1
	paddq	%xmm1, %xmm6
	paddq	%xmm4, %xmm6
	movdqa	112(%rsp), %xmm0
	punpckldq	%xmm2, %xmm0
	punpckhdq	%xmm2, %xmm11
	paddq	%xmm0, %xmm11
	movdqa	176(%rsp), %xmm0
	punpckldq	%xmm2, %xmm0
	paddq	%xmm0, %xmm11
	movdqa	48(%rsp), %xmm0
	punpckldq	%xmm2, %xmm0
	paddq	%xmm0, %xmm11
	paddq	%xmm8, %xmm11
	paddq	%xmm6, %xmm11
	paddq	%xmm7, %xmm11
	pshufd	$238, %xmm11, %xmm0
	paddq	%xmm11, %xmm0
	movaps	%xmm3, 224(%rsp)
	addb	228(%rsp), %al
	addb	229(%rsp), %al
	movq	%xmm0, %rcx
	movzbl	%al, %eax
	addq	%rax, %rcx
	cmpq	$128, %rcx
	jne	.LBB3_74
	addq	$1028, 128(%rsp)
	movq	136(%rsp), %rax
	incq	%rax
	movq	%rax, 112(%rsp)
	movaps	%xmm3, 6976(%rsp)
	movaps	144(%rsp), %xmm0
	movaps	%xmm0, 6992(%rsp)
	movaps	160(%rsp), %xmm0
	movaps	%xmm0, 7008(%rsp)
	movdqa	%xmm12, 7024(%rsp)
	xorl	%eax, %eax
	movq	memcpy@GOTPCREL(%rip), %r15
	movq	24(%rsp), %rcx
	leaq	1296(%rsp), %r12
	leaq	2752(%rsp), %rbx
	jmp	.LBB3_32
.LBB3_50:
	movdqa	2320(%rsp), %xmm0
	movq	48(%rsp), %rax
	movdqu	%xmm0, 20224(%rsp,%rax)
	movq	32(%rsp), %rax
	incq	%rax
	cmpq	$64, %rax
	movq	24(%rsp), %rcx
	je	.LBB3_51
.LBB3_32:
	movzbl	6976(%rsp,%rax), %r13d
	movq	%rax, 32(%rsp)
	shlq	$4, %rax
	movq	%rax, 48(%rsp)
	movdqu	(%rcx,%rax), %xmm0
	movdqa	%xmm0, 2320(%rsp)
	cmpq	$2, %r13
	ja	.LBB3_50
	movq	32(%rsp), %rax
	movl	%eax, %r14d
	shll	$24, %r14d
	.p2align	4
.LBB3_34:
	movaps	2320(%rsp), %xmm0
	movaps	%xmm0, 9024(%rsp)
	movq	%r13, 9040(%rsp)
	movl	(%rsp), %eax
	movl	%eax, 8000(%rsp)
	movl	$0, 8004(%rsp)
	movq	8(%rsp), %rax
	movq	%rax, 8008(%rsp)
	movl	$0, 8016(%rsp)
	movl	16(%rsp), %eax
	movl	%eax, 8020(%rsp)
	movl	%r14d, 8024(%rsp)
	movl	%r13d, %eax
	bswapl	%eax
	movl	%eax, 8028(%rsp)
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movdqa	80(%rsp), %xmm0
	leaq	2952(%rsp), %rax
	movdqu	%xmm0, (%rax)
	movq	3088(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 3088(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_36
	movq	3080(%rsp), %rax
	movups	2952(%rsp), %xmm0
	movdqu	2968(%rsp), %xmm1
	movdqu	2984(%rsp), %xmm2
	xorps	2752(%rsp), %xmm0
	movups	3000(%rsp), %xmm3
	movaps	%xmm0, 2752(%rsp)
	pxor	2768(%rsp), %xmm1
	movdqa	%xmm1, 2768(%rsp)
	pxor	2784(%rsp), %xmm2
	movdqa	%xmm2, 2784(%rsp)
	xorps	2800(%rsp), %xmm3
	movaps	%xmm3, 2800(%rsp)
	movups	3016(%rsp), %xmm0
	xorps	2816(%rsp), %xmm0
	movaps	%xmm0, 2816(%rsp)
	movups	3032(%rsp), %xmm0
	xorps	2832(%rsp), %xmm0
	movaps	%xmm0, 2832(%rsp)
	movups	3048(%rsp), %xmm0
	xorps	2848(%rsp), %xmm0
	movaps	%xmm0, 2848(%rsp)
	movdqu	3064(%rsp), %xmm0
	pxor	2864(%rsp), %xmm0
	movdqa	%xmm0, 2864(%rsp)
	xorq	%rax, 2880(%rsp)
	movq	%rbx, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3088(%rsp)
	xorl	%edi, %edi
.LBB3_36:
	incq	%r13
	movl	$32, %r12d
	leaq	8000(%rsp), %rbx
	jmp	.LBB3_37
	.p2align	4
.LBB3_41:
	subq	%r15, %r12
	addq	%r15, %rbx
	testq	%r12, %r12
	je	.LBB3_42
.LBB3_37:
	movl	$136, %r15d
	subq	%rdi, %r15
	cmpq	%r15, %r12
	cmovbq	%r12, %r15
	leaq	(%r15,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_76
	cmpq	$137, %rsi
	jae	.LBB3_76
	leaq	2952(%rsp), %rax
	addq	%rax, %rdi
	movq	%rbx, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	3088(%rsp), %rdi
	addq	%r15, %rdi
	movq	%rdi, 3088(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_41
	movq	3080(%rsp), %rax
	movups	2952(%rsp), %xmm0
	movdqu	2968(%rsp), %xmm1
	movdqu	2984(%rsp), %xmm2
	xorps	2752(%rsp), %xmm0
	movups	3000(%rsp), %xmm3
	movaps	%xmm0, 2752(%rsp)
	pxor	2768(%rsp), %xmm1
	movdqa	%xmm1, 2768(%rsp)
	pxor	2784(%rsp), %xmm2
	movdqa	%xmm2, 2784(%rsp)
	xorps	2800(%rsp), %xmm3
	movaps	%xmm3, 2800(%rsp)
	movups	3016(%rsp), %xmm0
	xorps	2816(%rsp), %xmm0
	movaps	%xmm0, 2816(%rsp)
	movups	3032(%rsp), %xmm0
	xorps	2832(%rsp), %xmm0
	movaps	%xmm0, 2832(%rsp)
	movups	3048(%rsp), %xmm0
	xorps	2848(%rsp), %xmm0
	movaps	%xmm0, 2848(%rsp)
	movdqu	3064(%rsp), %xmm0
	pxor	2864(%rsp), %xmm0
	movdqa	%xmm0, 2864(%rsp)
	xorq	%rax, 2880(%rsp)
	leaq	2752(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3088(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_41
	.p2align	4
.LBB3_42:
	movl	$344, %edx
	leaq	272(%rsp), %rdi
	leaq	2752(%rsp), %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$16, %r12d
	movq	608(%rsp), %rdi
	leaq	9024(%rsp), %rbx
	jmp	.LBB3_43
	.p2align	4
.LBB3_47:
	subq	%r15, %r12
	addq	%r15, %rbx
	testq	%r12, %r12
	je	.LBB3_48
.LBB3_43:
	movl	$136, %r15d
	subq	%rdi, %r15
	cmpq	%r15, %r12
	cmovbq	%r12, %r15
	leaq	(%r15,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_76
	cmpq	$137, %rsi
	jae	.LBB3_76
	leaq	472(%rsp), %rax
	addq	%rax, %rdi
	movq	%rbx, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	608(%rsp), %rdi
	addq	%r15, %rdi
	movq	%rdi, 608(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_47
	movq	600(%rsp), %rax
	movups	472(%rsp), %xmm0
	movdqu	488(%rsp), %xmm1
	movdqu	504(%rsp), %xmm2
	xorps	272(%rsp), %xmm0
	movups	520(%rsp), %xmm3
	movaps	%xmm0, 272(%rsp)
	pxor	288(%rsp), %xmm1
	movdqa	%xmm1, 288(%rsp)
	pxor	304(%rsp), %xmm2
	movdqa	%xmm2, 304(%rsp)
	xorps	320(%rsp), %xmm3
	movaps	%xmm3, 320(%rsp)
	movups	536(%rsp), %xmm0
	xorps	336(%rsp), %xmm0
	movaps	%xmm0, 336(%rsp)
	movups	552(%rsp), %xmm0
	xorps	352(%rsp), %xmm0
	movaps	%xmm0, 352(%rsp)
	movups	568(%rsp), %xmm0
	xorps	368(%rsp), %xmm0
	movaps	%xmm0, 368(%rsp)
	movdqu	584(%rsp), %xmm0
	pxor	384(%rsp), %xmm0
	movdqa	%xmm0, 384(%rsp)
	xorq	%rax, 400(%rsp)
	leaq	272(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 608(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_47
	.p2align	4
.LBB3_48:
	movl	$200, %edx
	movq	%rdi, %rbx
	leaq	2752(%rsp), %rbp
	movq	%rbp, %rdi
	leaq	272(%rsp), %rsi
	movq	memcpy@GOTPCREL(%rip), %r15
	callq	*%r15
	movq	%rbx, %rax
	cmpq	$137, %rbx
	jae	.LBB3_79
	pxor	%xmm0, %xmm0
	movdqa	%xmm0, 1408(%rsp)
	movdqa	%xmm0, 1392(%rsp)
	movdqa	%xmm0, 1376(%rsp)
	movdqa	%xmm0, 1360(%rsp)
	movdqa	%xmm0, 1344(%rsp)
	movdqa	%xmm0, 1328(%rsp)
	movdqa	%xmm0, 1312(%rsp)
	movdqa	%xmm0, 1296(%rsp)
	movq	$0, 1424(%rsp)
	leaq	1296(%rsp), %r12
	movq	%r12, %rdi
	leaq	472(%rsp), %rsi
	movq	%rax, %rbx
	movq	%rax, %rdx
	callq	*%r15
	xorb	$1, 1296(%rsp,%rbx)
	xorb	$-128, 1431(%rsp)
	movq	1424(%rsp), %rax
	movaps	1328(%rsp), %xmm0
	movaps	2752(%rsp), %xmm1
	movdqa	2768(%rsp), %xmm2
	xorps	1296(%rsp), %xmm1
	pxor	1312(%rsp), %xmm2
	movaps	%xmm1, 2752(%rsp)
	movdqa	%xmm2, 2768(%rsp)
	xorps	2784(%rsp), %xmm0
	movaps	1344(%rsp), %xmm1
	movaps	%xmm0, 2784(%rsp)
	xorps	2800(%rsp), %xmm1
	movaps	1360(%rsp), %xmm0
	movaps	%xmm1, 2800(%rsp)
	xorps	2816(%rsp), %xmm0
	movaps	1376(%rsp), %xmm1
	movaps	%xmm0, 2816(%rsp)
	xorps	2832(%rsp), %xmm1
	movaps	1392(%rsp), %xmm0
	movaps	%xmm1, 2832(%rsp)
	xorps	2848(%rsp), %xmm0
	movdqa	1408(%rsp), %xmm1
	movaps	%xmm0, 2848(%rsp)
	pxor	2864(%rsp), %xmm1
	movdqa	%xmm1, 2864(%rsp)
	xorq	%rax, 2880(%rsp)
	movq	%rbp, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movdqa	2752(%rsp), %xmm0
	movdqa	%xmm0, 1296(%rsp)
	movdqa	%xmm0, 2320(%rsp)
	cmpq	$3, %r13
	movq	%rbp, %rbx
	jne	.LBB3_34
	jmp	.LBB3_50
.LBB3_51:
	movl	(%rsp), %eax
	movl	%eax, 1296(%rsp)
	movl	$0, 1300(%rsp)
	movq	8(%rsp), %rax
	movq	%rax, 1304(%rsp)
	movl	$16777216, 1312(%rsp)
	movl	16(%rsp), %eax
	movl	%eax, 1316(%rsp)
	movq	$0, 1320(%rsp)
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	movq	memset@GOTPCREL(%rip), %r13
	movq	%r13, %rbp
	callq	*%r13
	movl	$16, %edx
	movq	%rbx, %rdi
	leaq	80(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$32, %edx
	movq	%rbx, %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%rbx, %rsi
	leaq	272(%rsp), %rbx
	movq	%rbx, %rdi
	callq	*%r15
	movl	$1024, %edx
	movq	%rbx, %rdi
	leaq	20224(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	10048(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	xorl	%eax, %eax
	movq	136(%rsp), %r8
	cmpq	$1, %r8
	setne	%al
	testq	%r8, %r8
	movups	10048(%rsp), %xmm0
	movaps	%xmm0, 2736(%rsp)
	movaps	%xmm0, 2320(%rsp)
	leaq	8(,%rax,8), %rcx
	cmoveq	%r8, %rcx
	movq	72(%rsp), %rax
	leaq	(%rcx,%rax), %rsi
	movq	%rcx, %rdi
	cmpq	%rcx, %rsi
	jb	.LBB3_80
	cmpq	$27, %rsi
	jae	.LBB3_80
	cmpq	$0, 72(%rsp)
	leaq	2752(%rsp), %r14
	je	.LBB3_81
	shlq	$4, %rdi
	leaq	16708(%rsp), %rax
	addq	%rax, %rdi
	movq	%rdi, 16(%rsp)
	movaps	2320(%rsp), %xmm0
	movaps	%xmm0, 9024(%rsp)
	shll	$24, %r8d
	xorl	%ecx, %ecx
	movq	%rbp, %r13
.LBB3_55:
	movaps	9024(%rsp), %xmm0
	movq	%rcx, %rax
	movl	$1, %edx
	shlq	%cl, %rdx
	shlq	$4, %rax
	addq	16(%rsp), %rax
	movq	208(%rsp), %rsi
	testl	%esi, %edx
	movq	%rax, %rdi
	leaq	8000(%rsp), %rdx
	cmoveq	%rdx, %rdi
	cmovneq	%rdx, %rax
	movaps	%xmm0, 8000(%rsp)
	movups	(%rdi), %xmm0
	movaps	%xmm0, 10048(%rsp)
	movups	(%rax), %xmm0
	leaq	10064(%rsp), %rax
	movups	%xmm0, (%rax)
	incq	%rcx
	movq	%rsi, %rax
	shrq	%cl, %rax
	movq	%rcx, (%rsp)
	bswapl	%ecx
	bswapl	%eax
	movq	%r8, %rbp
	movl	%r8d, 6976(%rsp)
	movl	$0, 6980(%rsp)
	movq	8(%rsp), %rdx
	movq	%rdx, 6984(%rsp)
	movq	$33554432, 6992(%rsp)
	movl	%ecx, 7000(%rsp)
	movl	%eax, 7004(%rsp)
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*%r13
	movdqa	80(%rsp), %xmm0
	leaq	2952(%rsp), %rax
	movdqu	%xmm0, (%rax)
	movq	3088(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 3088(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_57
	movq	3080(%rsp), %rax
	movups	2952(%rsp), %xmm0
	movdqu	2968(%rsp), %xmm1
	movdqu	2984(%rsp), %xmm2
	xorps	2752(%rsp), %xmm0
	movups	3000(%rsp), %xmm3
	movaps	%xmm0, 2752(%rsp)
	pxor	2768(%rsp), %xmm1
	movdqa	%xmm1, 2768(%rsp)
	pxor	2784(%rsp), %xmm2
	movdqa	%xmm2, 2784(%rsp)
	xorps	2800(%rsp), %xmm3
	movaps	%xmm3, 2800(%rsp)
	movups	3016(%rsp), %xmm0
	xorps	2816(%rsp), %xmm0
	movaps	%xmm0, 2816(%rsp)
	movups	3032(%rsp), %xmm0
	xorps	2832(%rsp), %xmm0
	movaps	%xmm0, 2832(%rsp)
	movups	3048(%rsp), %xmm0
	xorps	2848(%rsp), %xmm0
	movaps	%xmm0, 2848(%rsp)
	movdqu	3064(%rsp), %xmm0
	pxor	2864(%rsp), %xmm0
	movdqa	%xmm0, 2864(%rsp)
	xorq	%rax, 2880(%rsp)
	movq	%r14, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3088(%rsp)
	xorl	%edi, %edi
.LBB3_57:
	movl	$32, %r15d
	leaq	6976(%rsp), %r13
	leaq	272(%rsp), %r14
	jmp	.LBB3_58
.LBB3_62:
	subq	%rbx, %r15
	addq	%rbx, %r13
	testq	%r15, %r15
	je	.LBB3_63
.LBB3_58:
	movl	$136, %ebx
	subq	%rdi, %rbx
	cmpq	%rbx, %r15
	cmovbq	%r15, %rbx
	leaq	(%rbx,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB3_76
	cmpq	$137, %rsi
	jae	.LBB3_76
	leaq	2952(%rsp), %rax
	addq	%rax, %rdi
	movq	%r13, %rsi
	movq	%rbx, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	3088(%rsp), %rdi
	addq	%rbx, %rdi
	movq	%rdi, 3088(%rsp)
	cmpq	$136, %rdi
	jne	.LBB3_62
	movq	3080(%rsp), %rax
	movups	2952(%rsp), %xmm0
	movdqu	2968(%rsp), %xmm1
	movdqu	2984(%rsp), %xmm2
	xorps	2752(%rsp), %xmm0
	movups	3000(%rsp), %xmm3
	movaps	%xmm0, 2752(%rsp)
	pxor	2768(%rsp), %xmm1
	movdqa	%xmm1, 2768(%rsp)
	pxor	2784(%rsp), %xmm2
	movdqa	%xmm2, 2784(%rsp)
	xorps	2800(%rsp), %xmm3
	movaps	%xmm3, 2800(%rsp)
	movups	3016(%rsp), %xmm0
	xorps	2816(%rsp), %xmm0
	movaps	%xmm0, 2816(%rsp)
	movups	3032(%rsp), %xmm0
	xorps	2832(%rsp), %xmm0
	movaps	%xmm0, 2832(%rsp)
	movups	3048(%rsp), %xmm0
	xorps	2848(%rsp), %xmm0
	movaps	%xmm0, 2848(%rsp)
	movdqu	3064(%rsp), %xmm0
	pxor	2864(%rsp), %xmm0
	movdqa	%xmm0, 2864(%rsp)
	xorq	%rax, 2880(%rsp)
	leaq	2752(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 3088(%rsp)
	xorl	%edi, %edi
	jmp	.LBB3_62
.LBB3_63:
	movl	$344, %edx
	movq	%r14, %rdi
	leaq	2752(%rsp), %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$32, %r12d
	movq	608(%rsp), %rbx
	leaq	10048(%rsp), %r13
	jmp	.LBB3_64
.LBB3_68:
	subq	%r15, %r12
	addq	%r15, %r13
	testq	%r12, %r12
	je	.LBB3_69
.LBB3_64:
	movl	$136, %r15d
	subq	%rbx, %r15
	cmpq	%r15, %r12
	cmovbq	%r12, %r15
	leaq	(%r15,%rbx), %rsi
	cmpq	%rbx, %rsi
	jb	.LBB3_82
	cmpq	$137, %rsi
	jae	.LBB3_82
	leaq	472(%rsp), %rax
	addq	%rax, %rbx
	movq	%rbx, %rdi
	movq	%r13, %rsi
	movq	%r15, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	movq	608(%rsp), %rbx
	addq	%r15, %rbx
	movq	%rbx, 608(%rsp)
	cmpq	$136, %rbx
	jne	.LBB3_68
	movq	600(%rsp), %rax
	movups	472(%rsp), %xmm0
	movdqu	488(%rsp), %xmm1
	movdqu	504(%rsp), %xmm2
	xorps	272(%rsp), %xmm0
	movups	520(%rsp), %xmm3
	movaps	%xmm0, 272(%rsp)
	pxor	288(%rsp), %xmm1
	movdqa	%xmm1, 288(%rsp)
	pxor	304(%rsp), %xmm2
	movdqa	%xmm2, 304(%rsp)
	xorps	320(%rsp), %xmm3
	movaps	%xmm3, 320(%rsp)
	movups	536(%rsp), %xmm0
	xorps	336(%rsp), %xmm0
	movaps	%xmm0, 336(%rsp)
	movups	552(%rsp), %xmm0
	xorps	352(%rsp), %xmm0
	movaps	%xmm0, 352(%rsp)
	movups	568(%rsp), %xmm0
	xorps	368(%rsp), %xmm0
	movaps	%xmm0, 368(%rsp)
	movdqu	584(%rsp), %xmm0
	pxor	384(%rsp), %xmm0
	movdqa	%xmm0, 384(%rsp)
	xorq	%rax, 400(%rsp)
	leaq	272(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 608(%rsp)
	xorl	%ebx, %ebx
	jmp	.LBB3_68
.LBB3_69:
	movl	$200, %edx
	leaq	2752(%rsp), %r14
	movq	%r14, %rdi
	leaq	272(%rsp), %rsi
	movq	memcpy@GOTPCREL(%rip), %r15
	callq	*%r15
	cmpq	$137, %rbx
	jae	.LBB3_83
	pxor	%xmm0, %xmm0
	movdqa	%xmm0, 1408(%rsp)
	movdqa	%xmm0, 1392(%rsp)
	movdqa	%xmm0, 1376(%rsp)
	movdqa	%xmm0, 1360(%rsp)
	movdqa	%xmm0, 1344(%rsp)
	movdqa	%xmm0, 1328(%rsp)
	movdqa	%xmm0, 1312(%rsp)
	movdqa	%xmm0, 1296(%rsp)
	movq	$0, 1424(%rsp)
	leaq	1296(%rsp), %r12
	movq	%r12, %rdi
	leaq	472(%rsp), %rsi
	movq	%rbx, %rdx
	callq	*%r15
	xorb	$1, 1296(%rsp,%rbx)
	xorb	$-128, 1431(%rsp)
	movq	1424(%rsp), %rax
	movaps	1328(%rsp), %xmm0
	movaps	2752(%rsp), %xmm1
	movdqa	2768(%rsp), %xmm2
	xorps	1296(%rsp), %xmm1
	pxor	1312(%rsp), %xmm2
	movaps	%xmm1, 2752(%rsp)
	movdqa	%xmm2, 2768(%rsp)
	xorps	2784(%rsp), %xmm0
	movaps	1344(%rsp), %xmm1
	movaps	%xmm0, 2784(%rsp)
	xorps	2800(%rsp), %xmm1
	movaps	1360(%rsp), %xmm0
	movaps	%xmm1, 2800(%rsp)
	xorps	2816(%rsp), %xmm0
	movaps	1376(%rsp), %xmm1
	movaps	%xmm0, 2816(%rsp)
	xorps	2832(%rsp), %xmm1
	movaps	1392(%rsp), %xmm0
	movaps	%xmm1, 2832(%rsp)
	xorps	2848(%rsp), %xmm0
	movdqa	1408(%rsp), %xmm1
	movaps	%xmm0, 2848(%rsp)
	pxor	2864(%rsp), %xmm1
	movdqa	%xmm1, 2864(%rsp)
	xorq	%rax, 2880(%rsp)
	movq	%r14, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movdqa	2752(%rsp), %xmm0
	movdqa	%xmm0, 1296(%rsp)
	movdqa	%xmm0, 9024(%rsp)
	movq	(%rsp), %rcx
	cmpq	72(%rsp), %rcx
	movq	memset@GOTPCREL(%rip), %r13
	movq	%rbp, %r8
	jne	.LBB3_55
	movaps	9024(%rsp), %xmm0
	movaps	%xmm0, 2752(%rsp)
	jmp	.LBB3_72
.LBB3_81:
	movaps	2320(%rsp), %xmm0
	movaps	%xmm0, 2752(%rsp)
	movq	%rbp, %r13
.LBB3_72:
	movdqa	2752(%rsp), %xmm0
	movdqa	%xmm0, 192(%rsp)
	movq	128(%rsp), %rax
	leaq	(%rsp,%rax), %rdx
	addq	$12484, %rdx
	movq	112(%rsp), %rdi
	cmpq	$7740, %rax
	movl	$0, %ebp
	leaq	272(%rsp), %rbx
	leaq	2752(%rsp), %r14
	leaq	.Lanon.bee145f0cb2eac5728ff95be1b200579.2(%rip), %rsi
	jne	.LBB3_30
	movdqa	192(%rsp), %xmm0
	pcmpeqb	96(%rsp), %xmm0
	pmovmskb	%xmm0, %ecx
	xorl	%eax, %eax
	cmpl	$65535, %ecx
	sete	%al
	jmp	.LBB3_75
.LBB3_76:
	movl	$136, %edx
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_77:
	movl	$136, %edx
	movq	%r13, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_78:
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%r13, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_74:
	xorl	%eax, %eax
.LBB3_75:
	addq	$21288, %rsp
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
.LBB3_79:
	.cfi_def_cfa_offset 21344
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%rax, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_82:
	movl	$136, %edx
	movq	%rbx, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB3_83:
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%rbx, %rsi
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
	subq	$3288, %rsp
	.cfi_def_cfa_offset 3344
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rsi, %rbx
	leaq	32(%rsp), %rbp
	movups	16(%rdi), %xmm0
	movaps	%xmm0, 32(%rsp)
	movups	(%rdi), %xmm0
	movaps	%xmm0, 16(%rsp)
	leaq	4(%rdx), %rax
	movq	%rax, 192(%rsp)
	movq	$2400, 200(%rsp)
	movl	(%rdx), %r15d
	leaq	884(%rsp), %r12
	leaq	192(%rsp), %r13
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read
	leaq	2084(%rsp), %rdi
	movq	%r13, %rsi
	callq	_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read
	movl	%r15d, 3284(%rsp)
	leaq	2068(%rsp), %rax
	leaq	1140(%rsp), %r10
	leaq	192(%rsp), %rdi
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
	cmpb	$1, 192(%rsp)
	jne	.LBB4_8
	movups	251(%rsp), %xmm0
	movups	%xmm0, 170(%rsp)
	movups	193(%rsp), %xmm0
	movups	209(%rsp), %xmm1
	movups	225(%rsp), %xmm2
	movups	241(%rsp), %xmm3
	movaps	%xmm3, 160(%rsp)
	movaps	%xmm2, 144(%rsp)
	movaps	%xmm1, 128(%rsp)
	movaps	%xmm0, 112(%rsp)
	xorl	%ebp, %ebp
	leaq	192(%rsp), %rbx
	movq	%r15, %r13
	.p2align	4
.LBB4_2:
	leaq	170(%rsp), %r15
	movups	(%r15), %xmm0
	movaps	%xmm0, 80(%rsp)
	movl	$1, %eax
	movl	%ebp, %ecx
	shlq	%cl, %rax
	testl	%r13d, %eax
	movq	%r12, %rax
	leaq	80(%rsp), %rcx
	cmoveq	%rcx, %rax
	cmoveq	%r12, %rcx
	movups	(%rax), %xmm0
	movaps	%xmm0, 48(%rsp)
	movups	(%rcx), %xmm0
	incq	%rbp
	movq	%r13, %rax
	movl	%ebp, %ecx
	shrq	%cl, %rax
	leaq	64(%rsp), %rcx
	movups	%xmm0, (%rcx)
	movl	%eax, (%rsp)
	movl	%ebp, %eax
	shrl	$16, %eax
	movb	%al, 6(%rsp)
	movw	%bp, 4(%rsp)
	movb	$3, 7(%rsp)
	movq	$0, 8(%rsp)
	movl	$344, %edx
	movq	%rbx, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$16, %edx
	movq	%rbx, %rdi
	leaq	32(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$16, %edx
	movq	%rbx, %rdi
	movq	%rsp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	leaq	536(%rsp), %r14
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$32, %edx
	movq	%r14, %rdi
	leaq	48(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%rbx, %rdi
	movq	%r14, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movups	192(%rsp), %xmm0
	movups	%xmm0, (%r15)
	addq	$16, %r12
	cmpq	$16, %rbp
	jne	.LBB4_2
	shrl	$16, %r13d
	leaq	3268(%rsp), %rax
	leaq	2340(%rsp), %r10
	leaq	192(%rsp), %rdi
	movl	$1, %r12d
	movl	$1, %edx
	movl	$16, %r9d
	leaq	32(%rsp), %rsi
	leaq	170(%rsp), %r8
	movl	%r13d, %ecx
	pushq	%r10
	.cfi_adjust_cfa_offset 8
	pushq	%rax
	.cfi_adjust_cfa_offset 8
	callq	_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf
	addq	$16, %rsp
	.cfi_adjust_cfa_offset -16
	cmpb	$1, 192(%rsp)
	jne	.LBB4_8
	movq	251(%rsp), %rcx
	movq	259(%rsp), %rdx
	movl	%r13d, %ebx
	leaq	192(%rsp), %r15
	leaq	536(%rsp), %rbp
	leaq	80(%rsp), %r13
	leaq	2084(%rsp), %r14
	.p2align	4
.LBB4_5:
	movq	%rcx, 80(%rsp)
	movq	%rdx, 88(%rsp)
	leal	-1(%r12), %ecx
	movl	$1, %eax
	shlq	%cl, %rax
	testl	%ebx, %eax
	movq	%r14, %rax
	cmoveq	%r13, %rax
	movq	%r13, %rcx
	cmoveq	%r14, %rcx
	movups	(%rax), %xmm0
	movaps	%xmm0, 48(%rsp)
	movups	(%rcx), %xmm0
	leaq	64(%rsp), %rax
	movups	%xmm0, (%rax)
	movq	%rbx, %rax
	movl	%r12d, %ecx
	shrq	%cl, %rax
	movl	%r12d, %ecx
	orl	$8388608, %ecx
	movl	%eax, (%rsp)
	shrl	$16, %ecx
	movb	%cl, 6(%rsp)
	movw	%r12w, 4(%rsp)
	movb	$3, 7(%rsp)
	movq	$0, 8(%rsp)
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$16, %edx
	movq	%r15, %rdi
	leaq	32(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$16, %edx
	movq	%r15, %rdi
	movq	%rsp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movl	$344, %edx
	movq	%rbp, %rdi
	movq	%r15, %rsi
	callq	*memcpy@GOTPCREL(%rip)
	movl	$32, %edx
	movq	%rbp, %rdi
	leaq	48(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	movq	%r15, %rdi
	movq	%rbp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	192(%rsp), %rcx
	movq	200(%rsp), %rdx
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
	subq	$112, %rsp
	.cfi_def_cfa_offset 168
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	(%rdi), %r13
	movq	8(%rdi), %r10
	movq	40(%rdi), %rdx
	movq	120(%rdi), %rax
	movq	160(%rdi), %rcx
	movq	%rdx, -48(%rsp)
	xorq	%r13, %rdx
	movq	%rax, -56(%rsp)
	movq	%rcx, -40(%rsp)
	xorq	%rcx, %rax
	xorq	%rdx, %rax
	movq	48(%rdi), %rdx
	movq	88(%rdi), %r14
	movq	168(%rdi), %rcx
	movq	%rdx, -112(%rsp)
	xorq	%r10, %rdx
	movq	%r14, -72(%rsp)
	movq	%rcx, -24(%rsp)
	xorq	%rcx, %r14
	xorq	%rdx, %r14
	movq	16(%rdi), %rcx
	movq	56(%rdi), %rdx
	movq	96(%rdi), %rbx
	movq	%rdx, -96(%rsp)
	movq	%rcx, -64(%rsp)
	xorq	%rcx, %rdx
	movq	136(%rdi), %r15
	movq	%r15, -120(%rsp)
	xorq	%rbx, %r15
	xorq	%rdx, %r15
	movq	24(%rdi), %r8
	movq	64(%rdi), %rdx
	movq	%rdx, 40(%rsp)
	xorq	%r8, %rdx
	movq	104(%rdi), %rcx
	movq	184(%rdi), %rbp
	movq	%rbp, -32(%rsp)
	movq	%rcx, -88(%rsp)
	xorq	%rcx, %rbp
	xorq	%rdx, %rbp
	movq	32(%rdi), %rcx
	movq	72(%rdi), %rdx
	movq	%rdx, -104(%rsp)
	movq	%rcx, 32(%rsp)
	xorq	%rcx, %rdx
	movq	112(%rdi), %rcx
	movq	152(%rdi), %rsi
	movq	%rcx, -16(%rsp)
	movq	%rsi, -128(%rsp)
	xorq	%rsi, %rcx
	xorq	%rdx, %rcx
	movq	80(%rdi), %rdx
	movq	%rdx, -80(%rsp)
	xorq	%rdx, %rax
	movq	128(%rdi), %rsi
	movq	%rsi, %rdx
	xorq	%rsi, %r14
	movq	176(%rdi), %r11
	xorq	%r11, %r15
	movq	144(%rdi), %r12
	xorq	%r12, %rbp
	movq	%rdi, 88(%rsp)
	movq	192(%rdi), %r9
	xorq	%r9, %rcx
	movl	$8, %edi
	movq	%rdi, 48(%rsp)
	.p2align	4
.LBB9_1:
	movq	%r14, %rsi
	rolq	%rsi
	xorq	%rcx, %rsi
	movq	%rsi, %rdi
	movq	%rsi, 16(%rsp)
	movq	%rbp, %rsi
	rolq	%rsi
	rolq	%rcx
	xorq	%r14, %rsi
	movq	%rsi, %r14
	movq	%rsi, 96(%rsp)
	movq	%r15, %rsi
	rolq	%rsi
	xorq	%r15, %rcx
	xorq	%rax, %rsi
	movq	%rsi, 8(%rsp)
	rolq	%rax
	xorq	%rbp, %rax
	xorq	%rdi, %r13
	xorq	%r14, %rbx
	movq	-112(%rsp), %rbp
	xorq	%rsi, %rbp
	rolq	$43, %rbx
	rolq	$44, %rbp
	xorq	%rcx, %r12
	rolq	$21, %r12
	xorq	%rax, %r9
	movq	%rbx, %r14
	notq	%r14
	rolq	$14, %r9
	andq	%r12, %r14
	movq	%r13, %r15
	notq	%r15
	xorq	%rbp, %r14
	movq	%r14, 56(%rsp)
	andq	%rbp, %r15
	movq	%rbp, %rdi
	notq	%rdi
	andq	%rbx, %rdi
	movq	%r9, %rsi
	notq	%rsi
	andq	%r13, %rsi
	xorq	%r12, %rsi
	movq	%rsi, -112(%rsp)
	notq	%r12
	andq	%r9, %r12
	xorq	%rbx, %r12
	movq	%r12, 80(%rsp)
	xorq	%r9, %r15
	movq	%r15, (%rsp)
	leaq	.Lanon.88acde2316fa8a5d3ae8b67561f22eeb.5(%rip), %r15
	movq	48(%rsp), %rsi
	xorq	-8(%rsi,%r15), %rdi
	xorq	%r13, %rdi
	movq	%rdi, 104(%rsp)
	xorq	%rcx, %r8
	movq	-80(%rsp), %rdi
	movq	16(%rsp), %r13
	xorq	%r13, %rdi
	rolq	$28, %r8
	rolq	$3, %rdi
	movq	8(%rsp), %r12
	xorq	%r12, %rdx
	movq	-104(%rsp), %r14
	xorq	%rax, %r14
	rolq	$45, %rdx
	rolq	$20, %r14
	movq	96(%rsp), %r15
	xorq	%r15, %r11
	rolq	$61, %r11
	movq	%r14, %rsi
	notq	%rsi
	movq	%rdx, %rbx
	notq	%rbx
	andq	%rdi, %rsi
	movq	%rsi, %r9
	andq	%r11, %rbx
	xorq	%rdi, %rbx
	movq	%rbx, 64(%rsp)
	notq	%rdi
	movq	%r11, %rsi
	notq	%rsi
	andq	%r8, %rsi
	andq	%rdx, %rdi
	xorq	%rdx, %rsi
	movq	%rsi, 72(%rsp)
	xorq	%r8, %r9
	movq	%r9, -80(%rsp)
	notq	%r8
	xorq	%r14, %rdi
	movq	%rdi, -104(%rsp)
	andq	%r14, %r8
	xorq	%r11, %r8
	movq	%r8, 24(%rsp)
	movq	-96(%rsp), %r11
	xorq	%r15, %r11
	rolq	$6, %r11
	movq	-88(%rsp), %rsi
	xorq	%rcx, %rsi
	xorq	%r12, %r10
	rolq	$25, %rsi
	rolq	%r10
	movq	-128(%rsp), %r9
	xorq	%rax, %r9
	movq	-40(%rsp), %r8
	movq	%r13, %r14
	xorq	%r13, %r8
	rolq	$8, %r9
	rolq	$18, %r8
	movq	%r11, %rdx
	notq	%rdx
	andq	%rsi, %rdx
	movq	%rdx, %rdi
	movq	%r9, %rdx
	notq	%rdx
	andq	%r8, %rdx
	xorq	%rsi, %rdx
	movq	%rdx, -8(%rsp)
	notq	%rsi
	movq	%r8, %rbp
	notq	%rbp
	andq	%r10, %rbp
	xorq	%r9, %rbp
	movq	%rbp, -88(%rsp)
	andq	%r9, %rsi
	movq	%rsi, -128(%rsp)
	xorq	%r10, %rdi
	movq	%rdi, -96(%rsp)
	notq	%r10
	andq	%r11, %r10
	movq	%r10, %r13
	xorq	%r8, %r13
	movq	%r13, -40(%rsp)
	movq	-48(%rsp), %r8
	xorq	%r14, %r8
	rolq	$36, %r8
	movq	-72(%rsp), %rdx
	xorq	%r12, %rdx
	movq	-120(%rsp), %r10
	xorq	%r15, %r10
	rolq	$10, %rdx
	rolq	$15, %r10
	movq	-32(%rsp), %rdi
	xorq	%rcx, %rdi
	movq	32(%rsp), %r9
	xorq	%rax, %r9
	rolq	$56, %rdi
	rolq	$27, %r9
	xorq	-64(%rsp), %r15
	movq	%r8, %rsi
	notq	%rsi
	andq	%rdx, %rsi
	movq	%r10, %r14
	notq	%r14
	andq	%rdi, %r14
	xorq	%rdx, %r14
	movq	%r14, -72(%rsp)
	notq	%rdx
	andq	%r10, %rdx
	movq	%rdi, %r12
	notq	%r12
	andq	%r9, %r12
	xorq	%r10, %r12
	xorq	%r9, %rsi
	movq	%rsi, -32(%rsp)
	xorq	%r8, %rdx
	movq	%rdx, -48(%rsp)
	notq	%r9
	andq	%r8, %r9
	xorq	%rdi, %r9
	movq	%r9, %rdi
	movq	%r9, -120(%rsp)
	movq	80(%rsp), %r8
	xorq	64(%rsp), %r8
	movq	-8(%rsp), %rbx
	xorq	%r14, %rbx
	xorq	%r8, %rbx
	movq	-112(%rsp), %r9
	xorq	72(%rsp), %r9
	movq	%rbp, %r8
	xorq	%r12, %r8
	xorq	%r9, %r8
	movq	-128(%rsp), %r14
	xorq	%r11, %r14
	movq	%r14, -128(%rsp)
	movq	(%rsp), %r9
	xorq	24(%rsp), %r9
	xorq	%rdi, %r13
	xorq	%r9, %r13
	movq	%r13, -64(%rsp)
	xorq	40(%rsp), %rcx
	movq	-16(%rsp), %r9
	xorq	%rax, %r9
	movq	56(%rsp), %rax
	xorq	-104(%rsp), %rax
	movq	%r14, %r10
	xorq	%rdx, %r10
	xorq	%rax, %r10
	movq	16(%rsp), %rbp
	xorq	-56(%rsp), %rbp
	movq	8(%rsp), %r11
	xorq	-24(%rsp), %r11
	rolq	$62, %r15
	rolq	$41, %rbp
	rolq	$55, %rcx
	rolq	$2, %r11
	rolq	$39, %r9
	movq	%rcx, %rax
	notq	%rax
	andq	%r9, %rax
	movq	%rax, %r14
	movq	%rbp, %r13
	notq	%r13
	andq	%r11, %r13
	xorq	%r9, %r13
	notq	%r9
	movq	%r11, %rax
	notq	%rax
	andq	%rbp, %r9
	andq	%r15, %rax
	xorq	%rbp, %rax
	movq	%rax, %rbp
	movq	%rax, -56(%rsp)
	xorq	%r15, %r14
	movq	%r14, 8(%rsp)
	xorq	%rcx, %r9
	movq	%r9, 16(%rsp)
	notq	%r15
	andq	%rcx, %r15
	xorq	%r11, %r15
	movq	%r15, %rdi
	movq	-80(%rsp), %rax
	xorq	-96(%rsp), %rax
	xorq	%rsi, %rax
	xorq	%r14, %rax
	movq	104(%rsp), %rcx
	xorq	%rcx, %rax
	xorq	%r13, %rbx
	xorq	%rbp, %r8
	movq	-64(%rsp), %r11
	xorq	%r15, %r11
	xorq	%r9, %r10
	movq	%r8, %r9
	rolq	%r9
	xorq	%r10, %r9
	movq	%r10, %rdx
	rolq	%rdx
	xorq	%r11, %rdx
	movq	%rbx, %rsi
	rolq	%rsi
	xorq	%rax, %rsi
	movq	%rsi, %r14
	rolq	%r11
	rolq	%rax
	xorq	%rbx, %r11
	xorq	%r8, %rax
	xorq	%rax, %rdi
	movq	24(%rsp), %rbp
	xorq	%rax, %rbp
	xorq	%rax, -120(%rsp)
	xorq	%rax, (%rsp)
	xorq	-40(%rsp), %rax
	movq	%rax, -16(%rsp)
	movq	-8(%rsp), %rax
	xorq	%r9, %rax
	rolq	$43, %rax
	xorq	%r11, %r12
	movq	-104(%rsp), %r15
	xorq	%rsi, %r15
	rolq	$21, %r12
	rolq	$44, %r15
	xorq	%rdx, %rcx
	rolq	$14, %rdi
	movq	%rax, %rsi
	notq	%rsi
	andq	%r12, %rsi
	xorq	%r15, %rsi
	movq	%rsi, -8(%rsp)
	movq	%rcx, %rsi
	notq	%rsi
	andq	%r15, %rsi
	notq	%r15
	andq	%rax, %r15
	movq	%rdi, %r8
	notq	%r8
	andq	%rcx, %r8
	movq	%rcx, %r10
	xorq	%r12, %r8
	notq	%r12
	andq	%rdi, %r12
	xorq	%rax, %r12
	movq	%r12, -64(%rsp)
	xorq	%rdi, %rsi
	movq	%rsi, 32(%rsp)
	movq	48(%rsp), %rcx
	leaq	.Lanon.88acde2316fa8a5d3ae8b67561f22eeb.5(%rip), %rsi
	xorq	(%rcx,%rsi), %r15
	xorq	%r10, %r15
	movq	%r15, 24(%rsp)
	movq	-112(%rsp), %r10
	xorq	%r11, %r10
	rolq	$28, %r10
	movq	-96(%rsp), %rsi
	xorq	%rdx, %rsi
	movq	%rdx, %r15
	rolq	$3, %rsi
	movq	%r14, %rbx
	movq	-48(%rsp), %rax
	xorq	%r14, %rax
	rolq	$45, %rax
	rolq	$20, %rbp
	xorq	%r9, %r13
	rolq	$61, %r13
	movq	%rbp, %rdx
	notq	%rdx
	movq	%rax, %r14
	notq	%r14
	andq	%rsi, %rdx
	andq	%r13, %r14
	xorq	%rsi, %r14
	movq	%r14, -96(%rsp)
	notq	%rsi
	movq	%r13, %r14
	notq	%r14
	andq	%r10, %r14
	andq	%rax, %rsi
	xorq	%rax, %r14
	movq	%r14, 40(%rsp)
	xorq	%r10, %rdx
	movq	%rdx, -48(%rsp)
	notq	%r10
	xorq	%rbp, %rsi
	movq	%rsi, -112(%rsp)
	andq	%rbp, %r10
	xorq	%r13, %r10
	movq	%r10, -104(%rsp)
	movq	64(%rsp), %rdi
	xorq	%r9, %rdi
	movq	-72(%rsp), %rax
	xorq	%r9, %rax
	xorq	80(%rsp), %r9
	rolq	$6, %rdi
	movq	56(%rsp), %r14
	xorq	%rbx, %r14
	movq	-88(%rsp), %rdx
	movq	%r11, %r10
	xorq	%r11, %rdx
	rolq	%r14
	rolq	$25, %rdx
	movq	%rdx, -88(%rsp)
	movq	-120(%rsp), %rsi
	rolq	$8, %rsi
	movq	%rsi, -120(%rsp)
	movq	8(%rsp), %r12
	movq	%r15, %rcx
	movq	%r15, -24(%rsp)
	xorq	%r15, %r12
	rolq	$18, %r12
	movq	%rdi, %rbp
	notq	%rbp
	andq	%rdx, %rbp
	xorq	%r14, %rbp
	movq	%rdx, %r11
	notq	%r11
	movq	%r12, %rdx
	movq	%r12, %r13
	notq	%rdx
	andq	%rsi, %r11
	andq	%r14, %rdx
	movq	%rdx, %rsi
	notq	%r14
	andq	%rdi, %r14
	movq	%r14, 56(%rsp)
	xorq	%rdi, %r11
	movq	%r11, -72(%rsp)
	movq	-80(%rsp), %r15
	xorq	%rcx, %r15
	rolq	$36, %r15
	movq	-128(%rsp), %r12
	xorq	%rbx, %r12
	movq	%rbx, %rcx
	rolq	$15, %rax
	rolq	$10, %r12
	movq	-56(%rsp), %r11
	xorq	%r10, %r11
	movq	%r10, %r14
	rolq	$56, %r11
	movq	%r15, %rdi
	movq	%r15, %r10
	notq	%rdi
	movq	%rax, %r15
	notq	%r15
	andq	%r12, %rdi
	andq	%r11, %r15
	xorq	%r12, %r15
	movq	%r12, %rdx
	movq	(%rsp), %rbx
	rolq	$27, %rbx
	notq	%rdx
	andq	%rax, %rdx
	movq	%r11, %r12
	notq	%r12
	andq	%rbx, %r12
	xorq	%rax, %r12
	xorq	%rbx, %rdi
	movq	%rdi, -56(%rsp)
	xorq	%r10, %rdx
	movq	%rdx, (%rsp)
	notq	%rbx
	andq	%r10, %rbx
	xorq	%r11, %rbx
	movq	%rbx, -128(%rsp)
	movq	%rcx, %rax
	xorq	16(%rsp), %rax
	movq	-120(%rsp), %rbx
	movq	%rsi, %rdx
	xorq	%rbx, %rdx
	notq	%rbx
	movq	56(%rsp), %rdi
	xorq	%r13, %rdi
	andq	%r13, %rbx
	xorq	72(%rsp), %r14
	movq	-24(%rsp), %rcx
	xorq	-32(%rsp), %rcx
	rolq	$62, %r9
	rolq	$41, %rcx
	rolq	$55, %r14
	rolq	$2, %rax
	movq	-16(%rsp), %r10
	rolq	$39, %r10
	movq	%r14, %r13
	notq	%r13
	andq	%r10, %r13
	movq	%rcx, %r11
	notq	%r11
	andq	%rax, %r11
	xorq	%r10, %r11
	notq	%r10
	movq	%rax, %rsi
	notq	%rsi
	andq	%rcx, %r10
	andq	%r9, %rsi
	xorq	%rcx, %rsi
	xorq	%r9, %r13
	xorq	%r14, %r10
	notq	%r9
	andq	%r14, %r9
	xorq	%rax, %r9
	xorq	-88(%rsp), %rbx
	movq	-64(%rsp), %rax
	xorq	-96(%rsp), %rax
	xorq	%rbx, %rax
	movq	%r15, -120(%rsp)
	xorq	%r11, %r15
	xorq	%rax, %r15
	movq	-48(%rsp), %rax
	movq	%rbp, -80(%rsp)
	xorq	%rbp, %rax
	movq	40(%rsp), %rbp
	movq	%rdx, -88(%rsp)
	xorq	%rdx, %rbp
	movq	-8(%rsp), %r14
	xorq	-112(%rsp), %r14
	movq	32(%rsp), %rcx
	movq	%rdi, -16(%rsp)
	xorq	%rdi, %rcx
	xorq	-104(%rsp), %rcx
	movq	(%rsp), %rdi
	xorq	-72(%rsp), %r14
	xorq	-56(%rsp), %rax
	xorq	%r12, %rbp
	xorq	%r8, %rbp
	movq	%rdi, %rdx
	xorq	%rdi, %r14
	xorq	-128(%rsp), %rcx
	movq	%r13, -40(%rsp)
	xorq	%r13, %rax
	movq	24(%rsp), %r13
	xorq	%r13, %rax
	movq	%r10, -24(%rsp)
	xorq	%r10, %r14
	movq	-8(%rsp), %r10
	movq	%rsi, -32(%rsp)
	xorq	%rsi, %rbp
	xorq	%r9, %rcx
	movq	48(%rsp), %rsi
	addq	$16, %rsi
	movq	%rsi, 48(%rsp)
	cmpq	$200, %rsi
	jne	.LBB9_1
	movq	88(%rsp), %rax
	movq	%r13, (%rax)
	movq	-112(%rsp), %rcx
	movq	%rcx, 48(%rax)
	movq	%r8, 24(%rax)
	movq	-104(%rsp), %rcx
	movq	%rcx, 72(%rax)
	movq	%r10, 8(%rax)
	movq	-96(%rsp), %rcx
	movq	%rcx, 56(%rax)
	movq	-40(%rsp), %rcx
	movq	%rcx, 160(%rax)
	movq	32(%rsp), %rcx
	movq	%rcx, 32(%rax)
	movq	-48(%rsp), %rcx
	movq	%rcx, 40(%rax)
	movq	-72(%rsp), %rcx
	movq	%rcx, 88(%rax)
	movq	-120(%rsp), %rcx
	movq	%rcx, 136(%rax)
	movq	-32(%rsp), %rcx
	movq	%rcx, 184(%rax)
	movq	-64(%rsp), %rcx
	movq	%rcx, 16(%rax)
	movq	40(%rsp), %rcx
	movq	%rcx, 64(%rax)
	movq	-16(%rsp), %rcx
	movq	%rcx, 112(%rax)
	movq	-56(%rsp), %rcx
	movq	%rcx, 120(%rax)
	movq	-24(%rsp), %rcx
	movq	%rcx, 168(%rax)
	movq	-80(%rsp), %rcx
	movq	%rcx, 80(%rax)
	movq	%rbx, 96(%rax)
	movq	-88(%rsp), %rcx
	movq	%rcx, 104(%rax)
	movq	%rdx, 128(%rax)
	movq	%r12, 144(%rax)
	movq	-128(%rsp), %rcx
	movq	%rcx, 152(%rax)
	movq	%r11, 176(%rax)
	movq	%r9, 192(%rax)
	addq	$112, %rsp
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
	movups	200(%r14), %xmm0
	movups	(%r14), %xmm1
	xorps	%xmm0, %xmm1
	movups	16(%r14), %xmm0
	movups	32(%r14), %xmm2
	movups	48(%r14), %xmm3
	movups	%xmm1, (%r14)
	movups	216(%r14), %xmm1
	xorps	%xmm0, %xmm1
	movups	%xmm1, 16(%r14)
	movups	232(%r14), %xmm0
	xorps	%xmm2, %xmm0
	movups	%xmm0, 32(%r14)
	movups	248(%r14), %xmm0
	xorps	%xmm3, %xmm0
	movups	%xmm0, 48(%r14)
	movups	264(%r14), %xmm0
	movups	64(%r14), %xmm1
	xorps	%xmm0, %xmm1
	movups	%xmm1, 64(%r14)
	movups	280(%r14), %xmm0
	movups	80(%r14), %xmm1
	xorps	%xmm0, %xmm1
	movups	%xmm1, 80(%r14)
	movups	96(%r14), %xmm0
	movups	296(%r14), %xmm1
	xorps	%xmm0, %xmm1
	movups	%xmm1, 96(%r14)
	movups	112(%r14), %xmm0
	movups	312(%r14), %xmm1
	xorps	%xmm0, %xmm1
	movups	%xmm1, 112(%r14)
	xorq	%rax, 128(%r14)
	movq	%r14, %rdi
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
	movq	%rsi, %r14
	movq	%rdi, %rbx
	leaq	144(%rsp), %rdi
	movl	$200, %edx
	callq	*memcpy@GOTPCREL(%rip)
	movq	%r14, %rsi
	movq	336(%r14), %r14
	cmpq	$137, %r14
	jae	.LBB11_3
	cmpq	$136, %r14
	je	.LBB11_4
	addq	$200, %rsi
	xorps	%xmm0, %xmm0
	movaps	%xmm0, 112(%rsp)
	movaps	%xmm0, 96(%rsp)
	movaps	%xmm0, 80(%rsp)
	movaps	%xmm0, 64(%rsp)
	movaps	%xmm0, 48(%rsp)
	movaps	%xmm0, 32(%rsp)
	movaps	%xmm0, 16(%rsp)
	movaps	%xmm0, (%rsp)
	movq	$0, 128(%rsp)
	movq	%rsp, %rdi
	movq	%r14, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, (%rsp,%r14)
	xorb	$-128, 135(%rsp)
	movq	128(%rsp), %rax
	movaps	32(%rsp), %xmm0
	movaps	144(%rsp), %xmm1
	movaps	160(%rsp), %xmm2
	xorps	(%rsp), %xmm1
	xorps	16(%rsp), %xmm2
	movaps	%xmm1, 144(%rsp)
	movaps	%xmm2, 160(%rsp)
	xorps	176(%rsp), %xmm0
	movaps	48(%rsp), %xmm1
	movaps	%xmm0, 176(%rsp)
	xorps	192(%rsp), %xmm1
	movaps	64(%rsp), %xmm0
	movaps	%xmm1, 192(%rsp)
	xorps	208(%rsp), %xmm0
	movaps	80(%rsp), %xmm1
	movaps	%xmm0, 208(%rsp)
	xorps	224(%rsp), %xmm1
	movaps	96(%rsp), %xmm0
	movaps	%xmm1, 224(%rsp)
	xorps	240(%rsp), %xmm0
	movaps	112(%rsp), %xmm1
	movaps	%xmm0, 240(%rsp)
	xorps	256(%rsp), %xmm1
	movaps	%xmm1, 256(%rsp)
	xorq	%rax, 272(%rsp)
	leaq	144(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movaps	144(%rsp), %xmm0
	movaps	160(%rsp), %xmm1
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	addq	$344, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	retq
.LBB11_3:
	.cfi_def_cfa_offset 368
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%r14, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB11_4:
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
	movq	%rdi, 8(%rsp)
	leaq	16(%rsp), %rsi
	movq	(%r14), %r10
	leaq	-16(%r12), %rax
	shrq	$4, %rax
	xorl	%ecx, %ecx
	movq	%rax, %rdx
	xorl	%edi, %edi
	.p2align	4
.LBB12_2:
	testq	%rdx, %rdx
	je	.LBB12_22
	movq	%r12, %rbx
	leaq	(%r10,%rcx), %r13
	addq	$16, %r13
	leaq	32(%r10,%rcx), %r8
	addq	$-32, %r12
	movq	%r8, (%r14)
	movq	%r12, 8(%r14)
	movups	(%r13), %xmm0
	movups	%xmm0, (%rsi,%rcx)
	leaq	1(%rdi), %r9
	cmpq	%rax, %r9
	je	.LBB12_22
	leaq	(%r10,%rcx), %r15
	addq	$48, %r15
	leaq	-48(%rbx), %rbp
	movq	%r15, (%r14)
	movq	%rbp, 8(%r14)
	movups	(%r8), %xmm0
	movups	%xmm0, 16(%rsi,%rcx)
	addq	$2, %rdi
	addq	$32, %rcx
	addq	$-2, %rdx
	cmpq	$58, %rdi
	jne	.LBB12_2
	movq	%r10, (%rsp)
	leaq	952(%rsp), %rdi
	movl	$928, %edx
	callq	*memcpy@GOTPCREL(%rip)
	cmpq	$15, %rbp
	jbe	.LBB12_22
	movups	(%r15), %xmm0
	movaps	%xmm0, 16(%rsp)
	andq	$-16, %rbp
	cmpq	$16, %rbp
	je	.LBB12_22
	movups	48(%r13), %xmm0
	movaps	%xmm0, 32(%rsp)
	cmpq	$32, %rbp
	je	.LBB12_22
	movups	64(%r13), %xmm0
	movaps	%xmm0, 48(%rsp)
	cmpq	$48, %rbp
	je	.LBB12_22
	movups	80(%r13), %xmm0
	movaps	%xmm0, 64(%rsp)
	cmpq	$64, %rbp
	je	.LBB12_22
	movups	96(%r13), %xmm0
	movaps	%xmm0, 80(%rsp)
	cmpq	$80, %rbp
	je	.LBB12_22
	movups	112(%r13), %xmm0
	movaps	%xmm0, 96(%rsp)
	cmpq	$96, %rbp
	je	.LBB12_22
	movups	128(%r13), %xmm0
	movaps	%xmm0, 112(%rsp)
	cmpq	$112, %rbp
	je	.LBB12_22
	movups	144(%r13), %xmm0
	movaps	%xmm0, 128(%rsp)
	andq	$-16, %r12
	cmpq	$144, %r12
	je	.LBB12_22
	movups	160(%r13), %xmm0
	movaps	%xmm0, 144(%rsp)
	cmpq	$144, %rbp
	je	.LBB12_22
	movups	176(%r13), %xmm0
	movaps	%xmm0, 160(%rsp)
	cmpq	$160, %rbp
	je	.LBB12_22
	movups	192(%r13), %xmm0
	movaps	%xmm0, 176(%rsp)
	cmpq	$176, %rbp
	je	.LBB12_22
	movups	208(%r13), %xmm0
	movaps	%xmm0, 192(%rsp)
	cmpq	$192, %rbp
	je	.LBB12_22
	movups	224(%r13), %xmm0
	movaps	%xmm0, 208(%rsp)
	cmpq	$208, %rbp
	je	.LBB12_22
	movups	240(%r13), %xmm0
	movaps	%xmm0, 224(%rsp)
	cmpq	$224, %rbp
	je	.LBB12_22
	movups	256(%r13), %xmm0
	movaps	%xmm0, 240(%rsp)
	cmpq	$240, %rbp
	je	.LBB12_22
	addq	$-16, %rbx
	leaq	288(%r13), %rax
	addq	$-288, %rbx
	movq	%rax, (%r14)
	movq	%rbx, 8(%r14)
	movups	272(%r13), %xmm0
	movaps	%xmm0, 256(%rsp)
	leaq	16(%rsp), %rsi
	movq	memcpy@GOTPCREL(%rip), %rbx
	movl	$256, %edx
	movq	8(%rsp), %r14
	movq	%r14, %rdi
	callq	*%rbx
	movq	(%rsp), %rax
	movups	(%rax), %xmm0
	movups	%xmm0, 1184(%r14)
	addq	$256, %r14
	leaq	952(%rsp), %rsi
	movl	$928, %edx
	movq	%r14, %rdi
	callq	*%rbx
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
	.short	65535
	.short	0
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	65535
	.short	65535
.LCPI13_1:
	.short	65535
	.short	65535
	.short	65535
	.short	0
	.short	65535
	.short	65535
	.short	65535
	.short	65535
.LCPI13_2:
	.zero	16,3
.LCPI13_3:
	.byte	3
	.byte	3
	.byte	3
	.byte	3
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
	subq	$3272, %rsp
	.cfi_def_cfa_offset 3328
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%r9, %r14
	movq	%r8, %r15
	movq	%rsi, %rbp
	movq	%rdi, %r13
	movq	3328(%rsp), %rbx
	movl	%ecx, 12(%rsp)
	movl	%ecx, 1632(%rsp)
	movq	%rdx, 16(%rsp)
	movl	%edx, %eax
	shll	$7, %eax
	movb	%al, 1638(%rsp)
	movw	$0, 1636(%rsp)
	movb	$12, 1639(%rsp)
	movq	$0, 1640(%rsp)
	leaq	2560(%rsp), %r12
	movl	$344, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$16, %edx
	movq	%r12, %rdi
	movq	%rbp, 24(%rsp)
	movq	%rbp, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1632(%rsp), %rsi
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
	leaq	1632(%rsp), %rdi
	movq	%r12, %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
	movq	1640(%rsp), %rax
	movq	%rax, %rcx
	shrq	$52, %rcx
	jne	.LBB13_23
	movq	1632(%rsp), %rcx
	movabsq	$1229782938247303441, %rdx
	movq	%rcx, %rsi
	andq	%rdx, %rsi
	movq	%rcx, %rdi
	shrq	$2, %rdi
	andq	%rdx, %rdi
	addq	%rsi, %rdi
	movq	%rdi, %r8
	shrq	$4, %r8
	addq	%rdi, %r8
	movabsq	$1085102592571150095, %rdx
	andq	%rdx, %r8
	movabsq	$72340172838076673, %rsi
	imulq	%rsi, %r8
	shrq	$56, %r8
	movabsq	$300239975158033, %rdi
	movq	%rax, %r9
	andq	%rdi, %r9
	movq	%rax, %r10
	shrq	$2, %r10
	andq	%rdi, %r10
	addq	%r9, %r10
	movq	%r10, %rdi
	shrq	$4, %rdi
	addq	%r10, %rdi
	andq	%rdx, %rdi
	imulq	%rsi, %rdi
	shrq	$56, %rdi
	addl	%r8d, %edi
	movabsq	$3002399751580330, %r8
	andq	%rax, %r8
	movabsq	$-6148914691236517206, %r10
	andq	%rcx, %r10
	movq	%r10, %r9
	shrq	%r9
	subq	%r9, %r10
	movabsq	$3689348814741910323, %r11
	movq	%r10, %r9
	andq	%r11, %r9
	shrq	$2, %r10
	andq	%r11, %r10
	addq	%r9, %r10
	movq	%r10, %r9
	shrq	$4, %r9
	addq	%r10, %r9
	andq	%rdx, %r9
	imulq	%rsi, %r9
	shrq	$56, %r9
	movq	%r8, %r10
	shrq	%r10
	subq	%r10, %r8
	movq	%r8, %r10
	andq	%r11, %r10
	shrq	$2, %r8
	andq	%r11, %r8
	addq	%r10, %r8
	movq	%r8, %r10
	shrq	$4, %r10
	addq	%r8, %r10
	andq	%rdx, %r10
	imulq	%rsi, %r10
	shrq	$56, %r10
	addl	%r9d, %r10d
	leal	(%rdi,%r10,2), %edx
	cmpl	$106, %edx
	jne	.LBB13_23
	movq	%r13, 48(%rsp)
	movq	%rcx, %rdx
	shrdq	$12, %rax, %rdx
	movq	3336(%rsp), %r12
	movq	%rcx, %rsi
	shrdq	$14, %rax, %rsi
	movq	16(%rsp), %r15
	shll	$23, %r15d
	movq	%rcx, %rdi
	shrdq	$2, %rax, %rdi
	movq	%rcx, %r8
	shrdq	$4, %rax, %r8
	movq	%rcx, %r9
	shrdq	$6, %rax, %r9
	movq	%r9, %xmm0
	movq	%r8, %xmm1
	punpcklbw	%xmm0, %xmm1
	pslld	$16, %xmm1
	movdqa	.LCPI13_0(%rip), %xmm0
	movdqa	%xmm0, %xmm4
	pandn	%xmm1, %xmm4
	movq	%rdi, %xmm1
	movq	%rcx, %xmm2
	movdqa	%xmm2, %xmm3
	punpcklbw	%xmm1, %xmm3
	pand	%xmm0, %xmm3
	por	%xmm4, %xmm3
	movq	%rsi, %xmm1
	movq	%rdx, %xmm4
	punpcklbw	%xmm1, %xmm4
	psllq	$48, %xmm4
	movdqa	.LCPI13_1(%rip), %xmm1
	movdqa	%xmm1, %xmm5
	pandn	%xmm4, %xmm5
	movdqa	%xmm2, %xmm4
	psrlq	$10, %xmm4
	movdqa	%xmm2, %xmm6
	psrlq	$8, %xmm6
	punpcklbw	%xmm4, %xmm6
	pshufd	$80, %xmm6, %xmm4
	pand	%xmm1, %xmm4
	movq	%rcx, %rdx
	shrdq	$28, %rax, %rdx
	por	%xmm5, %xmm4
	movq	%rcx, %rsi
	shrdq	$30, %rax, %rsi
	pshufd	$85, %xmm4, %xmm4
	movq	%rcx, %rdi
	shrdq	$20, %rax, %rdi
	punpckldq	%xmm4, %xmm3
	movq	%rcx, %r8
	shrdq	$22, %rax, %r8
	movq	%rcx, %r9
	shrdq	$16, %rax, %r9
	movq	%rcx, %r10
	shrdq	$18, %rax, %r10
	movq	%r10, %xmm4
	movq	%r9, %xmm5
	punpcklbw	%xmm4, %xmm5
	pand	%xmm0, %xmm5
	movq	%r8, %xmm4
	movq	%rdi, %xmm6
	punpcklbw	%xmm4, %xmm6
	pslld	$16, %xmm6
	movdqa	%xmm0, %xmm4
	pandn	%xmm6, %xmm4
	por	%xmm5, %xmm4
	movq	%rsi, %xmm5
	movq	%rdx, %xmm6
	punpcklbw	%xmm5, %xmm6
	psllq	$48, %xmm6
	movdqa	%xmm1, %xmm5
	pandn	%xmm6, %xmm5
	movdqa	%xmm2, %xmm6
	psrlq	$26, %xmm6
	psrlq	$24, %xmm2
	punpcklbw	%xmm6, %xmm2
	pshufd	$80, %xmm2, %xmm2
	pand	%xmm1, %xmm2
	movq	%rcx, %rdx
	shrdq	$40, %rax, %rdx
	por	%xmm5, %xmm2
	movq	%rcx, %rsi
	shrdq	$42, %rax, %rsi
	pshufd	$85, %xmm2, %xmm2
	movq	%rcx, %rdi
	shrdq	$44, %rax, %rdi
	punpckldq	%xmm2, %xmm4
	movq	%rcx, %r8
	shrdq	$46, %rax, %r8
	punpcklqdq	%xmm4, %xmm3
	movq	%rcx, %r9
	shrdq	$36, %rax, %r9
	movdqa	.LCPI13_2(%rip), %xmm2
	movq	%rcx, %r10
	shrdq	$38, %rax, %r10
	pand	%xmm2, %xmm3
	movq	%rcx, %r11
	shrdq	$32, %rax, %r11
	movdqu	%xmm3, 224(%rsp)
	movq	%rcx, %rbx
	shrdq	$34, %rax, %rbx
	movq	%rbx, %xmm3
	movq	%r11, %xmm4
	punpcklbw	%xmm3, %xmm4
	pand	%xmm0, %xmm4
	movq	%r10, %xmm3
	movq	%r9, %xmm5
	punpcklbw	%xmm3, %xmm5
	pslld	$16, %xmm5
	movdqa	%xmm0, %xmm3
	pandn	%xmm5, %xmm3
	por	%xmm4, %xmm3
	movq	%r8, %xmm4
	movq	%rdi, %xmm5
	punpcklbw	%xmm4, %xmm5
	psllq	$48, %xmm5
	movdqa	%xmm1, %xmm4
	pandn	%xmm5, %xmm4
	movq	%rsi, %xmm5
	movq	%rdx, %xmm6
	punpcklbw	%xmm5, %xmm6
	pshufd	$80, %xmm6, %xmm5
	movq	%rcx, %rdx
	shrdq	$56, %rax, %rdx
	pand	%xmm1, %xmm5
	movq	%rcx, %rsi
	shrdq	$58, %rax, %rsi
	por	%xmm4, %xmm5
	movq	%rcx, %rdi
	shrdq	$60, %rax, %rdi
	pshufd	$85, %xmm5, %xmm4
	movq	%rcx, %r8
	shrdq	$62, %rax, %r8
	punpckldq	%xmm4, %xmm3
	movq	%rcx, %r9
	shrdq	$52, %rax, %r9
	movq	%rcx, %r10
	shrdq	$54, %rax, %r10
	movq	%rcx, %r11
	shrdq	$48, %rax, %r11
	shrdq	$50, %rax, %rcx
	movq	%rcx, %xmm4
	movq	%r11, %xmm5
	punpcklbw	%xmm4, %xmm5
	pand	%xmm0, %xmm5
	movq	%r10, %xmm4
	movq	%r9, %xmm6
	punpcklbw	%xmm4, %xmm6
	pslld	$16, %xmm6
	movdqa	%xmm0, %xmm4
	pandn	%xmm6, %xmm4
	por	%xmm5, %xmm4
	movq	%r8, %xmm5
	movq	%rdi, %xmm6
	punpcklbw	%xmm5, %xmm6
	psllq	$48, %xmm6
	movdqa	%xmm1, %xmm5
	pandn	%xmm6, %xmm5
	movq	%rsi, %xmm6
	movq	%rdx, %xmm7
	punpcklbw	%xmm6, %xmm7
	pshufd	$80, %xmm7, %xmm6
	pand	%xmm1, %xmm6
	por	%xmm5, %xmm6
	pshufd	$85, %xmm6, %xmm5
	punpckldq	%xmm5, %xmm4
	punpcklqdq	%xmm4, %xmm3
	pand	%xmm2, %xmm3
	movdqu	%xmm3, 240(%rsp)
	movq	%rax, %xmm4
	movdqa	%xmm4, %xmm3
	psrlq	$2, %xmm3
	movdqa	%xmm4, %xmm5
	punpcklbw	%xmm3, %xmm5
	pand	%xmm0, %xmm5
	movdqa	%xmm4, %xmm3
	psrlq	$6, %xmm3
	movdqa	%xmm4, %xmm6
	psrlq	$4, %xmm6
	punpcklbw	%xmm3, %xmm6
	pslld	$16, %xmm6
	movdqa	%xmm0, %xmm3
	pandn	%xmm6, %xmm3
	por	%xmm5, %xmm3
	movdqa	%xmm4, %xmm5
	psrlq	$14, %xmm5
	movdqa	%xmm4, %xmm6
	psrlq	$12, %xmm6
	punpcklbw	%xmm5, %xmm6
	psllq	$48, %xmm6
	movdqa	%xmm1, %xmm5
	pandn	%xmm6, %xmm5
	movdqa	%xmm4, %xmm6
	psrlq	$10, %xmm6
	movdqa	%xmm4, %xmm7
	psrlq	$8, %xmm7
	punpcklbw	%xmm6, %xmm7
	pshufd	$80, %xmm7, %xmm6
	pand	%xmm1, %xmm6
	por	%xmm5, %xmm6
	pshufd	$85, %xmm6, %xmm5
	punpckldq	%xmm5, %xmm3
	movdqa	%xmm4, %xmm5
	psrlq	$18, %xmm5
	movdqa	%xmm4, %xmm6
	psrlq	$16, %xmm6
	punpcklbw	%xmm5, %xmm6
	pand	%xmm0, %xmm6
	movdqa	%xmm4, %xmm5
	psrlq	$22, %xmm5
	movdqa	%xmm4, %xmm7
	psrlq	$20, %xmm7
	punpcklbw	%xmm5, %xmm7
	pslld	$16, %xmm7
	movdqa	%xmm0, %xmm5
	pandn	%xmm7, %xmm5
	por	%xmm6, %xmm5
	movdqa	%xmm4, %xmm6
	psrlq	$30, %xmm6
	movdqa	%xmm4, %xmm7
	psrlq	$28, %xmm7
	punpcklbw	%xmm6, %xmm7
	psllq	$48, %xmm7
	movdqa	%xmm1, %xmm6
	pandn	%xmm7, %xmm6
	movdqa	%xmm4, %xmm7
	psrlq	$26, %xmm7
	psrlq	$24, %xmm4
	punpcklbw	%xmm7, %xmm4
	pshufd	$80, %xmm4, %xmm4
	pand	%xmm1, %xmm4
	por	%xmm6, %xmm4
	pshufd	$85, %xmm4, %xmm4
	punpckldq	%xmm4, %xmm5
	punpcklqdq	%xmm5, %xmm3
	pand	%xmm2, %xmm3
	movq	%rax, %rcx
	shrq	$40, %rcx
	movq	%rax, %rdx
	shrq	$42, %rdx
	movq	%rax, %rsi
	shrq	$44, %rsi
	movq	%rax, %rdi
	shrq	$46, %rdi
	movq	%rax, %r8
	shrq	$36, %r8
	movq	%rax, %r9
	shrq	$38, %r9
	movq	%rax, %r10
	shrq	$32, %r10
	movq	%rax, %r11
	shrq	$34, %r11
	movd	%r11d, %xmm2
	movd	%r10d, %xmm4
	punpcklbw	%xmm2, %xmm4
	pand	%xmm0, %xmm4
	movd	%r9d, %xmm2
	movd	%r8d, %xmm5
	punpcklbw	%xmm2, %xmm5
	pslld	$16, %xmm5
	pandn	%xmm5, %xmm0
	por	%xmm4, %xmm0
	movd	%edi, %xmm2
	movd	%esi, %xmm4
	punpcklbw	%xmm2, %xmm4
	psllq	$48, %xmm4
	movd	%edx, %xmm2
	movd	%ecx, %xmm5
	punpcklbw	%xmm2, %xmm5
	pshufd	$80, %xmm5, %xmm2
	pand	%xmm1, %xmm2
	pandn	%xmm4, %xmm1
	por	%xmm2, %xmm1
	pshufd	$85, %xmm1, %xmm1
	punpckldq	%xmm1, %xmm0
	pand	.LCPI13_3(%rip), %xmm0
	movdqu	%xmm3, 256(%rsp)
	movq	%xmm0, 272(%rsp)
	movq	%rax, %rcx
	shrq	$48, %rcx
	andb	$3, %cl
	movb	%cl, 280(%rsp)
	shrq	$50, %rax
	movb	%al, 281(%rsp)
	xorl	%ebp, %ebp
	movq	%r15, 16(%rsp)
	movl	%r15d, %eax
	shrl	$16, %eax
	movl	%eax, 8(%rsp)
	leaq	672(%rsp), %r14
	leaq	80(%rsp), %rbx
	movq	memcpy@GOTPCREL(%rip), %r13
	jmp	.LBB13_3
.LBB13_23:
	movb	$0, (%r13)
.LBB13_24:
	addq	$3272, %rsp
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
	.p2align	4
.LBB13_21:
	.cfi_def_cfa_offset 3328
	movdqa	32(%rsp), %xmm0
	movq	56(%rsp), %rax
	movdqu	%xmm0, 1632(%rsp,%rax)
	incq	%rbp
	cmpq	$58, %rbp
	movq	3336(%rsp), %r12
	je	.LBB13_22
.LBB13_3:
	movzbl	224(%rsp,%rbp), %r15d
	movq	%rbp, %rax
	shlq	$4, %rax
	movq	%rax, 56(%rsp)
	movdqu	(%r12,%rax), %xmm0
	movdqa	%xmm0, 32(%rsp)
	cmpq	$2, %r15
	ja	.LBB13_21
	movq	%rbp, 64(%rsp)
	.p2align	4
.LBB13_5:
	movaps	32(%rsp), %xmm0
	movaps	%xmm0, 288(%rsp)
	movq	%rbp, 304(%rsp)
	movq	$0, 312(%rsp)
	movl	%r15d, %eax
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
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	24(%rsp), %rax
	movdqu	(%rax), %xmm0
	leaq	872(%rsp), %rax
	movdqu	%xmm0, (%rax)
	movq	1008(%rsp), %rdi
	addq	$16, %rdi
	movq	%rdi, 1008(%rsp)
	cmpq	$136, %rdi
	jne	.LBB13_7
	movq	1000(%rsp), %rax
	movups	872(%rsp), %xmm0
	movdqu	888(%rsp), %xmm1
	movdqu	904(%rsp), %xmm2
	xorps	672(%rsp), %xmm0
	movdqu	920(%rsp), %xmm3
	movaps	%xmm0, 672(%rsp)
	pxor	688(%rsp), %xmm1
	movdqa	%xmm1, 688(%rsp)
	pxor	704(%rsp), %xmm2
	movdqa	%xmm2, 704(%rsp)
	pxor	720(%rsp), %xmm3
	movdqa	%xmm3, 720(%rsp)
	movups	936(%rsp), %xmm0
	xorps	736(%rsp), %xmm0
	movaps	%xmm0, 736(%rsp)
	movups	952(%rsp), %xmm0
	xorps	752(%rsp), %xmm0
	movaps	%xmm0, 752(%rsp)
	movups	968(%rsp), %xmm0
	xorps	768(%rsp), %xmm0
	movaps	%xmm0, 768(%rsp)
	movdqu	984(%rsp), %xmm0
	pxor	784(%rsp), %xmm0
	movdqa	%xmm0, 784(%rsp)
	xorq	%rax, 800(%rsp)
	movq	%r14, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1008(%rsp)
	xorl	%edi, %edi
.LBB13_7:
	incq	%r15
	movq	%r15, 72(%rsp)
	movl	$16, %r12d
	jmp	.LBB13_8
	.p2align	4
.LBB13_12:
	subq	%r15, %r12
	addq	%r15, %rbx
	testq	%r12, %r12
	je	.LBB13_13
.LBB13_8:
	movl	$136, %r15d
	subq	%rdi, %r15
	cmpq	%r15, %r12
	cmovbq	%r12, %r15
	leaq	(%r15,%rdi), %rsi
	cmpq	%rdi, %rsi
	jb	.LBB13_25
	cmpq	$137, %rsi
	jae	.LBB13_25
	leaq	872(%rsp), %rax
	addq	%rax, %rdi
	movq	%rbx, %rsi
	movq	%r15, %rdx
	callq	*%r13
	movq	1008(%rsp), %rdi
	addq	%r15, %rdi
	movq	%rdi, 1008(%rsp)
	cmpq	$136, %rdi
	jne	.LBB13_12
	movq	1000(%rsp), %rax
	movups	872(%rsp), %xmm0
	movdqu	888(%rsp), %xmm1
	movdqu	904(%rsp), %xmm2
	xorps	672(%rsp), %xmm0
	movdqu	920(%rsp), %xmm3
	movaps	%xmm0, 672(%rsp)
	pxor	688(%rsp), %xmm1
	movdqa	%xmm1, 688(%rsp)
	pxor	704(%rsp), %xmm2
	movdqa	%xmm2, 704(%rsp)
	pxor	720(%rsp), %xmm3
	movdqa	%xmm3, 720(%rsp)
	movups	936(%rsp), %xmm0
	xorps	736(%rsp), %xmm0
	movaps	%xmm0, 736(%rsp)
	movups	952(%rsp), %xmm0
	xorps	752(%rsp), %xmm0
	movaps	%xmm0, 752(%rsp)
	movups	968(%rsp), %xmm0
	xorps	768(%rsp), %xmm0
	movaps	%xmm0, 768(%rsp)
	movdqu	984(%rsp), %xmm0
	pxor	784(%rsp), %xmm0
	movdqa	%xmm0, 784(%rsp)
	xorq	%rax, 800(%rsp)
	movq	%r14, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 1008(%rsp)
	xorl	%edi, %edi
	jmp	.LBB13_12
	.p2align	4
.LBB13_13:
	movl	$344, %edx
	leaq	320(%rsp), %rdi
	movq	%r14, %rsi
	callq	*%r13
	movl	$32, %r12d
	movq	656(%rsp), %r15
	leaq	288(%rsp), %rbx
	jmp	.LBB13_14
	.p2align	4
.LBB13_18:
	subq	%rbp, %r12
	addq	%rbp, %rbx
	testq	%r12, %r12
	je	.LBB13_19
.LBB13_14:
	movl	$136, %ebp
	subq	%r15, %rbp
	cmpq	%rbp, %r12
	cmovbq	%r12, %rbp
	leaq	(%r15,%rbp), %rsi
	cmpq	%r15, %rsi
	jb	.LBB13_26
	cmpq	$137, %rsi
	jae	.LBB13_26
	leaq	520(%rsp), %rax
	addq	%rax, %r15
	movq	%r15, %rdi
	movq	%rbx, %rsi
	movq	%rbp, %rdx
	callq	*%r13
	movq	656(%rsp), %r15
	addq	%rbp, %r15
	movq	%r15, 656(%rsp)
	cmpq	$136, %r15
	jne	.LBB13_18
	movq	648(%rsp), %rax
	movups	520(%rsp), %xmm0
	movdqu	536(%rsp), %xmm1
	movdqu	552(%rsp), %xmm2
	xorps	320(%rsp), %xmm0
	movdqu	568(%rsp), %xmm3
	movaps	%xmm0, 320(%rsp)
	pxor	336(%rsp), %xmm1
	movdqa	%xmm1, 336(%rsp)
	pxor	352(%rsp), %xmm2
	movdqa	%xmm2, 352(%rsp)
	pxor	368(%rsp), %xmm3
	movdqa	%xmm3, 368(%rsp)
	movups	584(%rsp), %xmm0
	xorps	384(%rsp), %xmm0
	movaps	%xmm0, 384(%rsp)
	movups	600(%rsp), %xmm0
	xorps	400(%rsp), %xmm0
	movaps	%xmm0, 400(%rsp)
	movups	616(%rsp), %xmm0
	xorps	416(%rsp), %xmm0
	movaps	%xmm0, 416(%rsp)
	movdqu	632(%rsp), %xmm0
	pxor	432(%rsp), %xmm0
	movdqa	%xmm0, 432(%rsp)
	xorq	%rax, 448(%rsp)
	leaq	320(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	$0, 656(%rsp)
	xorl	%r15d, %r15d
	jmp	.LBB13_18
	.p2align	4
.LBB13_19:
	movl	$200, %edx
	movq	%r14, %rdi
	leaq	320(%rsp), %rsi
	callq	*%r13
	cmpq	$137, %r15
	jae	.LBB13_27
	pxor	%xmm0, %xmm0
	movdqa	%xmm0, 192(%rsp)
	movdqa	%xmm0, 176(%rsp)
	movdqa	%xmm0, 160(%rsp)
	movdqa	%xmm0, 144(%rsp)
	movdqa	%xmm0, 128(%rsp)
	movdqa	%xmm0, 112(%rsp)
	movdqa	%xmm0, 96(%rsp)
	movdqa	%xmm0, 80(%rsp)
	movq	$0, 208(%rsp)
	leaq	80(%rsp), %rbx
	movq	%rbx, %rdi
	leaq	520(%rsp), %rsi
	movq	%r15, %rdx
	callq	*%r13
	xorb	$1, 80(%rsp,%r15)
	xorb	$-128, 215(%rsp)
	movq	208(%rsp), %rax
	movaps	112(%rsp), %xmm0
	movaps	672(%rsp), %xmm1
	movdqa	688(%rsp), %xmm2
	xorps	80(%rsp), %xmm1
	pxor	96(%rsp), %xmm2
	movaps	%xmm1, 672(%rsp)
	movdqa	%xmm2, 688(%rsp)
	xorps	704(%rsp), %xmm0
	movaps	128(%rsp), %xmm1
	movaps	%xmm0, 704(%rsp)
	xorps	720(%rsp), %xmm1
	movaps	144(%rsp), %xmm0
	movaps	%xmm1, 720(%rsp)
	xorps	736(%rsp), %xmm0
	movaps	160(%rsp), %xmm1
	movaps	%xmm0, 736(%rsp)
	xorps	752(%rsp), %xmm1
	movaps	176(%rsp), %xmm0
	movaps	%xmm1, 752(%rsp)
	xorps	768(%rsp), %xmm0
	movdqa	192(%rsp), %xmm1
	movaps	%xmm0, 768(%rsp)
	pxor	784(%rsp), %xmm1
	movdqa	%xmm1, 784(%rsp)
	xorq	%rax, 800(%rsp)
	movq	%r14, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movdqa	672(%rsp), %xmm0
	movdqa	%xmm0, 80(%rsp)
	movdqa	%xmm0, 32(%rsp)
	movq	72(%rsp), %r15
	cmpq	$3, %r15
	movq	64(%rsp), %rbp
	jne	.LBB13_5
	jmp	.LBB13_21
.LBB13_25:
	movl	$136, %edx
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB13_26:
	movl	$136, %edx
	movq	%r15, %rdi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.LBB13_22:
	leaq	672(%rsp), %rbx
	leaq	1632(%rsp), %rsi
	movl	$928, %edx
	movq	%rbx, %rdi
	callq	*memcpy@GOTPCREL(%rip)
	movl	12(%rsp), %eax
	movl	%eax, 1632(%rsp)
	movl	8(%rsp), %eax
	movb	%al, 1638(%rsp)
	movq	16(%rsp), %rax
	movw	%ax, 1636(%rsp)
	movb	$2, 1639(%rsp)
	movq	$0, 1640(%rsp)
	leaq	2904(%rsp), %r14
	movl	$344, %edx
	movq	%r14, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	$16, %edx
	movq	%r14, %rdi
	movq	24(%rsp), %rsi
	callq	_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
	leaq	1632(%rsp), %rsi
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
	movups	224(%rsp), %xmm0
	movups	240(%rsp), %xmm1
	movups	256(%rsp), %xmm2
	movups	266(%rsp), %xmm3
	movups	%xmm3, 1674(%rsp)
	movaps	%xmm2, 1664(%rsp)
	movaps	%xmm1, 1648(%rsp)
	movaps	%xmm0, 1632(%rsp)
	movups	1600(%rsp), %xmm2
	movups	%xmm2, 1690(%rsp)
	movq	48(%rsp), %rax
	movups	%xmm1, 17(%rax)
	movups	%xmm2, 59(%rax)
	movups	%xmm0, 1(%rax)
	movaps	1664(%rsp), %xmm0
	movups	%xmm0, 33(%rax)
	movaps	1680(%rsp), %xmm0
	movups	%xmm0, 49(%rax)
	movb	$1, (%rax)
	jmp	.LBB13_24
.LBB13_27:
	movl	$136, %edx
	xorl	%edi, %edi
	movq	%r15, %rsi
	callq	_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail
.Lfunc_end13:
	.size	_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf, .Lfunc_end13-_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf
	.cfi_endproc

	.type	.Lanon.88acde2316fa8a5d3ae8b67561f22eeb.5,@object
	.section	.rodata..Lanon.88acde2316fa8a5d3ae8b67561f22eeb.5,"a",@progbits
	.p2align	3, 0x0
.Lanon.88acde2316fa8a5d3ae8b67561f22eeb.5:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.88acde2316fa8a5d3ae8b67561f22eeb.5, 192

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

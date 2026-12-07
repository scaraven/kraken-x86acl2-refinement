	.att_syntax
	.file	"da.f7cffdfcf6b9277d-cgu.0"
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

	.section	.text.bcmp,"ax",@progbits
	.globl	bcmp
	.p2align	4
	.type	bcmp,@function
bcmp:
.Lfunc_begin1:
	.cfi_startproc
	testq	%rdx, %rdx
	je	.LBB1_5
	xorl	%ecx, %ecx
	.p2align	4
.LBB1_2:
	movzbl	(%rdi,%rcx), %eax
	movzbl	(%rsi,%rcx), %r8d
	cmpb	%r8b, %al
	jne	.LBB1_6
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB1_2
.LBB1_5:
	xorl	%eax, %eax
	retq
.LBB1_6:
	subl	%r8d, %eax
	retq
.Lfunc_end1:
	.size	bcmp, .Lfunc_end1-bcmp
	.cfi_endproc

	.section	.text.da_verify_cell,"ax",@progbits
	.globl	da_verify_cell
	.p2align	4
	.type	da_verify_cell,@function
da_verify_cell:
.Lfunc_begin2:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$128, %rsp
	.cfi_def_cfa_offset 176
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rcx, %r15
	movq	%rdx, %r14
	cmpq	$33, %rsi
	setae	%al
	cmpq	%rsi, %rdx
	setae	%cl
	cmpq	$127, %r15
	seta	%dl
	orb	%al, %cl
	orb	%dl, %cl
	je	.LBB2_1
.LBB2_73:
	xorl	%eax, %eax
.LBB2_74:
	addq	$128, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.LBB2_1:
	.cfi_def_cfa_offset 176
	leaq	_RNvNtCslh6cf4hIgpZ_2da4bump5ARENA(%rip), %rax
	movq	67108864(%rax), %rcx
	cmpq	$67106817, %rcx
	jb	.LBB2_2
	callq	_RNvNtCshUCiHv8I5f8_5alloc7raw_vec12handle_error
.LBB2_2:
	movq	%r9, %rbx
	movq	%rsi, %r13
	movq	%rdi, %r12
	leaq	2048(%rcx), %rdx
	movq	%rdx, 67108864(%rax)
	leaq	(%rax,%rcx), %rsi
	addq	%rcx, %rax
	addq	$15, %rax
	xorl	%ecx, %ecx
	.p2align	4
.LBB2_3:
	movq	(%r8,%rcx), %rdx
	movq	8(%r8,%rcx), %rdi
	movq	%rdx, -15(%rax,%rcx)
	movq	%rdi, -7(%rax,%rcx)
	addq	$16, %rcx
	cmpq	$2048, %rcx
	jne	.LBB2_3
	movq	%rsp, %rdi
	movl	$2048, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	testb	$1, %r15b
	jne	.LBB2_5
	movq	24(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 40(%rsp)
	movq	%rax, 32(%rsp)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rbx), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rbx), %rax
	jmp	.LBB2_39
.LBB2_5:
	movq	24(%rbx), %rax
	movq	%rax, 56(%rsp)
	movq	16(%rbx), %rax
	movq	%rax, 48(%rsp)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rcx, 40(%rsp)
	movq	%rax, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_39:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	32(%rbx), %rax
	testb	$2, %r15b
	jne	.LBB2_40
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_42
.LBB2_40:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_42:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	64(%rbx), %rax
	testb	$4, %r15b
	jne	.LBB2_43
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_45
.LBB2_43:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_45:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	96(%rbx), %rax
	testb	$8, %r15b
	jne	.LBB2_46
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_48
.LBB2_46:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_48:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	128(%rbx), %rax
	testb	$16, %r15b
	jne	.LBB2_49
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_51
.LBB2_49:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_51:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	160(%rbx), %rax
	testb	$32, %r15b
	jne	.LBB2_52
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_54
.LBB2_52:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_54:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	192(%rbx), %rax
	cmpq	$64, %r15
	jae	.LBB2_55
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_57
.LBB2_55:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_57:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	224(%rbx), %rax
	testb	$1, %r14b
	jne	.LBB2_58
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_60
.LBB2_58:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_60:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	256(%rbx), %rax
	testb	$2, %r14b
	jne	.LBB2_61
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_63
.LBB2_61:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_63:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	288(%rbx), %rax
	testb	$4, %r14b
	jne	.LBB2_64
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_66
.LBB2_64:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_66:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	leaq	320(%rbx), %rax
	testb	$8, %r14b
	jne	.LBB2_67
	movq	24(%rsp), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rsp), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rsp), %rcx
	movq	8(%rsp), %rdx
	movq	%rdx, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rdx
	movq	%rcx, 64(%rsp)
	movq	%rdx, 72(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	24(%rax), %rax
	jmp	.LBB2_69
.LBB2_67:
	movq	24(%rax), %rcx
	movq	%rcx, 56(%rsp)
	movq	16(%rax), %rcx
	movq	%rcx, 48(%rsp)
	movq	(%rax), %rcx
	movq	8(%rax), %rax
	movq	%rax, 40(%rsp)
	movq	%rcx, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_69:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rsp)
	movq	%rax, (%rsp)
	addq	$352, %rbx
	testb	$16, %r14b
	jne	.LBB2_70
	movq	24(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 48(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rcx, 40(%rsp)
	movq	%rax, 32(%rsp)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rbx), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rbx), %rax
	jmp	.LBB2_72
.LBB2_70:
	movq	24(%rbx), %rax
	movq	%rax, 56(%rsp)
	movq	16(%rbx), %rax
	movq	%rax, 48(%rsp)
	movq	(%rbx), %rax
	movq	8(%rbx), %rcx
	movq	%rcx, 40(%rsp)
	movq	%rax, 32(%rsp)
	movq	(%rsp), %rax
	movq	8(%rsp), %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, 72(%rsp)
	movq	16(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	24(%rsp), %rax
.LBB2_72:
	movq	%rax, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movq	120(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	112(%rsp), %rcx
	movq	%rcx, 16(%rsp)
	movq	96(%rsp), %rdx
	movq	104(%rsp), %rsi
	movq	%rsi, 8(%rsp)
	movq	%rdx, (%rsp)
	movq	%rax, 56(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%rsi, 40(%rsp)
	movq	%rdx, 32(%rsp)
	movb	%r13b, 64(%rsp)
	movq	$0, 65(%rsp)
	movq	$0, 73(%rsp)
	movq	$0, 81(%rsp)
	movq	$0, 88(%rsp)
	leaq	96(%rsp), %rdi
	leaq	32(%rsp), %rsi
	movl	$64, %edx
	callq	_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	movzbl	96(%rsp), %ecx
	cmpb	(%r12), %cl
	jne	.LBB2_73
	movq	%r12, %rax
	#APP
	#NO_APP
	movzbl	97(%rsp), %ecx
	cmpb	1(%r12), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	98(%rsp), %ecx
	cmpb	2(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	99(%rsp), %ecx
	cmpb	3(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	100(%rsp), %ecx
	cmpb	4(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	101(%rsp), %ecx
	cmpb	5(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	102(%rsp), %ecx
	cmpb	6(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	103(%rsp), %ecx
	cmpb	7(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	104(%rsp), %ecx
	cmpb	8(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	105(%rsp), %ecx
	cmpb	9(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	106(%rsp), %ecx
	cmpb	10(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	107(%rsp), %ecx
	cmpb	11(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	108(%rsp), %ecx
	cmpb	12(%rax), %cl
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	109(%rsp), %eax
	cmpb	13(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	110(%rsp), %eax
	cmpb	14(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	111(%rsp), %eax
	cmpb	15(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	112(%rsp), %eax
	cmpb	16(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	113(%rsp), %eax
	cmpb	17(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	114(%rsp), %eax
	cmpb	18(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	115(%rsp), %eax
	cmpb	19(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	116(%rsp), %eax
	cmpb	20(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	117(%rsp), %eax
	cmpb	21(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	118(%rsp), %eax
	cmpb	22(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	119(%rsp), %eax
	cmpb	23(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	120(%rsp), %eax
	cmpb	24(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	121(%rsp), %eax
	cmpb	25(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	122(%rsp), %eax
	cmpb	26(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	123(%rsp), %eax
	cmpb	27(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	124(%rsp), %eax
	cmpb	28(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	125(%rsp), %eax
	cmpb	29(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	126(%rsp), %eax
	cmpb	30(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movzbl	127(%rsp), %eax
	cmpb	31(%r12), %al
	jne	.LBB2_73
	#APP
	#NO_APP
	movl	$1, %eax
	jmp	.LBB2_74
.Lfunc_end2:
	.size	da_verify_cell, .Lfunc_end2-da_verify_cell
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	4
	.type	memcpy,@function
memcpy:
.Lfunc_begin3:
	.cfi_startproc
	movq	%rdi, %rax
	movl	%esi, %ecx
	orl	%eax, %ecx
	movl	%edx, %edi
	orl	%ecx, %edi
	testb	$7, %dil
	je	.LBB3_4
	testq	%rdx, %rdx
	je	.LBB3_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB3_3:
	movzbl	(%rsi,%rcx), %edi
	movb	%dil, (%rax,%rcx)
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB3_3
	jmp	.LBB3_7
.LBB3_4:
	testq	%rdx, %rdx
	je	.LBB3_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB3_6:
	movq	(%rsi,%rcx), %rdi
	movq	%rdi, (%rax,%rcx)
	addq	$8, %rcx
	#APP
	#NO_APP
	cmpq	%rdx, %rcx
	jb	.LBB3_6
.LBB3_7:
	retq
.Lfunc_end3:
	.size	memcpy, .Lfunc_end3-memcpy
	.cfi_endproc

	.section	.text.memmove,"ax",@progbits
	.globl	memmove
	.p2align	4
	.type	memmove,@function
memmove:
.Lfunc_begin4:
	.cfi_startproc
	movq	%rdi, %rax
	cmpq	%rsi, %rdi
	jbe	.LBB4_1
	testq	%rdx, %rdx
	je	.LBB4_7
	movq	%rdx, %rcx
	.p2align	4
.LBB4_6:
	movzbl	-1(%rsi,%rdx), %edi
	movb	%dil, -1(%rax,%rdx)
	#APP
	#NO_APP
	decq	%rcx
	movq	%rcx, %rdx
	jne	.LBB4_6
	jmp	.LBB4_7
.LBB4_1:
	testq	%rdx, %rdx
	je	.LBB4_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB4_3:
	movzbl	(%rsi,%rcx), %edi
	movb	%dil, (%rax,%rcx)
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB4_3
.LBB4_7:
	retq
.Lfunc_end4:
	.size	memmove, .Lfunc_end4-memmove
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	4
	.type	memset,@function
memset:
.Lfunc_begin5:
	.cfi_startproc
	movq	%rdi, %rax
	movl	%edx, %ecx
	orl	%eax, %ecx
	testb	$7, %cl
	je	.LBB5_4
	testq	%rdx, %rdx
	je	.LBB5_7
	xorl	%ecx, %ecx
	.p2align	4
.LBB5_3:
	movb	%sil, (%rax,%rcx)
	incq	%rcx
	#APP
	#NO_APP
	cmpq	%rcx, %rdx
	jne	.LBB5_3
	jmp	.LBB5_7
.LBB5_4:
	testq	%rdx, %rdx
	je	.LBB5_7
	movzbl	%sil, %esi
	movabsq	$72340172838076673, %rcx
	imulq	%rsi, %rcx
	xorl	%esi, %esi
	.p2align	4
.LBB5_6:
	movq	%rcx, (%rax,%rsi)
	addq	$8, %rsi
	#APP
	#NO_APP
	cmpq	%rdx, %rsi
	jb	.LBB5_6
.LBB5_7:
	retq
.Lfunc_end5:
	.size	memset, .Lfunc_end5-memset
	.cfi_endproc

	.section	.text.unlikely._RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler,"ax",@progbits
	.p2align	4
	.type	_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler,@function
_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler:
.Lfunc_begin6:
	.cfi_startproc
	pushq	%rax
	.cfi_def_cfa_offset 16
	callq	_RNvCs5fGHjzWXRav_7___rustc25___rdl_alloc_error_handler
.Lfunc_end6:
	.size	_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler, .Lfunc_end6-_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler
	.cfi_endproc

	.section	.text.unlikely._RNvCs5fGHjzWXRav_7___rustc25___rdl_alloc_error_handler,"ax",@progbits
	.p2align	4
	.type	_RNvCs5fGHjzWXRav_7___rustc25___rdl_alloc_error_handler,@function
_RNvCs5fGHjzWXRav_7___rustc25___rdl_alloc_error_handler:
.Lfunc_begin7:
	.file	1 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/alloc/src/alloc.rs"
	.loc	1 664 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp0:
	.loc	1 665 9 prologue_end
	callq	_RNvNtCs1gUZZmupoa8_4core9panicking18panic_nounwind_fmt
.Ltmp1:
.Lfunc_end7:
	.size	_RNvCs5fGHjzWXRav_7___rustc25___rdl_alloc_error_handler, .Lfunc_end7-_RNvCs5fGHjzWXRav_7___rustc25___rdl_alloc_error_handler
	.cfi_endproc

	.section	.text.unlikely._RNvNtCshUCiHv8I5f8_5alloc7raw_vec12handle_error,"ax",@progbits
	.p2align	4
	.type	_RNvNtCshUCiHv8I5f8_5alloc7raw_vec12handle_error,@function
_RNvNtCshUCiHv8I5f8_5alloc7raw_vec12handle_error:
.Lfunc_begin8:
	.file	2 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/alloc/src/raw_vec/mod.rs"
	.loc	2 887 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp2:
	.loc	2 890 38 prologue_end
	callq	_RNvNtCshUCiHv8I5f8_5alloc5alloc18handle_alloc_error
.Ltmp3:
.Lfunc_end8:
	.size	_RNvNtCshUCiHv8I5f8_5alloc7raw_vec12handle_error, .Lfunc_end8-_RNvNtCshUCiHv8I5f8_5alloc7raw_vec12handle_error
	.cfi_endproc

	.section	.text.unlikely._RNvNtCshUCiHv8I5f8_5alloc5alloc18handle_alloc_error,"ax",@progbits
	.p2align	4
	.type	_RNvNtCshUCiHv8I5f8_5alloc5alloc18handle_alloc_error,@function
_RNvNtCshUCiHv8I5f8_5alloc5alloc18handle_alloc_error:
.Lfunc_begin9:
	.loc	1 635 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp4:
	.loc	1 643 13 prologue_end
	callq	_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler
.Ltmp5:
.Lfunc_end9:
	.size	_RNvNtCshUCiHv8I5f8_5alloc5alloc18handle_alloc_error, .Lfunc_end9-_RNvNtCshUCiHv8I5f8_5alloc5alloc18handle_alloc_error
	.cfi_endproc

	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core9panicking18panic_nounwind_fmt,"ax",@progbits
	.p2align	4
	.type	_RNvNtCs1gUZZmupoa8_4core9panicking18panic_nounwind_fmt,@function
_RNvNtCs1gUZZmupoa8_4core9panicking18panic_nounwind_fmt:
.Lfunc_begin10:
	.file	3 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/panicking.rs"
	.loc	3 95 0
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
.Ltmp6:
	.loc	3 122 22 prologue_end
	callq	_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind
.Ltmp7:
.Lfunc_end10:
	.size	_RNvNtCs1gUZZmupoa8_4core9panicking18panic_nounwind_fmt, .Lfunc_end10-_RNvNtCs1gUZZmupoa8_4core9panicking18panic_nounwind_fmt
	.cfi_endproc
	.file	4 "/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67" "library/core/src/intrinsics/mod.rs"

	.section	.text._RNvCsndc0WgnAaH_9keccak2568keccak_f,"ax",@progbits
	.p2align	4
	.type	_RNvCsndc0WgnAaH_9keccak2568keccak_f,@function
_RNvCsndc0WgnAaH_9keccak2568keccak_f:
.Lfunc_begin11:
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
.LBB11_1:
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
	leaq	.Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5(%rip), %r15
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
	leaq	.Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5(%rip), %rsi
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
	jne	.LBB11_1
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
.Lfunc_end11:
	.size	_RNvCsndc0WgnAaH_9keccak2568keccak_f, .Lfunc_end11-_RNvCsndc0WgnAaH_9keccak2568keccak_f
	.cfi_endproc

	.section	.text._RNvCsndc0WgnAaH_9keccak25615hash_from_state,"ax",@progbits
	.p2align	4
	.type	_RNvCsndc0WgnAaH_9keccak25615hash_from_state,@function
_RNvCsndc0WgnAaH_9keccak25615hash_from_state:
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
	subq	$440, %rsp
	.cfi_def_cfa_offset 496
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdx, %r15
	movq	%rsi, %r12
	movq	%rdi, 296(%rsp)
	leaq	96(%rsp), %rdi
	movl	$200, %edx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movl	%r15d, %eax
	movl	$4042322161, %ecx
	imulq	%rax, %rcx
	shrq	$39, %rcx
	movl	%ecx, %eax
	shll	$7, %ecx
	leal	(%rcx,%rax,8), %eax
	movl	%r15d, %r14d
	subl	%eax, %r14d
	subq	%r14, %r15
	leaq	(%r12,%r15), %r15
	jne	.LBB12_2
	movq	$0, 88(%rsp)
	movq	$0, 80(%rsp)
	movq	$0, 72(%rsp)
	movq	$0, 64(%rsp)
	movq	$0, 56(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 32(%rsp)
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 8(%rsp)
	movq	$0, 48(%rsp)
	xorl	%ebx, %ebx
	xorl	%r13d, %r13d
	xorl	%ebp, %ebp
	jmp	.LBB12_5
.LBB12_2:
	leaq	96(%rsp), %r13
	.p2align	4
.LBB12_3:
	movq	(%r12), %rax
	xorq	%rax, 96(%rsp)
	movq	8(%r12), %rax
	xorq	%rax, 104(%rsp)
	movq	16(%r12), %rax
	xorq	%rax, 112(%rsp)
	movq	24(%r12), %rax
	xorq	%rax, 120(%rsp)
	movq	32(%r12), %rax
	xorq	%rax, 128(%rsp)
	movq	40(%r12), %rax
	xorq	%rax, 136(%rsp)
	movq	48(%r12), %rax
	xorq	%rax, 144(%rsp)
	movq	56(%r12), %rax
	xorq	%rax, 152(%rsp)
	movq	64(%r12), %rax
	xorq	%rax, 160(%rsp)
	movq	72(%r12), %rax
	xorq	%rax, 168(%rsp)
	movq	80(%r12), %rax
	xorq	%rax, 176(%rsp)
	movq	88(%r12), %rax
	xorq	%rax, 184(%rsp)
	movq	96(%r12), %rax
	xorq	%rax, 192(%rsp)
	movq	104(%r12), %rax
	xorq	%rax, 200(%rsp)
	movq	112(%r12), %rax
	xorq	%rax, 208(%rsp)
	movq	120(%r12), %rax
	xorq	%rax, 216(%rsp)
	movq	128(%r12), %rax
	xorq	%rax, 224(%rsp)
	movq	%r13, %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	addq	$136, %r12
	cmpq	%r15, %r12
	jne	.LBB12_3
	movq	96(%rsp), %rbp
	movq	104(%rsp), %r13
	movq	112(%rsp), %rbx
	movq	120(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	128(%rsp), %rax
	movq	%rax, 16(%rsp)
	movq	136(%rsp), %rax
	movq	%rax, 24(%rsp)
	movq	144(%rsp), %rax
	movq	%rax, 32(%rsp)
	movq	152(%rsp), %rax
	movq	%rax, 40(%rsp)
	movq	160(%rsp), %rax
	movq	%rax, 56(%rsp)
	movq	168(%rsp), %rax
	movq	%rax, 64(%rsp)
	movq	176(%rsp), %rax
	movq	%rax, 72(%rsp)
	movq	184(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	192(%rsp), %rax
	movq	%rax, 88(%rsp)
	movq	200(%rsp), %rax
	movq	%rax, 48(%rsp)
.LBB12_5:
	leaq	304(%rsp), %r12
	movl	$136, %edx
	movq	%r12, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	movq	%r12, %rdi
	movq	%r15, %rsi
	movq	%r14, %rdx
	callq	*memcpy@GOTPCREL(%rip)
	xorb	$1, 304(%rsp,%r14)
	xorb	$-128, 439(%rsp)
	xorq	304(%rsp), %rbp
	movq	%rbp, 96(%rsp)
	xorq	312(%rsp), %r13
	movq	%r13, 104(%rsp)
	xorq	320(%rsp), %rbx
	movq	8(%rsp), %rax
	xorq	328(%rsp), %rax
	movq	%rbx, 112(%rsp)
	movq	%rax, 120(%rsp)
	movq	16(%rsp), %rax
	xorq	336(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	24(%rsp), %rax
	xorq	344(%rsp), %rax
	movq	%rax, 136(%rsp)
	movq	32(%rsp), %rcx
	xorq	352(%rsp), %rcx
	movq	40(%rsp), %rax
	xorq	360(%rsp), %rax
	movq	%rcx, 144(%rsp)
	movq	%rax, 152(%rsp)
	movq	56(%rsp), %rax
	xorq	368(%rsp), %rax
	movq	%rax, 160(%rsp)
	movq	64(%rsp), %rax
	xorq	376(%rsp), %rax
	movq	%rax, 168(%rsp)
	movq	72(%rsp), %rcx
	xorq	384(%rsp), %rcx
	movq	80(%rsp), %rax
	xorq	392(%rsp), %rax
	movq	%rcx, 176(%rsp)
	movq	%rax, 184(%rsp)
	movq	88(%rsp), %rax
	xorq	400(%rsp), %rax
	movq	%rax, 192(%rsp)
	movq	48(%rsp), %rax
	xorq	408(%rsp), %rax
	movq	%rax, 200(%rsp)
	movq	416(%rsp), %rax
	xorq	%rax, 208(%rsp)
	movq	424(%rsp), %rax
	xorq	%rax, 216(%rsp)
	movq	432(%rsp), %rax
	xorq	%rax, 224(%rsp)
	leaq	96(%rsp), %rdi
	callq	_RNvCsndc0WgnAaH_9keccak2568keccak_f
	movq	120(%rsp), %rax
	movq	296(%rsp), %rdx
	movq	%rax, 24(%rdx)
	movq	112(%rsp), %rax
	movq	%rax, 16(%rdx)
	movq	96(%rsp), %rax
	movq	104(%rsp), %rcx
	movq	%rcx, 8(%rdx)
	movq	%rax, (%rdx)
	addq	$440, %rsp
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
.Lfunc_end12:
	.size	_RNvCsndc0WgnAaH_9keccak25615hash_from_state, .Lfunc_end12-_RNvCsndc0WgnAaH_9keccak25615hash_from_state
	.cfi_endproc

	.section	.text.memcmp,"ax",@progbits
	.globl	memcmp
	.p2align	4
	.type	memcmp,@function
memcmp:
.Lfunc_begin13:
	.cfi_startproc
	jmpq	*bcmp@GOTPCREL(%rip)
.Lfunc_end13:
	.size	memcmp, .Lfunc_end13-memcmp
	.cfi_endproc

	.type	_RNvNtCslh6cf4hIgpZ_2da4bump5ARENA,@object
	.section	.bss._RNvNtCslh6cf4hIgpZ_2da4bump5ARENA,"aw",@nobits
	.p2align	12, 0x0
_RNvNtCslh6cf4hIgpZ_2da4bump5ARENA:
	.zero	67108872
	.zero	4088
	.size	_RNvNtCslh6cf4hIgpZ_2da4bump5ARENA, 67112960

	.type	.Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5,@object
	.section	.rodata..Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5,"a",@progbits
	.p2align	3, 0x0
.Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5, 192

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
	.byte	5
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
	.byte	110
	.byte	14
	.byte	3
	.byte	14
	.byte	58
	.byte	11
	.byte	59
	.byte	5
	.ascii	"\207\001"
	.byte	25
	.byte	32
	.byte	11
	.byte	0
	.byte	0
	.byte	5
	.byte	46
	.byte	1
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
	.byte	6
	.byte	29
	.byte	0
	.byte	49
	.byte	19
	.byte	17
	.byte	1
	.byte	18
	.byte	6
	.byte	88
	.byte	11
	.byte	89
	.byte	5
	.byte	87
	.byte	11
	.byte	0
	.byte	0
	.byte	7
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
	.byte	18
	.byte	6
	.byte	0
	.byte	0
	.byte	8
	.byte	46
	.byte	1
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
	.long	.Linfo_string3
	.byte	2
	.long	.Linfo_string4
	.byte	3
	.quad	.Lfunc_begin7
	.long	.Lfunc_end7-.Lfunc_begin7
	.byte	1
	.byte	86
	.long	.Linfo_string15
	.long	.Linfo_string16
	.byte	1
	.short	664
	.byte	3


	.byte	0
	.byte	2
	.long	.Linfo_string6
	.byte	4
	.long	.Linfo_string7
	.long	.Linfo_string8
	.byte	1
	.short	641

	.byte	1
	.byte	0
	.byte	5
	.quad	.Lfunc_begin9
	.long	.Lfunc_end9-.Lfunc_begin9
	.byte	1
	.byte	86
	.long	.Linfo_string19
	.long	.Linfo_string6
	.byte	1
	.short	635
	.byte	3


	.byte	6
	.long	90
	.quad	.Ltmp4
	.long	.Ltmp5-.Ltmp4
	.byte	1
	.short	649
	.byte	9
	.byte	0
	.byte	0
	.byte	2
	.long	.Linfo_string5
	.byte	3
	.quad	.Lfunc_begin8
	.long	.Lfunc_end8-.Lfunc_begin8
	.byte	1
	.byte	86
	.long	.Linfo_string17
	.long	.Linfo_string18
	.byte	2
	.short	887
	.byte	3


	.byte	0
	.byte	0
	.byte	0
.Ldebug_info_end0:
.Lcu_begin1:
	.long	.Ldebug_info_end1-.Ldebug_info_start1
.Ldebug_info_start1:
	.short	4
	.long	.debug_abbrev
	.byte	8
	.byte	7
	.long	.Linfo_string0
	.short	28
	.long	.Linfo_string9
	.long	.Lline_table_start0
	.long	.Linfo_string2
	.quad	.Lfunc_begin10
	.long	.Lfunc_end10-.Lfunc_begin10
	.byte	2
	.long	.Linfo_string10
	.byte	2
	.long	.Linfo_string11
	.byte	2
	.long	.Linfo_string12
	.byte	4
	.long	.Linfo_string13
	.long	.Linfo_string14
	.byte	4
	.short	2623

	.byte	1
	.byte	0
	.byte	8
	.quad	.Lfunc_begin10
	.long	.Lfunc_end10-.Lfunc_begin10
	.byte	1
	.byte	86
	.long	.Linfo_string20
	.long	.Linfo_string12
	.byte	3
	.byte	95
	.byte	3


	.byte	6
	.long	57
	.quad	.Ltmp6
	.long	.Ltmp7-.Ltmp6
	.byte	4
	.short	2636
	.byte	9
	.byte	0
	.byte	0
	.byte	0
	.byte	0
.Ldebug_info_end1:
	.section	.text.unlikely._RNvCs5fGHjzWXRav_7___rustc25___rdl_alloc_error_handler,"ax",@progbits
.Lsec_end0:
	.section	.text.unlikely._RNvNtCshUCiHv8I5f8_5alloc7raw_vec12handle_error,"ax",@progbits
.Lsec_end1:
	.section	.text.unlikely._RNvNtCshUCiHv8I5f8_5alloc5alloc18handle_alloc_error,"ax",@progbits
.Lsec_end2:
	.section	.text.unlikely._RNvNtCs1gUZZmupoa8_4core9panicking18panic_nounwind_fmt,"ax",@progbits
.Lsec_end3:
	.section	.debug_aranges,"",@progbits
	.long	76
	.short	2
	.long	.Lcu_begin0
	.byte	8
	.byte	0
	.zero	4,255
	.quad	.Lfunc_begin7
	.quad	.Lsec_end0-.Lfunc_begin7
	.quad	.Lfunc_begin8
	.quad	.Lsec_end1-.Lfunc_begin8
	.quad	.Lfunc_begin9
	.quad	.Lsec_end2-.Lfunc_begin9
	.quad	0
	.quad	0
	.long	44
	.short	2
	.long	.Lcu_begin1
	.byte	8
	.byte	0
	.zero	4,255
	.quad	.Lfunc_begin10
	.quad	.Lsec_end3-.Lfunc_begin10
	.quad	0
	.quad	0
	.section	.debug_ranges,"",@progbits
.Ldebug_ranges0:
	.quad	.Lfunc_begin7
	.quad	.Lfunc_end7
	.quad	.Lfunc_begin8
	.quad	.Lfunc_end8
	.quad	.Lfunc_begin9
	.quad	.Lfunc_end9
	.quad	0
	.quad	0
	.section	.debug_str,"MS",@progbits,1
.Linfo_string0:
	.asciz	"clang LLVM (rustc version 1.99.1 (58cf8f9c3 2026-10-13))"
.Linfo_string1:
	.asciz	"/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67/library/alloc/src/lib.rs/@/alloc.d0a56055437745c0-cgu.0"
.Linfo_string2:
	.asciz	"/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67"
.Linfo_string3:
	.asciz	"alloc"
.Linfo_string4:
	.asciz	"__alloc_error_handler"
.Linfo_string5:
	.asciz	"raw_vec"
.Linfo_string6:
	.asciz	"handle_alloc_error"
.Linfo_string7:
	.asciz	"_RNvNvNtCshUCiHv8I5f8_5alloc5alloc18handle_alloc_error8rt_error"
.Linfo_string8:
	.asciz	"rt_error"
.Linfo_string9:
	.asciz	"/rustc/58cf8f9c35b355199727627d07ae34a4e2846d67/library/core/src/lib.rs/@/core.ed37fd7903368ee-cgu.0"
.Linfo_string10:
	.asciz	"core"
.Linfo_string11:
	.asciz	"panicking"
.Linfo_string12:
	.asciz	"panic_nounwind_fmt"
.Linfo_string13:
	.asciz	"_RNvNvNtCs1gUZZmupoa8_4core9panicking18panic_nounwind_fmt7runtime"
.Linfo_string14:
	.asciz	"runtime"
.Linfo_string15:
	.asciz	"_RNvCs5fGHjzWXRav_7___rustc25___rdl_alloc_error_handler"
.Linfo_string16:
	.asciz	"__rdl_alloc_error_handler"
.Linfo_string17:
	.asciz	"_RNvNtCshUCiHv8I5f8_5alloc7raw_vec12handle_error"
.Linfo_string18:
	.asciz	"handle_error"
.Linfo_string19:
	.asciz	"_RNvNtCshUCiHv8I5f8_5alloc5alloc18handle_alloc_error"
.Linfo_string20:
	.asciz	"_RNvNtCs1gUZZmupoa8_4core9panicking18panic_nounwind_fmt"
	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
	.section	.debug_line,"",@progbits
.Lline_table_start0:

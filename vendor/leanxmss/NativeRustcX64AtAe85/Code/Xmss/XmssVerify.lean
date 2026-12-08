module

public import NativeRustcX64AtAe85.Code.Xmss.XmssVerify.Names
public import Kraken.X64.Syntax
public import NativeRustcX64AtAe85.Infix

/-!
# `xmss_verify` as rustc compiles it

Its basic blocks `b0` to `b25`, its code `code` and each block's index in it (`b<k>_in_code`).
-/

namespace NativeRustcX64AtAe85.Xmss.XmssVerify

@[expose] public section

/-- Block 0, at `xmss_verify`. -/
def b0 : List Directive := [
  @Kraken.Directive.label Instr ConstExpr "xmss_verify",  -- xmss_verify:
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64))))),  -- pushq %rbp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64))))),  -- pushq %r15
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r14 Width.W64))))),  -- pushq %r14
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64))))),  -- pushq %r13
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64))))),  -- pushq %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- pushq %rbx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.sub Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsp Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (3288 : Int64))))),  -- subq $3288, %rsp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64))))),  -- movq %rsi, %rbx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rbp Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (32 : Int64))))),  -- leaq 32(%rsp), %rbp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rdi)) (@Option.none AddrIndex) (ConstExpr.int64 (16 : Int64))))))),  -- movq 16(%rdi), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rdi)) (@Option.none AddrIndex) (ConstExpr.int64 (24 : Int64))))))),  -- movq 24(%rdi), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (40 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))))),  -- movq %rcx, 40(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (32 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- movq %rax, 32(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rdi)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64))))))),  -- movq (%rdi), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rdi)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64))))))),  -- movq 8(%rdi), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (16 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- movq %rax, 16(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (24 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))))),  -- movq %rcx, 24(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rax Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rdx)) (@Option.none AddrIndex) (ConstExpr.int64 (4 : Int64))))),  -- leaq 4(%rdx), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- movq %rax, 112(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (120 : Int64)))) (@Operand.imm Width.W64 (ConstExpr.int64 (2400 : Int64))))),  -- movq $2400, 120(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r13 Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.mem Width.W32 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rdx)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64))))))),  -- movl (%rdx), %r13d
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.r12 Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (884 : Int64))))),  -- leaq 884(%rsp), %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.r15 Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64))))),  -- leaq 112(%rsp), %r15
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64))))),  -- movq %r12, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64))))),  -- movq %r15, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read") ConstExpr.after_current_instruction))))  -- callq _RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read
]

/-- Block 1, after the branch or call ending block 0. -/
def b1 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rdi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (2084 : Int64))))),  -- leaq 2084(%rsp), %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64))))),  -- movq %r15, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read") ConstExpr.after_current_instruction))))  -- callq _RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read
]

/-- Block 2, after the branch or call ending block 1. -/
def b2 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.mem Width.W32 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (3284 : Int64)))) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r13 Width.W32))))),  -- movl %r13d, 3284(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rax Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (2068 : Int64))))),  -- leaq 2068(%rsp), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.r10 Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (1140 : Int64))))),  -- leaq 1140(%rsp), %r10
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rdi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64))))),  -- leaq 112(%rsp), %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r9 Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (32 : Int64))))),  -- movl $32, %r9d
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64))))),  -- movq %rbp, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.xor Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32))))),  -- xorl %edx, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64))))),  -- movq %r13, %r15
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r13 Width.W32))))),  -- movl %r13d, %ecx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r8 Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- movq %rbx, %r8
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r10 Width.W64))))),  -- pushq %r10
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- pushq %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf") ConstExpr.after_current_instruction))))  -- callq _RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf
]

/-- Block 3, after the branch or call ending block 2. -/
def b3 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.add Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsp Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (16 : Int64))))),  -- addq $16, %rsp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W8 (@Operation.cmp Width.W8 (@RegOrMem.mem Width.W8 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64)))) (@Operand.imm Width.W8 (ConstExpr.int64 (1 : Int64))))),  -- cmpb $1, 112(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz ".LXmssVerify_8"))  -- jne .LXmssVerify_8
]

/-- Block 4, after the branch or call ending block 3. -/
def b4 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rsi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (113 : Int64))))),  -- leaq 113(%rsp), %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rdi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (462 : Int64))))),  -- leaq 462(%rsp), %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (74 : Int64))))),  -- movl $74, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.mem (AddrExpr.mk (@Option.some RegOrRip RegOrRip.rip) (@Option.none AddrIndex) (ConstExpr.sub (ConstExpr.gotSlot "memcpy") ConstExpr.after_current_instruction)))))  -- callq *memcpy@GOTPCREL(%rip)
]

/-- Block 5, after the branch or call ending block 4. -/
def b5 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.xor Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rbp Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rbp Width.W32))))),  -- xorl %ebp, %ebp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rbx Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64))))),  -- leaq 112(%rsp), %rbx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.nopalign Width.W64 (16 : Nat) (@Option.none Nat)))  -- .align 16
]

/-- Block 6, at `.LXmssVerify_2`. -/
def b6 : List Directive := [
  @Kraken.Directive.label Instr ConstExpr ".LXmssVerify_2",  -- .LXmssVerify_2:
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.r14 Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (520 : Int64))))),  -- leaq 520(%rsp), %r14
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.r14)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64))))))),  -- movq (%r14), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.r14)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64))))))),  -- movq 8(%r14), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (88 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))))),  -- movq %rcx, 88(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (80 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- movq %rax, 80(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (1 : Int64))))),  -- movl $1, %eax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rbp Width.W32))))),  -- movl %ebp, %ecx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.shl Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) ShiftCountExpr.cl)),  -- shlq %cl, %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.test Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r15 Width.W32))))),  -- testl %r15d, %eax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64))))),  -- movq %r12, %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rcx Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (80 : Int64))))),  -- leaq 80(%rsp), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.cmovcc Width.W64 CondCode.z (Reg.low Reg64.rax Width.W64) (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)))),  -- cmoveq %rcx, %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.cmovcc Width.W64 CondCode.z (Reg.low Reg64.rcx Width.W64) (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64)))),  -- cmoveq %r12, %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rax)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64))))))),  -- movq (%rax), %rdx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rax)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64))))))),  -- movq 8(%rax), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (56 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- movq %rax, 56(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (48 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64))))),  -- movq %rdx, 48(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rcx)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64))))))),  -- movq (%rcx), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rcx)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64))))))),  -- movq 8(%rcx), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rsi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (64 : Int64))))),  -- leaq 64(%rsp), %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsi)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))))),  -- movq %rcx, 8(%rsi)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.inc Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64)))),  -- incq %rbp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64))))),  -- movq %r15, %rdx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rbp Width.W32))))),  -- movl %ebp, %ecx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.shr Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64)) ShiftCountExpr.cl)),  -- shrq %cl, %rdx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsi)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- movq %rax, (%rsi)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.mem Width.W32 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64)))) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32))))),  -- movl %edx, (%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rbp Width.W32))))),  -- movl %ebp, %eax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.shr Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32)) (ShiftCountExpr.imm8 (ConstExpr.int64 (16 : Int64))))),  -- shrl $16, %eax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W8 (@Operation.mov Width.W8 (@RegOrMem.mem Width.W8 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (6 : Int64)))) (@Operand.regOrMem Width.W8 (@RegOrMem.reg Width.W8 (Reg.low Reg64.rax Width.W8))))),  -- movb %al, 6(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W16 (@Operation.mov Width.W16 (@RegOrMem.mem Width.W16 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (4 : Int64)))) (@Operand.regOrMem Width.W16 (@RegOrMem.reg Width.W16 (Reg.low Reg64.rbp Width.W16))))),  -- movw %bp, 4(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W8 (@Operation.mov Width.W8 (@RegOrMem.mem Width.W8 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (7 : Int64)))) (@Operand.imm Width.W8 (ConstExpr.int64 (3 : Int64))))),  -- movb $3, 7(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64)))) (@Operand.imm Width.W64 (ConstExpr.int64 (0 : Int64))))),  -- movq $0, 8(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (344 : Int64))))),  -- movl $344, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- movq %rbx, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.xor Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rsi Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rsi Width.W32))))),  -- xorl %esi, %esi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.mem (AddrExpr.mk (@Option.some RegOrRip RegOrRip.rip) (@Option.none AddrIndex) (ConstExpr.sub (ConstExpr.gotSlot "memset") ConstExpr.after_current_instruction)))))  -- callq *memset@GOTPCREL(%rip)
]

/-- Block 7, after the branch or call ending block 6. -/
def b7 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (16 : Int64))))),  -- movl $16, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- movq %rbx, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rsi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (32 : Int64))))),  -- leaq 32(%rsp), %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update") ConstExpr.after_current_instruction))))  -- callq _RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
]

/-- Block 8, after the branch or call ending block 7. -/
def b8 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (16 : Int64))))),  -- movl $16, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- movq %rbx, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsp Width.W64))))),  -- movq %rsp, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update") ConstExpr.after_current_instruction))))  -- callq _RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
]

/-- Block 9, after the branch or call ending block 8. -/
def b9 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (344 : Int64))))),  -- movl $344, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.r13 Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (536 : Int64))))),  -- leaq 536(%rsp), %r13
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64))))),  -- movq %r13, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- movq %rbx, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.mem (AddrExpr.mk (@Option.some RegOrRip RegOrRip.rip) (@Option.none AddrIndex) (ConstExpr.sub (ConstExpr.gotSlot "memcpy") ConstExpr.after_current_instruction)))))  -- callq *memcpy@GOTPCREL(%rip)
]

/-- Block 10, after the branch or call ending block 9. -/
def b10 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (32 : Int64))))),  -- movl $32, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64))))),  -- movq %r13, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rsi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (48 : Int64))))),  -- leaq 48(%rsp), %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update") ConstExpr.after_current_instruction))))  -- callq _RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
]

/-- Block 11, after the branch or call ending block 10. -/
def b11 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- movq %rbx, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64))))),  -- movq %r13, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize") ConstExpr.after_current_instruction))))  -- callq _RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
]

/-- Block 12, after the branch or call ending block 11. -/
def b12 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64))))))),  -- movq 112(%rsp), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (120 : Int64))))))),  -- movq 120(%rsp), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.r14)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))))),  -- movq %rcx, 8(%r14)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.r14)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- movq %rax, (%r14)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.add Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (16 : Int64))))),  -- addq $16, %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.cmp Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (16 : Int64))))),  -- cmpq $16, %rbp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz ".LXmssVerify_2"))  -- jne .LXmssVerify_2
]

/-- Block 13, after the branch or call ending block 12. -/
def b13 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.shr Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r15 Width.W32)) (ShiftCountExpr.imm8 (ConstExpr.int64 (16 : Int64))))),  -- shrl $16, %r15d
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rax Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (3268 : Int64))))),  -- leaq 3268(%rsp), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.r10 Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (2340 : Int64))))),  -- leaq 2340(%rsp), %r10
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rdi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64))))),  -- leaq 112(%rsp), %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r12 Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (1 : Int64))))),  -- movl $1, %r12d
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (1 : Int64))))),  -- movl $1, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r9 Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (16 : Int64))))),  -- movl $16, %r9d
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rsi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (32 : Int64))))),  -- leaq 32(%rsp), %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.r8 Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (520 : Int64))))),  -- leaq 520(%rsp), %r8
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r15 Width.W32))))),  -- movl %r15d, %ecx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r10 Width.W64))))),  -- pushq %r10
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.push Width.W64 (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- pushq %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf") ConstExpr.after_current_instruction))))  -- callq _RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf
]

/-- Block 14, after the branch or call ending block 13. -/
def b14 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.add Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsp Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (16 : Int64))))),  -- addq $16, %rsp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W8 (@Operation.cmp Width.W8 (@RegOrMem.mem Width.W8 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64)))) (@Operand.imm Width.W8 (ConstExpr.int64 (1 : Int64))))),  -- cmpb $1, 112(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz ".LXmssVerify_8"))  -- jne .LXmssVerify_8
]

/-- Block 15, after the branch or call ending block 14. -/
def b15 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (171 : Int64))))))),  -- movq 171(%rsp), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (179 : Int64))))))),  -- movq 179(%rsp), %rdx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r13 Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r15 Width.W32))))),  -- movl %r15d, %r13d
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.r15 Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64))))),  -- leaq 112(%rsp), %r15
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rbx Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (536 : Int64))))),  -- leaq 536(%rsp), %rbx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rbp Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (80 : Int64))))),  -- leaq 80(%rsp), %rbp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.r14 Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (2084 : Int64))))),  -- leaq 2084(%rsp), %r14
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.nopalign Width.W64 (16 : Nat) (@Option.none Nat)))  -- .align 16
]

/-- Block 16, at `.LXmssVerify_5`. -/
def b16 : List Directive := [
  @Kraken.Directive.label Instr ConstExpr ".LXmssVerify_5",  -- .LXmssVerify_5:
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (80 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))))),  -- movq %rcx, 80(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (88 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64))))),  -- movq %rdx, 88(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.lea Width.W32 (Reg.low Reg64.rcx Width.W32) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.r12)) (@Option.none AddrIndex) (ConstExpr.int64 (-1 : Int64))))),  -- leal -1(%r12), %ecx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (1 : Int64))))),  -- movl $1, %eax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.shl Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) ShiftCountExpr.cl)),  -- shlq %cl, %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.test Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r13 Width.W32))))),  -- testl %r13d, %eax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r14 Width.W64))))),  -- movq %r14, %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.cmovcc Width.W64 CondCode.z (Reg.low Reg64.rax Width.W64) (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64)))),  -- cmoveq %rbp, %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64))))),  -- movq %rbp, %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.cmovcc Width.W64 CondCode.z (Reg.low Reg64.rcx Width.W64) (@RegOrMem.reg Width.W64 (Reg.low Reg64.r14 Width.W64)))),  -- cmoveq %r14, %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rax)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64))))))),  -- movq (%rax), %rdx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rax)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64))))))),  -- movq 8(%rax), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (56 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- movq %rax, 56(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (48 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64))))),  -- movq %rdx, 48(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rcx)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64))))))),  -- movq (%rcx), %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rcx)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64))))))),  -- movq 8(%rcx), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rdx Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (64 : Int64))))),  -- leaq 64(%rsp), %rdx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rdx)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))))),  -- movq %rcx, 8(%rdx)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rdx)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64)))) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64))))),  -- movq %rax, (%rdx)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64))))),  -- movq %r13, %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r12 Width.W32))))),  -- movl %r12d, %ecx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.shr Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rax Width.W64)) ShiftCountExpr.cl)),  -- shrq %cl, %rax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.r12 Width.W32))))),  -- movl %r12d, %ecx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.or Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (8388608 : Int64))))),  -- orl $8388608, %ecx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.mem Width.W32 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (0 : Int64)))) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32))))),  -- movl %eax, (%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.shr Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rcx Width.W32)) (ShiftCountExpr.imm8 (ConstExpr.int64 (16 : Int64))))),  -- shrl $16, %ecx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W8 (@Operation.mov Width.W8 (@RegOrMem.mem Width.W8 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (6 : Int64)))) (@Operand.regOrMem Width.W8 (@RegOrMem.reg Width.W8 (Reg.low Reg64.rcx Width.W8))))),  -- movb %cl, 6(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W16 (@Operation.mov Width.W16 (@RegOrMem.mem Width.W16 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (4 : Int64)))) (@Operand.regOrMem Width.W16 (@RegOrMem.reg Width.W16 (Reg.low Reg64.r12 Width.W16))))),  -- movw %r12w, 4(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W8 (@Operation.mov Width.W8 (@RegOrMem.mem Width.W8 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (7 : Int64)))) (@Operand.imm Width.W8 (ConstExpr.int64 (3 : Int64))))),  -- movb $3, 7(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (8 : Int64)))) (@Operand.imm Width.W64 (ConstExpr.int64 (0 : Int64))))),  -- movq $0, 8(%rsp)
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (344 : Int64))))),  -- movl $344, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64))))),  -- movq %r15, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.xor Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rsi Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rsi Width.W32))))),  -- xorl %esi, %esi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.mem (AddrExpr.mk (@Option.some RegOrRip RegOrRip.rip) (@Option.none AddrIndex) (ConstExpr.sub (ConstExpr.gotSlot "memset") ConstExpr.after_current_instruction)))))  -- callq *memset@GOTPCREL(%rip)
]

/-- Block 17, after the branch or call ending block 16. -/
def b17 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (16 : Int64))))),  -- movl $16, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64))))),  -- movq %r15, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rsi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (32 : Int64))))),  -- leaq 32(%rsp), %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update") ConstExpr.after_current_instruction))))  -- callq _RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
]

/-- Block 18, after the branch or call ending block 17. -/
def b18 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (16 : Int64))))),  -- movl $16, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64))))),  -- movq %r15, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsp Width.W64))))),  -- movq %rsp, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update") ConstExpr.after_current_instruction))))  -- callq _RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
]

/-- Block 19, after the branch or call ending block 18. -/
def b19 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (344 : Int64))))),  -- movl $344, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- movq %rbx, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64))))),  -- movq %r15, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.mem (AddrExpr.mk (@Option.some RegOrRip RegOrRip.rip) (@Option.none AddrIndex) (ConstExpr.sub (ConstExpr.gotSlot "memcpy") ConstExpr.after_current_instruction)))))  -- callq *memcpy@GOTPCREL(%rip)
]

/-- Block 20, after the branch or call ending block 19. -/
def b20 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.mov Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rdx Width.W32)) (@Operand.imm Width.W32 (ConstExpr.int64 (32 : Int64))))),  -- movl $32, %edx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- movq %rbx, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.lea Width.W64 (Reg.low Reg64.rsi Width.W64) (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (48 : Int64))))),  -- leaq 48(%rsp), %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update") ConstExpr.after_current_instruction))))  -- callq _RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update
]

/-- Block 21, after the branch or call ending block 20. -/
def b21 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64))))),  -- movq %r15, %rdi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsi Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64))))),  -- movq %rbx, %rsi
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.call Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize") ConstExpr.after_current_instruction))))  -- callq _RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize
]

/-- Block 22, after the branch or call ending block 21. -/
def b22 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (112 : Int64))))))),  -- movq 112(%rsp), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.mov Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (120 : Int64))))))),  -- movq 120(%rsp), %rdx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.inc Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64)))),  -- incq %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.add Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r14 Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (16 : Int64))))),  -- addq $16, %r14
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.cmp Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (17 : Int64))))),  -- cmpq $17, %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.jcc Width.W64 CondCode.nz ".LXmssVerify_5"))  -- jne .LXmssVerify_5
]

/-- Block 23, after the branch or call ending block 22. -/
def b23 : List Directive := [
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.xor Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (16 : Int64))))))),  -- xorq 16(%rsp), %rcx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.xor Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.mem Width.W64 (AddrExpr.mk (@Option.some RegOrRip (RegOrRip.reg Reg64.rsp)) (@Option.none AddrIndex) (ConstExpr.int64 (24 : Int64))))))),  -- xorq 24(%rsp), %rdx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.xor Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32))))),  -- xorl %eax, %eax
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.or Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rdx Width.W64)) (@Operand.regOrMem Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rcx Width.W64))))),  -- orq %rcx, %rdx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W8 (@Operation.setcc Width.W8 CondCode.z (@RegOrMem.reg Width.W8 (Reg.low Reg64.rax Width.W8)))),  -- sete %al
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.jmp Width.W64 (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label ".LXmssVerify_7") ConstExpr.after_current_instruction))))  -- jmp .LXmssVerify_7
]

/-- Block 24, at `.LXmssVerify_8`. -/
def b24 : List Directive := [
  @Kraken.Directive.label Instr ConstExpr ".LXmssVerify_8",  -- .LXmssVerify_8:
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W32 (@Operation.xor Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32)) (@Operand.regOrMem Width.W32 (@RegOrMem.reg Width.W32 (Reg.low Reg64.rax Width.W32)))))  -- xorl %eax, %eax
]

/-- Block 25, at `.LXmssVerify_7`. -/
def b25 : List Directive := [
  @Kraken.Directive.label Instr ConstExpr ".LXmssVerify_7",  -- .LXmssVerify_7:
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.add Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rsp Width.W64)) (@Operand.imm Width.W64 (ConstExpr.int64 (3288 : Int64))))),  -- addq $3288, %rsp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbx Width.W64)))),  -- popq %rbx
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r12 Width.W64)))),  -- popq %r12
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r13 Width.W64)))),  -- popq %r13
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r14 Width.W64)))),  -- popq %r14
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.r15 Width.W64)))),  -- popq %r15
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.pop Width.W64 (@RegOrMem.reg Width.W64 (Reg.low Reg64.rbp Width.W64)))),  -- popq %rbp
  @Kraken.Directive.instr Instr ConstExpr (Instr.regular Width.W64 Width.W64 (@Operation.ret Width.W64))  -- retq
]

/-- The function's code: its blocks in order. -/
def code : List Directive := List.flatten [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25]

def codeLength : Nat := 219

def b0Offset : Nat := 0

def b0Length : Nat := 27

def b0End : Nat := 27

def b1Offset : Nat := 27

def b1Length : Nat := 3

def b1End : Nat := 30

def b2Offset : Nat := 30

def b2Length : Nat := 13

def b2End : Nat := 43

def b3Offset : Nat := 43

def b3Length : Nat := 3

def b3End : Nat := 46

def b4Offset : Nat := 46

def b4Length : Nat := 4

def b4End : Nat := 50

def b5Offset : Nat := 50

def b5Length : Nat := 3

def b5End : Nat := 53

def b6Offset : Nat := 53

def b6Length : Nat := 38

def b6End : Nat := 91

def b7Offset : Nat := 91

def b7Length : Nat := 4

def b7End : Nat := 95

def b8Offset : Nat := 95

def b8Length : Nat := 4

def b8End : Nat := 99

def b9Offset : Nat := 99

def b9Length : Nat := 5

def b9End : Nat := 104

def b10Offset : Nat := 104

def b10Length : Nat := 4

def b10End : Nat := 108

def b11Offset : Nat := 108

def b11Length : Nat := 3

def b11End : Nat := 111

def b12Offset : Nat := 111

def b12Length : Nat := 7

def b12End : Nat := 118

def b13Offset : Nat := 118

def b13Length : Nat := 13

def b13End : Nat := 131

def b14Offset : Nat := 131

def b14Length : Nat := 3

def b14End : Nat := 134

def b15Offset : Nat := 134

def b15Length : Nat := 8

def b15End : Nat := 142

def b16Offset : Nat := 142

def b16Length : Nat := 35

def b16End : Nat := 177

def b17Offset : Nat := 177

def b17Length : Nat := 4

def b17End : Nat := 181

def b18Offset : Nat := 181

def b18Length : Nat := 4

def b18End : Nat := 185

def b19Offset : Nat := 185

def b19Length : Nat := 4

def b19End : Nat := 189

def b20Offset : Nat := 189

def b20Length : Nat := 4

def b20End : Nat := 193

def b21Offset : Nat := 193

def b21Length : Nat := 3

def b21End : Nat := 196

def b22Offset : Nat := 196

def b22Length : Nat := 6

def b22End : Nat := 202

def b23Offset : Nat := 202

def b23Length : Nat := 6

def b23End : Nat := 208

def b24Offset : Nat := 208

def b24Length : Nat := 2

def b24End : Nat := 210

def b25Offset : Nat := 210

def b25Length : Nat := 9

def b25End : Nat := 219

def entryOffset : Nat := 0

def label_2Offset : Nat := 53

def label_5Offset : Nat := 142

def label_8Offset : Nat := 208

def label_7Offset : Nat := 210

end

set_option Elab.async false

public theorem code_length : code.length = codeLength := by decide +kernel

public theorem b0_in_code : b0.IsInfixAt code b0Offset :=
  List.isInfixAt_flatten_of (i := 0) rfl (by decide +kernel)

public theorem b0_length : b0.length = b0Length := by decide +kernel

public theorem b0_end : b0Offset + b0.length = b0End := by decide +kernel

public theorem b0_next : b0Offset + b0.length = b1Offset := by decide +kernel

public theorem b1_in_code : b1.IsInfixAt code b1Offset :=
  List.isInfixAt_flatten_of (i := 1) rfl (by decide +kernel)

public theorem b1_length : b1.length = b1Length := by decide +kernel

public theorem b1_end : b1Offset + b1.length = b1End := by decide +kernel

public theorem b1_next : b1Offset + b1.length = b2Offset := by decide +kernel

public theorem b2_in_code : b2.IsInfixAt code b2Offset :=
  List.isInfixAt_flatten_of (i := 2) rfl (by decide +kernel)

public theorem b2_length : b2.length = b2Length := by decide +kernel

public theorem b2_end : b2Offset + b2.length = b2End := by decide +kernel

public theorem b2_next : b2Offset + b2.length = b3Offset := by decide +kernel

public theorem b3_in_code : b3.IsInfixAt code b3Offset :=
  List.isInfixAt_flatten_of (i := 3) rfl (by decide +kernel)

public theorem b3_length : b3.length = b3Length := by decide +kernel

public theorem b3_end : b3Offset + b3.length = b3End := by decide +kernel

public theorem b3_next : b3Offset + b3.length = b4Offset := by decide +kernel

public theorem b4_in_code : b4.IsInfixAt code b4Offset :=
  List.isInfixAt_flatten_of (i := 4) rfl (by decide +kernel)

public theorem b4_length : b4.length = b4Length := by decide +kernel

public theorem b4_end : b4Offset + b4.length = b4End := by decide +kernel

public theorem b4_next : b4Offset + b4.length = b5Offset := by decide +kernel

public theorem b5_in_code : b5.IsInfixAt code b5Offset :=
  List.isInfixAt_flatten_of (i := 5) rfl (by decide +kernel)

public theorem b5_length : b5.length = b5Length := by decide +kernel

public theorem b5_end : b5Offset + b5.length = b5End := by decide +kernel

public theorem b5_next : b5Offset + b5.length = b6Offset := by decide +kernel

public theorem b6_in_code : b6.IsInfixAt code b6Offset :=
  List.isInfixAt_flatten_of (i := 6) rfl (by decide +kernel)

public theorem b6_length : b6.length = b6Length := by decide +kernel

public theorem b6_end : b6Offset + b6.length = b6End := by decide +kernel

public theorem b6_next : b6Offset + b6.length = b7Offset := by decide +kernel

public theorem b7_in_code : b7.IsInfixAt code b7Offset :=
  List.isInfixAt_flatten_of (i := 7) rfl (by decide +kernel)

public theorem b7_length : b7.length = b7Length := by decide +kernel

public theorem b7_end : b7Offset + b7.length = b7End := by decide +kernel

public theorem b7_next : b7Offset + b7.length = b8Offset := by decide +kernel

public theorem b8_in_code : b8.IsInfixAt code b8Offset :=
  List.isInfixAt_flatten_of (i := 8) rfl (by decide +kernel)

public theorem b8_length : b8.length = b8Length := by decide +kernel

public theorem b8_end : b8Offset + b8.length = b8End := by decide +kernel

public theorem b8_next : b8Offset + b8.length = b9Offset := by decide +kernel

public theorem b9_in_code : b9.IsInfixAt code b9Offset :=
  List.isInfixAt_flatten_of (i := 9) rfl (by decide +kernel)

public theorem b9_length : b9.length = b9Length := by decide +kernel

public theorem b9_end : b9Offset + b9.length = b9End := by decide +kernel

public theorem b9_next : b9Offset + b9.length = b10Offset := by decide +kernel

public theorem b10_in_code : b10.IsInfixAt code b10Offset :=
  List.isInfixAt_flatten_of (i := 10) rfl (by decide +kernel)

public theorem b10_length : b10.length = b10Length := by decide +kernel

public theorem b10_end : b10Offset + b10.length = b10End := by decide +kernel

public theorem b10_next : b10Offset + b10.length = b11Offset := by decide +kernel

public theorem b11_in_code : b11.IsInfixAt code b11Offset :=
  List.isInfixAt_flatten_of (i := 11) rfl (by decide +kernel)

public theorem b11_length : b11.length = b11Length := by decide +kernel

public theorem b11_end : b11Offset + b11.length = b11End := by decide +kernel

public theorem b11_next : b11Offset + b11.length = b12Offset := by decide +kernel

public theorem b12_in_code : b12.IsInfixAt code b12Offset :=
  List.isInfixAt_flatten_of (i := 12) rfl (by decide +kernel)

public theorem b12_length : b12.length = b12Length := by decide +kernel

public theorem b12_end : b12Offset + b12.length = b12End := by decide +kernel

public theorem b12_next : b12Offset + b12.length = b13Offset := by decide +kernel

public theorem b13_in_code : b13.IsInfixAt code b13Offset :=
  List.isInfixAt_flatten_of (i := 13) rfl (by decide +kernel)

public theorem b13_length : b13.length = b13Length := by decide +kernel

public theorem b13_end : b13Offset + b13.length = b13End := by decide +kernel

public theorem b13_next : b13Offset + b13.length = b14Offset := by decide +kernel

public theorem b14_in_code : b14.IsInfixAt code b14Offset :=
  List.isInfixAt_flatten_of (i := 14) rfl (by decide +kernel)

public theorem b14_length : b14.length = b14Length := by decide +kernel

public theorem b14_end : b14Offset + b14.length = b14End := by decide +kernel

public theorem b14_next : b14Offset + b14.length = b15Offset := by decide +kernel

public theorem b15_in_code : b15.IsInfixAt code b15Offset :=
  List.isInfixAt_flatten_of (i := 15) rfl (by decide +kernel)

public theorem b15_length : b15.length = b15Length := by decide +kernel

public theorem b15_end : b15Offset + b15.length = b15End := by decide +kernel

public theorem b15_next : b15Offset + b15.length = b16Offset := by decide +kernel

public theorem b16_in_code : b16.IsInfixAt code b16Offset :=
  List.isInfixAt_flatten_of (i := 16) rfl (by decide +kernel)

public theorem b16_length : b16.length = b16Length := by decide +kernel

public theorem b16_end : b16Offset + b16.length = b16End := by decide +kernel

public theorem b16_next : b16Offset + b16.length = b17Offset := by decide +kernel

public theorem b17_in_code : b17.IsInfixAt code b17Offset :=
  List.isInfixAt_flatten_of (i := 17) rfl (by decide +kernel)

public theorem b17_length : b17.length = b17Length := by decide +kernel

public theorem b17_end : b17Offset + b17.length = b17End := by decide +kernel

public theorem b17_next : b17Offset + b17.length = b18Offset := by decide +kernel

public theorem b18_in_code : b18.IsInfixAt code b18Offset :=
  List.isInfixAt_flatten_of (i := 18) rfl (by decide +kernel)

public theorem b18_length : b18.length = b18Length := by decide +kernel

public theorem b18_end : b18Offset + b18.length = b18End := by decide +kernel

public theorem b18_next : b18Offset + b18.length = b19Offset := by decide +kernel

public theorem b19_in_code : b19.IsInfixAt code b19Offset :=
  List.isInfixAt_flatten_of (i := 19) rfl (by decide +kernel)

public theorem b19_length : b19.length = b19Length := by decide +kernel

public theorem b19_end : b19Offset + b19.length = b19End := by decide +kernel

public theorem b19_next : b19Offset + b19.length = b20Offset := by decide +kernel

public theorem b20_in_code : b20.IsInfixAt code b20Offset :=
  List.isInfixAt_flatten_of (i := 20) rfl (by decide +kernel)

public theorem b20_length : b20.length = b20Length := by decide +kernel

public theorem b20_end : b20Offset + b20.length = b20End := by decide +kernel

public theorem b20_next : b20Offset + b20.length = b21Offset := by decide +kernel

public theorem b21_in_code : b21.IsInfixAt code b21Offset :=
  List.isInfixAt_flatten_of (i := 21) rfl (by decide +kernel)

public theorem b21_length : b21.length = b21Length := by decide +kernel

public theorem b21_end : b21Offset + b21.length = b21End := by decide +kernel

public theorem b21_next : b21Offset + b21.length = b22Offset := by decide +kernel

public theorem b22_in_code : b22.IsInfixAt code b22Offset :=
  List.isInfixAt_flatten_of (i := 22) rfl (by decide +kernel)

public theorem b22_length : b22.length = b22Length := by decide +kernel

public theorem b22_end : b22Offset + b22.length = b22End := by decide +kernel

public theorem b22_next : b22Offset + b22.length = b23Offset := by decide +kernel

public theorem b23_in_code : b23.IsInfixAt code b23Offset :=
  List.isInfixAt_flatten_of (i := 23) rfl (by decide +kernel)

public theorem b23_length : b23.length = b23Length := by decide +kernel

public theorem b23_end : b23Offset + b23.length = b23End := by decide +kernel

public theorem b23_next : b23Offset + b23.length = b24Offset := by decide +kernel

public theorem b24_in_code : b24.IsInfixAt code b24Offset :=
  List.isInfixAt_flatten_of (i := 24) rfl (by decide +kernel)

public theorem b24_length : b24.length = b24Length := by decide +kernel

public theorem b24_end : b24Offset + b24.length = b24End := by decide +kernel

public theorem b24_next : b24Offset + b24.length = b25Offset := by decide +kernel

public theorem b25_in_code : b25.IsInfixAt code b25Offset :=
  List.isInfixAt_flatten_of (i := 25) rfl (by decide +kernel)

public theorem b25_length : b25.length = b25Length := by decide +kernel

public theorem b25_end : b25Offset + b25.length = b25End := by decide +kernel

public theorem entry_at : code[entryOffset]? = some (.label entryLabel) := by decide +kernel

public theorem label_2_at : code[label_2Offset]? = some (.label label_2) := by decide +kernel

public theorem label_5_at : code[label_5Offset]? = some (.label label_5) := by decide +kernel

public theorem label_8_at : code[label_8Offset]? = some (.label label_8) := by decide +kernel

public theorem label_7_at : code[label_7Offset]? = some (.label label_7) := by decide +kernel

end NativeRustcX64AtAe85.Xmss.XmssVerify

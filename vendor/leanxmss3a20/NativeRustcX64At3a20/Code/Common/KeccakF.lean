module

public import NativeRustcX64At3a20.Code.Common.KeccakF.Names
public import NativeRustcX64At3a20.Code.Common.KeccakF.Part0
public import NativeRustcX64At3a20.Code.Common.KeccakF.Part1
public import NativeRustcX64At3a20.Code.Common.KeccakF.Part2
public import NativeRustcX64At3a20.Infix

/-!
# `_RNvCsndc0WgnAaH_9keccak2568keccak_f` as rustc compiles it

Its basic blocks `b0` to `b2`, its code `code` and each block's index in it (`b<k>_in_code`).
-/

namespace NativeRustcX64At3a20.Common.KeccakF

@[expose] public section

/-- The function's code: its blocks in order. -/
def code : List Directive := List.flatten [b0, b1, b2]

def codeLength : Nat := 617

def b0Offset : Nat := 0

def b0Length : Nat := 75

def b0End : Nat := 75

def b1Offset : Nat := 75

def b1Length : Nat := 491

def b1End : Nat := 566

def b2Offset : Nat := 566

def b2Length : Nat := 51

def b2End : Nat := 617

def entryOffset : Nat := 0

def label_1Offset : Nat := 75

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

public theorem entry_at : code[entryOffset]? = some (.label entryLabel) := by decide +kernel

public theorem label_1_at : code[label_1Offset]? = some (.label label_1) := by decide +kernel

end NativeRustcX64At3a20.Common.KeccakF

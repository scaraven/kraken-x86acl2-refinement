# extracted from Kraken/X64/TacticsTests.lean (def kstepJumpProgram)
mov $1, %rax
  jmp done
  mov $99, %rax
done:
  mov $42, %rax

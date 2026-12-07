# extracted from Kraken/X64/Examples/Examples.lean (def p2)
start:
  mov $1, %rax
  xor %rax, %rax
  jnz start
  mov $2, %rax

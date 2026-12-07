# extracted from Kraken/X64/Examples/Examples.lean (def p2_jump)
mov $2, %rax
loop:
  sub $1, %rax
  jnz loop
  mov $42, %rax

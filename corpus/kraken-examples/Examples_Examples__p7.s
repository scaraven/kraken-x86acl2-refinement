# extracted from Kraken/X64/Examples/Examples.lean (def p7)
start:
  nop 5
  nop 3
end:
  movl size(%rip), %eax
  jmp done
size:
  .long end - start
done:

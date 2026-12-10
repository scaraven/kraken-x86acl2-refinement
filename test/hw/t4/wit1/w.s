.intel_syntax noprefix
.text
mul byte ptr [rsi]
imul byte ptr [rsi + r8*1 + 2]
mul word ptr [rsi + 4]
imul word ptr [rsi + r8*2 + 4]
imul cx, word ptr [rsi + 8]
imul r9w, word ptr [rsi + r8*2 + 8], 0x1234
imul dx, word ptr [rsi], -3

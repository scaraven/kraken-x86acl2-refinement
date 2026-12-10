.intel_syntax noprefix
shld word ptr [rsi], cx, 4
shld word ptr [rsi+2], dx, cl
shrd word ptr [rsi+r8*2+2], bx, cl
shrd word ptr [rsi+6], r10w, 20

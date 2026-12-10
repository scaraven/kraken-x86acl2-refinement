.intel_syntax noprefix
btc word ptr [rsi], 3
btc dword ptr [rsi + 4], 33
btc qword ptr [rsi + r8*8], 255

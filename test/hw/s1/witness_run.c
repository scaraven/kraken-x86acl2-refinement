/* Runs the 24 instructions of KR/Ext/BitCountRunWitness.lean (bitCountRunProg) from the same
   start registers and data bytes on this CPU and prints the registers after the register phase
   (mid, = bcRegs11_vals) and after the memory phase (post, = bitCountRunPost).
   Build and run: gcc -O0 -o /tmp/w witness_run.c && /tmp/w > witness_run.out */
#include <stdio.h>
#include <stdint.h>
static unsigned char data[16] __attribute__((aligned(16))) =
 {0x00,0xCD,0xAB,0x89,0x67,0x45,0x23,0x01,0x80,0x00,0x00,0x00,0x00,0x10,0x00,0x40};
int main(void){
  uint64_t out[11], mid[11];
  __asm__ volatile(
    "push %%rbx; push %%rbp; push %%r12; push %%r13; push %%r14; push %%r15\n"
    "push %[o]; push %[m]\n"
    "mov %[d], %%rsi\n"
    "mov $0x1111111111111111, %%rax\n mov $0x2222222222222222, %%rbx\n"
    "mov $0x00F0000000001000, %%rcx\n xor %%edx, %%edx\n mov $1, %%edi\n"
    "mov $0x5555555555555555, %%rbp\n mov $0x8888888888888888, %%r8\n"
    "mov $0x9999999999999999, %%r9\n mov $0xAAAAAAAAAAAAAAAA, %%r10\n"
    "mov $0xBBBBBBBBBBBBBBBB, %%r11\n mov $0xCCCCCCCCCCCCCCCC, %%r12\n"
    "mov $0xDDDDDDDDDDDDDDDD, %%r13\n mov $0xEEEEEEEEEEEEEEEE, %%r14\n"
    "mov $0xFFFFFFFFFFFFFFFF, %%r15\n"
    ".intel_syntax noprefix\n"
    "tzcnt rax, rcx\n lzcnt rbx, rcx\n popcnt r8, rcx\n bsr r9, rdx\n"
    "tzcnt r10d, ecx\n lzcnt r11d, ecx\n popcnt r12d, ecx\n bsr r13d, edx\n"
    "tzcnt r14w, cx\n lzcnt r15w, cx\n popcnt bp, cx\n bsr ax, dx\n"
    ".att_syntax\n"
    "mov (%%rsp), %%rdx\n"   /* mid pointer */
    "mov %%rax,0(%%rdx); mov %%rbx,8(%%rdx); mov %%r8,16(%%rdx); mov %%r9,24(%%rdx); mov %%r10,32(%%rdx); mov %%r11,40(%%rdx); mov %%r12,48(%%rdx); mov %%r13,56(%%rdx); mov %%r14,64(%%rdx); mov %%r15,72(%%rdx); mov %%rbp,80(%%rdx)\n"
    ".intel_syntax noprefix\n"
    "tzcnt rax, qword ptr [rsi]\n lzcnt rbx, qword ptr [rsi + rdi*8]\n popcnt r8, qword ptr [rsi + 8]\n bsr r9, qword ptr [rsi + rdi*4 + 4]\n"
    "tzcnt r10d, dword ptr [rsi + 2]\n lzcnt r11d, dword ptr [rsi + rdi*1 + 3]\n popcnt r12d, dword ptr [rsi + rdi*2]\n bsr r13d, dword ptr [rsi + 12]\n"
    "tzcnt r14w, word ptr [rsi]\n lzcnt r15w, word ptr [rsi + rdi*8 + 6]\n popcnt bp, word ptr [rsi + rdi*1]\n bsr ax, word ptr [rsi + 14]\n"
    ".att_syntax\n"
    "mov 8(%%rsp), %%rdx\n"
    "mov %%rax,0(%%rdx); mov %%rbx,8(%%rdx); mov %%r8,16(%%rdx); mov %%r9,24(%%rdx); mov %%r10,32(%%rdx); mov %%r11,40(%%rdx); mov %%r12,48(%%rdx); mov %%r13,56(%%rdx); mov %%r14,64(%%rdx); mov %%r15,72(%%rdx); mov %%rbp,80(%%rdx)\n"
    "add $16, %%rsp\n"
    "pop %%r15; pop %%r14; pop %%r13; pop %%r12; pop %%rbp; pop %%rbx\n"
    : : [o]"r"(out), [m]"r"(mid), [d]"r"(data) : "rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11","memory","cc");
  const char*n[]={"rax","rbx","r8","r9","r10","r11","r12","r13","r14","r15","rbp"};
  for(int i=0;i<11;i++) printf("%s mid=%#llx post=%#llx\n",n[i],(unsigned long long)mid[i],(unsigned long long)out[i]);
}

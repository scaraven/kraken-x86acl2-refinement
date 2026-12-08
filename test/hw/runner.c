/* Hardware runner for the model-vs-CPU vectors (test/hw, doc/evidence/hw-model.md).
 *
 * Build: gcc -O2 -Wall -Wextra -o runner test/hw/runner.c   (a PIE, gcc's default here)
 * Run:   ./runner < vectors.txt > results.txt
 *
 * For each vector: fork a child that maps the vector's pages at their exact addresses
 * (MAP_FIXED_NOREPLACE), writes the page images (code bytes at rip, data bytes, 0xCC elsewhere),
 * sets the page protections and stops itself (PTRACE_TRACEME + raise(SIGSTOP)). The parent sets
 * the 16 GPRs, rip and rflags with PTRACE_SETREGS (orig_rax = -1, so the kernel does not treat
 * the stop as an interrupted system call and rewind rip), checks that the GPRs and rip read
 * back as set (every ptrace request is checked; a failure is a setup failure), single-steps
 * `n` instructions, reads
 * back the registers and every mapped page (process_vm_readv), and kills the child. A signal
 * other than the single-step SIGTRAP is recorded as a fault (signal number, si_code, si_addr),
 * with the registers at the fault.
 *
 * Addresses. At start the runner re-executes itself once with ADDR_NO_RANDOMIZE (personality(2),
 * unprivileged), so its own mappings sit at the kernel's fixed non-randomised places: the PIE
 * image near 0x555555554000, the mmap area and shared libraries just below 0x7ffff7fff000, the
 * stack just below 0x7ffffffff000. The vectors use pages below 0x1000000 (code, GOT, data) and
 * in 0x7ffe00000000..0x7ffecb000000 (heap, stack), gigabytes away from all of those. `-m` prints
 * the runner's own /proc/self/maps; MAP_FIXED_NOREPLACE fails (EEXIST) instead of replacing a
 * mapping, and such a vector is reported as a setup failure, never run.
 *
 * Input (hex numbers without 0x):
 *   V <id> <n>              (n < 0: single-step until rip leaves the start rip, at most -n steps)
 *   G <rax> <rcx> <rdx> <rbx> <rsp> <rbp> <rsi> <rdi> <r8> .. <r15> <rip> <rflags>
 *   M <addr> <bytes>        data bytes (any number of lines)
 *   C <addr> <bytes>        instruction bytes
 *   E
 * Output:
 *   R <id> <ok|fault|setup> <signo> <si_code> <si_addr> <steps> <rflags-as-set> <detail>
 *   G <18 values as above, after the steps or at the fault>
 *   W <addr> <before> <after>   every byte of a mapped page that changed
 *   E
 */
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/personality.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

#define PAGE 4096ULL
#define MAXR 64
#define MAXP 256

struct region { uint64_t addr; size_t len; uint8_t *b; int code; };
struct vec {
  char id[128];
  int n;
  uint64_t g[18];
  struct region r[MAXR];
  int nr;
};
struct page { uint64_t addr; int code, data; uint8_t img[PAGE]; };

static int hexval(int c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static void freevec(struct vec *v) {
  for (int i = 0; i < v->nr; i++) free(v->r[i].b);
  v->nr = 0;
}

/* Returns 1 on a vector, 0 at end of input, -1 on a malformed vector (message on stderr). */
static int readvec(FILE *in, struct vec *v) {
  static char *line = NULL;
  static size_t cap = 0;
  ssize_t len;
  int started = 0;
  v->nr = 0;
  while ((len = getline(&line, &cap, in)) > 0) {
    if (line[len - 1] == '\n') line[--len] = 0;
    if (len == 0) continue;
    char t = line[0];
    if (t == 'V') {
      if (sscanf(line, "V %127s %d", v->id, &v->n) != 2) return -1;
      started = 1;
    } else if (!started) {
      fprintf(stderr, "runner: line outside a vector: %.40s\n", line);
      return -1;
    } else if (t == 'G') {
      char *p = line + 1;
      for (int i = 0; i < 18; i++) {
        char *e;
        v->g[i] = strtoull(p, &e, 16);
        if (e == p) return -1;
        p = e;
      }
    } else if (t == 'M' || t == 'C') {
      if (v->nr == MAXR) return -1;
      char *p = line + 1, *e;
      uint64_t a = strtoull(p, &e, 16);
      while (*e == ' ') e++;
      size_t nh = strlen(e);
      if (nh % 2) return -1;
      struct region *r = &v->r[v->nr++];
      r->addr = a;
      r->len = nh / 2;
      r->code = t == 'C';
      r->b = malloc(r->len ? r->len : 1);
      for (size_t i = 0; i < r->len; i++) {
        int h = hexval(e[2 * i]), l = hexval(e[2 * i + 1]);
        if (h < 0 || l < 0) return -1;
        r->b[i] = (uint8_t)(h * 16 + l);
      }
    } else if (t == 'E') {
      return 1;
    } else {
      return -1;
    }
  }
  return started ? -1 : 0;
}

static int pagesOf(struct vec *v, struct page *pg, int *np) {
  int n = 0;
  for (int i = 0; i < v->nr; i++) {
    struct region *r = &v->r[i];
    if (r->len == 0) continue;
    for (uint64_t a = r->addr & ~(PAGE - 1); a < r->addr + r->len; a += PAGE) {
      int k;
      for (k = 0; k < n; k++)
        if (pg[k].addr == a) break;
      if (k == n) {
        if (n == MAXP) return -1;
        pg[n].addr = a;
        pg[n].code = pg[n].data = 0;
        memset(pg[n].img, 0xCC, PAGE);
        n++;
      }
      if (r->code) pg[k].code = 1; else pg[k].data = 1;
    }
  }
  for (int i = 0; i < v->nr; i++) {
    struct region *r = &v->r[i];
    for (size_t j = 0; j < r->len; j++) {
      uint64_t a = r->addr + j;
      for (int k = 0; k < n; k++)
        if (pg[k].addr == (a & ~(PAGE - 1))) { pg[k].img[a & (PAGE - 1)] = r->b[j]; break; }
    }
  }
  *np = n;
  return 0;
}

/* Child side: map, fill, protect, stop. Exit codes: 10 mmap failed, 11 mmap EEXIST (collision),
 * 12 mapped elsewhere, 13 mprotect failed. */
static void child(struct page *pg, int np) {
  if (ptrace(PTRACE_TRACEME, 0, 0, 0) != 0) _exit(9);
  for (int k = 0; k < np; k++) {
    void *want = (void *)pg[k].addr;
    void *p = mmap(want, PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (p == MAP_FAILED) _exit(errno == EEXIST ? 11 : 10);
    if (p != want) _exit(12);
    memcpy(p, pg[k].img, PAGE);
  }
  for (int k = 0; k < np; k++) {
    int prot = PROT_READ;
    if (pg[k].data) prot |= PROT_WRITE;
    if (pg[k].code) prot |= PROT_EXEC;
    if (mprotect((void *)pg[k].addr, PAGE, prot) != 0) _exit(13);
  }
  raise(SIGSTOP);
  _exit(14);
}

static void setgprs(struct user_regs_struct *u, const uint64_t *g) {
  u->rax = g[0]; u->rcx = g[1]; u->rdx = g[2]; u->rbx = g[3];
  u->rsp = g[4]; u->rbp = g[5]; u->rsi = g[6]; u->rdi = g[7];
  u->r8 = g[8]; u->r9 = g[9]; u->r10 = g[10]; u->r11 = g[11];
  u->r12 = g[12]; u->r13 = g[13]; u->r14 = g[14]; u->r15 = g[15];
  u->rip = g[16]; u->eflags = g[17];
}

static void getgprs(const struct user_regs_struct *u, uint64_t *g) {
  g[0] = u->rax; g[1] = u->rcx; g[2] = u->rdx; g[3] = u->rbx;
  g[4] = u->rsp; g[5] = u->rbp; g[6] = u->rsi; g[7] = u->rdi;
  g[8] = u->r8; g[9] = u->r9; g[10] = u->r10; g[11] = u->r11;
  g[12] = u->r12; g[13] = u->r13; g[14] = u->r14; g[15] = u->r15;
  g[16] = u->rip; g[17] = u->eflags;
}

/* Report the vector as a setup failure (detail: one token) and kill the child. */
static void setupfail(FILE *out, struct vec *v, pid_t pid, const char *detail) {
  int st;
  fprintf(out, "R %s setup 0 0 0 0 0 %s\nE\n", v->id, detail);
  kill(pid, SIGKILL);
  waitpid(pid, &st, 0);
}

/* A failed ptrace request; errno is read before anything else can change it. */
static void ptracefail(FILE *out, struct vec *v, pid_t pid, const char *req) {
  char d[64];
  snprintf(d, sizeof d, "ptrace-%s-errno-%d", req, errno);
  setupfail(out, v, pid, d);
}

static void runvec(struct vec *v, FILE *out) {
  static struct page pg[MAXP];
  static uint8_t post[PAGE];
  int np;
  if (pagesOf(v, pg, &np) != 0) {
    fprintf(out, "R %s setup 0 0 0 0 0 too-many-pages\nE\n", v->id);
    return;
  }
  fflush(out);
  pid_t pid = fork();
  if (pid < 0) { perror("fork"); exit(2); }
  if (pid == 0) child(pg, np);
  int st;
  if (waitpid(pid, &st, 0) != pid) { perror("waitpid"); exit(2); }
  if (WIFEXITED(st)) {
    fprintf(out, "R %s setup 0 0 0 0 0 child-exit-%d\nE\n", v->id, WEXITSTATUS(st));
    return;
  }
  if (!WIFSTOPPED(st) || WSTOPSIG(st) != SIGSTOP) {
    fprintf(out, "R %s setup 0 0 0 0 0 child-status-%x\nE\n", v->id, st);
    kill(pid, SIGKILL); waitpid(pid, &st, 0);
    return;
  }
  struct user_regs_struct u;
  uint64_t g[18];
  setgprs(&u, v->g); /* only to have a defined struct if GETREGS fails */
  if (ptrace(PTRACE_GETREGS, pid, 0, &u) != 0) { ptracefail(out, v, pid, "getregs"); return; }
  setgprs(&u, v->g);
  u.orig_rax = (unsigned long long)-1;
  if (ptrace(PTRACE_SETREGS, pid, 0, &u) != 0) { ptracefail(out, v, pid, "setregs"); return; }
  if (ptrace(PTRACE_GETREGS, pid, 0, &u) != 0) { ptracefail(out, v, pid, "getregs"); return; }
  getgprs(&u, g);
  /* The 16 GPRs and rip must read back as requested; rflags is reported (the kernel may adjust
   * bits it does not let user space set). */
  for (int i = 0; i < 17; i++)
    if (g[i] != v->g[i]) {
      char d[96];
      snprintf(d, sizeof d, "regs-readback-differs-%d-%llx-%llx", i, (unsigned long long)v->g[i],
               (unsigned long long)g[i]);
      setupfail(out, v, pid, d);
      return;
    }
  uint64_t asSet = u.eflags;
  const char *status = "ok";
  int signo = 0, code = 0, steps = 0;
  uint64_t addr = 0;
  /* n < 0: step until rip leaves the instruction's address, at most -n steps (rep strings) */
  int nmax = v->n < 0 ? -v->n : v->n;
  for (int i = 0; i < nmax; i++) {
    if (ptrace(PTRACE_SINGLESTEP, pid, 0, 0) != 0) { ptracefail(out, v, pid, "singlestep"); return; }
    if (waitpid(pid, &st, 0) != pid) { perror("waitpid"); exit(2); }
    if (!WIFSTOPPED(st)) {
      fprintf(out, "R %s setup 0 0 0 %d %llx child-gone-%x\nE\n", v->id, steps, (unsigned long long)asSet, st);
      return;
    }
    siginfo_t si;
    memset(&si, 0, sizeof si);
    if (ptrace(PTRACE_GETSIGINFO, pid, 0, &si) != 0) { ptracefail(out, v, pid, "getsiginfo"); return; }
    if (WSTOPSIG(st) == SIGTRAP && si.si_code == TRAP_TRACE) {
      steps++;
      if (v->n < 0) {
        if (ptrace(PTRACE_GETREGS, pid, 0, &u) != 0) { ptracefail(out, v, pid, "getregs"); return; }
        if (u.rip != v->g[16]) break;
      }
      continue;
    }
    status = "fault";
    signo = WSTOPSIG(st);
    code = si.si_code;
    addr = (uint64_t)si.si_addr;
    break;
  }
  if (ptrace(PTRACE_GETREGS, pid, 0, &u) != 0) { ptracefail(out, v, pid, "getregs"); return; }
  getgprs(&u, g);
  fprintf(out, "R %s %s %d %d %llx %d %llx -\nG", v->id, status, signo, code, (unsigned long long)addr, steps,
          (unsigned long long)asSet);
  for (int i = 0; i < 18; i++) fprintf(out, " %llx", (unsigned long long)g[i]);
  fputc('\n', out);
  for (int k = 0; k < np; k++) {
    struct iovec l = {post, PAGE}, r = {(void *)pg[k].addr, PAGE};
    if (process_vm_readv(pid, &l, 1, &r, 1, 0) != (ssize_t)PAGE) {
      fprintf(out, "X %llx unreadable\n", (unsigned long long)pg[k].addr);
      continue;
    }
    for (uint64_t j = 0; j < PAGE; j++)
      if (post[j] != pg[k].img[j])
        fprintf(out, "W %llx %02x %02x\n", (unsigned long long)(pg[k].addr + j), pg[k].img[j], post[j]);
  }
  fputs("E\n", out);
  kill(pid, SIGKILL);
  waitpid(pid, &st, 0);
}

int main(int argc, char **argv) {
  int pers = personality(0xffffffff);
  if (pers != -1 && !(pers & ADDR_NO_RANDOMIZE)) {
    if (personality(pers | ADDR_NO_RANDOMIZE) != -1) {
      execv("/proc/self/exe", argv);
      perror("execv /proc/self/exe");
    }
    fprintf(stderr, "runner: could not disable address randomisation\n");
    return 2;
  }
  if (argc > 1 && strcmp(argv[1], "-m") == 0) {
    FILE *m = fopen("/proc/self/maps", "r");
    int c;
    while (m && (c = fgetc(m)) != EOF) fputc(c, stdout);
    return 0;
  }
  struct vec *v = calloc(1, sizeof *v);
  int r, bad = 0;
  long count = 0;
  while ((r = readvec(stdin, v)) != 0) {
    if (r < 0) { fprintf(stderr, "runner: malformed vector after %ld\n", count); bad++; freevec(v); break; }
    runvec(v, stdout);
    freevec(v);
    count++;
  }
  fflush(stdout);
  fprintf(stderr, "runner: %ld vectors, %d malformed\n", count, bad);
  return bad ? 1 : 0;
}

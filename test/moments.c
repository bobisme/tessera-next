/* A signal at one exact moment of a native program: behind so many instructions of it. For bracket_model.ml. */

#define _GNU_SOURCE
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/syscall.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

/* Runs the program with this word and the name `output`.numbers, and its output in the file `output`. From where it first asks to hear of SIGINT, which is where the first bracket opens, it goes on by single instructions;
   behind `at` of them that thread gets the signal, or, if `at` is negative, right before it first calls the system for number -at. Gives (how it ended as a shell says it, or -1 if this could not be done; how many instructions there were). After 10 seconds it is killed: then it hangs. */
value tessera_moment(value program, value word, value output, value at_, value signal_) {
  CAMLparam5(program, word, output, at_, signal_);
  CAMLlocal1(result);
  long at = Long_val(at_), count = 0;
  int number = Int_val(signal_), status, code = -1;
  pid_t child = fork();
  if (child == 0) {
    int file = open(String_val(output), O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (file < 0 || dup2(file, 1) < 0 || dup2(file, 2) < 0) _exit(126);
    ptrace(PTRACE_TRACEME, 0, 0, 0);
    char other[4096];
    snprintf(other, sizeof other, "%s.numbers", String_val(output));
    execl(String_val(program), String_val(program), String_val(word), other, NULL);
    _exit(126);
  }
  pid_t clock = child > 0 ? fork() : -1;
  if (clock == 0) {
    prctl(PR_SET_PDEATHSIG, SIGKILL);
    sleep(10);
    kill(child, SIGKILL);
    _exit(0);
  }
  if (child > 0 && waitpid(child, &status, 0) == child && WIFSTOPPED(status)) {
    ptrace(PTRACE_SETOPTIONS, child, 0, PTRACE_O_TRACECLONE | PTRACE_O_TRACESYSGOOD | PTRACE_O_EXITKILL);
    ptrace(PTRACE_SYSCALL, child, 0, 0);
    int stepping = 0, sent = 0;
    pid_t worker = 0, one;
    while ((one = waitpid(-1, &status, __WALL)) > 0) {
      if (one == clock) {
        clock = -1;
        continue;
      }
      if (!WIFSTOPPED(status)) {
        if (one == child) {
          code = WIFSIGNALED(status) ? 128 + WTERMSIG(status) : WEXITSTATUS(status);
          break;
        }
        continue;
      }
      int why = WSTOPSIG(status), pass = 0;
      if (!stepping && why == (SIGTRAP | 0x80)) {
        struct user_regs_struct r;
        ptrace(PTRACE_GETREGS, one, 0, &r);
        if (r.orig_rax == SYS_rt_sigaction && r.rdi == SIGINT && r.rsi != 0) {
          stepping = 1;
          worker = one;
        }
      } else if (why == SIGTRAP && stepping && one == worker) {
        count++;
      } else if (why != SIGTRAP && why != (SIGTRAP | 0x80) && why != SIGSTOP) {
        pass = why;
      }
      int is_there = count >= at;
      if (stepping && one == worker && !sent && at < 0) {
        struct user_regs_struct r;
        ptrace(PTRACE_GETREGS, one, 0, &r);
        is_there = r.rax == (unsigned long)-at && (ptrace(PTRACE_PEEKTEXT, one, r.rip, 0) & 0xffff) == 0x050f; /* the instruction syscall */
      }
      if (stepping && one == worker && !sent && is_there) {
        sent = 1;
        pass = number;
      }
      /* Behind the signal it runs on by itself. */
      ptrace(sent && one == worker ? PTRACE_CONT : stepping ? (one == worker ? PTRACE_SINGLESTEP : PTRACE_CONT) : PTRACE_SYSCALL, one, 0, pass);
    }
  }
  if (clock > 0) {
    kill(clock, SIGKILL);
    waitpid(clock, &status, 0);
  }
  result = caml_alloc_tuple(2);
  Store_field(result, 0, Val_int(code));
  Store_field(result, 1, Val_long(count));
  CAMLreturn(result);
}

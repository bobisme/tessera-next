/* A signal at one exact moment of a native program: behind so many instructions of it. For bracket_model.ml. */

#define _GNU_SOURCE
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/perf_event.h>
#include <signal.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/syscall.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

/* Single steps cost a hundred thousand times what the instructions cost: with them alone a test took seconds of the kernel, more than a process may have on a busy PC
   (bn-74kn). So the processor counts, and stops the thread so many instructions before the moment; only the rest are steps. It stops a little late, mostly by fewer
   than 900 instructions, but a tight loop can run on for thousands. Then, or if the processor cannot count, the program runs again with the next of these; 0: all of it is steps. */
static const long early[] = {1000, 50000, 0};

/* A signal that no program uses. */
#define NEAR SIGSTKFLT

/* Counts the instructions of this thread outside of the kernel, from now on, and sends it NEAR behind `until` of them (0: never). -1 if this machine cannot. */
static int counter(pid_t thread, long until) {
  struct perf_event_attr what;
  memset(&what, 0, sizeof what);
  what.size = sizeof what;
  what.type = PERF_TYPE_HARDWARE;
  what.config = PERF_COUNT_HW_INSTRUCTIONS;
  what.exclude_kernel = 1;
  what.exclude_hv = 1;
  what.pinned = 1; /* All the time, also if others count: else it would miss some. */
  what.sample_period = until;
  what.wakeup_events = 1;
  what.disabled = 1;
  int file = syscall(SYS_perf_event_open, &what, thread, -1, -1, PERF_FLAG_FD_CLOEXEC);
  if (file < 0) return -1;
  struct f_owner_ex owner = {F_OWNER_TID, thread};
  if ((until > 0 && (fcntl(file, F_SETOWN_EX, &owner) || fcntl(file, F_SETSIG, NEAR) || fcntl(file, F_SETFL, O_ASYNC))) || ioctl(file, PERF_EVENT_IOC_ENABLE, 0)) {
    close(file);
    return -1;
  }
  return file;
}

/* -1: it could not count all of them. */
static long counted(int file) {
  uint64_t found;
  return read(file, &found, sizeof found) == sizeof found ? (long)found : -1;
}

/* All of tessera_moment, below, with the last `near` instructions as steps, or all if that is 0. Gives 0 if the moment was missed or nobody knows where it was: then nothing of it is
   to be used. */
static int run(const char *program, const char *word, const char *output, long at, int number, long near, int *code_, long *count_) {
  long count = 0;
  int status, code = -1, missed = 0;
  pid_t child = fork();
  if (child == 0) {
    int file = open(output, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (file < 0 || dup2(file, 1) < 0 || dup2(file, 2) < 0) _exit(126);
    ptrace(PTRACE_TRACEME, 0, 0, 0);
    char other[4096];
    snprintf(other, sizeof other, "%s.numbers", output);
    execl(program, program, word, other, NULL);
    _exit(126);
  }
  pid_t clock = child > 0 ? fork() : -1;
  if (clock == 0) {
    prctl(PR_SET_PDEATHSIG, SIGKILL);
    sleep(10);
    _exit(0);
  }
  if (child > 0 && waitpid(child, &status, 0) == child && WIFSTOPPED(status)) {
    ptrace(PTRACE_SETOPTIONS, child, 0, PTRACE_O_TRACECLONE | PTRACE_O_TRACEEXIT | PTRACE_O_TRACESYSGOOD | PTRACE_O_EXITKILL);
    ptrace(PTRACE_SYSCALL, child, 0, 0);
    /* Until the bracket, then until it is near, then in steps; behind the signal it runs on by itself. */
    enum { BEFORE, FAR, STEPS, SKIPPED, SENT } now = BEFORE;
    int file = -1;
    pid_t worker = 0, one;
    while ((one = waitpid(-1, &status, __WALL)) > 0) {
      if (one == clock) {
        clock = -1;
        /* While the thread is there: see below. */
        if (now == FAR && file >= 0 && count == 0) count = counted(file);
        kill(child, SIGKILL);
        continue;
      }
      if (!WIFSTOPPED(status)) {
        if (one == child) {
          code = WIFSIGNALED(status) ? 128 + WTERMSIG(status) : WEXITSTATUS(status);
          break;
        }
        continue;
      }
      int why = WSTOPSIG(status), event = status >> 16, pass = 0, is_call = why == (SIGTRAP | 0x80), is_worker = one == worker;
      struct user_regs_struct r;
      if (is_call) ptrace(PTRACE_GETREGS, one, 0, &r);
      if (now == BEFORE && is_call && r.orig_rax == SYS_rt_sigaction && r.rdi == SIGINT && r.rsi != 0) {
        worker = one;
        is_worker = 1;
        now = FAR;
        if (at >= 0) {
          int is_far = near > 0 && at > near;
          file = is_far ? counter(one, at == Max_long ? 0 : at - near) : -1;
          if (file < 0) now = STEPS;
        }
      } else if (now == FAR && is_worker && is_call && at < 0 && r.orig_rax == (unsigned long)-at) {
        /* It is in the kernel already. So this call does nothing, and once it is back it stands in front of the same call again. */
        r.orig_rax = -1;
        ptrace(PTRACE_SETREGS, one, 0, &r);
        now = SKIPPED;
      } else if (now == SKIPPED && is_worker && is_call) {
        r.rip -= 2;
        r.rax = -at;
        ptrace(PTRACE_SETREGS, one, 0, &r);
        syscall(SYS_tgkill, child, one, number);
        now = SENT;
      } else if (now == FAR && is_worker && why == NEAR && file >= 0) {
        ioctl(file, PERF_EVENT_IOC_DISABLE, 0);
        count = counted(file);
        now = STEPS;
        if (count < 0 || count > at) {
          missed = 1;
          kill(child, SIGKILL);
          continue;
        }
      } else if (now == FAR && is_worker && event == PTRACE_EVENT_EXIT && file >= 0) {
        /* Later a counter that never ran, since others hold them all, says 0 as if that were so. */
        count = counted(file);
      } else if (now == STEPS && is_worker && why == SIGTRAP && event == 0) {
        count++;
      } else if (why != SIGTRAP && !is_call && why != SIGSTOP && why != NEAR) {
        pass = why;
      }
      if (now == STEPS && is_worker && count >= at) {
        now = SENT;
        pass = number;
      }
      int calls = now == BEFORE || (is_worker && at < 0 && now != SENT);
      ptrace(calls ? PTRACE_SYSCALL : is_worker && now == STEPS ? PTRACE_SINGLESTEP : PTRACE_CONT, one, 0, pass);
    }
    if (file >= 0) {
      /* It ended before NEAR came. That is an answer if it is known to have ended before the moment. */
      if (now == FAR && (count <= 0 || (at != Max_long && count >= at))) missed = 1;
      close(file);
    }
  }
  if (clock > 0) {
    kill(clock, SIGKILL);
    waitpid(clock, &status, 0);
  }
  *code_ = code;
  *count_ = count;
  return !missed;
}

/* Runs the program with this word and the name `output`.numbers, and its output in the file `output`. Behind `at` instructions from where it first asks to hear of SIGINT, which is
   where the first bracket opens, that thread gets the signal, or, if `at` is negative, right before it first calls the system for number -at. Gives (how it ended as a shell says
   it, or -1 if this could not be done; how many instructions there were, if it got no signal and `at` is not negative; the
   processor says up to about 5 in 50,000 more than steps do). Each run is killed after 10 seconds: then it hangs. */
value tessera_moment(value program, value word, value output, value at_, value signal_) {
  CAMLparam5(program, word, output, at_, signal_);
  CAMLlocal1(result);
  long count;
  int code;
  const char *name = String_val(program), *first = String_val(word), *into = String_val(output);
  for (int k = 0; !run(name, first, into, Long_val(at_), Int_val(signal_), early[k], &code, &count); k++) {}
  result = caml_alloc_tuple(2);
  Store_field(result, 0, Val_int(code));
  Store_field(result, 1, Val_long(count));
  CAMLreturn(result);
}

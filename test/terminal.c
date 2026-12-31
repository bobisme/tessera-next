/* A program at a pseudo terminal, with somebody who types and a shell that lets it halt and go on. For parts/other_programs.ml. */

#define _GNU_SOURCE
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

static int terminal, other_side, out;
static char all[1 << 16];
static size_t used, looked;
static struct termios before;
static double limit;

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}

static void add(const char *text) {
  size_t n = strlen(text);
  if (used + n < sizeof all) {
    memcpy(all + used, text, n + 1);
    used += n;
  }
}

/* What the program has written so far. Waits for more at most so many milliseconds. */
static void hear(int most) {
  struct pollfd one = {.fd = other_side, .events = POLLIN};
  while (poll(&one, 1, most) > 0 && (one.revents & POLLIN)) {
    ssize_t n = read(other_side, all + used, sizeof all - used - 1);
    if (n <= 0) return;
    used += (size_t)n;
    all[used] = 0;
    most = 0;
  }
}

/* How the terminal is, and whose. */
static void look(const char *what) {
  struct termios mode;
  char line[200];
  hear(0);
  tcgetattr(terminal, &mode);
  int is_same = mode.c_lflag == before.c_lflag && mode.c_iflag == before.c_iflag && mode.c_oflag == before.c_oflag && mode.c_cflag == before.c_cflag;
  snprintf(line, sizeof line, "[%s, the terminal is %s]\n", what, is_same ? "as before" : "changed");
  add(line);
}

static void finish(pid_t program, const char *why) {
  if (why != NULL) {
    add(why);
    killpg(program, SIGKILL);
  }
  size_t at = 0;
  while (at < used) {
    ssize_t n = write(out, all + at, used - at);
    if (n <= 0) break;
    at += (size_t)n;
  }
  _exit(0);
}

static void ended(pid_t program, int status) {
  char line[80];
  if (WIFSIGNALED(status)) snprintf(line, sizeof line, "ended by signal %d", WTERMSIG(status));
  else snprintf(line, sizeof line, "code %d", WEXITSTATUS(status));
  look(line);
  finish(program, NULL);
}

static void go_on_below(pid_t program) {
  char name[100];
  int child, count = 0;
  snprintf(name, sizeof name, "/proc/%d/task", program);
  DIR *threads = opendir(name);
  for (struct dirent *one; threads != NULL && (one = readdir(threads)) != NULL;) {
    if (atoi(one->d_name) == 0) continue;
    snprintf(name, sizeof name, "/proc/%d/task/%d/children", program, atoi(one->d_name));
    FILE *below = fopen(name, "r");
    if (below == NULL) continue;
    for (; fscanf(below, "%d", &child) == 1; count++) kill(child, SIGCONT);
    fclose(below);
  }
  if (threads != NULL) closedir(threads);
  if (count == 0) finish(program, "\n[nobody says what it has started]\n");
}

/* The steps: "?text", wait until this appears behind what was looked at last; "!keys", type them; "#15", a signal for the program; "z", wait until it is halted; "c", let it go on; "C", first what it has started, and itself when that has set the mode of the terminal. */
static void step(pid_t program, const char *one) {
  char line[200];
  int status;
  switch (*one) {
    case '?':
      for (char *found; (found = strstr(all + looked, one + 1)) == NULL;) {
        if (now() > limit) {
          snprintf(line, sizeof line, "\n[waits for ever for %s]\n", one + 1);
          finish(program, line);
        }
        if (waitpid(program, &status, WNOHANG) > 0) ended(program, status);
        hear(20);
        found = strstr(all + looked, one + 1);
        if (found != NULL) { looked = (size_t)(found - all) + strlen(one + 1); break; }
      }
      break;
    case '!':
      if (write(other_side, one + 1, strlen(one + 1)) < 0) finish(program, "\n[nobody hears the keys]\n");
      break;
    case '#':
      kill(program, atoi(one + 1));
      break;
    case 'z':
      while (waitpid(program, &status, WUNTRACED | WNOHANG) == 0) {
        if (now() > limit) finish(program, "\n[never halts]\n");
        hear(20);
      }
      if (!WIFSTOPPED(status)) ended(program, status);
      tcsetpgrp(terminal, getpid());
      look("halted");
      looked = used;
      break;
    case 'c':
    case 'C':
      tcsetpgrp(terminal, program);
      if (*one == 'C') go_on_below(program);
      else killpg(program, SIGCONT);
      /* Whoever types before the program has its mode again would see an echo. */
      for (struct termios mode; tcgetattr(terminal, &mode) == 0 && mode.c_lflag == before.c_lflag;) {
        if (now() > limit) finish(program, "\n[the mode never comes back]\n");
        hear(5);
      }
      killpg(program, SIGCONT);
      break;
  }
}

/* All that appears at the terminal, and how it is there whenever somebody looks, goes into the file `output`. */
value tessera_terminal(value words, value steps, value output) {
  CAMLparam3(words, steps, output);
  pid_t shell = fork();
  if (shell == 0) {
    char name[100];
    size_t count = Wosize_val(words);
    char *argv[count + 1];
    for (size_t i = 0; i < count; i++) argv[i] = strdup(String_val(Field(words, i)));
    argv[count] = NULL;
    prctl(PR_SET_PDEATHSIG, SIGKILL);
    limit = now() + 15;
    out = open(String_val(output), O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    setsid();
    other_side = posix_openpt(O_RDWR | O_NOCTTY | O_CLOEXEC);
    if (other_side < 0 || grantpt(other_side) != 0 || unlockpt(other_side) != 0 || ptsname_r(other_side, name, sizeof name) != 0) finish(0, "[no terminal here]\n");
    /* The first one that a session opens is its own. */
    terminal = open(name, O_RDWR | O_CLOEXEC);
    signal(SIGTTOU, SIG_IGN);
    tcgetattr(terminal, &before);
    /* A new line stays one. */
    before.c_oflag &= ~(tcflag_t)OPOST;
    tcsetattr(terminal, TCSANOW, &before);
    tcgetattr(terminal, &before);
    pid_t program = fork();
    if (program == 0) {
      setpgid(0, 0);
      tcsetpgrp(terminal, getpid());
      for (int s = 1; s < NSIG; s++) signal(s, SIG_DFL);
      sigset_t none;
      sigemptyset(&none);
      sigprocmask(SIG_SETMASK, &none, NULL);
      for (int i = 0; i < 3; i++) dup2(terminal, i);
      setenv("TERM", "some-terminal", 1);
      execv(argv[0], argv);
      _exit(127);
    }
    setpgid(program, program);
    for (mlsize_t i = 0; i < Wosize_val(steps); i++) step(program, String_val(Field(steps, i)));
    int status;
    while (waitpid(program, &status, WNOHANG) == 0) {
      if (now() > limit) finish(program, "\n[never ends]\n");
      hear(20);
    }
    ended(program, status);
  }
  int status;
  while (waitpid(shell, &status, 0) < 0 && errno == EINTR) {}
  CAMLreturn(Val_unit);
}

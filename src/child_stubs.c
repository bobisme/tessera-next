/* See child.ml. */

#define _GNU_SOURCE
#include <caml/mlvalues.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdlib.h>
#include <sys/file.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

/* The kernel sends SIGKILL when the parent ends. If it ended before we asked for that, somebody else is the parent by now. */
static void bind_to(pid_t parent) {
  prctl(PR_SET_PDEATHSIG, SIGKILL);
  if (getppid() != parent) _exit(1);
}

value tessera_child_bind(value parent) {
  bind_to(Int_val(parent));
  return Val_unit;
}

static char **words_of(value array) {
  mlsize_t count = Wosize_val(array);
  char **words = malloc((count + 1) * sizeof *words);
  if (words == NULL) abort();
  for (mlsize_t i = 0; i < count; i++) words[i] = (char *)String_val(Field(array, i));
  words[count] = NULL;
  return words;
}

/* The type lock of leftovers.ml: 0, we have it; 1, somebody else has it; 2, nothing can be locked here, as folders on NFS. */
value tessera_try_lock(value file) {
  if (flock(Int_val(file), LOCK_EX | LOCK_NB) == 0) return Val_int(0);
  return Val_int(errno == EWOULDBLOCK ? 1 : 2);
}

/* This process goes on as the program in this file, which may be deleted by now. Gives only what went wrong, below 0. */
value tessera_child_become(value file, value words) {
  char **argv = words_of(words);
  fexecve(Int_val(file), argv, environ);
  int wrong = errno;
  free(argv);
  return Val_int(-wrong);
}

/* As execvpe, with the places where it would look. Not inline: the child has our variables, too, and would change them for us. */
__attribute__((noinline)) static int start_first(char **places, char **argv, char **envp) {
  int wrong = ENOENT;
  for (; *places != NULL; places++) {
    execve(*places, argv, envp);
    if (errno == ENOEXEC) {
      size_t count = 0;
      while (argv[count] != NULL) count++;
      char *shell[count + 2];
      shell[0] = "/bin/sh";
      shell[1] = *places;
      for (size_t i = 1; i <= count; i++) shell[i + 1] = argv[i];
      execve(shell[0], shell, envp);
      return errno;
    }
    if (errno == EACCES) wrong = EACCES;
    else if (errno != ENOENT && errno != ENOTDIR && errno != ESTALE && errno != ENODEV && errno != ETIMEDOUT) return errno;
  }
  return wrong;
}

/* Gives the number of the process, or what went wrong as a number below 0. Nothing here lets OCaml move its strings meanwhile. With vfork, since
   copying the tables for the memory of a large compiler takes longer than many a program that it starts. */
value tessera_child_start(value program, value words, value environment, value files, value more) {
  char **argv = words_of(words), **envp = words_of(environment), **places = words_of(Field(more, 2));
  const char *directory = String_val(Field(more, 1));
  volatile int wrong = 0;
  pid_t parent = getpid();
  sigset_t all, before;
  /* No handler of OCaml may run in the child, which still has our memory. */
  sigfillset(&all);
  sigprocmask(SIG_SETMASK, &all, &before);
  pid_t pid = vfork();
  if (pid == 0) {
    int at[3];
    bind_to(parent);
    struct rlimit limit;
    rlim_t most = Long_val(Field(more, 0));
    if (most > 0 && getrlimit(RLIMIT_CPU, &limit) == 0) {
      if (limit.rlim_cur == RLIM_INFINITY || limit.rlim_cur > most) limit.rlim_cur = most;
      if (limit.rlim_max == RLIM_INFINITY || limit.rlim_max > most) limit.rlim_max = most;
      setrlimit(RLIMIT_CPU, &limit);
    }
    for (int i = 0; i < 3; i++) at[i] = fcntl(Int_val(Field(files, i)), F_DUPFD_CLOEXEC, 3);
    for (int i = 0; i < 3; i++)
      if (at[i] < 0 || dup2(at[i], i) < 0) {
        wrong = errno;
        _exit(127);
      }
    /* What has a handler gets back the usual effect with execve, but only then. */
    for (int s = 1; s < NSIG; s++) {
      struct sigaction one;
      if (sigaction(s, NULL, &one) == 0 && one.sa_handler != SIG_IGN && one.sa_handler != SIG_DFL) signal(s, SIG_DFL);
    }
    sigprocmask(SIG_SETMASK, &before, NULL);
    if (*directory == 0) {
      execvpe(String_val(program), argv, envp);
      wrong = errno;
    } else if (chdir(directory) != 0) {
      wrong = 10000 + errno;
    } else {
      wrong = start_first(places, argv, envp);
    }
    _exit(127);
  }
  if (pid < 0) wrong = errno;
  sigprocmask(SIG_SETMASK, &before, NULL);
  free(argv);
  free(envp);
  free(places);
  if (wrong != 0) {
    if (pid > 0) while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
    return Val_int(-wrong);
  }
  return Val_int(pid);
}

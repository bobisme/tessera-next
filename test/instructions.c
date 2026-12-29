/* Counts the instructions of this process outside of the kernel. Linux lets everybody do that for processes of their own, unless
   /proc/sys/kernel/perf_event_paranoid is above 2. */

#include <caml/alloc.h>
#include <caml/mlvalues.h>
#include <linux/perf_event.h>
#include <stdint.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>

/* children: also all processes that start from here on. Gives a file, or -1 if this machine cannot count. */
value tessera_count_start(value children) {
  struct perf_event_attr what;
  memset(&what, 0, sizeof what);
  what.size = sizeof what;
  what.type = PERF_TYPE_HARDWARE;
  what.config = PERF_COUNT_HW_INSTRUCTIONS;
  what.exclude_kernel = 1;
  what.exclude_hv = 1;
  what.inherit = Bool_val(children);
  what.read_format = PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING;
  return Val_long(syscall(SYS_perf_event_open, &what, 0, -1, -1, PERF_FLAG_FD_CLOEXEC));
}

/* If others count too, the processor takes turns; then this is what it would have been. */
value tessera_count_read(value file) {
  uint64_t found[3];
  if (read(Int_val(file), found, sizeof found) != sizeof found || found[2] == 0) return caml_copy_double(-1.0);
  return caml_copy_double((double)found[0] * ((double)found[1] / (double)found[2]));
}

"""For subprocess: a program that these scripts start ends with them, and in any case after some seconds of CPU. As src/child.ml."""
import ctypes
import os
import resource
import signal

LIBC = ctypes.CDLL(None)
PR_SET_PDEATHSIG = 1


def bound(seconds=60):
    """preexec_fn=bound()"""
    parent = os.getpid()

    def in_child():
        LIBC.prctl(PR_SET_PDEATHSIG, signal.SIGKILL)
        # It ended before the line above.
        if os.getppid() != parent:
            os._exit(1)
        soft, hard = (seconds if n == resource.RLIM_INFINITY else min(n, seconds) for n in resource.getrlimit(resource.RLIMIT_CPU))
        resource.setrlimit(resource.RLIMIT_CPU, (soft, hard))

    return in_child

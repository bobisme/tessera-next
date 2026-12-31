//! `process.show`: a program that has our terminal, input and output, as an editor needs it.
//!
//! It stays in our own process group, as with git and its editor. In a group of its own, `ours | less` would leave less in the background, which then halts us all.
//! So what somebody types there, Ctrl-C, Ctrl-\ or Ctrl-Z, reaches us too, and `theirs` is deaf to it. After a program that a signal has ended, or while it is halted, the terminal gets
//! back the mode that it had. What a program that ends by itself has set there stays, as in a shell: that is what `stty -echo` is for.
//!
//! Only one at a time: another task waits for its turn. Whoever ends programs (process.rs) calls `over`, so a release finds the terminal as it was, and can show a program itself.

use crate::process::{self, Child};
use crate::task::{self, SIGNAL};
use crate::{Word, tasks};
use core::ptr;
use core::sync::atomic::{AtomicI32, AtomicUsize, Ordering::SeqCst};

/// The number of the program. 0: none.
static NUMBER: AtomicI32 = AtomicI32::new(0);
static TASK: AtomicUsize = AtomicUsize::new(0);
/// Is readable when it has ended. Below 0: this system has none.
static mut END: i32 = -1;
/// Below 0: there is none, or it is not ours now.
static TERMINAL: AtomicI32 = AtomicI32::new(-1);
static mut MODE: libc::termios = unsafe { core::mem::zeroed() };
/// A bit for each signal that came while we were deaf to it.
static SEEN: AtomicI32 = AtomicI32::new(0);

/// What somebody types who means the program that has the terminal.
const TYPED: [i32; 3] = [libc::SIGINT, libc::SIGQUIT, libc::SIGTSTP];
static mut BEFORE: [libc::sigaction; 3] = unsafe { core::mem::zeroed() };

extern "C" fn theirs(signal: i32) {
    SEEN.fetch_or(1 << signal, SeqCst);
}

unsafe fn is_ours(terminal: i32) -> bool {
    unsafe { terminal >= 0 && libc::tcgetpgrp(terminal) == libc::getpgrp() }
}

unsafe fn set_mode(mode: *const libc::termios) {
    unsafe {
        let terminal = TERMINAL.load(SeqCst);
        // In the background it belongs to somebody else.
        if is_ours(terminal) {
            libc::tcsetattr(terminal, libc::TCSADRAIN, mode);
        }
    }
}

/// Is this the mode that the terminal had before the program came?
unsafe fn is_first(mode: &libc::termios) -> bool {
    unsafe {
        let first = &*(&raw const MODE);
        mode.c_iflag == first.c_iflag && mode.c_oflag == first.c_oflag && mode.c_cflag == first.c_cflag && mode.c_lflag == first.c_lflag && mode.c_cc == first.c_cc
    }
}

unsafe fn be_deaf() {
    unsafe {
        SEEN.store(0, SeqCst);
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = theirs as extern "C" fn(i32) as usize;
        action.sa_flags = libc::SA_ONSTACK;
        for (i, signal) in TYPED.iter().enumerate() {
            let before = &raw mut BEFORE[i];
            libc::sigaction(*signal, ptr::null(), before);
            // What nohup or a shell has turned off stays so, there too.
            if (*before).sa_sigaction != libc::SIG_IGN {
                libc::sigaction(*signal, &action, ptr::null_mut());
            }
        }
    }
}

/// Has somebody typed this while we were deaf to it, or does it wait for us now? Whoever lets us go on takes a halt away that waits. `is_shown`: also if it came before all signals were
/// blocked for the start of the program that is shown.
pub(crate) unsafe fn is_typed(signal: i32, is_shown: bool) -> bool {
    unsafe {
        let mut waiting: libc::sigset_t = core::mem::zeroed();
        libc::sigpending(&mut waiting);
        libc::sigismember(&waiting, signal) == 1 || is_shown && SEEN.load(SeqCst) & 1 << signal != 0
    }
}

/// What was typed before there was a program that could hear it. Called right after the fork, while all signals are blocked, here and there: so one that it has got itself stays one.
pub(crate) unsafe fn pass_on(number: i32) {
    for signal in TYPED {
        unsafe {
            if is_typed(signal, true) {
                libc::kill(number, signal);
            }
        }
    }
}

/// Ctrl-C was meant for all of us.
unsafe fn end_too() {
    unsafe {
        task::hear(libc::SIGINT);
        if task::depth() == 0 && !tasks::are_several() {
            task::end_by_signal()
        }
    }
}

/// Ctrl-C can come while we are not deaf yet, or not any more. Outside of all brackets nobody else would look whether it did (bn-2yce).
unsafe fn listen_no_more() {
    unsafe {
        task::listen_no_more();
        if SIGNAL.load(SeqCst) != 0 && task::depth() == 0 && !tasks::are_several() {
            task::end_by_signal()
        }
    }
}

/// This program has ended. Also called by a handler: so it only does what is allowed there.
pub(crate) unsafe fn over(number: i32, by_signal: bool) {
    unsafe {
        if number == 0 || NUMBER.load(SeqCst) != number {
            return;
        }
        if by_signal {
            set_mode(&raw const MODE);
        }
        let terminal = TERMINAL.swap(-1, SeqCst);
        if terminal >= 0 {
            libc::close(terminal);
        }
        if END >= 0 {
            libc::close(END);
            END = -1;
        }
        for (i, signal) in TYPED.iter().enumerate() {
            libc::sigaction(*signal, &raw const BEFORE[i], ptr::null_mut());
        }
        NUMBER.store(0, SeqCst);
    }
}

/// It is halted, and its keyboard with it. So we halt too, and whoever started us has the terminal, until somebody lets us go on.
unsafe fn halt(number: i32) {
    unsafe {
        let mut mode: libc::termios = core::mem::zeroed();
        let has_mode = is_ours(TERMINAL.load(SeqCst)) && libc::tcgetattr(TERMINAL.load(SeqCst), &mut mode) == 0;
        // vim and less put the terminal right before they halt, and set their own mode when they go on: at the same time as we do, so this must not undo it.
        let has_mode = has_mode && !is_first(&mode);
        set_mode(&raw const MODE);
        let deaf = libc::signal(libc::SIGTSTP, libc::SIG_DFL);
        // Not SIGSTOP: where no shell could let us go on, this one does nothing.
        libc::raise(libc::SIGTSTP);
        libc::signal(libc::SIGTSTP, deaf);
        if has_mode {
            set_mode(&mode);
        }
        libc::kill(number, libc::SIGCONT);
    }
}

/// Another task has the terminal.
unsafe fn wait_for_turn() {
    unsafe {
        while NUMBER.load(SeqCst) != 0 {
            if TASK.load(SeqCst) == tasks::current() {
                // Whoever waited for that one will never go on. It should have ended with it.
                process::end_one(NUMBER.load(SeqCst));
                continue;
            }
            // One of our own, since the number of the other one can soon be that of another file.
            let end = if END >= 0 { libc::fcntl(END, libc::F_DUPFD_CLOEXEC, 3) } else { -1 };
            tasks::wait_for(&mut [tasks::reads(end), tasks::NO_FILE, tasks::NO_FILE], if end < 0 { 20 } else { -1 });
            if end >= 0 {
                libc::close(end);
            }
        }
    }
}

/// How it ended.
unsafe fn wait(number: i32) -> i32 {
    unsafe {
        loop {
            let several = tasks::are_several();
            let has_terminal = TERMINAL.load(SeqCst) >= 0;
            let how = if has_terminal { libc::WUNTRACED } else { 0 } | if several { libc::WNOHANG } else { 0 };
            let mut status = 0;
            let found = libc::waitpid(number, &mut status, how);
            if found == number {
                if !libc::WIFSTOPPED(status) {
                    return status;
                }
                halt(number);
            } else if found < 0 && crate::files::errno() != libc::EINTR {
                return process::LOST;
            }
            task::look();
            // Outside of all brackets too, or the terminal would stay as it is.
            if SIGNAL.load(SeqCst) != 0 && task::depth() == 0 && !several {
                process::end_one(number);
                task::end_by_signal()
            }
            if several && found == 0 {
                // Nothing here says that it was halted.
                let most = if END < 0 { 20 } else if has_terminal { 100 } else { -1 };
                tasks::wait_for(&mut [tasks::reads(END), tasks::NO_FILE, tasks::NO_FILE], most);
            }
        }
    }
}

/// The numbers are those of tes_process_all.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_process_shown(words: *const Word) -> Word {
    unsafe {
        task::look();
        wait_for_turn();
        task::listen();
        let terminal = libc::open(c"/dev/tty".as_ptr(), libc::O_RDWR | libc::O_CLOEXEC | libc::O_NOCTTY);
        if is_ours(terminal) && libc::tcgetattr(terminal, &raw mut MODE) == 0 {
            TERMINAL.store(terminal, SeqCst);
        } else if terminal >= 0 {
            libc::close(terminal);
        }
        be_deaf();
        let mut child: Child = match process::start_shown(words, |number| {
            TASK.store(tasks::current(), SeqCst);
            END = libc::syscall(libc::SYS_pidfd_open, number, 0) as i32;
            NUMBER.store(number, SeqCst);
        }) {
            Ok(child) => child,
            Err(code) => {
                let reason = crate::REASON;
                NUMBER.store(-1, SeqCst);
                over(-1, false);
                // Nobody else is there who could have heard it.
                for signal in TYPED {
                    if SEEN.load(SeqCst) & 1 << signal != 0 {
                        if signal == libc::SIGINT { end_too() } else { libc::raise(signal); }
                    }
                }
                task::look();
                listen_no_more();
                crate::REASON = reason;
                return code;
            }
        };
        let number = child.number;
        let status = wait(number);
        let interrupted = SEEN.load(SeqCst) & 1 << libc::SIGINT != 0;
        over(number, status != process::LOST && libc::WIFSIGNALED(status));
        let code = child.ended(status);
        if interrupted && code == process::KILLED && libc::WTERMSIG(status) == libc::SIGINT {
            // It has not caught it.
            end_too()
        }
        task::look();
        listen_no_more();
        if process::is_bad_end(code) {
            child.report();
        }
        code
    }
}

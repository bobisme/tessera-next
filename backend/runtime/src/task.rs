//! `task.bracket`: what has to be undone is undone once, whatever ends the program.
//!
//! A stop and a signal always end the program. So nobody goes back through the calls: the stack is left as it is, and the releases that are still open run on a
//! stack of their own, the innermost first. Then the program ends.
//!
//! A signal only sets a word (`CELL`), which stands in the program. Its code looks at that word at each round of a loop and at the start of each function that calls another
//! one, so where no object is half made. While the program waits for the system, the signal interrupts that, and `interrupted` comes here. Programs without a
//! bracket have neither the word nor the code for it.

use crate::{process, tasks};
use crate::{Word, fail, memory, prepare};
use alloc::vec::Vec;
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicI64, AtomicPtr, AtomicUsize, Ordering::SeqCst};

pub(crate) struct Bracket {
    /// A function of the program: takes 1 if a signal is why, 0 for a stop, and releases.
    pub(crate) undo: *mut Word,
    /// Its body is over, and its release has begun: nobody may begin it again.
    pub(crate) releasing: bool,
    /// Its task has not stopped, but another one has: `gather`.
    pub(crate) is_canceled: bool,
}

/// Those of the task that runs.
static mut OPEN: Vec<Bracket> = Vec::new();
/// How many there are in all tasks, for the handlers: these may not look into a Vec that is just growing.
static DEPTH: AtomicUsize = AtomicUsize::new(0);
/// How many are releasing around what runs now. No signal cancels that.
pub(crate) static RELEASING: AtomicUsize = AtomicUsize::new(0);
/// The word that the program looks at: is there something to do for `tes_task_look`?
static CELL: AtomicPtr<Word> = AtomicPtr::new(ptr::null_mut());
/// Calls a function of the program. Made by the compiler, since those have another way to be called.
static mut RUN: Option<unsafe extern "C" fn(*mut Word, Word) -> Word> = None;

/// The first signal, or 0, and when it came.
pub(crate) static SIGNAL: AtomicI32 = AtomicI32::new(0);
static SINCE: AtomicI64 = AtomicI64::new(0);
/// The stack was full, and a reserve is open: see `make_room`.
pub(crate) static FULL: AtomicBool = AtomicBool::new(false);
/// Each stack has one reserve. This one is in use.
pub(crate) static HAS_RESERVE: AtomicBool = AtomicBool::new(false);

const SIGNALS: [i32; 4] = [libc::SIGINT, libc::SIGTERM, libc::SIGHUP, libc::SIGALRM];
static mut BEFORE: [libc::sigaction; 4] = unsafe { core::mem::zeroed() };

/// `timeout` and others send the same signal twice, to the program and to its group. That is one.
const ONE_SIGNAL: i64 = 100;
/// A signal can come right before the program begins to wait. So one that nobody has seen yet knocks again, after so many microseconds.
const AGAIN: i64 = 10_000;

/// For the releases.
unsafe fn stack_size() -> usize {
    if unsafe { memory::is_checking() } { 1 << 22 } else { 1 << 26 }
}

pub(crate) unsafe fn milliseconds() -> i64 {
    unsafe {
        let mut now: libc::timespec = core::mem::zeroed();
        libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut now);
        now.tv_sec * 1000 + now.tv_nsec / 1_000_000
    }
}

pub(crate) unsafe fn set_cell(value: Word) {
    let cell = CELL.load(SeqCst);
    if !cell.is_null() {
        unsafe { cell.write_volatile(value) }
    }
}

pub(crate) unsafe fn knock(every: i64) {
    unsafe {
        let every = libc::timeval { tv_sec: 0, tv_usec: every };
        let timer = libc::itimerval { it_interval: every, it_value: every };
        libc::setitimer(libc::ITIMER_REAL, &timer, ptr::null_mut());
    }
}

unsafe fn all_signals() -> libc::sigset_t {
    unsafe {
        let mut all: libc::sigset_t = core::mem::zeroed();
        for signal in SIGNALS {
            libc::sigaddset(&mut all, signal);
        }
        all
    }
}

/// For the first thread of the process, which only waits for the one in which the program runs: a signal has to interrupt the one that works.
pub(crate) unsafe fn be_quiet() {
    unsafe {
        libc::pthread_sigmask(libc::SIG_BLOCK, &all_signals(), ptr::null_mut());
    }
}

/// The program that had the terminal ended by this signal, which was meant for us too.
pub(crate) unsafe fn hear(signal: i32) {
    if SIGNAL.load(SeqCst) == 0 {
        heard(signal)
    }
}

extern "C" fn heard(signal: i32) {
    unsafe {
        if signal == libc::SIGALRM {
            return;
        }
        let error = *libc::__errno_location();
        if SIGNAL.load(SeqCst) == 0 {
            SINCE.store(milliseconds(), SeqCst);
            SIGNAL.store(signal, SeqCst);
            if RELEASING.load(SeqCst) == 0 {
                set_cell(1);
            }
            // While one task releases, others can wait.
            if RELEASING.load(SeqCst) == 0 || tasks::are_several() {
                knock(AGAIN);
            }
        } else if signal != SIGNAL.load(SeqCst) || milliseconds() - SINCE.load(SeqCst) >= ONE_SIGNAL {
            process::kill_groups();
            die(signal)
        }
        *libc::__errno_location() = error;
    }
}

/// As if nobody had listened, so that whoever started this program sees which signal it was.
unsafe fn die(signal: i32) -> ! {
    unsafe {
        libc::signal(signal, libc::SIG_DFL);
        let mut one: libc::sigset_t = core::mem::zeroed();
        libc::sigaddset(&mut one, signal);
        libc::pthread_sigmask(libc::SIG_UNBLOCK, &one, ptr::null_mut());
        libc::raise(signal);
        libc::_exit(128 + signal)
    }
}

/// How many need us to listen: the first bracket, and a program that has the terminal.
static mut LISTENERS: usize = 0;

pub(crate) unsafe fn listen() {
    unsafe {
        LISTENERS += 1;
        if LISTENERS > 1 {
            return;
        }
        let mut action: libc::sigaction = core::mem::zeroed();
        // Two handlers never run into each other.
        action.sa_mask = all_signals();
        action.sa_sigaction = heard as extern "C" fn(i32) as usize;
        // The stack of the program may be full.
        action.sa_flags = libc::SA_ONSTACK;
        for (i, signal) in SIGNALS.iter().enumerate() {
            let before = &raw mut BEFORE[i];
            libc::sigaction(*signal, ptr::null(), before);
            // What nohup or a shell has turned off stays so.
            if (*before).sa_sigaction != libc::SIG_IGN || *signal == libc::SIGALRM {
                libc::sigaction(*signal, &action, ptr::null_mut());
            }
        }
        // Whoever started this program may have blocked it.
        let mut knocks: libc::sigset_t = core::mem::zeroed();
        libc::sigaddset(&mut knocks, libc::SIGALRM);
        libc::pthread_sigmask(libc::SIG_UNBLOCK, &knocks, ptr::null_mut());
    }
}

pub(crate) unsafe fn listen_no_more() {
    unsafe {
        LISTENERS -= 1;
        if LISTENERS > 0 {
            return;
        }
        knock(0);
        for (i, signal) in SIGNALS.iter().enumerate() {
            libc::sigaction(*signal, &raw const BEFORE[i], ptr::null_mut());
        }
    }
}

/// How many brackets are open, in all tasks.
pub(crate) fn depth() -> usize {
    DEPTH.load(SeqCst)
}

pub(crate) unsafe fn open() -> &'static mut Vec<Bracket> {
    unsafe { &mut *(&raw mut OPEN) }
}

unsafe fn begin_release() {
    unsafe {
        if let Some(last) = open().last_mut() {
            last.releasing = true;
        }
        // In this order: a signal between the two finds that it has to wait.
        RELEASING.fetch_add(1, SeqCst);
        set_cell(0);
    }
}

unsafe fn end_bracket() {
    unsafe {
        open().pop();
        DEPTH.fetch_sub(1, SeqCst);
        RELEASING.fetch_sub(1, SeqCst);
    }
}

/// What the runtime needs of the program: the word that this looks at, and the function that calls others.
pub(crate) unsafe fn can_call(cell: *mut Word, run: unsafe extern "C" fn(*mut Word, Word) -> Word) {
    unsafe {
        RUN = Some(run);
        CELL.store(cell, SeqCst);
    }
}

pub(crate) unsafe fn call(function: *mut Word, argument: Word) -> Word {
    unsafe { if let Some(run) = RUN { run(function, argument) } else { 0 } }
}

/// The body begins. What `undo` releases is there already.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_task_enter(undo: *mut Word, cell: *mut Word, run: unsafe extern "C" fn(*mut Word, Word) -> Word) -> Word {
    unsafe {
        can_call(cell, run);
        // A release that begins has to have room, so a body does not even begin without it. This stop, below, releases on another stack.
        let has_room = room() >= ROOM;
        if !has_room {
            open_reserve();
        }
        if depth() == 0 {
            listen();
        }
        open().push(Bracket { undo, releasing: false, is_canceled: false });
        DEPTH.fetch_add(1, SeqCst);
        if !has_room {
            too_deep()
        }
        0
    }
}

/// The body has given its value. From here on the release counts as begun, and the program calls it itself.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_task_leave() -> Word {
    unsafe {
        // The deepest place of the body was too deep, and nobody has looked since. This release has not begun yet.
        if FULL.load(SeqCst) {
            too_deep()
        }
        begin_release();
        if let Some(last) = open().last() {
            memory::tes_drop(last.undo);
        }
        process::move_out(open().len() - 1);
        0
    }
}

/// The release is done.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_task_left() -> Word {
    unsafe {
        end_bracket();
        if depth() == 0 {
            listen_no_more();
        }
        // One that came during the release had to wait until here. With other tasks `look` ends the program.
        if depth() == 0 && !tasks::are_several() && SIGNAL.load(SeqCst) != 0 {
            end_by_signal()
        }
        look();
        0
    }
}

pub(crate) unsafe fn end_by_signal() -> ! {
    unsafe {
        #[cfg(feature = "count")]
        crate::count::write();
        die(SIGNAL.load(SeqCst))
    }
}

/// The program has seen that its word is not 0.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_task_look() -> Word {
    unsafe {
        look();
        0
    }
}

/// Does not come back if a signal cancels what runs now. Whoever calls this has nothing half done.
pub(crate) unsafe fn look() {
    unsafe {
        if FULL.load(SeqCst) {
            too_deep()
        }
        if tasks::are_several() {
            if tasks::is_over() {
                tasks::leave()
            }
            return;
        }
        if SIGNAL.load(SeqCst) != 0 && RELEASING.load(SeqCst) == 0 && depth() > 0 {
            knock(0);
            release_all(true);
            end_by_signal()
        }
    }
}

/// The program ends. Each release that has not begun runs now. One that is under way was cut short by a stop: it does not begin again.
pub(crate) unsafe fn release_all(is_canceled: bool) {
    unsafe {
        if depth() == 0 {
            return;
        }
        // What comes now needs room here, and begins anew on another stack.
        if room() < ROOM {
            open_reserve();
        }
        FULL.store(false, SeqCst);
        let mut attributes: libc::pthread_attr_t = core::mem::zeroed();
        let mut thread: libc::pthread_t = core::mem::zeroed();
        libc::pthread_attr_init(&mut attributes);
        libc::pthread_attr_setstacksize(&mut attributes, stack_size());
        libc::pthread_attr_setguardsize(&mut attributes, crate::below());
        // The old stack may be full. It stays as it is, and its thread only waits.
        let why = is_canceled as usize as *mut libc::c_void;
        libc::pthread_sigmask(libc::SIG_BLOCK, &all_signals(), ptr::null_mut());
        if libc::pthread_create(&mut thread, &attributes, release_there, why) == 0 {
            libc::pthread_join(thread, ptr::null_mut());
        } else {
            libc::pthread_sigmask(libc::SIG_UNBLOCK, &all_signals(), ptr::null_mut());
            release_here(is_canceled as Word);
        }
    }
}

extern "C" fn release_there(why: *mut libc::c_void) -> *mut libc::c_void {
    unsafe {
        prepare(&why as *const _ as usize, stack_size());
        HAS_RESERVE.store(false, SeqCst);
        libc::pthread_sigmask(libc::SIG_UNBLOCK, &all_signals(), ptr::null_mut());
        release_here(why as Word);
        ptr::null_mut()
    }
}

unsafe fn release_here(is_canceled: Word) {
    unsafe {
        while let Some(last) = open().last() {
            if last.releasing {
                end_bracket();
                continue;
            }
            let (undo, is_canceled) = (last.undo, is_canceled | last.is_canceled as Word);
            begin_release();
            let inside = open().len();
            process::end_those(|depth, _| depth >= inside);
            call(undo, is_canceled);
            // It was too deep, and nobody has looked since. That is its own mistake, not one of the next release, which gets a new stack.
            if FULL.load(SeqCst) {
                too_deep()
            }
            end_bracket();
        }
        // Also what a release has begun that was cut short.
        process::end_those(|_, _| true);
    }
}

const ROOM: usize = 1 << 18;

pub(crate) fn too_deep() -> ! {
    FULL.store(false, SeqCst);
    fail("calls are nested too deeply")
}

/// The last address that the stack may use, without its reserve.
unsafe fn last_address() -> usize {
    unsafe { crate::STACK.0 + crate::guard() }
}

/// So much is left of the stack.
fn room() -> usize {
    let here = 0u8;
    (&raw const here as usize).saturating_sub(unsafe { last_address() })
}

/// 512 KB more, once for each stack.
unsafe fn open_reserve() -> bool {
    unsafe {
        const PAGE: usize = 1 << 12;
        if HAS_RESERVE.load(SeqCst) {
            return false;
        }
        let from = (last_address() - 2 * ROOM) & !(PAGE - 1);
        // Up to where the stack begins, which changes nothing where it is in use.
        let until = (crate::STACK.1 - crate::ABOVE) & !(PAGE - 1);
        // Newer versions of glibc guard the stack in this way, older ones by permissions. An old kernel does not know it, and then there is nothing to take away.
        const MADV_GUARD_REMOVE: i32 = 103;
        libc::madvise(from as *mut libc::c_void, until - from, MADV_GUARD_REMOVE);
        let is_open = libc::mprotect(from as *mut libc::c_void, until - from, libc::PROT_READ | libc::PROT_WRITE) == 0;
        // Not before: the calls above can be what no longer fits, and then the handler does the same.
        HAS_RESERVE.store(is_open, SeqCst);
        is_open
    }
}

/// The stack is full. With a bracket open, the program goes on for a moment, on the reserve, until it looks at its word: here it may be in the middle of anything.
pub(crate) unsafe fn make_room() -> bool {
    unsafe {
        if (depth() == 0 && tasks::current() == 0) || !open_reserve() {
            return false;
        }
        FULL.store(true, SeqCst);
        set_cell(1);
        true
    }
}

/// A stop, with the releases that it leaves behind.
pub(crate) unsafe fn stopped() {
    unsafe { release_all(false) }
}

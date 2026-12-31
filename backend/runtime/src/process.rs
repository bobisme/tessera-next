//! Other programs: `process.run` and `process.lines`. What such a program prints is read by streams.rs like a file, and here is what a file has not:
//! a second pipe, which has to be read at the same time, or the program would wait for ever once that one is full; and an end that can be a bad one.
//! Whoever lets go of the reader ends the program too. src/process.ml is the same for the evaluator.

use crate::files::{errno, name_of};
use crate::{WORDS, Word, items, refused, task, tasks, tes_array, text_of, write_all};
use alloc::string::String;
use alloc::vec::Vec;
use core::ffi::{CStr, c_char};
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicUsize, Ordering::SeqCst};

pub(crate) struct Child {
    /// 0: it has ended, and nobody has to wait for it any more.
    number: i32,
    /// Its error output. Below 0: closed.
    errors: i32,
    said: Vec<u8>,
    left_out: usize,
    /// As a shell says it: 128 and the number of the signal if one ended it.
    code: Word,
    /// So many of the names in READ were read before it began.
    read: usize,
    /// Its place in BOUND, if it began in a bracket or a task.
    bound: Option<usize>,
}

/// A program that has to end if what began it is canceled.
struct Bound {
    /// 0: a free place.
    number: AtomicI32,
    /// The task that began it, and how many brackets were open there.
    task: AtomicUsize,
    depth: AtomicUsize,
    /// With a bracket open around it, it has a session of its own: so Ctrl-C reaches only us, and we reach what it has started. A bracket of another task does not count: with
    /// the last bracket we stop to listen, and then nobody would end what is in that session.
    has_group: AtomicBool,
}

/// Those that began in a bracket or in a task. A handler reads this at any moment, so it never moves. If all are taken, the next program is as one without a bracket.
static BOUND: [Bound; 4096] = [const { Bound { number: AtomicI32::new(0), task: AtomicUsize::new(0), depth: AtomicUsize::new(0), has_group: AtomicBool::new(false) } }; 4096];

/// Behind so many places nobody has ever been.
static USED: AtomicUsize = AtomicUsize::new(0);

fn bound() -> &'static [Bound] {
    &BOUND[..USED.load(SeqCst)]
}

impl Bound {
    unsafe fn signal(&self, signal: i32) {
        let number = self.number.load(SeqCst);
        if number > 0 {
            unsafe { libc::kill(if self.has_group.load(SeqCst) { -number } else { number }, signal) };
        }
    }
}

/// The program ends at once: called by a handler.
pub(crate) unsafe fn kill_groups() {
    for one in bound() {
        unsafe { one.signal(libc::SIGKILL) }
    }
}

/// A bracket is over. What began in it and still runs belongs to the ones around it.
pub(crate) fn move_out(depth: usize) {
    for one in bound() {
        if one.task.load(SeqCst) == tasks::current() {
            one.depth.fetch_min(depth, SeqCst);
        }
    }
}

/// The same for all that this task has begun.
pub(crate) fn hand_over(task: usize, to: usize, depth: usize) {
    for one in bound() {
        if one.number.load(SeqCst) > 0 && one.task.load(SeqCst) == task {
            one.depth.store(depth, SeqCst);
            one.task.store(to, SeqCst);
        }
    }
}

/// Ends those of which this is true, by how many brackets were open and the task. They get a second together to do it by themselves.
pub(crate) unsafe fn end_those(is_meant: impl Fn(usize, usize) -> bool) {
    unsafe {
        let is_meant = |one: &Bound| one.number.load(SeqCst) > 0 && is_meant(one.depth.load(SeqCst), one.task.load(SeqCst));
        for one in bound() {
            if is_meant(one) {
                one.signal(libc::SIGTERM)
            }
        }
        let mut left = 1000;
        for one in bound() {
            if !is_meant(one) {
                continue;
            }
            let number = one.number.load(SeqCst);
            let mut has_ended = wait_quietly(number, libc::WNOHANG).is_some();
            while left > 0 && !has_ended {
                libc::usleep(1000);
                left -= 1;
                has_ended = wait_quietly(number, libc::WNOHANG).is_some();
            }
            // Others in the group may still be there. Without a group, this number can belong to somebody else by now.
            if !has_ended || one.has_group.load(SeqCst) {
                one.signal(libc::SIGKILL);
            }
            if !has_ended {
                wait_quietly(number, 0);
            }
            one.number.store(0, SeqCst);
        }
    }
}

/// The numbers that tes_fs_nextLine and tes_process_all give besides those of `io.error`.
const EXITED: Word = 20;
const KILLED: Word = 21;

/// Of its error output the last part stays: what went wrong mostly stands at the end.
const KEPT: usize = 64 << 10;

/// The names of the variables that the program has read with env.get.
static mut READ: Vec<Vec<u8>> = Vec::new();

pub(crate) unsafe fn has_read(name: &[u8]) {
    unsafe {
        if !READ.iter().any(|one| one == name) {
            READ.push(name.to_vec());
        }
    }
}

unsafe fn name_in(entry: *const c_char) -> &'static [u8] {
    unsafe {
        let entry = CStr::from_ptr(entry).to_bytes();
        &entry[..entry.iter().position(|c| *c == b'=').unwrap_or(entry.len())]
    }
}

/// Does the other program see this variable?
unsafe fn is_given(name: &[u8], read: usize) -> bool {
    unsafe {
        let usual = matches!(name, b"PATH" | b"HOME" | b"TZ" | b"LANG" | b"LANGUAGE") || name.starts_with(b"LC_");
        name != b"TESSERA_JSON" && (usual || READ[..read].iter().any(|one| one == name))
    }
}

unsafe fn variables() -> Vec<*mut c_char> {
    unsafe {
        let mut all = Vec::new();
        // They stand behind the words and a zero. Nothing here ever sets one.
        let mut at = WORDS.1.add(WORDS.0 + 1);
        while !(*at).is_null() {
            all.push(*at as *mut c_char);
            at = at.add(1);
        }
        all
    }
}

/// Both ends above 2, whatever of these three is closed in this program.
unsafe fn pipe() -> Option<[i32; 2]> {
    unsafe {
        let mut low = [0; 2];
        if libc::pipe2(low.as_mut_ptr(), libc::O_CLOEXEC) != 0 {
            return None;
        }
        let high = low.map(|end| libc::fcntl(end, libc::F_DUPFD_CLOEXEC, 3));
        let error = errno();
        for end in low {
            libc::close(end);
        }
        if high.iter().any(|end| *end < 0) {
            close(&high);
            *libc::__errno_location() = error;
            return None;
        }
        Some(high)
    }
}

unsafe fn close(files: &[i32]) {
    for file in files {
        if *file >= 0 {
            unsafe { libc::close(*file) };
        }
    }
}

/// Only what is allowed between fork and execve.
unsafe fn become_it(words: &[*mut c_char], variables: &[*mut c_char], output: i32, errors: i32, parent: i32, before: Option<&libc::sigset_t>, has_group: bool) {
    unsafe {
        // It ends when we are killed. Whoever ended before this line is not the parent any more.
        libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
        if libc::getppid() != parent {
            libc::_exit(1)
        }
        if let Some(before) = before {
            // Also without the terminal: a group in the background that asks there for a password would be halted, and nobody would hear of it.
            if has_group {
                libc::setsid();
            }
            // Our handlers would swallow what comes before execve.
            for signal in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP, libc::SIGALRM] {
                let mut action: libc::sigaction = core::mem::zeroed();
                libc::sigaction(signal, ptr::null(), &mut action);
                if action.sa_sigaction != libc::SIG_IGN {
                    libc::signal(signal, libc::SIG_DFL);
                }
            }
            libc::pthread_sigmask(libc::SIG_SETMASK, before, ptr::null_mut());
        }
        // What this program ignores would stay ignored there.
        libc::signal(libc::SIGPIPE, libc::SIG_DFL);
        libc::signal(libc::SIGXFSZ, libc::SIG_DFL);
        let nothing = libc::open(c"/dev/null".as_ptr(), libc::O_RDONLY);
        if nothing < 0 || (nothing != 0 && libc::dup2(nothing, 0) < 0) || libc::dup2(output, 1) < 0 || libc::dup2(errors, 2) < 0 {
            return;
        }
        if nothing > 2 {
            libc::close(nothing);
        }
        libc::execvpe(words[0], words.as_ptr().cast(), variables.as_ptr().cast());
    }
}

/// The file with its output, or the number of io.error.
pub(crate) unsafe fn start(words: *const Word) -> Result<(i32, Child), Word> {
    unsafe {
        let mut own: Vec<*mut c_char> = items(words).iter().map(|word| name_of(*word as *const Word)).collect();
        let result = if own.iter().any(|word| word.is_null()) {
            *libc::__errno_location() = libc::EINVAL;
            Err(refused())
        } else {
            own.push(ptr::null_mut());
            started(&own)
        };
        for word in own {
            libc::free(word.cast());
        }
        result
    }
}

unsafe fn started(words: &[*mut c_char]) -> Result<(i32, Child), Word> {
    unsafe {
        let read = READ.len();
        let mut given = variables();
        given.retain(|entry| is_given(name_in(*entry), read));
        given.push(ptr::null_mut());
        let Some(output) = pipe() else { return Err(refused()) };
        let Some(errors) = pipe() else {
            let code = refused();
            close(&output);
            return Err(code);
        };
        // Through this one comes what went wrong. It closes when the program has begun.
        let Some(wrong) = pipe() else {
            let code = refused();
            close(&output);
            close(&errors);
            return Err(code);
        };
        // If whoever started this program ignores it, nobody hears how a program ended.
        libc::signal(libc::SIGCHLD, libc::SIG_DFL);
        let parent = libc::getpid();
        let has_group = tasks::is_in_bracket();
        let bound = if has_group || tasks::are_several() { BOUND.iter().position(|one| one.number.load(SeqCst) == 0) } else { None };
        // No signal ends this program between the start of the other one and the place where we find it again.
        let (mut all, mut before): (libc::sigset_t, libc::sigset_t) = core::mem::zeroed();
        if bound.is_some() {
            libc::sigfillset(&mut all);
            libc::pthread_sigmask(libc::SIG_SETMASK, &all, &mut before);
        }
        let number = libc::fork();
        if number == 0 {
            become_it(words, &given, output[1], errors[1], parent, bound.map(|_| &before), has_group);
            let error = errno();
            libc::write(wrong[1], (&raw const error).cast(), 4);
            libc::_exit(127)
        }
        let mut error = if number < 0 { errno() } else { 0 };
        close(&[output[1], errors[1], wrong[1]]);
        if number > 0 {
            while libc::read(wrong[0], (&raw mut error).cast(), 4) < 0 && errno() == libc::EINTR {}
        }
        libc::close(wrong[0]);
        if let Some(place) = bound {
            if error == 0 {
                let one = &BOUND[place];
                USED.fetch_max(place + 1, SeqCst);
                one.depth.store(task::open().len(), SeqCst);
                one.task.store(tasks::current(), SeqCst);
                one.has_group.store(has_group, SeqCst);
                one.number.store(number, SeqCst);
            }
            libc::pthread_sigmask(libc::SIG_SETMASK, &before, ptr::null_mut());
        }
        if error != 0 {
            close(&[output[0], errors[0]]);
            if number > 0 {
                wait_quietly(number, 0);
            }
            *libc::__errno_location() = error;
            return Err(refused());
        }
        libc::fcntl(errors[0], libc::F_SETFL, libc::O_NONBLOCK);
        Ok((output[0], Child { number, errors: errors[0], said: Vec::new(), left_out: 0, code: 0, read, bound }))
    }
}

/// No status of a program: how it ended is lost.
const LOST: i32 = -1;

/// How it ended, or None if it still runs. `is_quiet`: nobody may be canceled here, since something is half done.
unsafe fn wait_as(number: i32, how: i32, is_quiet: bool) -> Option<i32> {
    unsafe {
        let mut status = 0;
        loop {
            let found = libc::waitpid(number, &mut status, how);
            // Whoever is canceled must not leave a number behind that may be somebody else's: so nobody looks after this.
            if found == number { return Some(status) }
            if found < 0 && errno() != libc::EINTR { return Some(LOST) }
            if !is_quiet {
                task::look();
            }
            if found == 0 { return None }
        }
    }
}

unsafe fn wait(number: i32, how: i32) -> Option<i32> {
    unsafe { wait_as(number, how, false) }
}

unsafe fn wait_quietly(number: i32, how: i32) -> Option<i32> {
    unsafe { wait_as(number, how, true) }
}

/// Is one of them ready? The first can be -1. With `most` milliseconds, or -1 for as long as it takes.
unsafe fn ready(output: i32, errors: i32, most: i32) -> (bool, bool) {
    unsafe {
        let mut both = [output, errors].map(|fd| libc::pollfd { fd, events: libc::POLLIN, revents: 0 });
        if tasks::are_several() {
            tasks::wait_for(&mut both, most);
            return (both[0].revents != 0, both[1].revents != 0);
        }
        while libc::poll(both.as_mut_ptr(), 2, most) < 0 {
            if errno() != libc::EINTR { return (true, false) }
            task::look();
        }
        (both[0].revents != 0, both[1].revents != 0)
    }
}

impl Child {
    /// It has ended.
    fn forget(&mut self) {
        self.number = 0;
        if let Some(place) = self.bound.take() {
            BOUND[place].number.store(0, SeqCst);
        }
    }

    unsafe fn signal(&self, signal: i32) {
        unsafe {
            match self.bound {
                Some(place) => BOUND[place].signal(signal),
                None => _ = libc::kill(self.number, signal),
            }
        }
    }

    /// Takes what there is, without waiting.
    unsafe fn hear(&mut self) {
        unsafe {
            let mut part = [0u8; 4096];
            loop {
                let count = libc::read(self.errors, part.as_mut_ptr().cast(), part.len());
                if count <= 0 {
                    if count < 0 && errno() == libc::EINTR { continue }
                    if count == 0 || errno() != libc::EAGAIN {
                        libc::close(self.errors);
                        self.errors = -1;
                    }
                    return;
                }
                self.said.extend_from_slice(&part[..count as usize]);
                if self.said.len() > 2 * KEPT {
                    self.shorten();
                }
            }
        }
    }

    fn shorten(&mut self) {
        let more = self.said.len().saturating_sub(KEPT);
        self.said.drain(..more);
        self.left_out += more;
    }

    /// As libc::read, and meanwhile nothing on the other pipe has to wait.
    pub(crate) unsafe fn read(&mut self, output: i32, to: *mut u8, most: usize) -> isize {
        unsafe {
            loop {
                let (first, second) = if self.errors < 0 && !tasks::are_several() { (true, false) } else { ready(output, self.errors, -1) };
                if second {
                    self.hear();
                }
                if first {
                    return libc::read(output, to.cast(), most);
                }
            }
        }
    }

    /// Its output has ended. 0 if it ended well, and then what it said as errors goes to ours; EXITED or KILLED; or the number of io.error.
    pub(crate) unsafe fn finish(&mut self) -> Word {
        unsafe {
            // Something that it started can go on and keep the pipe open: nobody waits for that.
            let mut pause = 1;
            let status = loop {
                let has_others = tasks::are_several();
                if let Some(status) = wait(self.number, if self.errors < 0 && !has_others { 0 } else { libc::WNOHANG }) { break status }
                // Its pipes mostly close right before it ends.
                if (self.errors >= 0 || has_others) && ready(-1, self.errors, if self.errors < 0 { pause } else { 10 }).1 {
                    self.hear();
                }
                pause = (2 * pause).min(50);
            };
            if self.errors >= 0 {
                self.hear();
            }
            self.forget();
            self.shorten();
            close(&[core::mem::replace(&mut self.errors, -1)]);
            if status == LOST {
                *libc::__errno_location() = libc::ECHILD;
                return refused();
            }
            if status == 0 {
                write_all(2, self.words().as_bytes());
                return 0;
            }
            if libc::WIFSIGNALED(status) {
                self.code = 128 + libc::WTERMSIG(status) as Word;
                return KILLED;
            }
            self.code = libc::WEXITSTATUS(status) as Word;
            EXITED
        }
    }

    fn words(&self) -> String {
        let mut all = String::new();
        if self.left_out > 0 {
            let _ = core::fmt::Write::write_fmt(&mut all, format_args!("… {} bytes in front of this are left out\n", self.left_out));
        }
        all.push_str(&String::from_utf8_lossy(&self.said));
        all
    }

    /// Nobody wants more of it: whoever has closed its output calls this. It gets a second to end by itself.
    pub(crate) unsafe fn stop(&mut self) {
        unsafe {
            if self.number == 0 {
                return;
            }
            close(&[core::mem::replace(&mut self.errors, -1)]);
            if wait_quietly(self.number, libc::WNOHANG).is_none() {
                self.signal(libc::SIGTERM);
                let mut left = 1000;
                while left > 0 && wait_quietly(self.number, libc::WNOHANG).is_none() {
                    libc::usleep(1000);
                    left -= 1;
                }
                if left == 0 {
                    self.signal(libc::SIGKILL);
                    wait_quietly(self.number, 0);
                }
            }
            self.forget();
        }
    }

    /// How it ended waits here until somebody asks.
    pub(crate) unsafe fn report(&self) {
        unsafe {
            CODE = self.code;
            ERRORS = text_of(self.words().as_bytes());
            let mut names: Vec<&[u8]> = variables().iter().map(|entry| name_in(*entry)).filter(|name| !is_given(name, self.read)).collect();
            names.sort();
            names.dedup();
            HELD_BACK = tes_array(names.len() as Word, 1);
            for (i, name) in names.iter().enumerate() {
                *(*HELD_BACK.add(1) as *mut Word).add(i) = text_of(String::from_utf8_lossy(name).as_bytes()) as Word;
            }
        }
    }
}

static mut CODE: Word = 0;
static mut ERRORS: *mut Word = ptr::null_mut();
static mut HELD_BACK: *mut Word = ptr::null_mut();

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_process_code() -> Word {
    unsafe { CODE }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_process_errors() -> *mut Word {
    unsafe { core::mem::replace(&mut ERRORS, ptr::null_mut()) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_process_heldBack() -> *mut Word {
    unsafe { core::mem::replace(&mut HELD_BACK, ptr::null_mut()) }
}

/// What a program printed before it ended badly, as a text whatever it is.
pub(crate) unsafe fn any_text(part: &[u8]) -> *mut Word {
    unsafe { text_of(String::from_utf8_lossy(part).as_bytes()) }
}

pub(crate) fn is_bad_end(code: Word) -> bool {
    code == EXITED || code == KILLED
}

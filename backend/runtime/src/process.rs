//! Other programs: `process.run` and `process.lines`. What such a program prints is read by streams.rs like a file, and here is what a file has not:
//! a second pipe, which has to be read at the same time, or the program would wait for ever once that one is full; and an end that can be a bad one.
//! Whoever lets go of the reader ends the program too. src/process.ml is the same for the evaluator.

use crate::files::{errno, name_of};
use crate::{WORDS, Word, items, refused, tes_array, text_of, write_all};
use alloc::string::String;
use alloc::vec::Vec;
use core::ffi::{CStr, c_char};
use core::ptr;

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
unsafe fn become_it(words: &[*mut c_char], variables: &[*mut c_char], output: i32, errors: i32, parent: i32) {
    unsafe {
        // It ends when we are killed. Whoever ended before this line is not the parent any more.
        libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
        if libc::getppid() != parent {
            libc::_exit(1)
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
        let number = libc::fork();
        if number == 0 {
            become_it(words, &given, output[1], errors[1], parent);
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
        if error != 0 {
            close(&[output[0], errors[0]]);
            if number > 0 {
                wait(number, 0);
            }
            *libc::__errno_location() = error;
            return Err(refused());
        }
        libc::fcntl(errors[0], libc::F_SETFL, libc::O_NONBLOCK);
        Ok((output[0], Child { number, errors: errors[0], said: Vec::new(), left_out: 0, code: 0, read }))
    }
}

/// No status of a program: how it ended is lost.
const LOST: i32 = -1;

/// How it ended, or None if it still runs.
unsafe fn wait(number: i32, how: i32) -> Option<i32> {
    unsafe {
        let mut status = 0;
        loop {
            let found = libc::waitpid(number, &mut status, how);
            if found == number { return Some(status) }
            if found == 0 { return None }
            if errno() != libc::EINTR { return Some(LOST) }
        }
    }
}

/// Is one of them ready? The first can be -1. With `most` milliseconds, or -1 for as long as it takes.
unsafe fn ready(output: i32, errors: i32, most: i32) -> (bool, bool) {
    unsafe {
        let mut both = [output, errors].map(|fd| libc::pollfd { fd, events: libc::POLLIN, revents: 0 });
        while libc::poll(both.as_mut_ptr(), 2, most) < 0 {
            if errno() != libc::EINTR { return (true, false) }
        }
        (both[0].revents != 0, both[1].revents != 0)
    }
}

impl Child {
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
                let (first, second) = if self.errors < 0 { (true, false) } else { ready(output, self.errors, -1) };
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
            let status = loop {
                if self.errors >= 0 && ready(-1, self.errors, 10).1 {
                    self.hear();
                }
                if let Some(status) = wait(self.number, if self.errors < 0 { 0 } else { libc::WNOHANG }) { break status }
            };
            if self.errors >= 0 {
                self.hear();
            }
            self.number = 0;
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
            if wait(self.number, libc::WNOHANG).is_none() {
                libc::kill(self.number, libc::SIGTERM);
                let mut left = 1000;
                while left > 0 && wait(self.number, libc::WNOHANG).is_none() {
                    libc::usleep(1000);
                    left -= 1;
                }
                if left == 0 {
                    libc::kill(self.number, libc::SIGKILL);
                    wait(self.number, 0);
                }
            }
            self.number = 0;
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

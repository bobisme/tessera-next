//! Other programs: `process.run`, `process.lines` and those of a command. `process.show` is in shown.rs. What such a program prints is read by streams.rs like a file, and here is what a file has not:
//! a second pipe, which has to be read at the same time, or the program would wait for ever once that one is full; and an end that can be a bad one.
//! Whoever lets go of the reader ends the program too. src/process.ml is the same for the evaluator.

use crate::files::{errno, name_of};
use crate::names::text_of_name;
use crate::{WORDS, Word, bytes, items, refused, shown, task, tasks, tes_array, text_of, write_all};
use alloc::string::String;
use alloc::vec::Vec;
use core::ffi::{CStr, c_char};
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicUsize, Ordering::SeqCst};

pub(crate) struct Child {
    /// 0: it has ended, and nobody has to wait for it any more.
    pub(crate) number: i32,
    /// Its error output. Below 0: closed.
    errors: i32,
    /// Where it reads. Below 0: closed, or it never gets anything.
    input: i32,
    /// What it has not read yet begins at `given`.
    to_give: Vec<u8>,
    given: usize,
    said: Vec<u8>,
    left_out: usize,
    /// As a shell says it: 128 and the number of the signal if one ended it.
    code: Word,
    /// So many of the names in READ were read before it began.
    read: usize,
    /// The names of the variables that it got beside those.
    own: Vec<Vec<u8>>,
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
        unsafe {
            one.signal(libc::SIGKILL);
            shown::over(one.number.load(SeqCst), true);
        }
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
    unsafe { end_all(|one| is_meant(one.depth.load(SeqCst), one.task.load(SeqCst))) }
}

unsafe fn end_all(is_meant: impl Fn(&Bound) -> bool) {
    unsafe {
        let is_meant = |one: &Bound| one.number.load(SeqCst) > 0 && is_meant(one);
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
            shown::over(number, true);
            one.number.store(0, SeqCst);
        }
    }
}

pub(crate) unsafe fn end_one(number: i32) {
    unsafe { end_all(|one| one.number.load(SeqCst) == number) }
}

/// The numbers that tes_fs_nextLine and tes_process_all give besides those of `io.error`.
const EXITED: Word = 20;
pub(crate) const KILLED: Word = 21;
/// The directory where the program should run is not there, or nobody may go there.
const NO_DIRECTORY: Word = 9;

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

/// What terminal it is. Without these an editor works as if at a typewriter.
const OF_TERMINAL: [&[u8]; 4] = [b"TERM", b"COLORTERM", b"TERMINFO", b"TERMINFO_DIRS"];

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

/// What a program gets. `files`: 0 to 2, or below 0 for our own.
struct Start<'a> {
    words: &'a [*mut c_char],
    variables: &'a [*mut c_char],
    files: [i32; 3],
    parent: i32,
    /// The signals as they were, if there is something to put right.
    before: Option<&'a libc::sigset_t>,
    has_group: bool,
    /// Null: ours.
    directory: *const c_char,
    /// With a directory: the files that execvpe would try from ours, and the words for a shell, whose second one is that file.
    places: &'a [*mut c_char],
    in_shell: &'a mut [*mut c_char],
}

/// Added to the error that a child reports if it is about its directory.
const OF_DIRECTORY: i32 = 1 << 20;

/// Only what is allowed between fork and execve. Gives what went wrong.
unsafe fn become_it(start: Start) -> i32 {
    unsafe {
        // It ends when we are killed. Whoever ended before this line is not the parent any more.
        libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
        if libc::getppid() != start.parent {
            libc::_exit(1)
        }
        if let Some(before) = start.before {
            // Also without the terminal: a group in the background that asks there for a password would be halted, and nobody would hear of it.
            if start.has_group {
                libc::setsid();
            }
            // Our handlers would swallow what comes before execve.
            for signal in [libc::SIGINT, libc::SIGQUIT, libc::SIGTSTP, libc::SIGTERM, libc::SIGHUP, libc::SIGALRM] {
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
        for (number, file) in start.files.into_iter().enumerate() {
            if file >= 0 && libc::dup2(file, number as i32) < 0 {
                return errno();
            }
        }
        if start.directory.is_null() {
            libc::execvpe(start.words[0], start.words.as_ptr().cast(), start.variables.as_ptr().cast());
            return errno();
        }
        if libc::chdir(start.directory) != 0 {
            return OF_DIRECTORY + errno();
        }
        // As execvpe goes on, but it would look from the new directory.
        let mut wrong = libc::ENOENT;
        for place in start.places {
            libc::execve(*place, start.words.as_ptr().cast(), start.variables.as_ptr().cast());
            match errno() {
                libc::ENOEXEC => {
                    start.in_shell[1] = *place;
                    libc::execve(start.in_shell[0], start.in_shell.as_ptr().cast(), start.variables.as_ptr().cast());
                    return errno();
                }
                libc::EACCES => wrong = libc::EACCES,
                libc::ENOENT | libc::ENOTDIR | libc::ESTALE | libc::ENODEV | libc::ETIMEDOUT => {}
                other => return other,
            }
        }
        wrong
    }
}

/// What went wrong before it was the other program, or 0. Ctrl-Z can halt it before that, if it has no group of its own, and then this would wait for ever, and nobody could halt or end
/// us: so it goes on, and is halted when it is that program.
unsafe fn how_it_began(number: i32, wrong: i32, is_shown: bool) -> i32 {
    unsafe {
        let (mut error, mut halted_by) = (0, 0);
        loop {
            match libc::poll(&mut tasks::reads(wrong), 1, 50) {
                0 => {
                    let mut found: libc::siginfo_t = core::mem::zeroed();
                    // Not waitpid: that would also take how it ended.
                    if libc::waitid(libc::P_PID, number as libc::id_t, &mut found, libc::WSTOPPED | libc::WNOHANG) == 0 && found.si_pid() == number {
                        halted_by = found.si_status();
                        libc::kill(number, libc::SIGCONT);
                    }
                }
                ready if ready < 0 && errno() == libc::EINTR => {}
                _ => {
                    if libc::read(wrong, (&raw mut error).cast(), 4) >= 0 || errno() != libc::EINTR {
                        break;
                    }
                }
            }
        }
        // Not if somebody has let all of us go on meanwhile.
        if halted_by != 0 && error == 0 && shown::is_typed(halted_by, is_shown) {
            libc::kill(number, halted_by);
        }
        error
    }
}

/// Texts for the system, with a zero behind each. They go away with this.
struct Names(Vec<*mut c_char>);

impl Names {
    unsafe fn of(texts: *const Word) -> Option<Names> {
        unsafe {
            let all = Names(items(texts).iter().map(|text| name_of(*text as *const Word)).collect());
            if all.0.iter().any(|one| one.is_null()) { None } else { Some(all) }
        }
    }

    unsafe fn add(&mut self, parts: &[&[u8]]) {
        unsafe {
            let size: usize = parts.iter().map(|part| part.len()).sum();
            let name = libc::malloc(size + 1) as *mut u8;
            if name.is_null() {
                crate::fail("out of memory")
            }
            let mut at = name;
            for part in parts {
                ptr::copy_nonoverlapping(part.as_ptr(), at, part.len());
                at = at.add(part.len());
            }
            *at = 0;
            self.0.push(name.cast());
        }
    }
}

impl Drop for Names {
    fn drop(&mut self) {
        for name in &self.0 {
            unsafe { libc::free(name.cast()) }
        }
    }
}

/// The files that execvpe would try for this program from here, with their whole names. None: the system does not say where we are.
unsafe fn places(program: &[u8]) -> Option<Names> {
    unsafe {
        let here = libc::getcwd(ptr::null_mut(), 0);
        if here.is_null() {
            return None;
        }
        let folder = CStr::from_ptr(here).to_bytes();
        let mut all = Names(Vec::new());
        let mut add = |parts: &[&[u8]]| {
            let whole: Vec<u8> = parts.concat();
            if whole.starts_with(b"/") { all.add(&[&whole]) } else { all.add(&[folder, b"/", &whole]) }
        };
        if program.contains(&b'/') {
            add(&[program]);
        } else if !program.is_empty() {
            let path = libc::getenv(c"PATH".as_ptr());
            let path = if path.is_null() { &b"/bin:/usr/bin"[..] } else { CStr::from_ptr(path).to_bytes() };
            for one in path.split(|c| *c == b':') {
                if one.is_empty() { add(&[program]) } else { add(&[one, b"/", program]) }
            }
        }
        libc::free(here.cast());
        Some(all)
    }
}

/// What a program is started with, beside its words.
struct More {
    input: Vec<u8>,
    directory: Names,
    /// NAME=value
    variables: Names,
    is_shown: bool,
}

unsafe fn invalid() -> Word {
    unsafe {
        *libc::__errno_location() = libc::EINVAL;
        refused()
    }
}

/// The file with its output, or the number of io.error. `variables`: NAME=value, each name once.
pub(crate) unsafe fn start(words: *const Word, input: *const Word, directory: *const Word, variables: *const Word) -> Result<(i32, Child), Word> {
    unsafe {
        let (Some(words), Some(variables)) = (Names::of(words), Names::of(variables)) else { return Err(invalid()) };
        let mut folder = Names(Vec::new());
        if bytes(directory) != b"." {
            let name = name_of(directory);
            if name.is_null() {
                invalid();
                return Err(NO_DIRECTORY);
            }
            folder.0.push(name);
        }
        started(words, More { input: bytes(input).to_vec(), directory: folder, variables, is_shown: false }, |_| ())
    }
}

/// With our own files. `begun` gets its number before any signal can end us.
pub(crate) unsafe fn start_shown(words: *const Word, begun: impl FnOnce(i32)) -> Result<Child, Word> {
    unsafe {
        let Some(words) = Names::of(words) else { return Err(invalid()) };
        started(words, More { input: Vec::new(), directory: Names(Vec::new()), variables: Names(Vec::new()), is_shown: true }, begun).map(|(_, child)| child)
    }
}

unsafe fn started(mut words: Names, more: More, begun: impl FnOnce(i32)) -> Result<(i32, Child), Word> {
    unsafe {
        let read = READ.len();
        let mut own: Vec<Vec<u8>> = more.variables.0.iter().map(|entry| name_in(*entry).to_vec()).collect();
        let is_shown = |name: &[u8]| more.is_shown && OF_TERMINAL.contains(&name);
        let mut given = variables();
        given.retain(|entry| (is_given(name_in(*entry), read) || is_shown(name_in(*entry))) && !own.iter().any(|name| name == name_in(*entry)));
        given.extend(&more.variables.0);
        if more.is_shown {
            own.extend(OF_TERMINAL.iter().map(|name| name.to_vec()));
        }
        given.push(ptr::null_mut());
        let directory = more.directory.0.first().copied().unwrap_or(ptr::null_mut());
        let mut files = Names(Vec::new());
        if !directory.is_null() {
            let Some(found) = places(CStr::from_ptr(words.0[0]).to_bytes()) else {
                refused();
                return Err(NO_DIRECTORY);
            };
            files = found;
        }
        let shell = c"/bin/sh".as_ptr() as *mut c_char;
        let mut in_shell = Vec::from([shell, shell]);
        in_shell.extend(&words.0[1..]);
        in_shell.push(ptr::null_mut());
        words.0.push(ptr::null_mut());

        // What it reads, its output, its errors, and what went wrong: that one closes when the program has begun. Each as [where it is read, where it is written].
        let mut pipes = [[-1; 2]; 4];
        for (i, one) in pipes.iter_mut().enumerate() {
            let is_needed = i == 3 || !more.is_shown && (i > 0 || !more.input.is_empty());
            let made = if is_needed {
                pipe()
            } else if i == 0 && !more.is_shown {
                let nothing = libc::open(c"/dev/null".as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC);
                // Above 2, as the others.
                let high = if (0..3).contains(&nothing) { libc::fcntl(nothing, libc::F_DUPFD_CLOEXEC, 3) } else { nothing };
                if high != nothing {
                    libc::close(nothing);
                }
                if high < 0 { None } else { Some([high, -1]) }
            } else {
                Some([-1; 2])
            };
            let Some(made) = made else {
                let code = refused();
                close(pipes.as_flattened());
                return Err(code);
            };
            *one = made;
        }
        let [input, output, errors, wrong] = pipes;
        // If whoever started this program ignores it, nobody hears how a program ended.
        libc::signal(libc::SIGCHLD, libc::SIG_DFL);
        let parent = libc::getpid();
        let has_group = !more.is_shown && tasks::is_in_bracket();
        let bound = if has_group || more.is_shown || tasks::are_several() { BOUND.iter().position(|one| one.number.load(SeqCst) == 0) } else { None };
        // No signal ends this program between the start of the other one and the place where we find it again.
        let (mut all, mut before): (libc::sigset_t, libc::sigset_t) = core::mem::zeroed();
        if bound.is_some() {
            libc::sigfillset(&mut all);
            libc::pthread_sigmask(libc::SIG_SETMASK, &all, &mut before);
        }
        let number = libc::fork();
        if number == 0 {
            let error = become_it(Start {
                words: &words.0,
                variables: &given,
                files: [input[0], output[1], errors[1]],
                parent,
                before: bound.map(|_| &before),
                has_group,
                directory,
                places: &files.0,
                in_shell: &mut in_shell,
            });
            libc::write(wrong[1], (&raw const error).cast(), 4);
            libc::_exit(127)
        }
        let error = if number < 0 { errno() } else { 0 };
        if number > 0 && more.is_shown {
            shown::pass_on(number);
        }
        close(&[input[0], output[1], errors[1], wrong[1]]);
        let error = if number > 0 { how_it_began(number, wrong[0], more.is_shown) } else { error };
        libc::close(wrong[0]);
        if error == 0 {
            begun(number);
        }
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
            close(&[input[1], output[0], errors[0]]);
            if number > 0 {
                wait_quietly(number, 0);
            }
            *libc::__errno_location() = error % OF_DIRECTORY;
            let code = refused();
            return Err(if error > OF_DIRECTORY { NO_DIRECTORY } else { code });
        }
        for ours in [input[1], errors[0]] {
            if ours >= 0 {
                libc::fcntl(ours, libc::F_SETFL, libc::O_NONBLOCK);
            }
        }
        Ok((output[0], Child { number, errors: errors[0], input: input[1], to_give: more.input, given: 0, said: Vec::new(), left_out: 0, code: 0, read, own, bound }))
    }
}

/// No status of a program: how it ended is lost.
pub(crate) const LOST: i32 = -1;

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

/// Is one of them ready? The last one is written. Each can be -1. With `most` milliseconds, or -1 for as long as it takes.
unsafe fn ready(output: i32, errors: i32, input: i32, most: i32) -> [bool; 3] {
    unsafe {
        let mut all = [tasks::reads(output), tasks::reads(errors), libc::pollfd { fd: input, events: libc::POLLOUT, revents: 0 }];
        if tasks::are_several() {
            tasks::wait_for(&mut all, most);
        } else {
            while libc::poll(all.as_mut_ptr(), 3, most) < 0 {
                if errno() != libc::EINTR { return [true, false, false] }
                task::look();
            }
        }
        all.map(|one| one.revents != 0)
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

    /// Gives it as much as it takes now, without waiting. One that does not want all of it is no error: how it ends says whether it is content.
    unsafe fn feed(&mut self) {
        unsafe {
            while self.input >= 0 {
                let left = &self.to_give[self.given..];
                let count = if left.is_empty() { 0 } else { libc::write(self.input, left.as_ptr().cast(), left.len()) };
                if count > 0 {
                    self.given += count as usize;
                } else if count == 0 || (errno() != libc::EINTR && errno() != libc::EAGAIN) {
                    self.stop_feeding();
                } else if errno() == libc::EAGAIN {
                    return;
                }
            }
        }
    }

    unsafe fn stop_feeding(&mut self) {
        unsafe { close(&[core::mem::replace(&mut self.input, -1)]) }
        self.to_give = Vec::new();
        self.given = 0;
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
                let is_alone = self.errors < 0 && self.input < 0 && !tasks::are_several();
                let [first, second, third] = if is_alone { [true, false, false] } else { ready(output, self.errors, self.input, -1) };
                if third {
                    self.feed();
                }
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
                let has_pipes = self.errors >= 0 || self.input >= 0;
                if let Some(status) = wait(self.number, if has_pipes || has_others { libc::WNOHANG } else { 0 }) { break status }
                // Its pipes mostly close right before it ends.
                if has_pipes || has_others {
                    let [_, second, third] = ready(-1, self.errors, self.input, if has_pipes { 10 } else { pause });
                    if second {
                        self.hear();
                    }
                    if third {
                        self.feed();
                    }
                }
                pause = (2 * pause).min(50);
            };
            if self.errors >= 0 {
                self.hear();
            }
            self.stop_feeding();
            self.shorten();
            close(&[core::mem::replace(&mut self.errors, -1)]);
            self.ended(status)
        }
    }

    /// Nobody waits for it any more. The numbers are those of `finish`.
    pub(crate) unsafe fn ended(&mut self, status: i32) -> Word {
        unsafe {
            self.forget();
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
            self.stop_feeding();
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
            let mut names: Vec<&[u8]> = variables().iter().map(|entry| name_in(*entry)).filter(|name| !is_given(name, self.read) && !self.own.iter().any(|own| own == name)).collect();
            names.sort();
            names.dedup();
            HELD_BACK = tes_array(names.len() as Word, 1);
            for (i, name) in names.iter().enumerate() {
                *(*HELD_BACK.add(1) as *mut Word).add(i) = text_of_name(name) as Word;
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

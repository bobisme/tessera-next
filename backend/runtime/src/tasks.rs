//! `task.mapConcurrent`: several calls that take turns, in one thread.
//!
//! Each task has a stack of its own, and there are at most `limit` of them for one call, made only when somebody waits. A task gives way where it waits for another program, and
//! nowhere else: `wait_for` is the only place. So between two waits nobody else changes anything.
//!
//! **Only a stop or a signal cancels, and both end the program.** So nobody takes a task apart: it is just not continued, and at the end `gather` puts the open brackets of all
//! tasks into one list, those of a task behind those of its caller. From there on task.rs goes on as if there had never been another task.
//!
//! The first stop in the order of the items wins, whatever the times: behind it all are canceled at once, and those in front of it go on, since one of them may stop too. So a program
//! says the same as with `map`. What is in a release is not canceled before that is done.

use crate::task::{self, Bracket, FULL, HAS_RESERVE, RELEASING, SIGNAL, call, milliseconds, open, set_cell, too_deep};
use crate::{STACK, Word, memory, process, stop_with, tes_array};
use alloc::vec::Vec;
use core::ptr;
use core::sync::atomic::{AtomicBool, Ordering::SeqCst};

struct Stop {
    item: usize,
    why: Vec<u8>,
}

/// One call of task.mapConcurrent.
struct Group {
    /// Takes the number of an item, and gives its answer.
    work: *mut Word,
    count: usize,
    limit: usize,
    /// The first item that nobody has begun.
    next: usize,
    running: usize,
    answers: *mut Word,
    stop: Option<Stop>,
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    /// Its stack waits for another item.
    Free,
    New,
    Runs,
    /// For one of its files, or until a time.
    Waits,
    /// For the group that it has called.
    Calls,
    /// That group is done.
    Ready,
    /// It has stopped.
    Stopped,
    /// It was canceled while it ran.
    Canceled,
}

struct Task {
    state: State,
    /// Who has called its group.
    parent: usize,
    item: usize,
    group: Option<Group>,
    /// Where its stack was left, and what crate::STACK says of it.
    at: usize,
    stack: (usize, usize),
    memory: *mut libc::c_void,
    // These are here while another task runs, and else in task.rs.
    has_reserve: bool,
    is_full: bool,
    releasing: usize,
    brackets: Vec<Bracket>,
    files: [libc::pollfd; 3],
    /// In milliseconds, or -1.
    until: i64,
}

/// Empty while there is no group. The first one is the program itself.
static mut TASKS: Vec<Task> = Vec::new();
static mut NOW: usize = 0;
/// The last one that had waited and went on: whoever stands behind it comes first.
static mut TURN: usize = 0;
/// Has any group a stop?
static mut HAS_STOP: bool = false;
/// For the handlers and for whoever waits.
static ARE_SEVERAL: AtomicBool = AtomicBool::new(false);

pub(crate) const NO_FILE: libc::pollfd = libc::pollfd { fd: -1, events: 0, revents: 0 };

/// To wait until something can be read there.
pub(crate) fn reads(fd: i32) -> libc::pollfd {
    libc::pollfd { fd, events: libc::POLLIN, revents: 0 }
}

pub(crate) fn are_several() -> bool {
    ARE_SEVERAL.load(SeqCst)
}

/// The number of the task that runs. 0: the program itself.
pub(crate) fn current() -> usize {
    unsafe { NOW }
}

unsafe fn tasks() -> &'static mut Vec<Task> {
    unsafe { &mut *(&raw mut TASKS) }
}

unsafe fn group(of: usize) -> &'static mut Group {
    unsafe {
        match &mut tasks()[of].group {
            Some(group) => group,
            None => crate::fail("a task without a group; this is a mistake in the compiler"),
        }
    }
}

// ---------------------------------------------------------------- stacks

#[cfg(target_arch = "x86_64")]
core::arch::global_asm!(
    ".hidden tessera_switch",
    ".globl tessera_switch",
    "tessera_switch:",
    "push rbp",
    "push rbx",
    "push r12",
    "push r13",
    "push r14",
    "push r15",
    "mov [rdi], rsp",
    "mov rsp, rsi",
    "pop r15",
    "pop r14",
    "pop r13",
    "pop r12",
    "pop rbx",
    "pop rbp",
    "ret",
);

unsafe extern "C" {
    /// Leaves this stack, and says where; goes on where the other one was left.
    fn tessera_switch(at: *mut usize, to: usize);
}

fn size() -> usize {
    if unsafe { memory::is_checking() } { 1 << 20 } else { 1 << 26 }
}

/// Puts `begin` where a task was left that has never run.
unsafe fn from_the_start(task: &mut Task) {
    unsafe {
        let top = task.memory as usize + crate::below() + size();
        let words = (top - 64) as *mut usize;
        for i in 0..8 {
            *words.add(i) = 0
        }
        *words.add(6) = begin as extern "C" fn() -> ! as usize;
        task.at = words as usize;
        task.stack = (top - size() - crate::guard(), top + crate::ABOVE);
    }
}

/// The number of a new task, or None if there is no memory for its stack.
unsafe fn new_task(parent: usize, item: usize) -> Option<usize> {
    unsafe {
        let number = match (1..tasks().len()).find(|number| *number != NOW && tasks()[*number].state == State::Free) {
            Some(number) => number,
            None => {
                let whole = crate::below() + size();
                let memory = libc::mmap(ptr::null_mut(), whole, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE | libc::MAP_STACK, -1, 0);
                if memory == libc::MAP_FAILED {
                    return None;
                }
                // Without a guard, a call that is too deep would write somewhere else.
                if libc::mprotect(memory, crate::below(), libc::PROT_NONE) != 0 {
                    libc::munmap(memory, whole);
                    return None;
                }
                tasks().push(Task { memory, ..task_of(0, 0) });
                tasks().len() - 1
            }
        };
        let releasing = releasing(parent);
        let task = &mut tasks()[number];
        // Whoever had this stack before never opened its reserve: that always ends in a stop, and then the stack is not free.
        *task = Task { memory: task.memory, state: State::New, releasing, ..task_of(parent, item) };
        from_the_start(task);
        Some(number)
    }
}

fn task_of(parent: usize, item: usize) -> Task {
    Task {
        state: State::Free,
        parent,
        item,
        group: None,
        at: 0,
        stack: (0, 0),
        memory: ptr::null_mut(),
        has_reserve: false,
        is_full: false,
        releasing: 0,
        brackets: Vec::new(),
        files: [NO_FILE; 3],
        until: -1,
    }
}

// ---------------------------------------------------------------- who may go on

unsafe fn brackets(of: usize) -> &'static mut Vec<Bracket> {
    unsafe { if of == NOW { open() } else { &mut tasks()[of].brackets } }
}

/// How many releases are under way around this task, its own and those in which its group was called.
unsafe fn releasing(task: usize) -> usize {
    unsafe { if task == NOW { RELEASING.load(SeqCst) } else { tasks()[task].releasing } }
}

/// Is a bracket open around what runs now, in this task or in one that has called it?
pub(crate) unsafe fn is_in_bracket() -> bool {
    unsafe {
        let mut one = NOW;
        while one != 0 && brackets(one).is_empty() {
            one = tasks()[one].parent;
        }
        !brackets(one).is_empty()
    }
}

/// It does not go on: a signal has come, or somebody in front of it has stopped, or in front of one that has called it. A release protects from all that comes from around it.
unsafe fn is_canceled(task: usize) -> bool {
    unsafe {
        if SIGNAL.load(SeqCst) != 0 && releasing(task) == 0 {
            return true;
        }
        let mut one = task;
        while HAS_STOP && one != 0 && !brackets(one).iter().any(|bracket| bracket.releasing) {
            let Task { parent, item, .. } = tasks()[one];
            if group(parent).stop.as_ref().is_some_and(|stop| stop.item <= item) {
                return true;
            }
            one = parent;
        }
        false
    }
}

pub(crate) unsafe fn is_over() -> bool {
    unsafe { is_canceled(NOW) }
}

/// Is there anybody in the group of this task, or in theirs, who still goes on?
unsafe fn is_active_below(owner: usize) -> bool {
    unsafe {
        (1..tasks().len()).any(|number| {
            let mut one = number;
            if matches!(tasks()[one].state, State::Free | State::Stopped | State::Canceled) || is_canceled(one) {
                return false;
            }
            while one != 0 {
                one = tasks()[one].parent;
                if one == owner {
                    return true;
                }
            }
            false
        })
    }
}

// ---------------------------------------------------------------- the end

/// The programs of those that do not go on have to end at once, though their releases may come much later.
unsafe fn end_programs() {
    unsafe { process::end_those(|_, task| task != 0 && task < tasks().len() && (tasks()[task].state == State::Stopped || is_canceled(task))) }
}

/// This task stops, and says why.
unsafe fn end(task: usize, why: Vec<u8>) {
    unsafe {
        if task == 0 {
            gather();
            stop_with(&[&why], true)
        }
        let Task { parent, item, .. } = tasks()[task];
        tasks()[task].state = State::Stopped;
        let group = group(parent);
        if group.stop.as_ref().is_none_or(|stop| item < stop.item) {
            group.stop = Some(Stop { item, why });
        }
        HAS_STOP = true;
        end_programs();
    }
}

/// A stop in a task that is not the program itself.
pub(crate) unsafe fn stopped(parts: &[&[u8]]) -> ! {
    unsafe {
        end(NOW, parts.concat());
        loop {
            go_on()
        }
    }
}

/// The task that runs was canceled.
pub(crate) unsafe fn leave() -> ! {
    unsafe {
        tasks()[NOW].state = State::Canceled;
        loop {
            go_on()
        }
    }
}

/// From here on there is only one task, which has all brackets. The stacks stay: this may be one of them.
unsafe fn gather() {
    unsafe {
        unsafe fn add(task: usize, all: &mut Vec<Bracket>) {
            unsafe {
                let is_canceled = task != 0 && tasks()[task].state != State::Stopped;
                all.extend(brackets(task).drain(..).map(|bracket| Bracket { is_canceled: is_canceled || bracket.is_canceled, ..bracket }));
                let mut others: Vec<usize> = (1..tasks().len()).filter(|other| *other != task && tasks()[*other].state != State::Free && tasks()[*other].parent == task).collect();
                others.sort_by_key(|other| tasks()[*other].item);
                for other in others {
                    add(other, all)
                }
            }
        }
        let mut all = Vec::new();
        add(0, &mut all);
        process::end_those(|_, task| task != 0);
        RELEASING.store(all.iter().filter(|bracket| bracket.releasing).count(), SeqCst);
        *open() = all;
        core::mem::forget(core::mem::take(tasks()));
        NOW = 0;
        HAS_STOP = false;
        ARE_SEVERAL.store(false, SeqCst);
    }
}

// ---------------------------------------------------------------- turns

/// Who goes on. Waits until somebody can.
unsafe fn choose() -> usize {
    unsafe {
        loop {
            let has_signal = SIGNAL.load(SeqCst) != 0;
            if has_signal || HAS_STOP {
                end_programs();
                if has_signal {
                    task::knock(0)
                }
            }
            // A group in which nobody goes on any more, and one has stopped: so its caller stops.
            if HAS_STOP {
                let over = (0..tasks().len()).find(|task| {
                    let one = &tasks()[*task];
                    one.state == State::Calls && one.group.as_ref().is_some_and(|group| group.stop.is_some()) && !is_active_below(*task)
                });
                if let Some(over) = over {
                    let why = group(over).stop.take().map(|stop| stop.why).unwrap_or_default();
                    end(over, why);
                    continue;
                }
            }
            let mut files = Vec::new();
            let mut waiting = Vec::new();
            let mut until = -1;
            let count = tasks().len();
            for i in 1..=count {
                let number = (TURN + i) % count;
                let state = tasks()[number].state;
                if matches!(state, State::Free | State::Stopped | State::Canceled | State::Runs) || is_canceled(number) {
                    continue;
                }
                match state {
                    State::Ready | State::New => return number,
                    State::Calls => {
                        let group = group(number);
                        if group.stop.is_none() && group.next < group.count && group.running < group.limit {
                            let (item, is_first) = (group.next, group.running == 0);
                            // Fewer at the same time do as well.
                            if let Some(new) = new_task(number, item) {
                                let group = self::group(number);
                                group.next += 1;
                                group.running += 1;
                                return new;
                            } else if is_first {
                                end(number, b"there is no memory for the stack of a task".to_vec());
                                break;
                            }
                        }
                    }
                    _ => {
                        let one = &tasks()[number];
                        files.extend(one.files);
                        waiting.push(number);
                        if one.until >= 0 && (until < 0 || one.until < until) {
                            until = one.until
                        }
                    }
                }
            }
            if waiting.is_empty() {
                // Nobody goes on: after a stop its caller hears of it in the next round.
                if HAS_STOP && (0..count).any(|task| tasks()[task].group.as_ref().is_some_and(|group| group.stop.is_some())) {
                    continue;
                }
                gather();
                task::release_all(true);
                task::end_by_signal()
            }
            let most = if until < 0 { -1 } else { (until - milliseconds()).clamp(0, 1 << 30) as i32 };
            if libc::poll(files.as_mut_ptr(), files.len() as u64, most) < 0 && crate::files::errno() == libc::EINTR {
                continue;
            }
            let now = milliseconds();
            for (i, number) in waiting.into_iter().enumerate() {
                let own = [files[3 * i], files[3 * i + 1], files[3 * i + 2]];
                let task = &mut tasks()[number];
                if own.iter().any(|file| file.revents != 0) || (task.until >= 0 && task.until <= now) {
                    task.files = own;
                    TURN = number;
                    return number;
                }
            }
        }
    }
}

/// Gives way. Comes back when this task is chosen again.
unsafe fn go_on() {
    unsafe {
        let next = choose();
        let old = NOW;
        if next != old {
            let releasing = RELEASING.load(SeqCst);
            let task = &mut tasks()[old];
            task.brackets = core::mem::take(open());
            task.releasing = releasing;
            task.stack = STACK;
            task.has_reserve = HAS_RESERVE.load(SeqCst);
            task.is_full = FULL.load(SeqCst);
            let task = &mut tasks()[next];
            *open() = core::mem::take(&mut task.brackets);
            NOW = next;
            RELEASING.store(task.releasing, SeqCst);
            STACK = task.stack;
            HAS_RESERVE.store(task.has_reserve, SeqCst);
            FULL.store(task.is_full, SeqCst);
        }
        tasks()[next].state = State::Runs;
        set_cell(0);
        // One that came in between saw the numbers of the task before.
        if FULL.load(SeqCst) || (SIGNAL.load(SeqCst) != 0 && RELEASING.load(SeqCst) == 0) {
            set_cell(1);
        }
        if next != old {
            tessera_switch(&raw mut tasks()[old].at, tasks()[next].at)
        }
    }
}

/// As poll, for at most `most` milliseconds, or -1. Meanwhile the others go on.
pub(crate) unsafe fn wait_for(files: &mut [libc::pollfd; 3], most: i32) {
    unsafe {
        task::look();
        let task = &mut tasks()[NOW];
        task.files = *files;
        task.until = if most < 0 { -1 } else { milliseconds() + most as i64 };
        task.state = State::Waits;
        go_on();
        *files = tasks()[NOW].files;
    }
}

/// The first function on the stack of a task.
extern "C" fn begin() -> ! {
    unsafe {
        loop {
            let Task { parent, item, .. } = tasks()[NOW];
            let work = group(parent).work;
            // A function takes itself over when it is called.
            memory::dup(work);
            let answer = call(work, item as Word);
            if FULL.load(SeqCst) {
                too_deep()
            }
            process::hand_over(NOW, parent, brackets(parent).len());
            let is_over = is_canceled(NOW);
            let group = group(parent);
            *(*group.answers.add(1) as *mut Word).add(item) = answer;
            if !is_over && group.stop.is_none() && group.next < group.count {
                tasks()[NOW].item = group.next;
                group.next += 1;
                continue;
            }
            group.running -= 1;
            tasks()[NOW].state = State::Free;
            if group.running == 0 && group.stop.is_none() && group.next == group.count {
                tasks()[parent].state = State::Ready;
            }
            // Whoever needs this stack begins on it anew.
            loop {
                go_on()
            }
        }
    }
}

/// The answers of `work` for 0 to `count` - 1. `cell` and `run` as for tes_task_enter.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_task_all(work: *mut Word, count: Word, limit: Word, cell: *mut Word, run: unsafe extern "C" fn(*mut Word, Word) -> Word) -> *mut Word {
    unsafe {
        task::can_call(cell, run);
        let answers = tes_array(count, 1);
        if count > 0 {
            if tasks().is_empty() {
                tasks().push(Task { state: State::Runs, ..task_of(0, 0) });
                ARE_SEVERAL.store(true, SeqCst);
            }
            let own = &mut tasks()[NOW];
            own.group = Some(Group { work, count: count as usize, limit: limit as usize, next: 0, running: 0, answers, stop: None });
            own.state = State::Calls;
            go_on();
            tasks()[NOW].group = None;
            if NOW == 0 {
                for task in tasks().drain(1..) {
                    libc::munmap(task.memory, crate::below() + size());
                }
                tasks().clear();
                ARE_SEVERAL.store(false, SeqCst);
            }
        }
        memory::tes_drop(work);
        task::look();
        answers
    }
}

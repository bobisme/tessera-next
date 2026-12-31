//! Only with the feature `count`, for `tessera explain memory FILE -- WORDS` and test/made.ml (src/counted.ml): what a program makes, where, and what
//! becomes of it. Ordinary programs have none of this.
//!
//! Every object has four more words in front of it: its site, what has happened to it, the call in which it was made, and a free one. The
//! program calls the functions below between its usual instructions (Clif, "for counted.ml"), and `memory.rs` and `lib.rs` say what is allocated
//! and freed.
//!
//! An object needs no memory if nobody ever holds it but the variables of one function, or of that and its callers. So the marks of an object say
//! where it has been, and the parts of one that is taken apart get its marks: they have been there too.

use crate::memory::{ITEMS, OBJECT, count, each_reference, extent, layout};
use crate::{Word, fail};
use core::fmt::Write;
use core::ptr;

pub const FRONT: usize = 4;

/// Given to a function, given back by one, through a function value, a second holder, in an array, a function value or a constant.
const PASSED: Word = 1;
const RETURNED: Word = 2;
const THROUGH: Word = 4;
const SHARED: Word = 8;
const KEPT: Word = 16;
/// It was a part of an object that was taken apart or dropped before.
const INNER: Word = 32;
/// It stands in the memory of one that could be saved.
const BORROWED: Word = 64;
/// A function value that was called: it dies in there. That alone is no reason to need memory.
const CALLED: Word = 128;
/// Given to a function a second time, or given back by the one that got it.
const PASSED_ON: Word = 256;

/// What became of an object, the strongest first: kept, shared, through, passed, passed but only taken apart by the one call that got it, returned, here.
const FATES: usize = 7;

#[repr(C)]
#[derive(Clone, Copy)]
struct Site {
    /// For each kind of `memory.rs`: new memory, its bytes, and how many were freed.
    made: [u64; 4],
    bytes: [u64; 4],
    freed: [u64; 4],
    /// In the memory of another object.
    again: u64,
    /// Those of them whose memory could be saved, and how many of these could be saved too.
    borrowed: u64,
    borrowed_saved: u64,
    /// By fate: made in new memory, made in old memory, and the ones that were parts of another.
    fresh: [u64; FATES],
    reused: [u64; FATES],
    inner: [u64; FATES],
    /// Arrays: copied since somebody else held them or they had no room, and grown: with the items moved by us, or by the system if need be.
    copies: u64,
    moves: u64,
    resized: u64,
    /// Of the objects that were made here.
    dups: u64,
    drops: u64,
    last_drops: u64,
    /// Taken apart or dropped in another call than the one that made them, though they have been nowhere. Must be 0.
    unexplained: u64,
    /// How often the program came by here.
    runs: u64,
    /// How often all items of an array went behind those of another one here.
    appended: u64,
}

const FUNCTION: usize = 7;

static mut SITES: *mut Site = ptr::null_mut();
static mut SITE_COUNT: usize = 0;
/// For each function: dups, those of what stands in the program, drops, the same, drops that free, taken apart, and by the only holder.
static mut FUNCTIONS: *mut [u64; FUNCTION] = ptr::null_mut();
static mut FUNCTION_COUNT: usize = 0;
/// For each site and function outside of the library: what was made in new memory while that one was at work.
static mut FOR: *mut u64 = ptr::null_mut();
static mut RUNTIME: [u64; 2] = [0; 2];

static mut SITE: usize = 0;
/// The call that is at work: a number, below it in 20 bits the line that it was called from (PLACE), and in the lower 20 bits the last function that is
/// not from the library.
static mut ROUND: Word = 0;
/// Only with TESSERA_ASKED=FUNCTION: in which line of this function the program is, also while others work for it. 0: in none. EVERY: in which line of the
/// program it is, also while the library works for it.
static mut PLACE: usize = 0;
static mut ASKED: Word = 0;
const EVERY: Word = -1;

/// What happened at a site for a line. Only pairs that occur have one: sites times lines would be gigabytes for a large program.
#[repr(C)]
struct Pair {
    site: u32,
    place: u32,
    runs: u64,
    copies: u64,
    copied_bytes: u64,
    made: u64,
    /// Of new memory, and what an array got more when the system made it larger.
    bytes: u64,
    appended: u64,
}

const MOST_PAIRS: usize = 1 << 20;
const SLOTS: usize = 1 << 21;
static mut PAIRS: *mut Pair = ptr::null_mut();
static mut PAIR_COUNT: usize = 0;
/// Where a pair stands, and 1 more. 0: nothing here.
static mut SLOT: *mut u32 = ptr::null_mut();
/// The pair of the last time, since it is nearly always the same one again.
static mut LAST_PAIR: usize = 0;
/// Only from here on there is something to write, and only once: a signal can come while that is done.
static mut READY: bool = false;
static mut LAST: Word = 0;

unsafe fn zeros(bytes: usize) -> *mut u8 {
    unsafe {
        let start = libc::mmap(ptr::null_mut(), bytes.max(1), libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0);
        if start == libc::MAP_FAILED {
            fail("no room to count")
        }
        start.cast()
    }
}

/// TESSERA_COUNTS="SITES FUNCTIONS FILE"
unsafe fn setting<'a>() -> (usize, usize, &'a [u8]) {
    unsafe {
        let words = libc::getenv(c"TESSERA_COUNTS".as_ptr());
        if words.is_null() {
            fail("this program counts what it makes: TESSERA_COUNTS is missing")
        }
        let mut words = core::ffi::CStr::from_ptr(words).to_str().unwrap_or("").splitn(3, ' ');
        let mut number = || words.next().and_then(|word| word.parse().ok()).unwrap_or(0);
        let (sites, functions) = (number(), number());
        (sites, functions, words.next().unwrap_or("").as_bytes())
    }
}

/// None if nobody asked for lines, or for those of a function that is not at work.
#[inline]
unsafe fn here<'a>() -> Option<&'a mut Pair> {
    unsafe {
        if ASKED == 0 || PLACE == 0 && ASKED != EVERY {
            return None;
        }
        let last = &mut *PAIRS.add(LAST_PAIR);
        if last.site as usize != SITE || last.place as usize != PLACE {
            LAST_PAIR = find()
        }
        Some(&mut *PAIRS.add(LAST_PAIR))
    }
}

#[inline(never)]
unsafe fn find() -> usize {
    unsafe {
        let mut slot = (((SITE as u64) << 32 | PLACE as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 43) as usize;
        loop {
            let found = *SLOT.add(slot) as usize;
            if found == 0 {
                break;
            }
            let pair = &*PAIRS.add(found - 1);
            if pair.site as usize == SITE && pair.place as usize == PLACE {
                return found - 1;
            }
            slot = (slot + 1) % SLOTS;
        }
        // The first one is site 0 in no line: also for what finds no room.
        if PAIR_COUNT == MOST_PAIRS {
            return 0;
        }
        let new = PAIR_COUNT;
        (*PAIRS.add(new)).site = SITE as u32;
        (*PAIRS.add(new)).place = PLACE as u32;
        PAIR_COUNT += 1;
        *SLOT.add(slot) = new as u32 + 1;
        new
    }
}

/// In front of everything. Site 0 is what the runtime makes on its own.
pub unsafe fn start() {
    unsafe {
        let (sites, functions, _) = setting();
        SITE_COUNT = sites;
        FUNCTION_COUNT = functions;
        SITES = zeros(sites * size_of::<Site>()).cast();
        FUNCTIONS = zeros(functions * size_of::<[u64; FUNCTION]>()).cast();
        let asked = libc::getenv(c"TESSERA_ASKED".as_ptr());
        if !asked.is_null() {
            ASKED = core::ffi::CStr::from_ptr(asked).to_str().unwrap_or("").parse().unwrap_or(0);
        }
        if ASKED != 0 {
            PAIRS = zeros(MOST_PAIRS * size_of::<Pair>()).cast();
            SLOT = zeros(SLOTS * 4).cast();
            find();
        }
        // Read from end to end when it is written: 170 MB for the checker, and who asks for every line has no use for it.
        if ASKED != EVERY {
            FOR = zeros(sites * functions * 8).cast()
        }
        READY = true;
        for signal in [libc::SIGINT, libc::SIGTERM] {
            let mut action: libc::sigaction = core::mem::zeroed();
            libc::sigaction(signal, ptr::null(), &mut action);
            // Whoever started it can have said that it is not to be ended by this.
            if action.sa_sigaction != libc::SIG_IGN {
                action.sa_sigaction = ended as extern "C" fn(i32) as usize;
                action.sa_flags = libc::SA_ONSTACK;
                libc::sigaction(signal, &action, ptr::null_mut());
            }
        }
    }
}

/// Somebody ends the program: the counts, and then as without us. This thread has the signals to itself (lib.rs), so it is not counting meanwhile.
extern "C" fn ended(signal: i32) {
    unsafe {
        if READY {
            write();
            libc::signal(signal, libc::SIG_DFL);
            libc::raise(signal);
        }
    }
}

/// 0 stands for a word that this case of a value has no use for.
unsafe fn is_counted(object: *const Word) -> bool {
    unsafe { !object.is_null() && *count(object) < crate::memory::FOREVER / 2 }
}

unsafe fn front<'a>(object: *mut Word) -> &'a mut [Word; FRONT] {
    unsafe { &mut *extent(object).0.sub(FRONT).cast() }
}

unsafe fn site_of<'a>(object: *mut Word) -> &'a mut Site {
    unsafe { &mut *SITES.add(front(object)[0] as usize) }
}

unsafe fn kind(object: *const Word) -> usize {
    unsafe { (layout(object) & 3) as usize }
}

unsafe fn mark(object: *mut Word, more: Word) {
    unsafe {
        if is_counted(object) {
            front(object)[1] |= more
        }
    }
}

fn fate(marks: Word) -> usize {
    [KEPT, SHARED, THROUGH, PASSED_ON, PASSED, RETURNED].iter().position(|mark| marks & mark != 0).unwrap_or(6)
}

/// Given to a call, or lent: then the caller frees it afterwards, which is the same here.
unsafe fn passed(object: *mut Word) {
    unsafe {
        if is_counted(object) {
            let front = front(object);
            front[1] |= if front[1] & PASSED != 0 { PASSED_ON } else { PASSED };
        }
    }
}

fn could_be_saved(marks: Word) -> bool {
    fate(marks) >= 5
}

// ---------------------------------------------------------------- from memory.rs and lib.rs

pub unsafe fn made(object: *mut Word, bytes: usize) {
    unsafe {
        *front(object) = [SITE as Word, 0, ROUND, 0];
        let site = &mut *SITES.add(SITE);
        site.made[kind(object)] += 1;
        if let Some(pair) = here() {
            pair.made += 1;
            pair.bytes += bytes as u64
        }
        site.bytes[kind(object)] += bytes as u64;
        if !FOR.is_null() {
            *FOR.add(SITE * FUNCTION_COUNT + (ROUND & 0xF_FFFF) as usize) += 1
        }
    }
}

/// Nobody holds it any more. Its parts get its marks.
pub unsafe fn dies(object: *mut Word) {
    unsafe {
        let marks = front(object)[1];
        if kind(object) == OBJECT as usize {
            let site = site_of(object);
            let fate = fate(marks);
            if marks & (PASSED | RETURNED | THROUGH | SHARED | KEPT | INNER | CALLED) == 0 && front(object)[2] != ROUND {
                site.unexplained += 1
            }
            if front(object)[3] == 0 { site.fresh[fate] += 1 } else { site.reused[fate] += 1 }
            if marks & INNER != 0 {
                site.inner[fate] += 1
            }
            if marks & BORROWED != 0 && could_be_saved(marks) {
                site.borrowed_saved += 1
            }
            each_reference::<false>(object, layout(object), |part| {
                let part = part as *mut Word;
                if marks & PASSED != 0 {
                    passed(part)
                }
                mark(part, marks & !(BORROWED | CALLED) | INNER);
            })
        }
    }
}

pub unsafe fn freed(object: *mut Word) {
    unsafe { site_of(object).freed[kind(object)] += 1 }
}

pub unsafe fn dropped_by_runtime(object: *mut Word) {
    unsafe {
        RUNTIME[1] += 1;
        if *count(object) == 1 {
            dies(object)
        }
    }
}

pub unsafe fn held_by_runtime(object: *mut Word) {
    unsafe {
        RUNTIME[0] += 1;
        mark(object, SHARED)
    }
}

pub unsafe fn copied(items: usize) {
    unsafe {
        (*SITES.add(SITE)).copies += 1;
        if let Some(pair) = here() {
            pair.copies += 1;
            pair.copied_bytes += items as u64 * 8
        }
    }
}

/// All items of an array go behind those of another one. Only `tessera explain memory` is compared with this.
pub unsafe fn appended() {
    unsafe {
        (*SITES.add(SITE)).appended += 1;
        if let Some(pair) = here() {
            pair.appended += 1
        }
    }
}

/// `more`: so many bytes. If the system does not do it, that is new memory like any other.
pub unsafe fn grown(by_system: bool, more: usize) {
    unsafe {
        let site = &mut *SITES.add(SITE);
        if by_system { site.resized += 1 } else { site.moves += 1 }
        if by_system && let Some(pair) = here() {
            pair.bytes += more as u64
        }
    }
}

// ---------------------------------------------------------------- from the program

/// A call begins, or the next round of a loop. `function`: its number, twice, and 1 more for one of the library.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_enter(function: Word) -> Word {
    unsafe {
        LAST += 1;
        let user = if function & 1 == 1 { ROUND & 0xF_FFFF } else { function >> 1 };
        ROUND = LAST << 40 | (PLACE as Word) << 20 | user;
        ROUND
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_back(round: Word) {
    unsafe {
        ROUND = round;
        PLACE = (round >> 20 & 0xF_FFFF) as usize
    }
}

/// `owner`: the function that this place is in, twice, and 1 more if it is that one itself that is at work, and not a function value written in it: such
/// a one may be called when the function is long over.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_from(place: Word, owner: Word) {
    unsafe {
        if ASKED == EVERY || owner >> 1 == ASKED && ASKED != 0 && (owner & 1 == 1 || PLACE != 0) {
            PLACE = place as usize
        }
    }
}

/// What is made next is made here.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_site(site: Word, round: Word) {
    unsafe {
        SITE = site as usize;
        (*SITES.add(SITE)).runs += 1;
        if let Some(pair) = here() {
            pair.runs += 1
        }
        ROUND = round;
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_passed(object: *mut Word) {
    unsafe { passed(object) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_called(object: *mut Word) {
    unsafe { mark(object, CALLED) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_returned(object: *mut Word) {
    unsafe {
        if is_counted(object) {
            let front = front(object);
            front[1] |= if front[1] & PASSED != 0 { RETURNED | PASSED_ON } else { RETURNED };
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_through(object: *mut Word) {
    unsafe { mark(object, THROUGH) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_kept(object: *mut Word) {
    unsafe { mark(object, KEPT) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_dup(object: *mut Word, function: Word) {
    unsafe {
        let function = &mut *FUNCTIONS.add(function as usize);
        if is_counted(object) {
            function[0] += 1;
            site_of(object).dups += 1;
            mark(object, SHARED)
        } else {
            function[1] += 1
        }
    }
}

/// In front of the drop itself.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_drop(object: *mut Word, function: Word) {
    unsafe {
        let function = &mut *FUNCTIONS.add(function as usize);
        if !is_counted(object) {
            function[3] += 1;
            return;
        }
        function[2] += 1;
        site_of(object).drops += 1;
        if *count(object) == 1 {
            function[4] += 1;
            site_of(object).last_drops += 1;
            dies(object)
        }
    }
}

/// In front of taking apart.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_open(object: *mut Word, function: Word) {
    unsafe {
        let function = &mut *FUNCTIONS.add(function as usize);
        function[5] += 1;
        if is_counted(object) && *count(object) == 1 {
            function[6] += 1;
            dies(object)
        }
    }
}

/// An object in the memory of one that was taken apart.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_count_again(object: *mut Word) {
    unsafe {
        let saved = could_be_saved(front(object)[1]);
        // The one before is gone, though its memory is not free.
        let site = &mut *SITES.add(SITE);
        site.again += 1;
        site.borrowed += saved as u64;
        *front(object) = [SITE as Word, if saved { BORROWED } else { 0 }, ROUND, 1];
    }
}

// ---------------------------------------------------------------- at the end

struct Out(i32, usize, [u8; 4096]);

impl Out {
    fn flush(&mut self) {
        unsafe { crate::write_all(self.0, &self.2[..self.1]) }
        self.1 = 0
    }
}

impl Write for Out {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        for byte in text.bytes() {
            if self.1 == self.2.len() {
                self.flush()
            }
            self.2[self.1] = byte;
            self.1 += 1;
        }
        Ok(())
    }
}

/// One line for each site, function, and pair of both with something to say. The order of the numbers is the one of the fields above.
pub unsafe fn write() {
    unsafe {
        if !READY {
            return;
        }
        READY = false;
        let (_, _, path) = setting();
        let mut name = [0u8; 1024];
        if path.len() >= name.len() {
            fail("the name of the file for the counts is too long")
        }
        name[..path.len()].copy_from_slice(path);
        let file = libc::open(name.as_ptr().cast(), libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC, 0o600);
        if file < 0 {
            fail("the counts cannot be written")
        }
        let mut out = Out(file, 0, [0; 4096]);
        let numbers = |out: &mut Out, what: &str, i: usize, from: *const u64, count: usize| {
            let all = core::slice::from_raw_parts(from, count);
            if all.iter().any(|n| *n != 0) {
                let _ = write!(out, "{what} {i}");
                for n in all {
                    let _ = write!(out, " {n}");
                }
                let _ = out.write_str("\n");
            }
        };
        for i in 0..SITE_COUNT {
            numbers(&mut out, "site", i, SITES.add(i).cast(), size_of::<Site>() / 8);
            for j in 0..if FOR.is_null() { 0 } else { FUNCTION_COUNT } {
                let n = *FOR.add(i * FUNCTION_COUNT + j);
                if n != 0 {
                    let _ = writeln!(out, "for {i} {j} {n}");
                }
            }
        }
        for i in 0..PAIR_COUNT {
            let Pair { site, place, runs, copies, copied_bytes, made, bytes, appended } = &*PAIRS.add(i);
            if runs + copies + made + bytes + appended > 0 {
                let _ = writeln!(out, "at {site} {place} {runs} {copies} {copied_bytes} {made} {bytes} {appended}");
            }
        }
        for i in 0..FUNCTION_COUNT {
            numbers(&mut out, "function", i, FUNCTIONS.add(i).cast(), FUNCTION);
        }
        numbers(&mut out, "runtime", 0, (&raw const RUNTIME).cast(), 2);
        let _ = out.write_str("end 0\n");
        out.flush();
        libc::close(file);
    }
}

/// `ITEMS` have no fate of their own.
const _: () = assert!(ITEMS == 3 && OBJECT == 0);

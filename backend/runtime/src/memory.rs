//! Objects, their counts, and the memory they stand in.
//!
//! In front of every object stands one word: 32 bits for the count of its holders, 32 for its layout.
//!
//! ```text
//! bits 0-1   kind: 0 object, 1 text, 2 array, 3 the items of an array
//! object     bits 2-8 how many words, bits 9-31 which of them are references. For more than 23 words the references stand
//!            in a word of their own in front of the count. For more than 64 the number is WIDE, and that word is the address of
//!            a table in the program: how many words, then 64 of them in each word which are references.
//! items      bit 2: they are references
//! ```
//!
//! Small objects come from lists of free memory, one for each size in steps of 16 bytes; large ones from malloc, so that a
//! growing array can stay in its place and its memory goes back to the system.

// Without the lists of free memory if every object is counted.
#![cfg_attr(feature = "count", allow(dead_code))]

use crate::{Word, fail, stop, write_all};
use core::ptr;

pub const OBJECT: u32 = 0;
pub const TEXT: u32 = 1;
pub const ARRAY: u32 = 2;
pub const ITEMS: u32 = 3;

/// What stands in the program itself starts with this count, so it never gets down to 0.
pub const FOREVER: u32 = 1 << 30;

/// Stands for the number of words if there are more than 64.
const WIDE: usize = 127;
/// A file that is read line by line (streams.rs) says that it is WIDE, and this is its table: one word, which is no reference. So nobody else has to ask
/// whether an object is a file.
pub static FILE_TABLE: [Word; 2] = [1, 0];
pub const FILE: u32 = OBJECT | (WIDE as u32) << 2;

const STEP: usize = 16;
const SMALL: usize = 1024;
const FIRST: usize = 1 << 18;
const PAGE: usize = 1 << 21;
const PIECE: usize = 1 << 23;

static mut FREE: [*mut Word; SMALL / STEP + 1] = [ptr::null_mut(); SMALL / STEP + 1];
static mut NEXT: usize = 0;
static mut END: usize = 0;

/// For tests: `TESSERA_CHECK=1` counts the objects and never uses freed memory again, but looks at the end whether
/// somebody did. `TESSERA_CHECK=copies` also says at the end how many arrays were copied because they had another holder or no room.
static mut CHECK: bool = false;
static mut ALIVE: i64 = 0;
pub static mut COPIES: u64 = 0;
static mut GRAVE: *mut Word = ptr::null_mut();
const DEAD: u8 = 0xDD;

unsafe fn system(bytes: usize) -> *mut Word {
    let start = unsafe { libc::malloc(bytes) } as *mut Word;
    if start.is_null() { fail("out of memory") }
    start
}

/// With room for `count.rs` in front, and always from the system.
#[cfg(feature = "count")]
pub unsafe fn take(bytes: usize) -> *mut Word {
    unsafe {
        if CHECK { ALIVE += 1 }
        system(bytes + crate::count::FRONT * 8).add(crate::count::FRONT)
    }
}

/// Memory for this many bytes, the word for the count included. Gives the address of that word.
#[cfg(not(feature = "count"))]
#[inline(always)]
pub unsafe fn take(bytes: usize) -> *mut Word {
    unsafe {
        if bytes <= SMALL {
            let class = bytes.div_ceil(STEP);
            let first = *FREE.get_unchecked(class);
            if !first.is_null() {
                *FREE.get_unchecked_mut(class) = *first as *mut Word;
                return first;
            }
            let start = NEXT;
            if start + class * STEP <= END {
                NEXT = start + class * STEP;
                return start as *mut Word;
            }
        }
        take_more(bytes)
    }
}

/// Large memory, a new piece for small objects, or the checking mode, where nothing is ever found in the lists.
#[cfg(not(feature = "count"))]
#[cold]
#[inline(never)]
unsafe fn take_more(bytes: usize) -> *mut Word {
    unsafe {
        if CHECK {
            ALIVE += 1;
            return if bytes > SMALL { system(bytes) } else { unused(bytes) };
        }
        if bytes > SMALL {
            return system(bytes);
        }
        // The first piece is small. Later ones are a multiple of the large pages of the processor, which saves it much of the
        // work of looking up addresses.
        if END == 0 {
            NEXT = system(FIRST) as usize;
            END = NEXT + FIRST;
        } else {
            let start = libc::mmap(ptr::null_mut(), PIECE + PAGE, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0);
            if start == libc::MAP_FAILED { fail("out of memory") }
            NEXT = (start as usize).next_multiple_of(PAGE);
            END = NEXT + PIECE;
            libc::madvise(NEXT as *mut libc::c_void, PIECE, libc::MADV_HUGEPAGE);
        }
        take(bytes)
    }
}

/// For the checking mode: a piece that nobody has had before, since none is used again there. `NEXT` and `END` stay 0, so that `take` comes to
/// `take_more` each time. A call of malloc for each object was more work than all else in a program that makes many.
#[cfg(not(feature = "count"))]
unsafe fn unused(bytes: usize) -> *mut Word {
    static mut BLOCK: (usize, usize) = (0, 0);
    unsafe {
        let size = bytes.next_multiple_of(STEP);
        let (mut start, mut end) = BLOCK;
        if end - start < size {
            start = system(FIRST) as usize;
            end = start + FIRST;
        }
        BLOCK = (start + size, end);
        start as *mut Word
    }
}

#[cfg(feature = "count")]
pub unsafe fn give_back(start: *mut Word, _: usize) {
    unsafe {
        if CHECK { ALIVE -= 1 }
        libc::free(start.sub(crate::count::FRONT).cast())
    }
}

#[cfg(not(feature = "count"))]
#[inline(always)]
pub unsafe fn give_back(start: *mut Word, bytes: usize) {
    unsafe {
        if CHECK {
            bury(start, bytes)
        } else if bytes <= SMALL {
            let class = bytes.div_ceil(STEP);
            *start = *FREE.get_unchecked(class) as Word;
            *FREE.get_unchecked_mut(class) = start;
        } else {
            libc::free(start.cast());
        }
    }
}

/// Kept in a list, filled with bytes that nobody may change.
#[cfg(not(feature = "count"))]
#[cold]
#[inline(never)]
unsafe fn bury(start: *mut Word, bytes: usize) {
    unsafe {
        ALIVE -= 1;
        ptr::write_bytes(start as *mut u8, DEAD, bytes);
        let entry = unused(24);
        *entry = start as Word;
        *entry.add(1) = bytes as Word;
        *entry.add(2) = GRAVE as Word;
        GRAVE = entry;
    }
}

/// Only for large memory: another size, in the same place if possible.
#[cfg(feature = "count")]
pub unsafe fn resize(start: *mut Word, bytes: usize) -> *mut Word {
    let front = crate::count::FRONT;
    let new = unsafe { libc::realloc(start.sub(front).cast(), bytes + front * 8) } as *mut Word;
    if new.is_null() { fail("out of memory") }
    unsafe { new.add(front) }
}

/// Only for large memory: another size, in the same place if possible.
#[cfg(not(feature = "count"))]
pub unsafe fn resize(start: *mut Word, bytes: usize) -> *mut Word {
    let new = unsafe { libc::realloc(start.cast(), bytes) } as *mut Word;
    if new.is_null() { fail("out of memory") }
    new
}

pub unsafe fn is_large(bytes: usize) -> bool {
    bytes > SMALL || cfg!(feature = "count") && unsafe { CHECK }
}

#[inline]
pub fn header(layout: u32) -> Word {
    ((layout as u64) << 32 | 1) as Word
}

#[inline]
pub unsafe fn count(object: *const Word) -> *mut u32 {
    unsafe { object.sub(1) as *mut u32 }
}

#[inline]
pub unsafe fn layout(object: *const Word) -> u32 {
    unsafe { *count(object).add(1) }
}

#[inline]
pub unsafe fn is_alone(object: *const Word) -> bool {
    unsafe { *count(object) == 1 }
}

#[inline]
pub unsafe fn dup(object: *const Word) {
    #[cfg(feature = "count")]
    unsafe { crate::count::held_by_runtime(object.cast_mut()) }
    unsafe { *count(object) += 1 }
}

/// An object, a text or an array: this many bytes for its words, and a count of 1.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_new(bytes: Word, header: Word) -> *mut Word {
    unsafe {
        let start = take(bytes as usize + 8);
        *start = header;
        #[cfg(feature = "count")]
        crate::count::made(start.add(1), bytes as usize + 8);
        start.add(1)
    }
}

/// An object with more than 23 words. `references`: these, or the address of the table for more than 64.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_newWide(words: Word, references: Word) -> *mut Word {
    unsafe {
        let start = take(words as usize * 8 + 16);
        *start = references;
        *start.add(1) = header(OBJECT | (if words > 64 { WIDE as u32 } else { words as u32 }) << 2);
        #[cfg(feature = "count")]
        crate::count::made(start.add(2), words as usize * 8 + 16);
        start.add(2)
    }
}

/// How many words an object has, if its head says WIDE.
#[cold]
#[inline(never)]
unsafe fn many(object: *mut Word) -> usize {
    unsafe { **object.sub(2).cast::<*const Word>() as usize }
}

/// Where the memory of an object starts, and how large it is.
#[inline(always)]
pub unsafe fn extent(object: *mut Word) -> (*mut Word, usize) {
    unsafe {
        let layout = layout(object);
        match layout & 3 {
            OBJECT => {
                let words = (layout >> 2 & 127) as usize;
                if words > 23 {
                    let words = if words == WIDE { many(object) } else { words };
                    (object.sub(2), words * 8 + 16)
                } else {
                    (object.sub(1), words * 8 + 8)
                }
            }
            TEXT => (object.sub(1), 16 + *object as usize),
            ARRAY => (object.sub(1), 32),
            _ => (object.sub(1), 24 + *object as usize * 8),
        }
    }
}

/// Only the memory: the parts belong to somebody else by now.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_release(object: *mut Word) {
    unsafe {
        if !object.is_null() {
            #[cfg(feature = "count")]
            crate::count::freed(object);
            let (start, bytes) = extent(object);
            give_back(start, bytes)
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_drop(object: *mut Word) {
    unsafe {
        #[cfg(feature = "count")]
        crate::count::dropped_by_runtime(object);
        let count = count(object);
        if *count == 1 { tes_free(object) } else { *count -= 1 }
    }
}

/// Eight at once, for the ways out of a long function: see `drop_all` in clif.ml. 0: there is none.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_dropEight(a: *mut Word, b: *mut Word, c: *mut Word, d: *mut Word, e: *mut Word, f: *mut Word, g: *mut Word, h: *mut Word) {
    unsafe {
        for object in [a, b, c, d, e, f, g, h] {
            if !object.is_null() { tes_drop(object) }
        }
    }
}

/// The same object with another word: in place if nobody else holds it, else in a copy. For ⟨..s, f7: v⟩ of a wide record: see `changing` in clif.ml.
/// Takes the object over, and the word if it is a reference.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_change(object: *mut Word, at: Word, word: Word, is_reference: Word) -> *mut Word {
    unsafe {
        let mut object = object;
        if !is_alone(object) {
            let (start, bytes) = extent(object);
            let front = object.offset_from(start) as usize;
            let new = take(bytes);
            ptr::copy_nonoverlapping(start, new, bytes / 8);
            let new = new.add(front);
            *count(new) = 1;
            #[cfg(feature = "count")]
            crate::count::made(new, bytes);
            each_reference::<false>(new, layout(new), |part| dup(part as *const Word));
            tes_drop(object);
            object = new;
        }
        let place = object.add(at as usize);
        let old = *place as *mut Word;
        *place = word;
        if is_reference != 0 && !old.is_null() { tes_drop(old) }
        object
    }
}

/// Objects that nobody holds any more, but whose parts are still to be counted down. Not on the stack of the program, since
/// a chain can be long.
static mut WAITING: *mut *mut Word = ptr::null_mut();
static mut WAITING_ROOM: usize = 0;
static mut WAITING_USED: usize = 0;

#[inline(always)]
unsafe fn wait(object: *mut Word) {
    unsafe {
        if WAITING_USED == WAITING_ROOM {
            WAITING_ROOM = (WAITING_ROOM * 2).max(256);
            WAITING = libc::realloc(WAITING.cast(), WAITING_ROOM * 8).cast();
            if WAITING.is_null() { fail("out of memory") }
        }
        *WAITING.add(WAITING_USED) = object;
        WAITING_USED += 1;
    }
}

#[inline(always)]
unsafe fn down(part: Word) {
    unsafe {
        let part = part as *mut Word;
        let count = count(part);
        if *count != 1 {
            *count -= 1
        } else if layout(part) == TEXT {
            // Holds nothing, and is what most objects hold.
            #[cfg(feature = "count")]
            crate::count::freed(part);
            give_back(part.sub(1), 16 + *part as usize)
        } else {
            #[cfg(feature = "count")]
            crate::count::dies(part);
            wait(part)
        }
    }
}

/// Calls `one` for each reference in an object with this layout. `DIES`: it is freed next, so a file is closed.
#[inline(always)]
pub unsafe fn each_reference<const DIES: bool>(object: *mut Word, layout: u32, mut one: impl FnMut(Word)) {
    unsafe {
        // The number of words where it stands, since moving it costs an instruction for each object that is freed.
        let words = layout & 127 << 2;
        let mut references = if words <= 23 << 2 {
            (layout >> 9) as u64
        } else if words != (WIDE as u32) << 2 {
            *object.sub(2) as u64
        } else {
            each_of_many::<DIES>(object, &mut one);
            0
        };
        while references != 0 {
            one(*object.add(references.trailing_zeros() as usize));
            references &= references - 1;
        }
    }
}

/// The same for more than 64 words, apart from the way of all others.
#[cold]
#[inline(never)]
unsafe fn each_of_many<const DIES: bool>(object: *mut Word, one: &mut impl FnMut(Word)) {
    unsafe {
        let table = *object.sub(2) as *const Word;
        if DIES && table == FILE_TABLE.as_ptr() { crate::streams::forget(object) }
        for i in 0..(*table as usize).div_ceil(64) {
            let mut references = *table.add(1 + i) as u64;
            while references != 0 {
                one(*object.add(64 * i + references.trailing_zeros() as usize));
                references &= references - 1;
            }
        }
    }
}

/// With more waiting objects than this, `free_large` fetches what it frees this many objects later, if that lies this many bytes away: `bn-1yoj`.
const MANY: usize = 1024;
const AHEAD: usize = 64;
/// So many at once, since looking at each one costs more than it brings where nothing has to be fetched.
const AT_ONCE: usize = 8;
const FAR: usize = AHEAD * 4096;

/// Asks for the memory in front of an object, where its count is, without waiting for it.
#[inline(always)]
unsafe fn fetch(object: Word) {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        use core::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
        _mm_prefetch::<_MM_HINT_T0>((object as *const i8).wrapping_sub(8))
    }
}

/// Asks for some of the waiting objects, and for the first part of others that are freed in half the time and should be here by now. Their other parts
/// were mostly made along with the first and lie beside it.
#[inline(never)]
unsafe fn fetch_later() {
    unsafe {
        for i in 0..AT_ONCE {
            fetch(*WAITING.add(WAITING_USED - AHEAD - i) as Word);
            let soon = *WAITING.add(WAITING_USED - AHEAD / 2 - i);
            let layout = layout(soon);
            if layout & 3 == OBJECT {
                // None here for more than 23 words.
                let references = layout >> 9;
                if references != 0 { fetch(*soon.add(references.trailing_zeros() as usize)) }
            } else if layout & 3 == ARRAY {
                fetch(*soon.add(2))
            }
        }
    }
}

/// Nobody holds this object any more. Frees it, and what only it held.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_free(object: *mut Word) {
    unsafe {
        let mut object = object;
        loop {
            let layout = layout(object);
            match layout & 3 {
                OBJECT => each_reference::<true>(object, layout, |part| down(part)),
                ARRAY => down(*object.add(2)),
                ITEMS if layout & 4 != 0 => {
                    if *object.add(1) as usize > MANY { return free_large(object) }
                    for i in 0..*object.add(1) as usize {
                        down(*object.add(2 + i))
                    }
                }
                _ => {}
            }
            #[cfg(feature = "count")]
            crate::count::freed(object);
            let (start, bytes) = extent(object);
            give_back(start, bytes);
            if WAITING_USED == 0 {
                return;
            }
            WAITING_USED -= 1;
            object = *WAITING.add(WAITING_USED);
        }
    }
}

/// The same for many items and for all that waits behind them. The memory of so many need not be in the cache any more. If they lie one behind the other,
/// the processor notices and fetches them by itself. Between far ones there are more than 4 KB each, and it looks no further than that. Apart from
/// `tes_free`, where any other line costs programs with small objects 1 to 3 % of their time, also if it does nothing for them.
#[cold]
#[inline(never)]
unsafe fn free_large(items: *mut Word) {
    unsafe {
        let mut object = items;
        // Looks ahead when fewer wait than this. Falls with them, but does not rise with the parts of one item, or the same ones would be fetched
        // again and again: 2 % of the time for an array of trees.
        let mut fewer = 0;
        loop {
            let layout = layout(object);
            match layout & 3 {
                OBJECT => each_reference::<true>(object, layout, |part| down(part)),
                ARRAY => down(*object.add(2)),
                ITEMS if layout & 4 != 0 => {
                    for i in 0..*object.add(1) as usize {
                        down(*object.add(2 + i))
                    }
                    if *object.add(1) as usize > MANY { fewer = WAITING_USED }
                }
                _ => {}
            }
            #[cfg(feature = "count")]
            crate::count::freed(object);
            let (start, bytes) = extent(object);
            give_back(start, bytes);
            if WAITING_USED == 0 {
                return;
            }
            WAITING_USED -= 1;
            object = *WAITING.add(WAITING_USED);
            if WAITING_USED < fewer && WAITING_USED > MANY {
                fewer = WAITING_USED + 1 - AT_ONCE;
                let later = *WAITING.add(WAITING_USED - AHEAD);
                if (later as usize).abs_diff(object as usize) > FAR { fetch_later() }
            }
        }
    }
}

// ---------------------------------------------------------------- the checking mode

/// Constants live as long as the program. In the checking mode they are dropped at the end.
static mut KEPT: [*mut Word; 1024] = [ptr::null_mut(); 1024];
static mut KEPT_COUNT: usize = 0;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_keep(object: *mut Word) {
    unsafe {
        if CHECK {
            if KEPT_COUNT == KEPT.len() { fail("the checking mode has room for 1024 constants") }
            KEPT[KEPT_COUNT] = object;
            KEPT_COUNT += 1;
        }
    }
}

pub unsafe fn is_checking() -> bool {
    unsafe { CHECK }
}

/// Gives the size of the stack: a small one in the checking mode, so that a loop that fills it is noticed soon.
pub unsafe fn start() -> usize {
    unsafe {
        CHECK = !libc::getenv(c"TESSERA_CHECK".as_ptr()).is_null();
        if CHECK { 1 << 22 } else { 1 << 30 }
    }
}

/// At the end of a program that did not stop.
pub unsafe fn finish() {
    unsafe {
        if !CHECK {
            return;
        }
        if core::ffi::CStr::from_ptr(libc::getenv(c"TESSERA_CHECK".as_ptr())) == c"copies" {
            let mut line = [0u8; 64];
            let bytes = libc::snprintf(line.as_mut_ptr().cast(), line.len(), c"%llu arrays copied\n".as_ptr(), COPIES);
            write_all(2, &line[..bytes as usize]);
        }
        for i in 0..KEPT_COUNT {
            tes_drop(KEPT[i])
        }
        let mut entry = GRAVE;
        while !entry.is_null() {
            let bytes = core::slice::from_raw_parts(*entry as *const u8, *entry.add(1) as usize);
            let (words, rest) = bytes.as_chunks::<8>();
            if words.iter().any(|word| *word != [DEAD; 8]) || rest.iter().any(|byte| *byte != DEAD) {
                write_all(2, b"memory: something was changed after it was freed\n");
                stop(&[b"checking mode"])
            }
            entry = *entry.add(2) as *mut Word;
        }
        if ALIVE != 0 {
            write_all(2, if ALIVE > 0 { b"memory: something was never freed\n" } else { b"memory: something was freed twice\n" });
            stop(&[b"checking mode"])
        }
    }
}

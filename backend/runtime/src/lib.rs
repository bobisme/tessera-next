//! What a program cannot do in Tessera itself. Everything else stands in `lib/prelude.tes`.
//!
//! Every value is one word of 64 bits. An F64 is its bits, the others that do not fit are pointers:
//!
//! ```text
//! String   [length in bytes] [the bytes]
//! Array    [length] [pointer to the items]     in front of the items: [room] [used]
//! others   [number of the case, for types with cases] [one word for each part]
//! ```
//!
//! Values never change, except for one trick: an array grows in place if nobody has used the room behind it yet.
//! Older arrays that share the items do not see it, since each has its own length.
//!
//! Memory is never freed. That is the largest gap of the trial.
#![no_std]
#![allow(clippy::missing_safety_doc, static_mut_refs)]

use core::fmt::Write;
use core::ptr;

type Word = i64;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    fail("the runtime has a mistake")
}

/// Named by Rust's core library, which is compiled for unwinding. Nothing unwinds here.
#[unsafe(no_mangle)]
pub extern "C" fn rust_eh_personality() {}

// ---------------------------------------------------------------- memory

static mut NEXT: usize = 0;
static mut END: usize = 0;

unsafe fn reserve() {
    // Address space only: a page costs memory when it is used for the first time.
    let mut size: usize = 1 << 40;
    while size >= 1 << 28 {
        let start = unsafe {
            libc::mmap(
                ptr::null_mut(),
                size,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                -1,
                0,
            )
        };
        if start != libc::MAP_FAILED {
            unsafe {
                NEXT = start as usize;
                END = NEXT + size;
            }
            return;
        }
        size /= 2;
    }
    fail("no memory")
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_alloc(bytes: Word) -> *mut Word {
    unsafe {
        let start = NEXT;
        NEXT = start + ((bytes as usize + 7) & !7);
        if NEXT > END {
            fail("out of memory")
        }
        start as *mut Word
    }
}

// ---------------------------------------------------------------- texts

unsafe fn bytes<'a>(text: *const Word) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(text.add(1) as *const u8, *text as usize) }
}

unsafe fn str<'a>(text: *const Word) -> &'a str {
    unsafe { core::str::from_utf8_unchecked(bytes(text)) }
}

/// Writes a new text at the end of the memory in use.
struct Builder {
    start: *mut Word,
    length: usize,
}

impl Builder {
    unsafe fn new() -> Builder {
        Builder { start: unsafe { tes_alloc(8) }, length: 0 }
    }
    unsafe fn add(&mut self, part: &[u8]) {
        unsafe {
            let to = (self.start.add(1) as *mut u8).add(self.length);
            self.length += part.len();
            if self.start as usize + 16 + self.length > END {
                fail("out of memory")
            }
            ptr::copy_nonoverlapping(part.as_ptr(), to, part.len());
        }
    }
    unsafe fn finish(self) -> *mut Word {
        unsafe {
            *self.start = self.length as Word;
            NEXT = self.start as usize + 8 + ((self.length + 7) & !7);
            self.start
        }
    }
}

impl Write for Builder {
    fn write_str(&mut self, part: &str) -> core::fmt::Result {
        unsafe { self.add(part.as_bytes()) };
        Ok(())
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_byteAt(text: *const Word, index: Word) -> Word {
    unsafe {
        let all = bytes(text);
        match all.get(index as usize) {
            Some(byte) => *byte as Word,
            None => fail("a text ends before this place"),
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_byteSlice(text: *const Word, from: Word, to: Word) -> *mut Word {
    unsafe {
        let mut new = Builder::new();
        match bytes(text).get(from as usize..to as usize) {
            Some(part) => new.add(part),
            None => fail("a text ends before this place"),
        }
        new.finish()
    }
}

/// The character that starts at this byte.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_runeAtByte(text: *const Word, index: Word) -> Word {
    unsafe {
        match str(text).get(index as usize..).and_then(|rest| rest.chars().next()) {
            Some(rune) => rune as Word,
            None => fail("a text ends before this place"),
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Rune_text(rune: Word) -> *mut Word {
    unsafe {
        let mut new = Builder::new();
        let rune = char::from_u32_unchecked(rune as u32);
        new.add(rune.encode_utf8(&mut [0; 4]).as_bytes());
        new.finish()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_equal(a: *const Word, b: *const Word) -> Word {
    unsafe { (bytes(a) == bytes(b)) as Word }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_compare(a: *const Word, b: *const Word) -> Word {
    unsafe { bytes(a).cmp(bytes(b)) as Word }
}

fn mix(value: u64) -> u64 {
    let value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

/// Mixes one more word into a hash.
#[unsafe(no_mangle)]
pub extern "C" fn tes_mix(hash: Word, value: Word) -> Word {
    mix((hash as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ value as u64) as Word
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_hash(text: *const Word) -> Word {
    let mut hash = 7;
    for part in unsafe { bytes(text) }.chunks(8) {
        let mut word = [0; 8];
        word[..part.len()].copy_from_slice(part);
        hash = tes_mix(hash, Word::from_le_bytes(word));
    }
    tes_mix(hash, unsafe { *text })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_I64_text(number: Word) -> *mut Word {
    unsafe {
        let mut new = Builder::new();
        let _ = write!(new, "{number}");
        new.finish()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_F64_text(number: Word) -> *mut Word {
    unsafe {
        let mut new = Builder::new();
        let _ = write!(new, "{:?}", f64::from_bits(number as u64));
        new.finish()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_F64_formatFixed(number: Word, places: Word) -> *mut Word {
    unsafe {
        if !(0..=1000).contains(&places) {
            fail("formatFixed takes 0 to 1000 places")
        }
        let mut new = Builder::new();
        let _ = write!(new, "{:.*}", places as usize, f64::from_bits(number as u64));
        new.finish()
    }
}

// ---------------------------------------------------------------- arrays

unsafe fn items<'a>(array: *const Word) -> &'a [Word] {
    unsafe { core::slice::from_raw_parts(*array.add(1) as *const Word, *array as usize) }
}

unsafe fn view(length: usize, items: *mut Word) -> *mut Word {
    unsafe {
        let array = tes_alloc(16);
        *array = length as Word;
        *array.add(1) = items as Word;
        array
    }
}

unsafe fn room(size: usize, used: usize) -> *mut Word {
    unsafe {
        let start = tes_alloc((size as Word + 2) * 8);
        *start = size as Word;
        *start.add(1) = used as Word;
        start.add(2)
    }
}

/// An array of this length whose items are still to be written.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_array(length: Word) -> *mut Word {
    unsafe { view(length as usize, room(length as usize, length as usize)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_withRoom(size: Word) -> *mut Word {
    unsafe { view(0, room(size.clamp(0, 1 << 32) as usize, 0)) }
}

/// The items of `array` with `more` places behind them, already counted as used.
unsafe fn grow(array: *const Word, more: usize) -> *mut Word {
    unsafe {
        let old = items(array);
        let start = *array.add(1) as *mut Word;
        let (size, used) = (*start.sub(2) as usize, *start.sub(1) as usize);
        if used == old.len() && used + more <= size {
            *start.sub(1) = (used + more) as Word;
            return start;
        }
        let new = room((old.len() * 2).max(old.len() + more).max(4), old.len() + more);
        ptr::copy_nonoverlapping(old.as_ptr(), new, old.len());
        new
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_push(array: *const Word, item: Word) -> *mut Word {
    unsafe {
        let length = *array as usize;
        let new = grow(array, 1);
        *new.add(length) = item;
        view(length + 1, new)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_append(array: *const Word, more: *const Word) -> *mut Word {
    unsafe {
        let (length, more) = (*array as usize, items(more));
        let new = grow(array, more.len());
        ptr::copy_nonoverlapping(more.as_ptr(), new.add(length), more.len());
        view(length + more.len(), new)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_slice(array: *const Word, from: Word, to: Word) -> *mut Word {
    unsafe {
        let all = items(array);
        let from = from.clamp(0, all.len() as Word) as usize;
        let to = to.clamp(from as Word, all.len() as Word) as usize;
        let new = tes_array((to - from) as Word);
        ptr::copy_nonoverlapping(all[from..to].as_ptr(), *new.add(1) as *mut Word, to - from);
        new
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_join(pieces: *const Word, separator: *const Word) -> *mut Word {
    unsafe {
        let mut new = Builder::new();
        for (index, piece) in items(pieces).iter().enumerate() {
            if index > 0 {
                new.add(bytes(separator));
            }
            new.add(bytes(*piece as *const Word));
        }
        new.finish()
    }
}

/// Exact: only the result has to fit into 64 bits, not each step.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_I64_sumOf(numbers: *const Word) -> Word {
    let total: i128 = unsafe { items(numbers) }.iter().map(|n| *n as i128).sum();
    match Word::try_from(total) {
        Ok(total) => total,
        Err(_) => fail("the sum does not fit into 64 bits"),
    }
}

// ---------------------------------------------------------------- random values for properties

static mut SEED: u64 = 1;

#[unsafe(no_mangle)]
pub extern "C" fn tes_startRandom(seed: Word) {
    unsafe { SEED = seed as u64 }
}

/// From 0 to below `limit`. For a limit of 0 any number at all.
#[unsafe(no_mangle)]
pub extern "C" fn tes_randomBelow(limit: Word) -> Word {
    let value = unsafe {
        SEED = SEED.wrapping_add(0x9e37_79b9_7f4a_7c15);
        mix(SEED)
    };
    if limit == 0 { value as Word } else { ((value >> 1) as Word) % limit }
}

// ---------------------------------------------------------------- output, tests and stops

unsafe fn write_all(to: i32, mut part: &[u8]) {
    while !part.is_empty() {
        let written = unsafe { libc::write(to, part.as_ptr().cast(), part.len()) };
        if written <= 0 {
            unsafe { libc::_exit(1) }
        }
        part = &part[written as usize..];
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_print(text: *const Word) {
    unsafe { write_all(1, bytes(text)) }
}

/// Set while a test runs, so that a stop can say which one it was.
static mut TEST: *const Word = ptr::null();
static mut FAILED: bool = false;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_testStart(name: *const Word) {
    unsafe {
        TEST = name;
        FAILED = false;
    }
}

/// Prints the name the first time, and the reason each time.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_testFail(reason: *const Word) {
    unsafe {
        if !FAILED {
            FAILED = true;
            write_all(1, b"FAILED ");
            tes_print(TEST);
            write_all(1, b"\n");
        }
        write_all(1, b"  ");
        tes_print(reason);
        write_all(1, b"\n");
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn tes_testFailed() -> Word {
    unsafe { FAILED as Word }
}

unsafe fn stop(parts: &[&[u8]]) -> ! {
    unsafe {
        write_all(2, b"stopped");
        if !TEST.is_null() {
            write_all(2, b" in the test ");
            write_all(2, bytes(TEST));
        }
        write_all(2, b": ");
        for part in parts {
            write_all(2, part);
        }
        write_all(2, b"\n");
        libc::_exit(101)
    }
}

fn fail(message: &str) -> ! {
    unsafe { stop(&[message.as_bytes()]) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_stop(message: *const Word) -> Word {
    unsafe { stop(&[bytes(message)]) }
}

/// `place` is a text such as `line 12: `, `sign` one such as ` + `.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_stopNumbers(place: *const Word, a: Word, sign: *const Word, b: Word, why: *const Word) -> ! {
    unsafe {
        let (a, b) = (tes_I64_text(a), tes_I64_text(b));
        stop(&[bytes(place), bytes(a), bytes(sign), bytes(b), bytes(why)])
    }
}

// ---------------------------------------------------------------- the start

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_readInput() -> *mut Word {
    unsafe {
        let mut new = Builder::new();
        let mut part = [0u8; 65536];
        loop {
            let count = libc::read(0, part.as_mut_ptr().cast(), part.len());
            if count < 0 {
                fail("the input cannot be read")
            }
            if count == 0 {
                break;
            }
            new.add(&part[..count as usize]);
        }
        let text = new.finish();
        if core::str::from_utf8(bytes(text)).is_err() {
            fail("the input is not valid UTF-8")
        }
        text
    }
}

unsafe extern "C" {
    /// Made by the compiler. Gives the exit code.
    fn tessera_entry() -> Word;
}

const STACK: usize = 1 << 30;

extern "C" fn overflow(_: i32) {
    fail("calls are nested too deeply")
}

extern "C" fn start(_: *mut libc::c_void) -> *mut libc::c_void {
    unsafe {
        // The handler needs a stack of its own, since the other one is full.
        let mut own: libc::stack_t = core::mem::zeroed();
        own.ss_sp = tes_alloc(65536).cast();
        own.ss_size = 65536;
        libc::sigaltstack(&own, ptr::null_mut());
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = overflow as extern "C" fn(i32) as usize;
        action.sa_flags = libc::SA_ONSTACK;
        libc::sigaction(libc::SIGSEGV, &action, ptr::null_mut());
        libc::exit(tessera_entry() as i32)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn main(_: i32, _: *const *const u8) -> i32 {
    unsafe {
        reserve();
        let mut attributes: libc::pthread_attr_t = core::mem::zeroed();
        let mut thread: libc::pthread_t = core::mem::zeroed();
        libc::pthread_attr_init(&mut attributes);
        libc::pthread_attr_setstacksize(&mut attributes, STACK);
        if libc::pthread_create(&mut thread, &attributes, start, ptr::null_mut()) != 0 {
            fail("no stack")
        }
        libc::pthread_join(thread, ptr::null_mut());
        1
    }
}

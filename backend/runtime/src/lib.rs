//! What a program cannot do in Tessera itself. Everything else stands in `lib/prelude.tes`.
//!
//! Every value is one word of 64 bits. An F64 is its bits, the others that do not fit are addresses of objects (`memory.rs`):
//!
//! ```text
//! text     [length in bytes] [the bytes]
//! array    [length] [address of its first item] [the items]
//! items    [room] [used] [the items]
//! others   [number of the case, for types with cases] [one word for each part]
//! ```
//!
//! Functions that change something do so only if nobody else can see it: an array that nobody else holds, or the free room
//! behind the items. What a function takes over and what it only looks at stands in `Core.runtime`.
#![no_std]
#![allow(clippy::missing_safety_doc, static_mut_refs)]

use alloc::alloc::{GlobalAlloc, Layout};
use core::fmt::Write;
use core::ptr;

extern crate alloc;

#[cfg(feature = "count")]
mod count;
mod changes;
mod digest;
mod disk;
mod files;
mod memory;
mod names;
mod numbers;
mod process;
mod shown;
mod sorts;
mod streams;
mod task;
mod tasks;
mod web;
use memory::{ARRAY, COPIES, FOREVER, ITEMS, OBJECT, TEXT, count, dup, header, is_alone, layout, tes_drop, tes_new, tes_release};

type Word = i64;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    fail("the runtime has a mistake")
}

/// Named by Rust's core library, which is compiled for unwinding. Nothing unwinds here.
#[unsafe(no_mangle)]
pub extern "C" fn rust_eh_personality() {}

/// Only for what Rust itself allocates, which is a text with other letters, and the room for a sort. Objects come from `memory.rs`.
struct System;

unsafe impl GlobalAlloc for System {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let start = unsafe { libc::malloc(layout.size()) };
        if start.is_null() {
            fail("out of memory")
        }
        #[cfg(feature = "count")]
        unsafe { count::grown(true, layout.size()) }
        start.cast()
    }

    unsafe fn dealloc(&self, start: *mut u8, _: Layout) {
        unsafe { libc::free(start.cast()) }
    }
}

#[global_allocator]
static SYSTEM: System = System;

// ---------------------------------------------------------------- texts

unsafe fn bytes<'a>(text: *const Word) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(text.add(1) as *const u8, *text as usize) }
}

unsafe fn str<'a>(text: *const Word) -> &'a str {
    unsafe { core::str::from_utf8_unchecked(bytes(text)) }
}

/// A new text of this length. Its bytes are still to be written.
unsafe fn new_text(length: usize) -> (*mut Word, *mut u8) {
    unsafe {
        let text = tes_new((length + 8) as Word, header(TEXT));
        *text = length as Word;
        (text, text.add(1) as *mut u8)
    }
}

unsafe fn text_of(part: &[u8]) -> *mut Word {
    unsafe {
        let (text, to) = new_text(part.len());
        ptr::copy_nonoverlapping(part.as_ptr(), to, part.len());
        text
    }
}

/// The text of a number: 309 digits, and up to 1000 behind the point.
struct Digits {
    bytes: [u8; 1400],
    used: usize,
}

impl Write for Digits {
    fn write_str(&mut self, part: &str) -> core::fmt::Result {
        let to = self.bytes.get_mut(self.used..self.used + part.len()).ok_or(core::fmt::Error)?;
        to.copy_from_slice(part.as_bytes());
        self.used += part.len();
        Ok(())
    }
}

unsafe fn written(arguments: core::fmt::Arguments) -> *mut Word {
    let mut digits = Digits { bytes: [0; 1400], used: 0 };
    if digits.write_fmt(arguments).is_err() {
        fail("a number is too long")
    }
    unsafe { text_of(&digits.bytes[..digits.used]) }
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
        match bytes(text).get(from as usize..to as usize) {
            Some(part) => text_of(part),
            None => fail("a text ends before this place"),
        }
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
        text_of(self::rune(rune).encode_utf8(&mut [0; 4]).as_bytes())
    }
}

/// The characters one after the other, in one text.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_from(runes: *const Word) -> *mut Word {
    unsafe {
        let runes = items(runes);
        let (text, mut to) = new_text(runes.iter().map(|one| rune(*one).len_utf8()).sum());
        for one in runes {
            let one = rune(*one);
            if one.is_ascii() {
                *to = one as u8;
                to = to.add(1);
            } else {
                let mut room = [0; 4];
                let part = one.encode_utf8(&mut room).as_bytes();
                ptr::copy_nonoverlapping(part.as_ptr(), to, part.len());
                to = to.add(part.len());
            }
        }
        text
    }
}

fn rune(rune: Word) -> char {
    unsafe { char::from_u32_unchecked(rune as u32) }
}

#[unsafe(no_mangle)]
pub extern "C" fn tes_Rune_isLetter(letter: Word) -> Word {
    rune(letter).is_alphabetic() as Word
}

#[unsafe(no_mangle)]
pub extern "C" fn tes_Rune_isUpper(letter: Word) -> Word {
    rune(letter).is_uppercase() as Word
}

#[unsafe(no_mangle)]
pub extern "C" fn tes_Rune_isLower(letter: Word) -> Word {
    rune(letter).is_lowercase() as Word
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_upper(text: *const Word) -> *mut Word {
    unsafe { text_of(str(text).to_uppercase().as_bytes()) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_lower(text: *const Word) -> *mut Word {
    unsafe { text_of(str(text).to_lowercase().as_bytes()) }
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

/// Another number in every run, so that nobody can write an input whose keys all collide. The order of a Dict does not depend on it.
static mut HASH_SEED: u64 = 0;

/// Mixes one more word into a hash.
#[unsafe(no_mangle)]
pub extern "C" fn tes_mix(hash: Word, value: Word) -> Word {
    mix((hash as u64 ^ unsafe { HASH_SEED }).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ value as u64) as Word
}

/// One to seven bytes as a word, the first one lowest. Reads some of them twice instead of copying them into a word in memory. With that one, each row of
/// `tstat` waited 57 of its 890 cycles at the place where the word was read back (bn-2zgd).
#[inline(always)]
const fn few(part: &[u8]) -> u64 {
    let n = part.len();
    match (part.first_chunk::<4>(), part.last_chunk::<4>()) {
        (Some(first), Some(last)) => u32::from_le_bytes(*first) as u64 | (u32::from_le_bytes(*last) as u64) << (8 * (n - 4)),
        _ => part[0] as u64 | (part[n / 2] as u64) << (8 * (n / 2)) | (part[n - 1] as u64) << (8 * (n - 1)),
    }
}

/// A byte that does not count would only make tables slow, and no test would see it. So whoever builds this checks each length.
const _: () = {
    let bytes = [0x81, 0x42, 0xc3, 0x24, 0xa5, 0x66, 0xe7];
    let mut n = 1;
    while n <= bytes.len() {
        let (mut word, mut i) = (0, 0);
        while i < n {
            word |= (bytes[i] as u64) << (8 * i);
            i += 1;
        }
        assert!(few(bytes.split_at(n).0) == word);
        n += 1;
    }
};

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_String_hash(text: *const Word) -> Word {
    let mut hash = 7;
    let (words, end) = unsafe { bytes(text) }.as_chunks::<8>();
    for word in words {
        hash = tes_mix(hash, Word::from_le_bytes(*word));
    }
    if !end.is_empty() {
        hash = tes_mix(hash, few(end) as Word);
    }
    tes_mix(hash, unsafe { *text })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_I64_text(number: Word) -> *mut Word {
    unsafe {
        // Often a small number, so without the detour through the general way.
        let mut digits = [0u8; 20];
        let (mut left, mut at) = (number.unsigned_abs(), 20);
        loop {
            at -= 1;
            digits[at] = b'0' + (left % 10) as u8;
            left /= 10;
            if left == 0 {
                break;
            }
        }
        if number < 0 {
            at -= 1;
            digits[at] = b'-';
        }
        text_of(&digits[at..])
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_F64_text(number: Word) -> *mut Word {
    unsafe { written(format_args!("{:?}", f64::from_bits(number as u64))) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_F64_read(text: *const Word, from: Word, to: Word) -> Word {
    numbers::read(unsafe { str(text).get_unchecked(from as usize..to as usize) }).to_bits() as Word
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_F64_formatFixed(number: Word, places: Word) -> *mut Word {
    unsafe {
        if !(0..=1000).contains(&places) {
            fail("formatFixed takes 0 to 1000 places")
        }
        written(format_args!("{:.*}", places as usize, f64::from_bits(number as u64)))
    }
}

// ---------------------------------------------------------------- arrays

unsafe fn items<'a>(array: *const Word) -> &'a [Word] {
    unsafe { core::slice::from_raw_parts(*array.add(1) as *const Word, *array as usize) }
}

/// Room for items, `used` of them to be written.
/// `references`: 0 for numbers, 1 for references, 3 for references that could hold the very array that they stand in.
unsafe fn room(size: usize, used: usize, references: Word) -> *mut Word {
    unsafe {
        let new = tes_new((size as Word + 2) * 8, header(ITEMS | (references as u32) << 2));
        *new = size as Word;
        *new.add(1) = used as Word;
        new
    }
}

unsafe fn view(length: usize, first: *mut Word, items: *mut Word) -> *mut Word {
    unsafe {
        let array = tes_new(24, header(ARRAY));
        *array = length as Word;
        *array.add(1) = first as Word;
        *array.add(2) = items as Word;
        array
    }
}

/// The items of all empty arrays: those of numbers, and those of references.
static mut NOTHING: [[Word; 3]; 4] = [nothing(0), nothing(1), nothing(2), nothing(3)];

const fn nothing(references: Word) -> [Word; 3] {
    [FOREVER as Word | (ITEMS as Word | references << 2) << 32, 0, 0]
}

/// What `room` was told about these items.
unsafe fn about(held: *const Word) -> Word {
    unsafe { (layout(held) >> 2 & 3) as Word }
}

/// An array of this length whose items are still to be written.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_array(length: Word, references: Word) -> *mut Word {
    unsafe {
        if length == 0 {
            return tes_Array_withRoom(0, references);
        }
        let new = room(length as usize, length as usize, references);
        view(length as usize, new.add(2), new)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_withRoom(size: Word, references: Word) -> *mut Word {
    unsafe {
        let new = if size <= 0 {
            let nothing = NOTHING[references as usize].as_mut_ptr().add(1);
            dup(nothing);
            nothing
        } else {
            room(size.min(1 << 32) as usize, 0, references)
        };
        view(0, new.add(2), new)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_repeat(count: Word, item: Word, references: Word) -> *mut Word {
    unsafe {
        let array = tes_array(count.clamp(0, 1 << 40), references);
        let new = core::slice::from_raw_parts_mut(*array.add(1) as *mut Word, *array as usize);
        for place in new {
            *place = item;
            if references != 0 {
                dup(item as *const Word)
            }
        }
        if references != 0 {
            tes_drop(item as *mut Word)
        }
        array
    }
}

/// The items behind an array that somebody takes over, in memory of their own with this room, all of them counted.
unsafe fn copy(array: *mut Word, size: usize) -> *mut Word {
    unsafe {
        let old = items(array);
        // The first item of an array without items copies nothing.
        if !old.is_empty() {
            COPIES += 1;
            #[cfg(feature = "count")]
            count::copied(old.len());
        }
        let references = about(*array.add(2) as *const Word);
        let new = room(size, old.len(), references);
        ptr::copy_nonoverlapping(old.as_ptr(), new.add(2), old.len());
        if references != 0 {
            for item in old {
                dup(*item as *const Word)
            }
        }
        new
    }
}

/// Makes room for `more` items behind the array, which is taken over. They count as used, but are still to be written.
unsafe fn grow(array: *mut Word, more: usize) -> *mut Word {
    unsafe {
        let length = *array as usize;
        let first = *array.add(1) as *mut Word;
        let mut held = *array.add(2) as *mut Word;
        let before = first.offset_from(held.add(2)) as usize;
        let alone = is_alone(array);
        if alone && is_alone(held) {
            // Nobody else sees what stands behind this array, so it can go.
            let references = about(held);
            while *held.add(1) as usize > before + length {
                *held.add(1) -= 1;
                if references != 0 {
                    tes_drop(*held.add(2 + *held.add(1) as usize) as *mut Word)
                }
            }
            let needed = before + length + more;
            let size = *held as usize;
            if needed > size && before == 0 {
                let new_size = needed.max(size * 2).max(4);
                #[cfg(feature = "count")]
                count::grown(memory::is_large(24 + size * 8) && memory::is_large(24 + new_size * 8), (new_size - size) * 8);
                if memory::is_large(24 + size * 8) && memory::is_large(24 + new_size * 8) {
                    held = memory::resize(held.sub(1), 24 + new_size * 8).add(1);
                } else {
                    let new = room(new_size, 0, references);
                    ptr::copy_nonoverlapping(held.add(2), new.add(2), length);
                    tes_release(held);
                    held = new;
                }
                *held = new_size as Word;
                *held.add(1) = length as Word;
                *array.add(1) = held.add(2) as Word;
                *array.add(2) = held as Word;
            }
        }
        let used = *held.add(1) as usize;
        // Where the new item could hold this very buffer, in place would be a circle, which is never freed. So that is done only if
        // nobody else holds the items. The compiler knows from their type whether they could (Lower.can_hold_its_array).
        let circle = about(held) == 3 && !(alone && is_alone(held));
        if circle || used != before + length || used + more > *held as usize {
            let new = copy(array, (length * 2).max(length + more).max(4));
            *new.add(1) += more as Word;
            if alone {
                tes_drop(held);
                *array = (length + more) as Word;
                *array.add(1) = new.add(2) as Word;
                *array.add(2) = new as Word;
                return array;
            }
            tes_drop(array);
            return view(length + more, new.add(2), new);
        }
        *held.add(1) += more as Word;
        if alone {
            *array += more as Word;
            return array;
        }
        dup(held);
        let first = *array.add(1) as *mut Word;
        tes_drop(array);
        view(length + more, first, held)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_push(array: *mut Word, item: Word) -> *mut Word {
    unsafe {
        let (length, held) = (*array as usize, *array.add(2) as *mut Word);
        let used = *held.add(1);
        let end = (*array.add(1) as *mut Word).add(length);
        // The usual case: nobody else holds it, it ends where the used room ends, and there is room.
        if *count(array) | *count(held) == 1 && end == held.add(2 + used as usize) && used < *held {
            *end = item;
            *held.add(1) = used + 1;
            *array = length as Word + 1;
            return array;
        }
        push_slowly(array, item)
    }
}

#[cold]
#[inline(never)]
unsafe fn push_slowly(array: *mut Word, item: Word) -> *mut Word {
    unsafe {
        let new = grow(array, 1);
        *(*new.add(1) as *mut Word).add(*new as usize - 1) = item;
        new
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_append(array: *mut Word, more: *const Word) -> *mut Word {
    unsafe {
        let count = *more as usize;
        #[cfg(feature = "count")]
        count::appended();
        if count == 0 {
            return array;
        }
        let length = *array as usize;
        let references = layout(*more.add(2) as *const Word) & 4 != 0;
        let new = grow(array, count);
        // Only now, since the items of `more` may be those that just moved.
        let more = items(more);
        if references {
            for item in more {
                dup(*item as *const Word)
            }
        }
        ptr::copy_nonoverlapping(more.as_ptr(), (*new.add(1) as *mut Word).add(length), count);
        new
    }
}

/// Shows a part of the same items, unless that would keep many others alive.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_slice(array: *mut Word, from: Word, to: Word) -> *mut Word {
    unsafe {
        let length = *array;
        if from < 0 || to < from || to > length {
            stop(&[b"slice: ", bytes(tes_I64_text(from)), b" to ", bytes(tes_I64_text(to)), b" is not in an array of length ", bytes(tes_I64_text(length))])
        }
        let count = (to - from) as usize;
        let first = (*array.add(1) as *mut Word).add(from as usize);
        let held = *array.add(2) as *mut Word;
        let new = if is_alone(array) {
            *array = count as Word;
            *array.add(1) = first as Word;
            array
        } else {
            dup(held);
            tes_drop(array);
            view(count, first, held)
        };
        if *held as usize > 16 && count * 4 < *held as usize {
            let own = copy(new, count);
            tes_drop(held);
            *new.add(1) = own.add(2) as Word;
            *new.add(2) = own as Word;
        }
        new
    }
}

/// The array, with items that nobody else sees.
#[inline]
unsafe fn own(array: *mut Word) -> *mut Word {
    unsafe {
        if *count(array) | *count(*array.add(2) as *const Word) == 1 { array } else { own_copy(array) }
    }
}

#[cold]
#[inline(never)]
unsafe fn own_copy(array: *mut Word) -> *mut Word {
    unsafe {
        let new = copy(array, *array as usize);
        let result = view(*array as usize, new.add(2), new);
        tes_drop(array);
        result
    }
}

/// The item at this place, and the array with another one there. The place is known to be good.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_exchange(array: *mut Word, index: Word, item: Word) -> *mut Word {
    unsafe {
        let array = own(array);
        let place = (*array.add(1) as *mut Word).add(index as usize);
        let references = layout(*array.add(2) as *const Word) >> 2 & 1;
        let pair = tes_new(16, header(OBJECT | 2 << 2 | (2 | references) << 9));
        *pair = *place;
        *pair.add(1) = array as Word;
        *place = item;
        pair
    }
}

/// The array with another item at this place, which is known to be good.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_put(array: *mut Word, index: Word, item: Word) -> *mut Word {
    unsafe {
        let held = *array.add(2) as *const Word;
        // Numbers that nobody else sees. The other ways stand apart, since whoever calls something has to save registers first, on every way through it.
        if *count(array) | *count(held) == 1 && layout(held) & 4 == 0 {
            *(*array.add(1) as *mut Word).add(index as usize) = item;
            return array;
        }
        put_and_drop(array, index, item)
    }
}

#[inline(never)]
unsafe fn put_and_drop(array: *mut Word, index: Word, item: Word) -> *mut Word {
    unsafe {
        let array = own(array);
        let place = (*array.add(1) as *mut Word).add(index as usize);
        if layout(*array.add(2) as *const Word) & 4 != 0 {
            tes_drop(*place as *mut Word)
        }
        *place = item;
        array
    }
}

/// One text out of several, whose addresses stand here.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_join(pieces: *const Word, count: Word) -> *mut Word {
    unsafe {
        let pieces = core::slice::from_raw_parts(pieces, count as usize);
        let length = pieces.iter().map(|piece| *(*piece as *const Word) as usize).sum();
        let (text, mut to) = new_text(length);
        for piece in pieces {
            let piece = bytes(*piece as *const Word);
            ptr::copy_nonoverlapping(piece.as_ptr(), to, piece.len());
            to = to.add(piece.len());
        }
        text
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_join(pieces: *const Word, separator: *const Word) -> *mut Word {
    unsafe {
        let (pieces, separator) = (items(pieces), bytes(separator));
        let between = separator.len() * pieces.len().saturating_sub(1);
        let length = pieces.iter().map(|piece| *(*piece as *const Word) as usize).sum::<usize>() + between;
        let (text, mut to) = new_text(length);
        for (index, piece) in pieces.iter().enumerate() {
            if index > 0 {
                ptr::copy_nonoverlapping(separator.as_ptr(), to, separator.len());
                to = to.add(separator.len());
            }
            let piece = bytes(*piece as *const Word);
            ptr::copy_nonoverlapping(piece.as_ptr(), to, piece.len());
            to = to.add(piece.len());
        }
        text
    }
}

/// Exact: only the result has to fit into 64 bits, not each step. `place`: as in `tes_stopNumbers`, or empty.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_I64_sumOf(numbers: *const Word, place: *const Word) -> Word {
    let total: i128 = unsafe { items(numbers) }.iter().map(|n| *n as i128).sum();
    match Word::try_from(total) {
        Ok(total) => total,
        Err(_) => unsafe { stop(&[bytes(place), b"the sum does not fit into 64 bits"]) },
    }
}

/// For each column of `lines` the sum of `row` × column, from 0.0 on and in this order, so to the last bit what one sum after the other would give. Whoever calls this
/// has looked that all lines are equally long, and that there is one for each item of `row`. Two columns at once, which is up to the compiler of Rust.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_F64_sumsOfLines(row: *const Word, lines: *const Word) -> *mut Word {
    unsafe {
        let lines = items(lines);
        let array = tes_array(lines.first().map_or(0, |line| *(*line as *const Word)), 0);
        let sums = core::slice::from_raw_parts_mut(*array.add(1) as *mut f64, *array as usize);
        sums.fill(0.0);
        for (x, line) in items(row).iter().zip(lines) {
            let x = f64::from_bits(*x as u64);
            for (sum, y) in sums.iter_mut().zip(items(*line as *const Word)) {
                *sum += x * f64::from_bits(*y as u64);
            }
        }
        array
    }
}

// ---------------------------------------------------------------- random values for properties

static mut SEED: u64 = 1;

#[unsafe(no_mangle)]
pub extern "C" fn tes_startRandom(seed: Word) {
    unsafe { SEED = seed as u64 }
}

/// std.random. These two give the same numbers for ever: somebody has written down a seed.
#[unsafe(no_mangle)]
pub extern "C" fn tes_random_derived(state: Word, label: Word) -> Word {
    mix((state as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ label as u64) as Word
}

/// Other numbers than those of all keys that are derived from this one.
#[unsafe(no_mangle)]
pub extern "C" fn tes_random_bits(state: Word, attempt: Word) -> Word {
    let own = mix(state as u64 ^ 0x6a09_e667_f3bc_c909);
    mix(own.wrapping_add((attempt as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))) as Word
}

/// 0 or more, from the system. -1 if it has none.
#[unsafe(no_mangle)]
pub extern "C" fn tes_random_system() -> Word {
    let mut found = 0u64;
    loop {
        let count = unsafe { libc::getrandom((&raw mut found).cast(), 8, 0) };
        if count == 8 { return (found >> 1) as Word }
        if count >= 0 || !unsafe { interrupted() } { return -1 }
    }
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
            if unsafe { interrupted() || waited(to) } {
                continue;
            }
            // Who cannot say why the program ends still ends with its own code.
            if to == 2 {
                return;
            }
            #[cfg(feature = "count")]
            unsafe { count::write() }
            unsafe { libc::_exit(1) }
        }
        part = &part[written as usize..];
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_print(text: *const Word) {
    unsafe { write_all(1, bytes(text)) }
}

/// How the tests go. Two processes see it: the one that runs them, and the one that waits for it (tes_tests).
#[repr(C)]
struct Tests {
    /// How many have started. The last of them may still run.
    started: usize,
    failed: usize,
    /// The test that runs, or null. It stands in the program itself, so at the same place in both processes.
    name: *const Word,
    /// Of a property the round that runs, with its random numbers. -1: another test.
    round: Word,
    seed: u64,
    /// Is it printed already that this one failed?
    said: bool,
    ended: bool,
}

static mut TESTS: *mut Tests = ptr::null_mut();
/// One byte for each test: 1 if it passed.
static mut PASSED: *mut u8 = ptr::null_mut();
/// How many tests this process has come to, and how many ran before it started.
static mut MET: usize = 0;
static mut BEFORE: usize = 0;

/// Runs all that is behind this call in a process of its own. If a test ends that process, it has failed, and another process goes on
/// behind it. So a process is needed only for each test that stops. At the end, the file that the first word names gets a
/// byte for each test: 1 if it passed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_tests(count: Word) -> Word {
    unsafe {
        let count = count as usize;
        let size = size_of::<Tests>() + count;
        let shared = libc::mmap(ptr::null_mut(), size, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_SHARED | libc::MAP_ANONYMOUS, -1, 0);
        if shared == libc::MAP_FAILED {
            fail("out of memory")
        }
        TESTS = shared.cast();
        PASSED = TESTS.add(1).cast();
        // If somebody ends `tessera test`, as `timeout` does, a test without an end must not run on.
        libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
        loop {
            BEFORE = (*TESTS).started;
            let parent = libc::getpid();
            let child = libc::fork();
            if child < 0 {
                fail("the system starts no other process")
            }
            if child == 0 {
                // It does not go on alone if somebody ends the one that waits.
                libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
                if libc::getppid() != parent {
                    libc::_exit(1)
                }
                return 0;
            }
            let mut status = 0;
            while libc::waitpid(child, &mut status, 0) < 0 && interrupted() {}
            let signal = if libc::WIFSIGNALED(status) { libc::WTERMSIG(status) } else { 0 };
            let code = if signal != 0 { 128 + signal } else { libc::WEXITSTATUS(status) };
            if (*TESTS).ended && code <= 1 {
                write_passed(count);
            }
            // 101 is a stop. Any other code says that it was not the test that ended the process.
            let by_test = !(*TESTS).ended && !(*TESTS).name.is_null() && (code == 101 || signal != 0);
            if !by_test || [libc::SIGINT, libc::SIGTERM, libc::SIGHUP, libc::SIGQUIT].contains(&signal) {
                libc::_exit(code)
            }
            if signal != 0 {
                start_reason();
                write_all(1, b"ended by signal ");
                write_all(1, bytes(tes_I64_text(signal as Word)));
                write_all(1, b"\n");
            }
            // Also if nothing could be printed.
            (*TESTS).said = true;
            tes_testEnd();
        }
    }
}

/// If this goes wrong, nobody knows what passed, and the tests run again.
unsafe fn write_passed(count: usize) {
    unsafe {
        if WORDS.0 > 1 {
            let file = libc::open(*WORDS.1.add(1), libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC | libc::O_CLOEXEC, 0o600);
            if file >= 0 {
                libc::write(file, PASSED.cast(), count);
                libc::close(file);
            }
        }
    }
}

/// Gives 0 for a test that ran before this process started.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_testStart(name: *const Word) -> Word {
    unsafe {
        MET += 1;
        if MET <= BEFORE {
            return 0;
        }
        (*TESTS).said = false;
        (*TESTS).round = -1;
        (*TESTS).name = name;
        (*TESTS).started = MET;
        disk::empty();
        1
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_testEnd() -> Word {
    unsafe {
        let tests = &mut *TESTS;
        tests.name = ptr::null();
        if tests.said {
            if is_marked() {
                write_all(1, b"\x02\n")
            }
            tests.failed += 1
        } else {
            *PASSED.add(tests.started - 1) = 1
        }
        0
    }
}

/// The start of a line that says why the test failed. The first time, its name stands in front.
unsafe fn start_reason() {
    unsafe {
        let tests = &mut *TESTS;
        if !tests.said {
            tests.said = true;
            if is_marked() {
                write_all(1, b"\x01");
                for (number, behind) in [(tests.started as Word - 1, b" "), (tests.round, b" "), (tests.seed as Word, b"\n")] {
                    write_all(1, bytes(tes_I64_text(number)));
                    write_all(1, behind);
                }
            }
            write_all(1, b"FAILED ");
            write_all(1, bytes(tests.name));
            write_all(1, b"\n");
        }
        write_all(1, b"  ");
    }
}

/// A property is about to draw its values. If this round fails, the compiler wants to know the random numbers: src/smaller.ml.
#[unsafe(no_mangle)]
pub extern "C" fn tes_testRound(round: Word) -> Word {
    unsafe {
        (*TESTS).round = round;
        (*TESTS).seed = SEED;
        disk::empty();
        0
    }
}

/// Only `tessera test` gives the program a word, and only that takes these marks out again.
unsafe fn is_marked() -> bool {
    unsafe { WORDS.0 > 1 }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_testFail(reason: *const Word) {
    unsafe {
        start_reason();
        write_all(1, bytes(reason));
        write_all(1, b"\n");
    }
}

/// Has the test that runs failed?
#[unsafe(no_mangle)]
pub extern "C" fn tes_testFailed() -> Word {
    unsafe { (*TESTS).said as Word }
}

#[unsafe(no_mangle)]
pub extern "C" fn tes_testsFailed() -> Word {
    unsafe { (*TESTS).failed as Word }
}

/// Gives the exit code.
#[unsafe(no_mangle)]
pub extern "C" fn tes_testsEnd() -> Word {
    unsafe {
        (*TESTS).ended = true;
        ((*TESTS).failed > 0) as Word
    }
}

/// `is_safe`: nothing is half done, so the releases of open brackets can run.
unsafe fn stop_with(parts: &[&[u8]], is_safe: bool) -> ! {
    unsafe {
        if is_safe && tasks::current() != 0 {
            tasks::stopped(parts)
        }
        let in_test = !TESTS.is_null() && !(*TESTS).name.is_null();
        let to = if in_test { 1 } else { 2 };
        if in_test {
            start_reason()
        }
        write_all(to, b"stopped: ");
        for part in parts {
            write_all(to, part);
        }
        write_all(to, b"\n");
        if is_safe {
            task::stopped()
        }
        #[cfg(feature = "count")]
        count::write();
        libc::_exit(101)
    }
}

unsafe fn stop(parts: &[&[u8]]) -> ! {
    unsafe { stop_with(parts, true) }
}

fn fail(message: &str) -> ! {
    unsafe { stop(&[message.as_bytes()]) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_stop(place: *const Word, why: *const Word) -> Word {
    unsafe { stop(&[bytes(place), bytes(why)]) }
}

/// `place` is a text such as `line 12: `, `sign` one such as ` + `.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_stopNumbers(place: *const Word, a: Word, sign: *const Word, b: Word, why: *const Word) -> ! {
    unsafe {
        let (a, b) = (tes_I64_text(a), tes_I64_text(b));
        stop(&[bytes(place), bytes(a), bytes(sign), bytes(b), bytes(why)])
    }
}

// ---------------------------------------------------------------- words, files and printing

/// The words that the program was started with, its name included.
static mut WORDS: (usize, *const *const libc::c_char) = (0, ptr::null());

unsafe fn word<'a>(i: usize) -> &'a [u8] {
    unsafe { core::ffi::CStr::from_ptr(*WORDS.1.add(i)).to_bytes() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_cli_args() -> *mut Word {
    unsafe {
        let count = WORDS.0.max(1) - 1;
        let array = tes_array(count as Word, 1);
        let items = *array.add(1) as *mut Word;
        for i in 0..count {
            *items.add(i) = names::text_of_name(word(i + 1)) as Word;
        }
        array
    }
}

/// For a program whose `main` does not use `args`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_noWords() -> Word {
    unsafe {
        if WORDS.0 > 1 {
            write_all(2, b"this program takes no words, but got \"");
            for byte in word(1) {
                match byte {
                    b'"' => write_all(2, b"\\\""),
                    b'\\' => write_all(2, b"\\\\"),
                    b'\n' => write_all(2, b"\\n"),
                    b'\t' => write_all(2, b"\\t"),
                    b'\r' => write_all(2, b"\\r"),
                    other => write_all(2, &[*other]),
                }
            }
            write_all(2, b"\"\n");
            #[cfg(feature = "count")]
            count::write();
            libc::_exit(2)
        }
        0
    }
}

/// The error of the system that has no case of its own, or NO_TEXT.
static mut REASON: i32 = 0;

/// What a program printed is no text, and BAD says where: the line, the byte in it, both from 1 on, and what it is.
const NO_TEXT: i32 = -1;
static mut BAD: (usize, usize, u8) = (0, 0, 0);

/// Whether this is a text; if not, where. `above`: how many lines are in front of it.
unsafe fn is_text(part: &[u8], above: usize) -> bool {
    unsafe {
        let Err(why) = core::str::from_utf8(part) else { return true };
        let at = why.valid_up_to();
        let start = part[..at].iter().rposition(|c| *c == b'\n').map_or(0, |i| i + 1);
        BAD = (above + part[..at].iter().filter(|c| **c == b'\n').count() + 1, at - start + 1, part[at]);
        false
    }
}

unsafe fn where_bad() -> *mut Word {
    unsafe { written(format_args!("line {}, byte {} is \\x{:02x}", BAD.0, BAD.1, BAD.2)) }
}

/// The number of io.error for what the system just refused.
unsafe fn refused() -> Word {
    unsafe {
        REASON = *libc::__errno_location();
        match REASON {
            libc::ENOENT | libc::ENOTDIR => 1,
            libc::EACCES | libc::EPERM | libc::EROFS => 2,
            libc::ENOSPC => 3,
            libc::EPIPE => 6,
            libc::EEXIST => 8,
            _ => 7,
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_io_reason() -> *mut Word {
    unsafe { if REASON == NO_TEXT { where_bad() } else { text_of(core::ffi::CStr::from_ptr(libc::strerror(REASON)).to_bytes()) } }
}

/// Again, if a signal came in between. If that one cancels what runs, this does not come back.
unsafe fn interrupted() -> bool {
    unsafe {
        let is_so = *libc::__errno_location() == libc::EINTR;
        if is_so {
            task::look()
        }
        is_so
    }
}

/// If the system cannot take more at the moment, and does not wait by itself: waits until it can.
unsafe fn waited(to: i32) -> bool {
    unsafe {
        if *libc::__errno_location() != libc::EAGAIN {
            return false;
        }
        let mut one = libc::pollfd { fd: to, events: libc::POLLOUT, revents: 0 };
        if libc::poll(&mut one, 1, -1) < 0 {
            interrupted();
        }
        true
    }
}

/// A line. In one piece, so that lines of several programs do not mix.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_io_write(line: *const Word) -> Word {
    unsafe {
        let line = bytes(line);
        let mut parts = [
            libc::iovec { iov_base: line.as_ptr() as *mut _, iov_len: line.len() },
            libc::iovec { iov_base: b"\n".as_ptr() as *mut _, iov_len: 1 },
        ];
        while parts[1].iov_len > 0 {
            let written = libc::writev(1, parts.as_ptr(), 2);
            if written < 0 {
                if interrupted() || waited(1) { continue }
                return refused();
            }
            let mut written = written as usize;
            for part in &mut parts {
                let now = written.min(part.iov_len);
                part.iov_base = part.iov_base.add(now);
                part.iov_len -= now;
                written -= now;
            }
        }
        0
    }
}

/// The error of `main`: its text to stderr. Gives the exit code.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_failed(message: *const Word) -> Word {
    unsafe {
        let message = bytes(message);
        if !message.is_empty() {
            write_all(2, message);
            write_all(2, b"\n");
        }
        1
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_exit(code: Word, message: *const Word) -> Word {
    unsafe {
        if !(1..=125).contains(&code) {
            stop(&[b"cli.exit takes a code from 1 to 125, not ", bytes(tes_I64_text(code))])
        }
        tes_failed(message);
        code
    }
}

// ---------------------------------------------------------------- the time

static mut NOW: libc::timespec = libc::timespec { tv_sec: 0, tv_nsec: 0 };

/// The seconds since 1970. tes_time_rest has the rest of the same moment.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_time_look() -> Word {
    unsafe {
        libc::clock_gettime(libc::CLOCK_REALTIME, &raw mut NOW);
        NOW.tv_sec
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_time_rest() -> Word {
    unsafe { NOW.tv_nsec }
}

// ---------------------------------------------------------------- the start

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_readInput() -> *mut Word {
    unsafe {
        let mut size = 1 << 16;
        let mut start = libc::malloc(size) as *mut u8;
        let mut used = 0;
        loop {
            if start.is_null() {
                fail("out of memory")
            }
            let count = libc::read(0, start.add(used).cast(), size - used);
            if count < 0 {
                fail("the input cannot be read")
            }
            if count == 0 {
                break;
            }
            used += count as usize;
            if used == size {
                size *= 2;
                start = libc::realloc(start.cast(), size).cast();
            }
        }
        let input = core::slice::from_raw_parts(start, used);
        if !is_text(input, 0) {
            stop(&[b"the input is not valid UTF-8: ", bytes(where_bad()), b". If it is Latin-1, put iconv -f LATIN1 -t UTF-8 in front"])
        }
        let text = text_of(input);
        libc::free(start.cast());
        text
    }
}

unsafe extern "C" {
    /// Made by the compiler. Gives the exit code.
    fn tessera_entry() -> Word;
}

/// Nobody may touch this much below the stack. A page is enough for the program and this runtime: their functions touch each page of a large frame. The
/// rest is for the C library, which promises nothing. Only a page in the checking mode, so that a test of a small program finds a frame that does not.
unsafe fn guard() -> usize {
    if unsafe { memory::is_checking() } { 1 << 12 } else { 1 << 20 }
}

/// So much below the stack belongs to nobody else. A bracket needs a part of it when the stack is full: task.rs.
fn below() -> usize {
    1 << 20
}

/// STACK ends so much above the first address that anybody knows of it.
const ABOVE: usize = 1 << 16;

/// Where the stack of the program lies.
static mut STACK: (usize, usize) = (0, 0);

extern "C" fn bad_access(_: i32, info: *const libc::siginfo_t, _: *const libc::c_void) {
    unsafe {
        let at = (*info).si_addr() as usize;
        let is_full = STACK.0 <= at && at < STACK.1;
        if is_full && task::make_room() {
            return;
        }
        let why = if is_full { "calls are nested too deeply" } else { "memory was used in a wrong way; this is a mistake in the compiler" };
        stop_with(&[why.as_bytes()], false)
    }
}

/// For the thread that calls this. `here`: an address at the beginning of its stack.
unsafe fn prepare(here: usize, size: usize) {
    unsafe {
        // The stack begins a little above, so the guard ends above this too.
        STACK = (here - size - guard(), here + ABOVE);
        // The handler needs a stack of its own, since the other one is full.
        let mut own: libc::stack_t = core::mem::zeroed();
        own.ss_sp = libc::malloc(65536);
        own.ss_size = 65536;
        libc::sigaltstack(&own, ptr::null_mut());
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = bad_access as extern "C" fn(i32, *const libc::siginfo_t, *const libc::c_void) as usize;
        action.sa_flags = libc::SA_ONSTACK | libc::SA_SIGINFO;
        libc::sigaction(libc::SIGSEGV, &action, ptr::null_mut());
    }
}

extern "C" fn start(size: *mut libc::c_void) -> *mut libc::c_void {
    unsafe {
        prepare(&size as *const _ as usize, size as usize);
        #[cfg(feature = "count")]
        count::start();
        let code = tessera_entry() as i32;
        #[cfg(feature = "count")]
        count::write();
        memory::finish();
        libc::exit(code)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn main(count: i32, words: *const *const libc::c_char) -> i32 {
    unsafe {
        WORDS = (count as usize, words);
        // The kernel puts 16 random bytes there for every program.
        let random = libc::getauxval(libc::AT_RANDOM) as *const u64;
        if !random.is_null() {
            HASH_SEED = if cfg!(feature = "count") { 1 } else { random.read_unaligned() }
        }
        // Whoever prints to a pipe that is closed gets io.Closed, and no signal ends the program.
        libc::signal(libc::SIGPIPE, libc::SIG_IGN);
        // The same for a file that may not get larger: io.Failed.
        libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
        let stack = memory::start();
        let mut attributes: libc::pthread_attr_t = core::mem::zeroed();
        let mut thread: libc::pthread_t = core::mem::zeroed();
        libc::pthread_attr_init(&mut attributes);
        libc::pthread_attr_setstacksize(&mut attributes, stack);
        libc::pthread_attr_setguardsize(&mut attributes, below());
        if libc::pthread_create(&mut thread, &attributes, start, stack as *mut libc::c_void) != 0 {
            fail("no stack")
        }
        task::be_quiet();
        libc::pthread_join(thread, ptr::null_mut());
        1
    }
}

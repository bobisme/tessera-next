//! Files that are read line by line. Such a file is an object like any other: whoever lets go of it last closes it (`memory::extent`). It is closed
//! earlier when nothing more can come from it, at its end and at an error.

use crate::disk;
use crate::files::{MOST, errno, name_of, open_file};
use crate::memory::{FILE, FILE_TABLE, header, take};
use crate::{REASON, Word, fail, interrupted, refused, text_of};
use core::ptr;

struct Reader {
    /// Below 0: closed.
    file: i32,
    /// What the next call says if the file is closed: the number of io.error, or END.
    code: Word,
    /// The error of the system for that. Between opening and reading, others can have gone wrong.
    error: i32,
    start: *mut u8,
    room: usize,
    /// What was read and not given yet.
    from: usize,
    until: usize,
}

const END: Word = -1;
const ROOM: usize = 1 << 16;

/// The line that tes_fs_nextLine found, until tes_fs_line takes it.
static mut LINE: *mut Word = ptr::null_mut();

/// Opens the file at once. If that fails, the first line says so.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_open(path: *const Word) -> *mut Word {
    unsafe {
        let reader = libc::malloc(size_of::<Reader>()) as *mut Reader;
        if reader.is_null() {
            fail("out of memory")
        }
        *reader = Reader { file: -1, code: 1, error: 0, start: ptr::null_mut(), room: 0, from: 0, until: 0 };
        let name = name_of(path);
        if !name.is_null() {
            (*reader).file = open_file(name, libc::O_RDONLY, 0);
            if (*reader).file < 0 {
                (*reader).error = errno();
                (*reader).code = refused();
            }
            libc::free(name.cast());
        }
        let place = take(24);
        *place = FILE_TABLE.as_ptr() as Word;
        *place.add(1) = header(FILE);
        *place.add(2) = reader as Word;
        #[cfg(feature = "count")]
        crate::count::made(place.add(2), 24);
        place.add(2)
    }
}

unsafe fn end(reader: *mut Reader, code: Word) -> Word {
    unsafe {
        if code > 0 {
            (*reader).error = errno();
        }
        (*reader).code = code;
        if (*reader).file >= 0 {
            disk::close((*reader).file);
            (*reader).file = -1;
        }
        libc::free((*reader).start.cast());
        (*reader).start = ptr::null_mut();
        code
    }
}

/// Nobody holds the file any more.
#[cold]
#[inline(never)]
pub(crate) unsafe fn forget(object: *mut Word) {
    unsafe {
        let reader = *object as *mut Reader;
        end(reader, END);
        libc::free(reader.cast());
    }
}

unsafe fn give(line: &[u8]) -> bool {
    unsafe {
        if core::str::from_utf8(line).is_err() {
            return false;
        }
        LINE = text_of(line);
        true
    }
}

/// 0: tes_fs_line has the next line, without its end. -1: there is none. Else the number of io.error, and nothing comes behind it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_nextLine(object: *const Word) -> Word {
    unsafe {
        let reader = *object as *mut Reader;
        let r = &mut *reader;
        if r.file < 0 {
            // An error comes once.
            let code = core::mem::replace(&mut r.code, END);
            if code > 0 { REASON = r.error }
            return code;
        }
        // How much of the waiting part has no end of a line in it.
        let mut seen = 0;
        loop {
            let waiting = r.until - r.from;
            if waiting > seen {
                let first = r.start.add(r.from);
                let found = libc::memchr(first.add(seen).cast(), 10, waiting - seen) as *const u8;
                if !found.is_null() {
                    let length = found.offset_from(first) as usize;
                    r.from += length + 1;
                    let own = if length > 0 && *first.add(length - 1) == 13 { length - 1 } else { length };
                    if own > MOST { return end(reader, 4) }
                    return if give(core::slice::from_raw_parts(first, own)) { 0 } else { end(reader, 5) };
                }
                seen = waiting;
            }
            // One more for the \r of a longest line.
            if waiting > MOST + 1 {
                return end(reader, 4);
            }
            if r.from > 0 {
                ptr::copy(r.start.add(r.from), r.start, waiting);
                r.from = 0;
                r.until = waiting;
            }
            if r.until == r.room {
                r.room = if r.room == 0 { ROOM } else { 2 * r.room };
                r.start = libc::realloc(r.start.cast(), r.room).cast();
                if r.start.is_null() {
                    fail("out of memory")
                }
            }
            let count = disk::read(r.file, r.start.add(r.until).cast(), r.room - r.until);
            if count < 0 {
                if interrupted() { continue }
                let code = refused();
                return end(reader, code);
            }
            if count == 0 {
                if waiting == 0 { return end(reader, END) }
                if waiting > MOST { return end(reader, 4) }
                if !give(core::slice::from_raw_parts(r.start, waiting)) { return end(reader, 5) }
                end(reader, END);
                return 0;
            }
            r.until += count as usize;
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_line() -> *mut Word {
    unsafe { core::mem::replace(&mut LINE, ptr::null_mut()) }
}

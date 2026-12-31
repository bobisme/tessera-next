//! Files that are read line by line. Such a file is an object like any other: whoever lets go of it last closes it (`memory::extent`). It is closed
//! earlier when nothing more can come from it, at its end and at an error. The output of another program is read here too (process.rs).

use crate::disk;
use crate::files::{MOST, errno, name_of, no_name, open_file};
use crate::names::text_of_name;
use crate::process::{self, Child};
use crate::memory::{FILE, FILE_TABLE, header, take};
use crate::{NO_TEXT, REASON, Word, fail, interrupted, is_text, refused, task, text_of};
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
    /// How many lines were given.
    lines: usize,
    /// Names of files come in here: what is no UTF-8 is written as in such a name (names.rs).
    names: bool,
    /// The program whose output this is.
    child: Option<Child>,
}

const END: Word = -1;
const ROOM: usize = 1 << 16;

/// The line that tes_fs_nextLine found, until tes_fs_line takes it.
static mut LINE: *mut Word = ptr::null_mut();

/// Opens the file at once. If that fails, the first line says so.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_open(path: *const Word) -> *mut Word {
    unsafe {
        let mut reader = NEW;
        let name = name_of(path);
        if !name.is_null() {
            reader.file = open_file(name, libc::O_RDONLY, 0);
            if reader.file < 0 {
                reader.error = errno();
                reader.code = refused();
            }
            libc::free(name.cast());
        } else {
            reader.code = no_name(path, 1);
        }
        object_of(reader)
    }
}

/// As tes_fs_open for a program and its words, which is started at once. `variables`: NAME=value, each name once. `names`: it prints names of files.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_process_open(words: *const Word, input: *const Word, directory: *const Word, variables: *const Word, names: Word) -> *mut Word {
    unsafe {
        let mut reader = NEW;
        match process::start(words, input, directory, variables) {
            Ok((file, child)) => {
                reader.file = file;
                reader.child = Some(child);
                reader.names = names != 0;
            }
            Err(code) => {
                reader.error = REASON;
                reader.code = code;
            }
        }
        object_of(reader)
    }
}

const NEW: Reader = Reader { file: -1, code: 1, error: 0, start: ptr::null_mut(), room: 0, from: 0, until: 0, lines: 0, names: false, child: None };

unsafe fn object_of(new: Reader) -> *mut Word {
    unsafe {
        let reader = libc::malloc(size_of::<Reader>()) as *mut Reader;
        if reader.is_null() {
            fail("out of memory")
        }
        reader.write(new);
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
            if (*reader).child.is_some() { libc::close((*reader).file) } else { disk::close((*reader).file) };
            (*reader).file = -1;
        }
        if let Some(child) = &mut (*reader).child {
            child.stop();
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
        ptr::drop_in_place(reader);
        libc::free(reader.cast());
    }
}

impl Reader {
    /// Room for more behind what waits, which moves to the front.
    unsafe fn grow(&mut self) {
        unsafe {
            if self.from > 0 {
                let waiting = self.until - self.from;
                ptr::copy(self.start.add(self.from), self.start, waiting);
                self.from = 0;
                self.until = waiting;
            }
            if self.until < self.room {
                return;
            }
            self.room = if self.room == 0 { ROOM } else { 2 * self.room };
            self.start = libc::realloc(self.start.cast(), self.room).cast();
            if self.start.is_null() {
                fail("out of memory")
            }
        }
    }

    unsafe fn read(&mut self) -> isize {
        unsafe {
            let (to, most) = (self.start.add(self.until), self.room - self.until);
            match &mut self.child {
                Some(child) => child.read(self.file, to, most),
                None => disk::read(self.file, to.cast(), most),
            }
        }
    }

    /// What a closed file says. An error comes once.
    unsafe fn closed(&mut self) -> Word {
        unsafe {
            let code = core::mem::replace(&mut self.code, END);
            if code > 0 { REASON = self.error }
            code
        }
    }

    /// Behind the last byte: END, or that the program ended badly.
    unsafe fn last(&mut self) -> Word {
        unsafe {
            let ended = self.child.as_mut().map(|child| child.finish());
            // A signal that came while we waited is seen here at the latest, whatever the system said first.
            if ended.is_some() {
                task::look()
            }
            match ended {
                None | Some(0) => END,
                Some(code) => code,
            }
        }
    }
}

/// Whoever hears of a bad end can ask for more.
unsafe fn told(reader: &Reader, code: Word) -> Word {
    unsafe {
        if process::is_bad_end(code) && let Some(child) = &reader.child {
            child.report();
        }
        code
    }
}

/// All that a program prints, at most MOST. 0: tes_fs_line has it. A program that ended badly: tes_fs_line has it too. Else the number of io.error.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_process_all(object: *const Word) -> Word {
    unsafe {
        let reader = *object as *mut Reader;
        let r = &mut *reader;
        if r.file < 0 {
            REASON = r.error;
            return r.code;
        }
        loop {
            if r.until > MOST { return end(reader, 4) }
            r.grow();
            let count = r.read();
            if count < 0 {
                if interrupted() { continue }
                let code = refused();
                return end(reader, code);
            }
            r.until += count as usize;
            if count == 0 { break }
        }
        let last = r.last();
        let all = core::slice::from_raw_parts(r.start, r.until);
        if process::is_bad_end(last) {
            LINE = if r.names { text_of_name(all) } else { process::any_text(all) };
        } else if last == END && !give(all, 0, r.names) {
            return no_text(reader);
        }
        end(reader, last);
        if last == END { 0 } else { told(r, last) }
    }
}

unsafe fn give(part: &[u8], above: usize, names: bool) -> bool {
    unsafe {
        if names {
            LINE = text_of_name(part);
            return true;
        }
        let is_text = is_text(part, above);
        if is_text {
            LINE = text_of(part)
        }
        is_text
    }
}

unsafe fn no_text(reader: *mut Reader) -> Word {
    unsafe {
        end(reader, 5);
        REASON = NO_TEXT;
        5
    }
}

/// 0: tes_fs_line has the next line, without its end. -1: there is none. Else the number of io.error, and nothing comes behind it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_nextLine(object: *const Word) -> Word {
    unsafe {
        let reader = *object as *mut Reader;
        let r = &mut *reader;
        if r.file < 0 {
            let code = r.closed();
            return told(r, code);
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
                    r.lines += 1;
                    return if give(core::slice::from_raw_parts(first, own), r.lines - 1, r.names) { 0 } else { no_text(reader) };
                }
                seen = waiting;
            }
            // One more for the \r of a longest line.
            if waiting > MOST + 1 {
                return end(reader, 4);
            }
            r.grow();
            let count = r.read();
            if count < 0 {
                if interrupted() { continue }
                let code = refused();
                return end(reader, code);
            }
            if count == 0 {
                if waiting > MOST { return end(reader, 4) }
                if waiting > 0 && !give(core::slice::from_raw_parts(r.start, waiting), r.lines, r.names) { return no_text(reader) }
                // While that waits, others can put theirs there.
                let line = LINE;
                let last = r.last();
                LINE = line;
                end(reader, last);
                return if waiting > 0 { 0 } else { r.code = END; told(r, last) };
            }
            r.until += count as usize;
        }
    }
}

/// As tes_fs_nextLine for the next `size` bytes, whatever they are. There are fewer only at the end of the file.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_nextChunk(object: *const Word, size: Word) -> Word {
    unsafe {
        let reader = *object as *mut Reader;
        let r = &mut *reader;
        let size = size as usize;
        if r.file < 0 {
            return r.closed();
        }
        loop {
            let waiting = r.until - r.from;
            if waiting >= size {
                LINE = text_of(core::slice::from_raw_parts(r.start.add(r.from), size));
                r.from += size;
                return 0;
            }
            r.grow();
            let count = r.read();
            if count < 0 {
                if interrupted() { continue }
                let code = refused();
                return end(reader, code);
            }
            if count == 0 {
                if waiting > 0 { LINE = text_of(core::slice::from_raw_parts(r.start, waiting)) }
                end(reader, END);
                return if waiting > 0 { 0 } else { r.code = END; END };
            }
            r.until += count as usize;
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_line() -> *mut Word {
    unsafe { core::mem::replace(&mut LINE, ptr::null_mut()) }
}

//! Files, folders and variables: what a program asks the system for. Each function gives the number of `io.error`, 0 if all went well;
//! what it found waits here until the next one takes it.

use crate::names::{bytes_of, text_of_name};
use crate::{Word, disk, bytes, fail, interrupted, refused, tes_array, text_of, waited, REASON};
use core::ptr;

/// For the system, with a zero at its end; to be freed. Null if no file has such a name (`no_name`): with a zero inside, where the system would stop
/// reading, or a text that names.rs makes of no name.
pub(crate) unsafe fn name_of(path: *const Word) -> *mut libc::c_char {
    unsafe {
        let path = bytes(path);
        let Ok(other) = bytes_of(path) else { return ptr::null_mut() };
        let path = other.as_deref().unwrap_or(path);
        if path.contains(&0) {
            return ptr::null_mut();
        }
        let name = libc::malloc(path.len() + 1) as *mut u8;
        if name.is_null() {
            fail("out of memory")
        }
        ptr::copy_nonoverlapping(path.as_ptr(), name, path.len());
        *name.add(path.len()) = 0;
        name.cast()
    }
}

/// What to say if `name_of` gave nothing. `otherwise`: the number for a zero.
pub(crate) unsafe fn no_name(path: *const Word, otherwise: Word) -> Word {
    unsafe { if bytes_of(bytes(path)).is_err() { 5 } else if otherwise == 7 { refused_as(libc::EINVAL) } else { otherwise } }
}

/// As if the system had refused with this error.
pub(crate) unsafe fn refused_as(error: i32) -> Word {
    unsafe {
        *libc::__errno_location() = error;
        refused()
    }
}

/// Where something is made, "Not a directory" is not the same as NotFound.
pub(crate) unsafe fn refused_to_make(error: i32) -> Word {
    unsafe {
        if error == libc::ENOTDIR {
            REASON = error;
            return 7;
        }
        refused_as(error)
    }
}

pub(crate) unsafe fn errno() -> i32 {
    unsafe { *libc::__errno_location() }
}

/// What stands there, behind any links: None, or whether it is a folder.
unsafe fn is_folder(name: *const libc::c_char) -> Option<bool> {
    unsafe {
        let mut found: libc::stat = core::mem::zeroed();
        if disk::stat(name, &mut found) == 0 { Some(found.st_mode & libc::S_IFMT == libc::S_IFDIR) } else { None }
    }
}

pub(crate) const MOST: usize = 8 << 20;

/// What tes_fs_load read, until tes_fs_loaded takes it.
static mut LOADED: *mut Word = ptr::null_mut();

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_load(path: *const Word) -> Word {
    unsafe {
        let name = name_of(path);
        if name.is_null() {
            return no_name(path, 1);
        }
        let file = open_file(name, libc::O_RDONLY, 0);
        let code = if file < 0 { refused() } else { 0 };
        libc::free(name.cast());
        if code != 0 {
            return code;
        }
        let code = read_file(file);
        disk::close(file);
        code
    }
}

unsafe fn read_file(file: i32) -> Word {
    unsafe {
        let mut size = 1 << 16;
        let mut start = libc::malloc(size) as *mut u8;
        let mut used = 0;
        let code = loop {
            if start.is_null() {
                fail("out of memory")
            }
            let count = disk::read(file, start.add(used).cast(), size - used);
            if count < 0 {
                if interrupted() { continue }
                break refused();
            }
            used += count as usize;
            if used > MOST {
                break 4;
            }
            if count == 0 {
                let all = core::slice::from_raw_parts(start, used);
                if core::str::from_utf8(all).is_err() {
                    break 5;
                }
                LOADED = text_of(all);
                break 0;
            }
            if used == size {
                size *= 2;
                start = libc::realloc(start.cast(), size).cast();
            }
        };
        libc::free(start.cast());
        code
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_loaded() -> *mut Word {
    unsafe { core::mem::replace(&mut LOADED, ptr::null_mut()) }
}

/// What tes_fs_look found: the size, the seconds and nanoseconds of the last change, and the number of the kind.
static mut LOOKED: [Word; 4] = [0; 4];

/// Of a link itself, not of what it leads to.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_look(path: *const Word) -> Word {
    unsafe {
        let name = name_of(path);
        if name.is_null() {
            return no_name(path, 1);
        }
        let mut found: libc::stat = core::mem::zeroed();
        let code = if disk::lstat(name, &mut found) == 0 { 0 } else { refused() };
        libc::free(name.cast());
        if code == 0 {
            let kind = match found.st_mode & libc::S_IFMT {
                libc::S_IFREG => 0,
                libc::S_IFDIR => 1,
                libc::S_IFLNK => 2,
                _ => 3,
            };
            LOOKED = [found.st_size as Word, found.st_mtime as Word, found.st_mtime_nsec as Word, kind];
        }
        code
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_looked(i: Word) -> Word {
    unsafe { LOOKED[i as usize & 3] }
}

/// The names that tes_fs_enter found, until tes_fs_entries takes them.
static mut ENTRIES: *mut Word = ptr::null_mut();

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_enter(path: *const Word) -> Word {
    unsafe {
        let name = name_of(path);
        if name.is_null() {
            return no_name(path, 1);
        }
        let folder = disk::opendir(name);
        let code = if !folder.is_null() {
            0
        } else {
            // A file is there, but it is no folder: that is not NotFound.
            let error = errno();
            if error == libc::ENOTDIR && is_folder(name).is_some() { refused_to_make(error) } else { refused_as(error) }
        };
        libc::free(name.cast());
        if code != 0 {
            return code;
        }
        let code = read_folder(folder);
        disk::closedir(folder);
        code
    }
}

/// The names in a folder without . and .., one behind the other, each with its zero: where they start (to be freed), how long, and how many.
pub(crate) unsafe fn names_in(folder: *mut libc::DIR) -> Result<(*mut u8, usize, Word), Word> {
    unsafe {
        let mut size = 1 << 12;
        let mut start = libc::malloc(size) as *mut u8;
        let (mut used, mut count) = (0, 0);
        let code = loop {
            if start.is_null() {
                fail("out of memory")
            }
            *libc::__errno_location() = 0;
            let name = disk::next_name(folder);
            if name.is_null() {
                if errno() == 0 {
                    return Ok((start, used, count));
                }
                break refused();
            }
            let name = core::ffi::CStr::from_ptr(name);
            if name.to_bytes() == b"." || name.to_bytes() == b".." {
                continue;
            }
            let name = name.to_bytes_with_nul();
            while used + name.len() > size {
                size *= 2;
                start = libc::realloc(start.cast(), size).cast();
                if start.is_null() {
                    fail("out of memory")
                }
            }
            ptr::copy_nonoverlapping(name.as_ptr(), start.add(used), name.len());
            used += name.len();
            count += 1;
        };
        libc::free(start.cast());
        Err(code)
    }
}

unsafe fn read_folder(folder: *mut libc::DIR) -> Word {
    unsafe {
        let (start, _, count) = match names_in(folder) {
            Ok(found) => found,
            Err(code) => return code,
        };
        ENTRIES = tes_array(count, 1);
        let items = *ENTRIES.add(1) as *mut Word;
        let mut from = 0;
        for i in 0..count as usize {
            let name = core::ffi::CStr::from_ptr(start.add(from).cast()).to_bytes();
            *items.add(i) = text_of_name(name) as Word;
            from += name.len() + 1;
        }
        libc::free(start.cast());
        0
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_entries() -> *mut Word {
    unsafe { core::mem::replace(&mut ENTRIES, ptr::null_mut()) }
}

/// A folder and those above it that are missing. Good if it is there already, also if somebody else makes it at the same time.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_makeFolder(path: *const Word) -> Word {
    unsafe {
        let name = name_of(path);
        if name.is_null() {
            return no_name(path, 7);
        }
        // Not that of the text, which is longer if bytes of the name are no UTF-8.
        let length = libc::strlen(name);
        let mut code = if length == 0 { 1 } else { 0 };
        for end in 1..=length {
            let at = name.add(end);
            // a//b and a/ have no other folders than a/b and a.
            if (end < length && *at != b'/' as libc::c_char) || *name.add(end - 1) == b'/' as libc::c_char && end > 1 {
                continue;
            }
            let sign = *at;
            *at = 0;
            if disk::mkdir(name, 0o777) != 0 {
                let error = errno();
                code = match is_folder(name) {
                    Some(true) => 0,
                    Some(false) if end < length => refused_to_make(libc::ENOTDIR),
                    _ => refused_to_make(error),
                };
            }
            *at = sign;
            if code != 0 {
                break;
            }
        }
        libc::free(name.cast());
        code
    }
}

/// Below 0 if the system refused.
pub(crate) unsafe fn open_file(name: *const libc::c_char, how: i32, rights: libc::mode_t) -> i32 {
    unsafe {
        loop {
            let file = disk::open(name, how | libc::O_CLOEXEC, rights as libc::c_uint);
            if file >= 0 || !interrupted() { return file }
        }
    }
}

pub(crate) unsafe fn write_text(file: i32, mut part: &[u8]) -> Word {
    unsafe {
        while !part.is_empty() {
            let written = disk::write(file, part.as_ptr().cast(), part.len());
            if written < 0 {
                if interrupted() || waited(file) { continue }
                return refused();
            }
            part = &part[written as usize..];
        }
        0
    }
}

/// `code`: how it went so far. Some systems say only here that the disk is full.
pub(crate) unsafe fn close_file(file: i32, code: Word) -> Word {
    unsafe { if disk::close(file) != 0 && code == 0 && !interrupted() { refused() } else { code } }
}

/// Writes all of it and closes the file.
pub(crate) unsafe fn write_all(file: i32, text: &[u8]) -> Word {
    unsafe { close_file(file, write_text(file, text)) }
}

/// The text behind what the file has; a new file if there is none.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_addText(path: *const Word, text: *const Word) -> Word {
    unsafe {
        let name = name_of(path);
        if name.is_null() {
            return no_name(path, 7);
        }
        let file = open_file(name, libc::O_WRONLY | libc::O_APPEND | libc::O_CREAT, 0o666);
        let code = if file < 0 { refused() } else { write_all(file, bytes(text)) };
        libc::free(name.cast());
        code
    }
}

/// The value of a variable, or nothing. An array, since that is an Option without a case that the runtime would have to know.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_env_values(variable: *const Word) -> *mut Word {
    unsafe {
        // No variable has such a name, but the system would find A=B in A=B=C.
        let name = if bytes(variable).contains(&b'=') { ptr::null_mut() } else { name_of(variable) };
        let value = if name.is_null() { ptr::null_mut() } else { libc::getenv(name) };
        if !name.is_null() {
            crate::process::has_read(core::ffi::CStr::from_ptr(name).to_bytes());
        }
        libc::free(name.cast());
        if value.is_null() {
            return tes_array(0, 1);
        }
        let array = tes_array(1, 1);
        *(*array.add(1) as *mut Word) = text_of_name(core::ffi::CStr::from_ptr(value).to_bytes()) as Word;
        array
    }
}

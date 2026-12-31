//! What replaces, renames and removes files. The numbers are those of files.rs. src/outside.ml does the same for the evaluator.

use crate::files::{MOST, errno, name_of, names_in, no_name, close_file, open_file, refused_as, refused_to_make, write_all, write_text};
use crate::{Word, disk, bytes, fail, refused};
use core::ptr;

/// The name of the file that `name` leads to through links, or of the one that would be made there. Takes over `name` and gives one to be freed;
/// null if the system refused.
unsafe fn behind_links(mut name: *mut libc::c_char) -> *mut libc::c_char {
    unsafe {
        let mut links = 0;
        loop {
            let mut to = [0u8; libc::PATH_MAX as usize];
            let length = disk::readlink(name, to.as_mut_ptr().cast(), to.len());
            // No link, or nothing there yet.
            if length < 0 && (errno() == libc::EINVAL || errno() == libc::ENOENT) {
                return name;
            }
            links += 1;
            if length < 0 || links > 40 {
                let error = if length < 0 { errno() } else { libc::ELOOP };
                libc::free(name.cast());
                *libc::__errno_location() = error;
                return ptr::null_mut();
            }
            let length = length as usize;
            let folder = if to[0] == b'/' { 0 } else { folder_of(name) };
            let next = libc::malloc(folder + length + 1) as *mut u8;
            if next.is_null() {
                fail("out of memory")
            }
            ptr::copy_nonoverlapping(name.cast(), next, folder);
            ptr::copy_nonoverlapping(to.as_ptr(), next.add(folder), length);
            *next.add(folder + length) = 0;
            libc::free(name.cast());
            name = next.cast();
        }
    }
}

/// How much of the name is its folder, with the / at the end.
unsafe fn folder_of(name: *const libc::c_char) -> usize {
    unsafe { core::ffi::CStr::from_ptr(name).to_bytes().iter().rposition(|c| *c == b'/').map_or(0, |i| i + 1) }
}

/// The whole file. The old one stays as it was until the new one is complete, which then takes its name. Where the system can do that, the new one has no name
/// before, so a program that is killed meanwhile leaves nothing. Else it leaves `.tessera-` with two numbers beside the old file, and nobody removes that: the
/// numbers do not say whose it is, nor whether they still run.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_replaceText(path: *const Word, text: *const Word) -> Word {
    unsafe {
        let text = bytes(text);
        if text.len() > MOST {
            return 4;
        }
        let mut name = name_of(path);
        if name.is_null() {
            return no_name(path, 7);
        }
        let mut old: libc::stat = core::mem::zeroed();
        let there = disk::stat(name, &mut old) == 0;
        let kind = old.st_mode & libc::S_IFMT;
        let code = if !there && errno() != libc::ENOENT {
            refused()
        } else if there && kind == libc::S_IFDIR {
            refused_as(libc::EISDIR)
        } else if there && is_own_output(&old) {
            // As /dev/stdout is, if the output goes to a file: all that is printed later would go to the old file, which has no name any more.
            refused_as(libc::EBUSY)
        } else if there && kind != libc::S_IFREG {
            // A pipe or a device has nothing that could be replaced.
            let file = open_file(name, libc::O_WRONLY, 0);
            if file < 0 { refused() } else { write_all(file, text) }
        } else {
            name = behind_links(name);
            if name.is_null() { refused() } else { replace(name, if there { Some(&old) } else { None }, text) }
        };
        libc::free(name.cast());
        code
    }
}

/// Is it a file to which the program prints?
unsafe fn is_own_output(old: &libc::stat) -> bool {
    unsafe {
        [1, 2].iter().any(|file| {
            let mut own: libc::stat = core::mem::zeroed();
            old.st_mode & libc::S_IFMT == libc::S_IFREG && disk::fstat(*file, &mut own) == 0 && (own.st_dev, own.st_ino) == (old.st_dev, old.st_ino)
        })
    }
}

static mut NUMBER: u32 = 0;

/// Another name in this folder, whose own name `beside` begins with.
unsafe fn another_name(beside: *mut libc::c_char, folder: usize) {
    unsafe {
        NUMBER = NUMBER.wrapping_add(1);
        libc::snprintf(beside.add(folder), 64, c".tessera-%d-%u".as_ptr(), libc::getpid(), NUMBER);
    }
}

/// No code that a program gets.
const NOT_POSSIBLE: Word = -1;

/// Here there is a file with a name for one moment only, and only if it replaces another one: the system has no single step for that.
/// NOT_POSSIBLE: the disk has no files without a name (NFS), or there is no /proc. Then nothing has changed.
unsafe fn replace_unnamed(name: *const libc::c_char, beside: *mut libc::c_char, folder: usize, rights: libc::c_uint, old: Option<&libc::stat>, text: &[u8]) -> Word {
    unsafe {
        *beside.add(folder) = 0;
        let file = disk::unnamed(if folder == 0 { c".".as_ptr() } else { beside }, rights);
        if file < 0 {
            return NOT_POSSIBLE;
        }
        let mut code = fill(file, name, old, text);
        if code == 0 && !disk::is_whole(file) {
            code = refused();
        }
        if code != 0 {
            return close_file(file, code);
        }
        if old.is_none() {
            if disk::give_first_name(file, name) == 0 {
                return close_file(file, 0);
            }
            if errno() != libc::EEXIST {
                close_file(file, 0);
                return NOT_POSSIBLE;
            }
            // Somebody has made one meanwhile. It is replaced, as one that was there before.
        }
        loop {
            another_name(beside, folder);
            if disk::give_first_name(file, beside) == 0 {
                break;
            }
            if errno() != libc::EEXIST {
                close_file(file, 0);
                return NOT_POSSIBLE;
            }
        }
        take_place(beside, name, close_file(file, 0))
    }
}

/// The text, and the rights of the old file at `name`.
unsafe fn fill(file: i32, name: *const libc::c_char, old: Option<&libc::stat>, text: &[u8]) -> Word {
    unsafe {
        let mut code = write_text(file, text);
        // Behind the text, since writing takes some rights away.
        if code == 0 && old.is_some_and(|old| !same_rights(file, name, old)) {
            code = refused();
        }
        code
    }
}

/// `code`: 0 if the file `beside` is complete. If not, or if it cannot have that name, it goes.
unsafe fn take_place(beside: *const libc::c_char, name: *const libc::c_char, mut code: Word) -> Word {
    unsafe {
        if code == 0 && disk::rename(beside, name) != 0 {
            code = refused();
        }
        if code != 0 {
            disk::unlink(beside);
        }
        code
    }
}

unsafe fn replace(name: *const libc::c_char, old: Option<&libc::stat>, text: &[u8]) -> Word {
    unsafe {
        // Who may not write to the file may not replace it, though the system only asks for the rights of the folder.
        if old.is_some() {
            let file = open_file(name, libc::O_WRONLY, 0);
            if file < 0 {
                return refused();
            }
            disk::close(file);
        }
        let folder = folder_of(name);
        let beside = libc::malloc(folder + 64) as *mut libc::c_char;
        if beside.is_null() {
            fail("out of memory")
        }
        ptr::copy_nonoverlapping(name, beside, folder);
        // Nobody else sees the text before the file has the rights of the old one.
        let rights = if old.is_some() { 0o600 } else { 0o666 };
        let code = replace_unnamed(name, beside, folder, rights, old, text);
        if code != NOT_POSSIBLE {
            libc::free(beside.cast());
            return code;
        }
        let file = loop {
            another_name(beside, folder);
            let file = open_file(beside, libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL, rights);
            if file >= 0 || errno() != libc::EEXIST {
                break file;
            }
        };
        if file < 0 {
            let code = refused();
            libc::free(beside.cast());
            return code;
        }
        let code = fill(file, name, old, text);
        let code = take_place(beside, name, close_file(file, code));
        libc::free(beside.cast());
        code
    }
}

/// Gives the new file the access list of the old one, or none if that has none: it could have got one from its folder.
unsafe fn same_list(file: i32, name: *const libc::c_char) -> bool {
    unsafe {
        let list = c"system.posix_acl_access".as_ptr();
        let mut found = [0u8; 8192];
        let length = disk::getxattr(name, list, found.as_mut_ptr().cast(), found.len());
        let none = || errno() == libc::ENODATA || errno() == libc::ENOTSUP;
        if length >= 0 { disk::fsetxattr(file, list, found.as_ptr().cast(), length as usize) == 0 } else { none() && (disk::fremovexattr(file, list) == 0 || none()) }
    }
}

/// Gives the new file the owner, the group and the rights of the old one. If the system does not allow that, nothing is replaced: others could
/// read what they could not read before, or lose their own file.
unsafe fn same_rights(file: i32, name: *const libc::c_char, old: &libc::stat) -> bool {
    unsafe {
        let mut new: libc::stat = core::mem::zeroed();
        if disk::fstat(file, &mut new) != 0 {
            return false;
        }
        let owned = new.st_uid == old.st_uid && new.st_gid == old.st_gid;
        if !owned && disk::fchown(file, old.st_uid, old.st_gid) != 0 {
            return false;
        }
        same_list(file, name) && disk::fstat(file, &mut new) == 0 && (new.st_mode == old.st_mode || disk::fchmod(file, old.st_mode & 0o7777) == 0)
    }
}

/// Another name, maybe in another folder. A file that has the new name is replaced.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_move(old: *const Word, new: *const Word) -> Word {
    unsafe {
        let before = name_of(old);
        if before.is_null() {
            return no_name(old, 1);
        }
        let after = name_of(new);
        let code = if after.is_null() {
            no_name(new, 7)
        } else if disk::rename(before, after) == 0 {
            0
        } else {
            refused_there(before, errno())
        };
        libc::free(before.cast());
        libc::free(after.cast());
        code
    }
}

/// The system refused to change what has this name: NotFound only if nothing is there.
unsafe fn refused_there(name: *const libc::c_char, error: i32) -> Word {
    unsafe {
        let mut found: libc::stat = core::mem::zeroed();
        if disk::lstat(name, &mut found) == 0 { refused_to_make(error) } else { refused() }
    }
}

/// One file, link or empty folder.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_removeOne(path: *const Word) -> Word {
    unsafe {
        let name = name_of(path);
        if name.is_null() {
            return no_name(path, 1);
        }
        let mut found: libc::stat = core::mem::zeroed();
        let code = if disk::lstat(name, &mut found) != 0 {
            refused()
        } else if (if found.st_mode & libc::S_IFMT == libc::S_IFDIR { disk::rmdir(name) } else { disk::unlink(name) }) == 0 {
            0
        } else {
            refused_to_make(errno())
        };
        libc::free(name.cast());
        code
    }
}

/// Opens a folder, but not through a link, and nothing else.
const FOLDER: i32 = libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC;

/// A folder with all that is in it. Stops at the first thing that the system does not let go; what went before is gone.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_fs_removeTree(path: *const Word) -> Word {
    unsafe {
        let name = name_of(path);
        if name.is_null() {
            return no_name(path, 1);
        }
        // With a / behind it the system would follow a link.
        // Not that of the text: see tes_fs_makeFolder.
        let mut length = libc::strlen(name);
        while length > 1 && *name.add(length - 1) == b'/' as libc::c_char {
            length -= 1;
        }
        *name.add(length) = 0;
        // The system refuses to remove these themselves, but only when all in them is gone.
        let last = core::ffi::CStr::from_ptr(name.add(folder_of(name))).to_bytes();
        let code = if length > 0 && (last.is_empty() || last == b"." || last == b"..") {
            refused_as(libc::EINVAL)
        } else if !is_folder_itself(name) {
            refused_there(name, libc::ENOTDIR)
        } else if disk::rmdir(name) == 0 {
            0
        } else if !is_full() {
            refused_there(name, errno())
        } else {
            let folder = disk::open(name, FOLDER, 0);
            if folder < 0 {
                refused_there(name, errno())
            } else {
                let code = make_empty(folder);
                if code == 0 && disk::rmdir(name) != 0 { refused() } else { code }
            }
        };
        libc::free(name.cast());
        code
    }
}

/// Not a link to one. False also if nothing can be found out.
unsafe fn is_folder_itself(name: *const libc::c_char) -> bool {
    unsafe {
        let mut found: libc::stat = core::mem::zeroed();
        disk::lstat(name, &mut found) == 0 && found.st_mode & libc::S_IFMT == libc::S_IFDIR
    }
}

/// The system did not remove the folder because something is in it. An empty one goes at once, also one into which nobody may look.
unsafe fn is_full() -> bool {
    unsafe { errno() == libc::ENOTEMPTY || errno() == libc::EEXIST }
}

/// A folder on the way down: the names in it, one behind the other, the one at which we are, and which folder it is.
struct Level {
    above: *mut Level,
    names: *mut u8,
    used: usize,
    at: usize,
    place: (libc::dev_t, libc::ino_t),
}

unsafe fn place_of(folder: i32) -> (libc::dev_t, libc::ino_t) {
    unsafe {
        let mut found: libc::stat = core::mem::zeroed();
        disk::fstat(folder, &mut found);
        (found.st_dev, found.st_ino)
    }
}

unsafe fn level(folder: i32, above: *mut Level) -> Result<*mut Level, Word> {
    unsafe {
        let copy = disk::open_again(folder);
        let entries = if copy < 0 { ptr::null_mut() } else { disk::fdopendir(copy) };
        if entries.is_null() {
            let code = refused();
            if copy >= 0 {
                disk::close(copy);
            }
            return Err(code);
        }
        let found = names_in(entries);
        disk::closedir(entries);
        let (names, used, _) = found?;
        let level = libc::malloc(size_of::<Level>()) as *mut Level;
        if level.is_null() {
            fail("out of memory")
        }
        level.write(Level { above, names, used, at: 0, place: place_of(folder) });
        Ok(level)
    }
}

unsafe fn up(level: *mut Level) -> *mut Level {
    unsafe {
        let above = (*level).above;
        libc::free((*level).names.cast());
        libc::free(level.cast());
        above
    }
}

/// Only one folder is open at a time, and nothing calls itself, so folders can be as deep as the disk allows. Each name is looked up in the open
/// folder, so nobody can put a link in the way meanwhile. Takes over `folder`.
unsafe fn make_empty(mut folder: i32) -> Word {
    unsafe {
        let mut here: *mut Level = ptr::null_mut();
        let code = 'all: loop {
            here = match level(folder, here) {
                Ok(level) => level,
                Err(code) => break code,
            };
            loop {
                let mut below = -1;
                while (*here).at < (*here).used {
                    let name = (*here).names.add((*here).at) as *const libc::c_char;
                    let gone = disk::unlinkat(folder, name, 0) == 0 || errno() == libc::EISDIR && disk::unlinkat(folder, name, libc::AT_REMOVEDIR) == 0;
                    if !gone && errno() != libc::ENOENT {
                        if !is_full() {
                            break 'all refused();
                        }
                        below = disk::openat(folder, name, FOLDER);
                        if below < 0 {
                            break 'all refused();
                        }
                        break;
                    }
                    (*here).at += libc::strlen(name) + 1;
                }
                if below >= 0 {
                    disk::close(folder);
                    folder = below;
                    break;
                }
                here = up(here);
                if here.is_null() {
                    break 'all 0;
                }
                let above = disk::openat(folder, c"..".as_ptr(), FOLDER);
                if above < 0 {
                    break 'all refused();
                }
                disk::close(folder);
                folder = above;
                // Somebody moved the folder in which we were.
                if place_of(folder) != (*here).place {
                    break 'all refused_as(libc::ESTALE);
                }
                let name = (*here).names.add((*here).at) as *const libc::c_char;
                if disk::unlinkat(folder, name, libc::AT_REMOVEDIR) != 0 && errno() != libc::ENOENT {
                    break 'all refused();
                }
                (*here).at += libc::strlen(name) + 1;
            }
        };
        while !here.is_null() {
            here = up(here);
        }
        disk::close(folder);
        code
    }
}

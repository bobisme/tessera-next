//! What files.rs and changes.rs ask for goes through here, and through nothing else: a test of the suite looks for that. In a program it goes to
//! the system. In tests it goes to a disk in memory, which is empty when a test or a round of a property begins, and never to the system.
//! The functions have the names, the parameters and the errors of the system's. src/disk.ml is the same for the evaluator.
//!
//! The disk in memory has no links, no owners and no rights, and it is never full. `/` is the folder in which the test runs. Each change takes a
//! second, from 1970 on.

use crate::{TESTS, fail};
use core::ffi::{CStr, c_char, c_void};
use core::ptr;

/// The program has tests, and tes_tests was the first that it called.
fn in_memory() -> bool {
    unsafe { !TESTS.is_null() }
}

struct Node {
    /// Null: it is the first folder, or it has no name any more.
    parent: *mut Node,
    /// Those in the same folder, the newest first.
    next: *mut Node,
    before: *mut Node,
    first: *mut Node,
    /// The next one at the same place of TABLE.
    chain: *mut Node,
    name: *mut u8,
    length: usize,
    folder: bool,
    text: *mut u8,
    used: usize,
    room: usize,
    changed: i64,
    number: u64,
    opened: usize,
}

struct Open {
    node: *mut Node,
    at: usize,
    append: bool,
    /// Of a folder the entry that is read next.
    entry: *mut Node,
}

static mut FIRST: *mut Node = ptr::null_mut();
/// All nodes with a name, by the number of their folder and their name.
static mut TABLE: *mut *mut Node = ptr::null_mut();
static mut ROOM: usize = 0;
const SMALL: usize = 64;
static mut COUNT: usize = 0;
static mut NUMBER: u64 = 0;
static mut NOW: i64 = 0;

/// No number of a file that the system has opened.
const FILES: i32 = 1 << 20;
/// The open ones, and places without a node.
static mut OPEN: *mut Open = ptr::null_mut();
static mut OPEN_ROOM: usize = 0;

fn no(error: i32) -> i32 {
    unsafe { *libc::__errno_location() = error };
    -1
}

unsafe fn room_for<T>(count: usize) -> *mut T {
    unsafe {
        let start = libc::calloc(count, size_of::<T>()) as *mut T;
        if start.is_null() {
            fail("out of memory")
        }
        start
    }
}

unsafe fn new_node(folder: bool) -> *mut Node {
    unsafe {
        let node = room_for::<Node>(1);
        NUMBER += 1;
        (*node).number = NUMBER;
        (*node).folder = folder;
        (*node).changed = NOW;
        node
    }
}

unsafe fn free(node: *mut Node) {
    unsafe {
        libc::free((*node).name.cast());
        libc::free((*node).text.cast());
        libc::free(node.cast());
    }
}

/// An empty disk. Before the first test there is none yet.
pub(crate) unsafe fn empty() {
    unsafe {
        // A test that stops leaves the files of its streams open.
        for i in 0..OPEN_ROOM {
            if !(*OPEN.add(i)).node.is_null() {
                close(FILES + i as i32);
            }
        }
        for i in 0..ROOM {
            let mut node = *TABLE.add(i);
            while !node.is_null() {
                let next = (*node).chain;
                free(node);
                node = next;
            }
            *TABLE.add(i) = ptr::null_mut();
        }
        // Else each later test would go through a table that one of them has made large.
        if ROOM > SMALL {
            libc::free(TABLE.cast());
            TABLE = ptr::null_mut();
            ROOM = 0;
        }
        COUNT = 0;
        NUMBER = 0;
        NOW = 0;
        if !FIRST.is_null() {
            free(FIRST);
        }
        FIRST = new_node(true);
    }
}

unsafe fn place(folder: *mut Node, name: &[u8]) -> usize {
    unsafe {
        let mut hash = (*folder).number ^ 0xcbf2_9ce4_8422_2325;
        for c in name {
            hash = (hash ^ *c as u64).wrapping_mul(0x100_0000_01b3);
        }
        (hash ^ hash >> 32) as usize & (ROOM - 1)
    }
}

unsafe fn name_of(node: *mut Node) -> &'static [u8] {
    unsafe { core::slice::from_raw_parts((*node).name, (*node).length) }
}

unsafe fn child(folder: *mut Node, name: &[u8]) -> *mut Node {
    unsafe {
        if ROOM == 0 {
            return ptr::null_mut();
        }
        let mut node = *TABLE.add(place(folder, name));
        while !node.is_null() && ((*node).parent != folder || name_of(node) != name) {
            node = (*node).chain;
        }
        node
    }
}

unsafe fn into_table(node: *mut Node) {
    unsafe {
        let at = TABLE.add(place((*node).parent, name_of(node)));
        (*node).chain = *at;
        *at = node;
    }
}

unsafe fn changed(node: *mut Node) {
    unsafe {
        NOW += 1;
        (*node).changed = NOW;
    }
}

/// Gives the node a name in this folder, which has nothing of that name.
unsafe fn put(folder: *mut Node, name: &[u8], node: *mut Node) {
    unsafe {
        if COUNT == ROOM {
            let (old, room) = (TABLE, ROOM);
            ROOM = if room == 0 { SMALL } else { 2 * room };
            TABLE = room_for::<*mut Node>(ROOM);
            for i in 0..room {
                let mut node = *old.add(i);
                while !node.is_null() {
                    let next = (*node).chain;
                    into_table(node);
                    node = next;
                }
            }
            libc::free(old.cast());
        }
        COUNT += 1;
        (*node).name = room_for::<u8>(name.len() + 1);
        ptr::copy_nonoverlapping(name.as_ptr(), (*node).name, name.len());
        (*node).length = name.len();
        (*node).parent = folder;
        (*node).before = ptr::null_mut();
        (*node).next = (*folder).first;
        if !(*folder).first.is_null() {
            (*(*folder).first).before = node;
        }
        (*folder).first = node;
        into_table(node);
        changed(folder);
    }
}

/// Takes the name away. The node is freed when nobody has it open.
unsafe fn take(node: *mut Node, keep: bool) {
    unsafe {
        let folder = (*node).parent;
        let mut at = TABLE.add(place(folder, name_of(node)));
        while *at != node {
            at = &raw mut (**at).chain;
        }
        *at = (*node).chain;
        if (*node).before.is_null() { (*folder).first = (*node).next } else { (*(*node).before).next = (*node).next }
        if !(*node).next.is_null() {
            (*(*node).next).before = (*node).before;
        }
        COUNT -= 1;
        libc::free((*node).name.cast());
        (*node).name = ptr::null_mut();
        (*node).length = 0;
        (*node).parent = ptr::null_mut();
        changed(folder);
        if !keep && (*node).opened == 0 {
            free(node);
        }
    }
}

// ---- paths

#[derive(PartialEq)]
enum Last {
    Name,
    Dot,
    /// ..
    Above,
    /// Only /
    First,
}

/// Where a path leads: the folder and the last word in it. `slash`: one stands behind that.
struct Place {
    folder: *mut Node,
    name: &'static [u8],
    last: Last,
    slash: bool,
}

/// Goes through all words but the last one.
unsafe fn way(start: *mut Node, path: *const c_char) -> Result<Place, i32> {
    unsafe {
        let path: &'static [u8] = CStr::from_ptr(path).to_bytes();
        if path.is_empty() {
            return Err(libc::ENOENT);
        }
        if path.len() >= libc::PATH_MAX as usize {
            return Err(libc::ENAMETOOLONG);
        }
        let mut folder = if path[0] == b'/' { FIRST } else { start };
        let mut found = Place { folder, name: b"", last: Last::First, slash: true };
        let mut from = 0;
        loop {
            while from < path.len() && path[from] == b'/' {
                from += 1;
            }
            if from == path.len() {
                return Ok(found);
            }
            if found.last != Last::First {
                folder = node_at(&found)?;
                if folder.is_null() {
                    return Err(libc::ENOENT);
                }
            }
            if !(*folder).folder {
                return Err(libc::ENOTDIR);
            }
            let mut until = from;
            while until < path.len() && path[until] != b'/' {
                until += 1;
            }
            let name = &path[from..until];
            let last = if name == b"." { Last::Dot } else if name == b".." { Last::Above } else { Last::Name };
            found = Place { folder, name, last, slash: until < path.len() };
            from = until;
        }
    }
}

/// What has the last word as its name. Null: nothing.
unsafe fn node_at(place: &Place) -> Result<*mut Node, i32> {
    unsafe {
        match place.last {
            Last::Name if place.name.len() > 255 => Err(libc::ENAMETOOLONG),
            Last::Name => Ok(child(place.folder, place.name)),
            Last::Above if !(*place.folder).parent.is_null() => Ok((*place.folder).parent),
            _ => Ok(place.folder),
        }
    }
}

/// What is there. An error if nothing is, or a file where a / behind the name says that it is a folder.
unsafe fn found(start: *mut Node, path: *const c_char) -> Result<*mut Node, i32> {
    unsafe {
        let place = way(start, path)?;
        let node = node_at(&place)?;
        if node.is_null() {
            Err(libc::ENOENT)
        } else if place.slash && !(*node).folder {
            Err(libc::ENOTDIR)
        } else {
            Ok(node)
        }
    }
}

fn number(result: Result<(), i32>) -> i32 {
    match result {
        Ok(()) => 0,
        Err(error) => no(error),
    }
}

// ---- open files

unsafe fn opened(file: i32) -> Option<&'static mut Open> {
    unsafe {
        let i = file.wrapping_sub(FILES) as usize;
        let open = if i < OPEN_ROOM { &mut *OPEN.add(i) } else { return None };
        if open.node.is_null() { None } else { Some(open) }
    }
}

unsafe fn open_node(node: *mut Node, append: bool) -> i32 {
    unsafe {
        let mut i = 0;
        while i < OPEN_ROOM && !(*OPEN.add(i)).node.is_null() {
            i += 1;
        }
        if i == OPEN_ROOM {
            let (old, room) = (OPEN, OPEN_ROOM);
            OPEN_ROOM = if room == 0 { 16 } else { 2 * room };
            OPEN = room_for::<Open>(OPEN_ROOM);
            if room > 0 {
                ptr::copy_nonoverlapping(old, OPEN, room);
            }
            libc::free(old.cast());
        }
        *OPEN.add(i) = Open { node, at: 0, append, entry: (*node).first };
        (*node).opened += 1;
        FILES + i as i32
    }
}

unsafe fn open_from(start: *mut Node, path: *const c_char, how: i32) -> Result<i32, i32> {
    unsafe {
        let writes = how & libc::O_ACCMODE != libc::O_RDONLY;
        let node = if how & libc::O_CREAT != 0 {
            let place = way(start, path)?;
            if place.last != Last::Name || place.slash {
                return Err(libc::EISDIR);
            }
            let node = node_at(&place)?;
            if node.is_null() {
                let node = new_node(false);
                put(place.folder, place.name, node);
                (*node).changed = NOW;
                node
            } else if how & libc::O_EXCL != 0 {
                return Err(libc::EEXIST);
            } else {
                node
            }
        } else {
            found(start, path)?
        };
        if (*node).folder && writes {
            return Err(libc::EISDIR);
        }
        if !(*node).folder && how & libc::O_DIRECTORY != 0 {
            return Err(libc::ENOTDIR);
        }
        Ok(open_node(node, how & libc::O_APPEND != 0))
    }
}

pub(crate) unsafe fn open(path: *const c_char, how: i32, rights: libc::c_uint) -> i32 {
    unsafe { if in_memory() { open_from(FIRST, path, how).unwrap_or_else(no) } else { libc::open(path, how, rights) } }
}

pub(crate) unsafe fn openat(folder: i32, path: *const c_char, how: i32) -> i32 {
    unsafe {
        if !in_memory() {
            return libc::openat(folder, path, how);
        }
        match opened(folder) {
            Some(open) => open_from(open.node, path, how).unwrap_or_else(no),
            None => no(libc::EBADF),
        }
    }
}

pub(crate) unsafe fn close(file: i32) -> i32 {
    unsafe {
        if !in_memory() {
            return libc::close(file);
        }
        let Some(open) = opened(file) else { return no(libc::EBADF) };
        let node = open.node;
        open.node = ptr::null_mut();
        (*node).opened -= 1;
        if (*node).opened == 0 && (*node).parent.is_null() && node != FIRST {
            free(node);
        }
        0
    }
}

/// The same file or folder once more, with a number of its own.
pub(crate) unsafe fn open_again(file: i32) -> i32 {
    unsafe {
        if !in_memory() {
            return libc::fcntl(file, libc::F_DUPFD_CLOEXEC, 0);
        }
        match opened(file) {
            Some(open) => open_node(open.node, open.append),
            None => no(libc::EBADF),
        }
    }
}

pub(crate) unsafe fn read(file: i32, to: *mut c_void, most: usize) -> isize {
    unsafe {
        if !in_memory() {
            return libc::read(file, to, most);
        }
        match opened(file) {
            None => no(libc::EBADF) as isize,
            Some(open) if (*open.node).folder => no(libc::EISDIR) as isize,
            Some(open) => {
                let count = most.min((*open.node).used - open.at);
                if count > 0 {
                    ptr::copy_nonoverlapping((*open.node).text.add(open.at), to.cast(), count);
                }
                open.at += count;
                count as isize
            }
        }
    }
}

pub(crate) unsafe fn write(file: i32, from: *const c_void, count: usize) -> isize {
    unsafe {
        if !in_memory() {
            return libc::write(file, from, count);
        }
        let Some(open) = opened(file) else { return no(libc::EBADF) as isize };
        let node = &mut *open.node;
        if open.append {
            open.at = node.used;
        }
        let until = open.at + count;
        if until > node.room {
            node.room = until.max(2 * node.room);
            node.text = libc::realloc(node.text.cast(), node.room).cast();
            if node.text.is_null() {
                fail("out of memory")
            }
        }
        if count > 0 {
            ptr::copy_nonoverlapping(from.cast(), node.text.add(open.at), count);
            changed(node);
        }
        open.at = until;
        node.used = node.used.max(until);
        count as isize
    }
}

// ---- what is there

unsafe fn describe(node: *mut Node, into: *mut libc::stat) {
    unsafe {
        into.write_bytes(0, 1);
        (*into).st_dev = u64::MAX;
        (*into).st_ino = (*node).number;
        (*into).st_mode = if (*node).folder { libc::S_IFDIR | 0o755 } else { libc::S_IFREG | 0o644 };
        (*into).st_size = (*node).used as i64;
        (*into).st_mtime = (*node).changed;
    }
}

unsafe fn look(path: *const c_char, into: *mut libc::stat) -> i32 {
    unsafe { number(found(FIRST, path).map(|node| describe(node, into))) }
}

pub(crate) unsafe fn stat(path: *const c_char, into: *mut libc::stat) -> i32 {
    unsafe { if in_memory() { look(path, into) } else { libc::stat(path, into) } }
}

pub(crate) unsafe fn lstat(path: *const c_char, into: *mut libc::stat) -> i32 {
    unsafe { if in_memory() { look(path, into) } else { libc::lstat(path, into) } }
}

pub(crate) unsafe fn fstat(file: i32, into: *mut libc::stat) -> i32 {
    unsafe {
        if !in_memory() {
            return libc::fstat(file, into);
        }
        match opened(file) {
            Some(open) => {
                describe(open.node, into);
                0
            }
            None => no(libc::EBADF),
        }
    }
}

pub(crate) unsafe fn readlink(path: *const c_char, to: *mut c_char, room: usize) -> isize {
    unsafe { if in_memory() { no(found(FIRST, path).err().unwrap_or(libc::EINVAL)) as isize } else { libc::readlink(path, to, room) } }
}

/// Of a disk in memory it is the number of the open folder, and no place in memory.
pub(crate) unsafe fn opendir(path: *const c_char) -> *mut libc::DIR {
    unsafe {
        if !in_memory() {
            return libc::opendir(path);
        }
        let folder = open(path, libc::O_RDONLY | libc::O_DIRECTORY, 0);
        if folder < 0 { ptr::null_mut() } else { ptr::without_provenance_mut(folder as usize) }
    }
}

pub(crate) unsafe fn fdopendir(folder: i32) -> *mut libc::DIR {
    unsafe { if in_memory() { ptr::without_provenance_mut(folder as usize) } else { libc::fdopendir(folder) } }
}

/// The next name in it. Null at the end, or if the system refused: then it sets the number of the error.
pub(crate) unsafe fn next_name(folder: *mut libc::DIR) -> *const c_char {
    unsafe {
        if !in_memory() {
            let entry = libc::readdir(folder);
            return if entry.is_null() { ptr::null() } else { (*entry).d_name.as_ptr() };
        }
        match opened(folder.addr() as i32) {
            Some(open) if !open.entry.is_null() => {
                let name = (*open.entry).name;
                open.entry = (*open.entry).next;
                name.cast()
            }
            _ => ptr::null(),
        }
    }
}

pub(crate) unsafe fn closedir(folder: *mut libc::DIR) -> i32 {
    unsafe { if in_memory() { close(folder.addr() as i32) } else { libc::closedir(folder) } }
}

// ---- changes

pub(crate) unsafe fn mkdir(path: *const c_char, rights: libc::mode_t) -> i32 {
    unsafe {
        if !in_memory() {
            return libc::mkdir(path, rights);
        }
        let make = || {
            let place = way(FIRST, path)?;
            if place.last != Last::Name || !node_at(&place)?.is_null() {
                return Err(libc::EEXIST);
            }
            let node = new_node(true);
            put(place.folder, place.name, node);
            (*node).changed = NOW;
            Ok(())
        };
        number(make())
    }
}

unsafe fn remove(start: *mut Node, path: *const c_char, folder: bool) -> Result<(), i32> {
    unsafe {
        let place = way(start, path)?;
        match place.last {
            Last::Name => {}
            _ if !folder => return Err(libc::EISDIR),
            Last::Dot => return Err(libc::EINVAL),
            Last::Above => return Err(libc::ENOTEMPTY),
            Last::First => return Err(libc::EBUSY),
        }
        let node = node_at(&place)?;
        if node.is_null() {
            return Err(libc::ENOENT);
        }
        if (*node).folder != folder {
            return Err(if folder { libc::ENOTDIR } else { libc::EISDIR });
        }
        if !folder && place.slash {
            return Err(libc::ENOTDIR);
        }
        if !(*node).first.is_null() {
            return Err(libc::ENOTEMPTY);
        }
        take(node, false);
        Ok(())
    }
}

pub(crate) unsafe fn rmdir(path: *const c_char) -> i32 {
    unsafe { if in_memory() { number(remove(FIRST, path, true)) } else { libc::rmdir(path) } }
}

pub(crate) unsafe fn unlink(path: *const c_char) -> i32 {
    unsafe { if in_memory() { number(remove(FIRST, path, false)) } else { libc::unlink(path) } }
}

pub(crate) unsafe fn unlinkat(folder: i32, path: *const c_char, how: i32) -> i32 {
    unsafe {
        if !in_memory() {
            return libc::unlinkat(folder, path, how);
        }
        match opened(folder) {
            Some(open) => number(remove(open.node, path, how & libc::AT_REMOVEDIR != 0)),
            None => no(libc::EBADF),
        }
    }
}

unsafe fn is_inside(mut node: *mut Node, folder: *mut Node) -> bool {
    unsafe {
        while !node.is_null() && node != folder {
            node = (*node).parent;
        }
        !node.is_null()
    }
}

unsafe fn give_name(old: *const c_char, new: *const c_char) -> Result<(), i32> {
    unsafe {
        let (from, to) = (way(FIRST, old)?, way(FIRST, new)?);
        if from.last != Last::Name || to.last != Last::Name {
            return Err(libc::EBUSY);
        }
        let node = node_at(&from)?;
        if node.is_null() {
            return Err(libc::ENOENT);
        }
        let there = node_at(&to)?;
        if is_inside(to.folder, node) {
            return Err(libc::EINVAL);
        }
        if !there.is_null() && is_inside(from.folder, there) {
            return Err(libc::ENOTEMPTY);
        }
        if !(*node).folder && (from.slash || to.slash) {
            return Err(libc::ENOTDIR);
        }
        if there == node {
            return Ok(());
        }
        if !there.is_null() {
            if (*node).folder != (*there).folder {
                return Err(if (*node).folder { libc::ENOTDIR } else { libc::EISDIR });
            }
            if !(*there).first.is_null() {
                return Err(libc::ENOTEMPTY);
            }
            take(there, false);
        }
        take(node, true);
        put(to.folder, to.name, node);
        Ok(())
    }
}

pub(crate) unsafe fn rename(old: *const c_char, new: *const c_char) -> i32 {
    unsafe { if in_memory() { number(give_name(old, new)) } else { libc::rename(old, new) } }
}

// ---- a file without a name, which the system frees if the program is killed. In memory nobody could tell, so there is none

pub(crate) unsafe fn unnamed(folder: *const c_char, rights: libc::c_uint) -> i32 {
    unsafe { if in_memory() { no(libc::ENOTSUP) } else { libc::open(folder, libc::O_TMPFILE | libc::O_WRONLY | libc::O_CLOEXEC, rights) } }
}

/// Some systems say only when a file is closed that the disk is full. This asks while the file has no name yet, and it stays open.
pub(crate) unsafe fn is_whole(file: i32) -> bool {
    unsafe {
        let same = libc::fcntl(file, libc::F_DUPFD_CLOEXEC, 0);
        same >= 0 && (libc::close(same) == 0 || *libc::__errno_location() == libc::EINTR)
    }
}

/// Its first name. Never that of a file that is there: EEXIST.
pub(crate) unsafe fn give_first_name(file: i32, path: *const c_char) -> i32 {
    unsafe {
        let mut own = [0 as c_char; 40];
        libc::snprintf(own.as_mut_ptr(), own.len(), c"/proc/self/fd/%d".as_ptr(), file);
        libc::linkat(libc::AT_FDCWD, own.as_ptr(), libc::AT_FDCWD, path, libc::AT_SYMLINK_FOLLOW)
    }
}

// ---- owners and rights, which the disk in memory does not have

pub(crate) unsafe fn fchown(file: i32, user: libc::uid_t, group: libc::gid_t) -> i32 {
    unsafe { if in_memory() { 0 } else { libc::fchown(file, user, group) } }
}

pub(crate) unsafe fn fchmod(file: i32, rights: libc::mode_t) -> i32 {
    unsafe { if in_memory() { 0 } else { libc::fchmod(file, rights) } }
}

pub(crate) unsafe fn getxattr(path: *const c_char, name: *const c_char, to: *mut c_void, room: usize) -> isize {
    unsafe { if in_memory() { no(libc::ENOTSUP) as isize } else { libc::getxattr(path, name, to, room) } }
}

pub(crate) unsafe fn fsetxattr(file: i32, name: *const c_char, from: *const c_void, length: usize) -> i32 {
    unsafe { if in_memory() { no(libc::ENOTSUP) } else { libc::fsetxattr(file, name, from, length, 0) } }
}

pub(crate) unsafe fn fremovexattr(file: i32, name: *const c_char) -> i32 {
    unsafe { if in_memory() { no(libc::ENOTSUP) } else { libc::fremovexattr(file, name) } }
}

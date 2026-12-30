//! Memory for a program that runs for a moment, with one thread: pieces are cut from large blocks, and one that is given back waits in the list of
//! its size for the next that wants it. The blocks go back to the system when the program ends.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;
use std::ptr::null_mut;

/// Pieces have 16, 32, 64, ... bytes. Larger ones than this come from the system.
const LARGEST: usize = 1 << 15;
const BLOCK: usize = 1 << 20;

struct Lists {
    next: *mut u8,
    left: usize,
    free: [*mut u8; 16],
}

pub struct Memory(UnsafeCell<Lists>);

// SAFETY: tessera-object starts no threads.
unsafe impl Sync for Memory {}

impl Memory {
    pub const fn new() -> Memory {
        Memory(UnsafeCell::new(Lists { next: null_mut(), left: 0, free: [null_mut(); 16] }))
    }
}

/// The number of the list, for pieces of 1 << number bytes. None: too large.
fn list_of(layout: &Layout) -> Option<usize> {
    let size = layout.size().max(layout.align()).max(16);
    (size <= LARGEST).then(|| (size - 1).ilog2() as usize + 1)
}

// SAFETY: a piece belongs to nobody else, since it comes from the unused end of a block or from the list of those given back. It begins at a
// multiple of 16, and `list_of` sends what wants more than that to the system.
unsafe impl GlobalAlloc for Memory {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let Some(list) = list_of(&layout).filter(|_| layout.align() <= 16) else { return unsafe { System.alloc(layout) } };
        let lists = unsafe { &mut *self.0.get() };
        let first = lists.free[list];
        if !first.is_null() {
            lists.free[list] = unsafe { *(first as *mut *mut u8) };
            return first;
        }
        let size = 1 << list;
        if lists.left < size {
            let block = unsafe { System.alloc(Layout::from_size_align_unchecked(BLOCK, 16)) };
            if block.is_null() {
                return block;
            }
            (lists.next, lists.left) = (block, BLOCK);
        }
        let piece = lists.next;
        lists.next = unsafe { piece.add(size) };
        lists.left -= size;
        piece
    }

    unsafe fn dealloc(&self, piece: *mut u8, layout: Layout) {
        let Some(list) = list_of(&layout).filter(|_| layout.align() <= 16) else { return unsafe { System.dealloc(piece, layout) } };
        let lists = unsafe { &mut *self.0.get() };
        unsafe { *(piece as *mut *mut u8) = lists.free[list] };
        lists.free[list] = piece;
    }

    unsafe fn realloc(&self, piece: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let wanted = unsafe { Layout::from_size_align_unchecked(size, layout.align()) };
        match (list_of(&layout), list_of(&wanted)) {
            (None, None) => return unsafe { System.realloc(piece, layout, size) },
            (old, new) if old == new && layout.align() <= 16 => return piece,
            _ => (),
        }
        let new = unsafe { self.alloc(wanted) };
        if !new.is_null() {
            unsafe { std::ptr::copy_nonoverlapping(piece, new, layout.size().min(size)) };
            unsafe { self.dealloc(piece, layout) };
        }
        new
    }
}

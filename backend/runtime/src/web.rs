//! What backend/web needs of the runtime, and what stands in its place in a test, which reaches no network. The linker leaves out what nobody calls.

use crate::{Word, task, tasks, tes_array, text_of};

#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_web_text(first: *const u8, count: usize) -> *mut Word {
    unsafe { text_of(core::slice::from_raw_parts(first, count)) }
}

/// Until something can be read or written there, or for so many milliseconds; it can come back earlier. Other tasks go on meanwhile.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_web_wait(file: i32, events: i16, most: i32) {
    unsafe {
        let mut all = [libc::pollfd { fd: file, events, revents: 0 }, tasks::NO_FILE, tasks::NO_FILE];
        if tasks::are_several() {
            tasks::wait_for(&mut all, most);
        } else {
            libc::poll(all.as_mut_ptr(), 1, most);
            task::look();
        }
    }
}

/// `tes_http_ask` in a test: src/clif.ml.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_no_http_ask(_: *const Word, _: Word, _: Word, _: *const Word, _: Word) -> *mut Word {
    unsafe {
        let array = tes_array(2, 1);
        let items = *array.add(1) as *mut Word;
        *items = text_of(b"none") as Word;
        *items.add(1) = text_of(b"a test has no network; std.http.pretend makes a site for it") as Word;
        array
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn tes_no_http_clock() -> Word {
    0
}

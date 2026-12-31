//! One request of `std.http`, and its answer. Only programs that reach it are linked with this: src/build.ml.
//!
//! What an address may look like, which redirects are followed and what a code means stands in lib/prelude.tes, where a test reaches it too. Here is what needs the
//! system: the name, the connection, https, and an answer as the server sends it. Nothing from the server is believed: each part has a limit, and what does not
//! follow the rules is refused and not repaired.
//!
//! It waits in one place, `Line::wait`, and there other tasks go on. Whoever is canceled there never comes back, so nothing may be locked meanwhile.

mod answer;
mod connect;
mod names;

use connect::Line;
use core::ffi::c_int;

type Word = i64;

/// Why there is no answer. The first word is what lib/prelude.tes knows it by.
pub(crate) enum Wrong {
    None(String),
    Late,
    Untrusted(String),
    Bad(String),
    Large,
    Text,
}

// From the runtime: backend/runtime/src/web.rs.
unsafe extern "C" {
    fn tes_web_text(first: *const u8, count: usize) -> *mut Word;
    fn tes_web_wait(file: c_int, events: i16, most: i32);
    fn tes_array(length: Word, references: Word) -> *mut Word;
}

/// Until something can be read or written there, or until this time. Others go on meanwhile.
pub(crate) fn wait(file: c_int, events: i16, until: i64) -> Result<(), Wrong> {
    let left = until - now();
    if left <= 0 {
        return Err(Wrong::Late);
    }
    unsafe { tes_web_wait(file, events, left.min(1 << 30) as i32) };
    Ok(())
}

/// Milliseconds on a clock that nobody sets.
pub(crate) fn now() -> i64 {
    unsafe {
        let mut now: libc::timespec = core::mem::zeroed();
        libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut now);
        now.tv_sec * 1000 + now.tv_nsec / 1_000_000
    }
}

unsafe fn str<'a>(text: *const Word) -> &'a str {
    unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(text.add(1) as *const u8, *text as usize)) }
}

fn ask(server: &str, port: u16, is_secure: bool, path: &str, until: i64) -> Result<answer::Answer, Wrong> {
    // lib/prelude.tes has looked at both. A line more in a request would be another request.
    if !server.bytes().chain(path.bytes()).all(|c| (33..127).contains(&c)) {
        return Err(Wrong::Bad("the address has signs that no request can have".into()));
    }
    let usual = if is_secure { 443 } else { 80 };
    let host = if port == usual { server.to_string() } else { format!("{server}:{port}") };
    let mut line = Line::to(server, port, is_secure, until)?;
    line.send(format!("GET {path} HTTP/1.1\r\nHost: {host}\r\nUser-Agent: tessera\r\nAccept-Encoding: identity\r\nConnection: close\r\n\r\n").as_bytes())?;
    answer::read(&mut line)
}

/// If a program is told to go through another server and does not, that is mostly why nobody answers. The address there can have a password in it, so only the name.
fn proxy(is_secure: bool) -> String {
    let names: &[&str] = if is_secure { &["HTTPS_PROXY", "https_proxy", "ALL_PROXY", "all_proxy"] } else { &["http_proxy", "HTTP_PROXY", "ALL_PROXY", "all_proxy"] };
    match names.iter().find(|name| std::env::var_os(name).is_some_and(|value| !value.is_empty())) {
        Some(name) => format!("; {name} is set, and std.http does not use it yet"),
        None => String::new(),
    }
}

/// What came of it, as texts: "answer", its code, where it leads and the body; or a word for what went wrong, and why. `until`: a time of tes_http_clock.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_http_ask(server: *const Word, port: Word, is_secure: Word, path: *const Word, until: Word) -> *mut Word {
    let found = ask(unsafe { str(server) }, port as u16, is_secure != 0, unsafe { str(path) }, until);
    let parts: Vec<Vec<u8>> = match found {
        Ok(answer) => vec![b"answer".to_vec(), answer.code.to_string().into_bytes(), answer.location, answer.body],
        Err(wrong) => {
            let (word, why) = match wrong {
                Wrong::None(why) => ("none", why + &proxy(is_secure != 0)),
                Wrong::Late => ("late", proxy(is_secure != 0)),
                Wrong::Untrusted(why) => ("untrusted", why),
                Wrong::Bad(why) => ("bad", why),
                Wrong::Large => ("large", String::new()),
                Wrong::Text => ("text", String::new()),
            };
            vec![word.into(), why.into()]
        }
    };
    unsafe {
        let array = tes_array(parts.len() as Word, 1);
        for (i, part) in parts.iter().enumerate() {
            *(*array.add(1) as *mut Word).add(i) = tes_web_text(part.as_ptr(), part.len()) as Word;
        }
        array
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn tes_http_clock() -> Word {
    now()
}

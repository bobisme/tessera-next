//! Names of files as texts. The system takes any bytes, and a text is UTF-8. So each byte of a name that is no UTF-8 becomes one of the 128 private
//! characters U+10FE80 to U+10FEFF, and `bytes_of` turns it back. A name that has one of these characters itself gets one for each of its four bytes:
//! so two names never become the same text. src/file_names.ml is the same for the evaluator.

use crate::{Word, text_of};
use alloc::vec::Vec;

/// The first two bytes of all these characters, and then 0xBA or 0xBB. Hardly any text has them.
const START: [u8; 2] = [0xF4, 0x8F];

fn is_ours(part: &[u8]) -> bool {
    part.len() >= 4 && part[..2] == START && part[2] & 0xFE == 0xBA
}

/// Can be asked for at every name, since it is quick.
fn may_have_ours(part: &[u8]) -> bool {
    part.contains(&START[0]) && part.windows(2).any(|two| two == START)
}

fn put(byte: u8, to: &mut Vec<u8>) {
    to.extend_from_slice(&[START[0], START[1], 0xB8 | byte >> 6, 0x80 | byte & 0x3F]);
}

/// What is UTF-8 already.
fn put_text(mut part: &[u8], to: &mut Vec<u8>) {
    while !part.is_empty() {
        if is_ours(part) {
            part[..4].iter().for_each(|byte| put(*byte, to));
            part = &part[4..];
        } else {
            to.push(part[0]);
            part = &part[1..];
        }
    }
}

/// None: the name is a text as it is.
fn written(name: &[u8]) -> Option<Vec<u8>> {
    if core::str::from_utf8(name).is_ok() && !may_have_ours(name) {
        return None;
    }
    let (mut rest, mut to) = (name, Vec::with_capacity(4 * name.len()));
    while let Err(why) = core::str::from_utf8(rest) {
        let good = why.valid_up_to();
        put_text(&rest[..good], &mut to);
        put(rest[good], &mut to);
        rest = &rest[good + 1..];
    }
    put_text(rest, &mut to);
    Some(to)
}

/// The text for a name that comes from the system.
pub(crate) unsafe fn text_of_name(name: &[u8]) -> *mut Word {
    unsafe {
        match written(name) {
            None => text_of(name),
            Some(text) => text_of(&text),
        }
    }
}

/// The name that a text means, if it is not the text itself. Err: no name has this text, as if somebody had put two such characters side by side that
/// together are a letter.
pub(crate) fn bytes_of(text: &[u8]) -> Result<Option<Vec<u8>>, ()> {
    if !may_have_ours(text) {
        return Ok(None);
    }
    let (mut rest, mut name) = (text, Vec::with_capacity(text.len()));
    while !rest.is_empty() {
        if is_ours(rest) {
            name.push(rest[2] << 6 | rest[3] & 0x3F);
            rest = &rest[4..];
        } else {
            name.push(rest[0]);
            rest = &rest[1..];
        }
    }
    let again = written(&name);
    if again.as_deref().unwrap_or(&name) == text { Ok(Some(name)) } else { Err(()) }
}

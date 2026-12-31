//! An answer of HTTP/1.1, as RFC 9112 has it. One request for each connection, so nothing behind an answer matters.

use crate::Wrong;
use crate::connect::Line;

pub(crate) struct Answer {
    pub(crate) code: u16,
    /// Where a redirect leads, as it stands there. Else empty.
    pub(crate) location: Vec<u8>,
    /// UTF-8.
    pub(crate) body: Vec<u8>,
}

/// All lines in front of the body together, also those of answers that only say that another one comes.
const MOST_HEAD: usize = 64 << 10;
const MOST_BODY: usize = 8 << 20;
/// Of a body that only explains an error.
const MOST_WHY: usize = 8 << 10;

fn bad<T>(line: &Line, why: &str) -> Result<T, Wrong> {
    Err(Wrong::Bad(format!("{}: {why}", line.server())))
}

/// What was read and not used yet.
struct Reader<'a> {
    line: &'a mut Line,
    kept: Vec<u8>,
    at: usize,
    head: usize,
}

impl Reader<'_> {
    /// False: the server has ended the connection.
    fn more(&mut self) -> Result<bool, Wrong> {
        self.kept.drain(..self.at);
        self.at = 0;
        let mut part = [0u8; 16 << 10];
        let count = self.line.receive(&mut part)?;
        self.kept.extend_from_slice(&part[..count]);
        Ok(count > 0)
    }

    /// The next line, without its end.
    fn next_line(&mut self) -> Result<Vec<u8>, Wrong> {
        let mut seen = 0;
        loop {
            let rest = &self.kept[self.at..];
            if let Some(end) = rest[seen..].iter().position(|c| *c == b'\n').map(|i| seen + i) {
                let whole = rest[..end].to_vec();
                self.at += end + 1;
                self.head += end + 1;
                if self.head > MOST_HEAD {
                    return bad(self.line, "the lines in front of the answer have more than 64 KiB");
                }
                return match whole.strip_suffix(b"\r") {
                    Some(line) if !line.contains(&b'\r') && !line.contains(&0) => Ok(line.to_vec()),
                    _ => bad(self.line, "a line in front of the answer does not end as it should"),
                };
            }
            seen = rest.len();
            if self.head + seen > MOST_HEAD {
                return bad(self.line, "the lines in front of the answer have more than 64 KiB");
            }
            if !self.more()? {
                return if self.head + seen == 0 { Err(Wrong::None(format!("{}: the connection was closed without an answer", self.line.server()))) } else { bad(self.line, "the answer breaks off in front of its text") };
            }
        }
    }

    /// `count` bytes behind `body`, or as many as there is room for.
    fn take(&mut self, body: &mut Vec<u8>, mut count: u64, most: usize) -> Result<(), Wrong> {
        while count > 0 && body.len() <= most {
            if self.at == self.kept.len() && !self.more()? {
                return bad(self.line, "the answer is shorter than it says");
            }
            let part = ((self.kept.len() - self.at) as u64).min(count) as usize;
            body.extend_from_slice(&self.kept[self.at..self.at + part]);
            self.at += part;
            count -= part as u64;
        }
        Ok(())
    }
}

fn is_token(name: &[u8]) -> bool {
    !name.is_empty() && name.iter().all(|c| c.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(c))
}

fn trimmed(value: &[u8]) -> &[u8] {
    let is_blank = |c: &u8| *c == b' ' || *c == b'\t';
    let from = value.iter().position(|c| !is_blank(c)).unwrap_or(value.len());
    let to = value.iter().rposition(|c| !is_blank(c)).map_or(from, |i| i + 1);
    &value[from..to]
}

/// Its name and its value.
fn header(line: &[u8]) -> Option<(&[u8], &[u8])> {
    let colon = line.iter().position(|c| *c == b':')?;
    let (name, value) = (&line[..colon], &line[colon + 1..]);
    (is_token(name) && value.iter().all(|c| *c == b'\t' || !c.is_ascii_control())).then(|| (name, trimmed(value)))
}

/// How the body ends.
enum End {
    Length(u64),
    Chunks,
    Connection,
}

pub(crate) fn read(line: &mut Line) -> Result<Answer, Wrong> {
    let mut from = Reader { line, kept: Vec::new(), at: 0, head: 0 };
    loop {
        let first = from.next_line()?;
        // HTTP/1.1 200 and then words, which may be missing.
        let is_first = first.len() >= 12 && (first.starts_with(b"HTTP/1.1") || first.starts_with(b"HTTP/1.0")) && first[8] == b' ' && first[9..12].iter().all(u8::is_ascii_digit) && (first.len() == 12 || first[12] == b' ');
        if !is_first {
            return bad(from.line, "what answers there does not speak HTTP/1.1");
        }
        let code = first[9..12].iter().fold(0, |code, c| 10 * code + (c - b'0') as u16);
        let (mut lengths, mut encodings, mut locations): (Vec<Vec<u8>>, Vec<Vec<u8>>, Vec<Vec<u8>>) = Default::default();
        let mut is_packed = false;
        loop {
            let one = from.next_line()?;
            if one.is_empty() {
                break;
            }
            let Some((name, value)) = header(&one) else {
                return bad(from.line, "a line in front of the answer is no header");
            };
            let value = value.to_vec();
            match name.to_ascii_lowercase().as_slice() {
                b"content-length" => lengths.push(value),
                b"transfer-encoding" => encodings.push(value.to_ascii_lowercase()),
                b"location" => locations.push(value),
                b"content-encoding" => is_packed |= !value.is_empty() && !value.eq_ignore_ascii_case(b"identity"),
                _ => {}
            }
        }
        if code < 100 {
            return bad(from.line, "the answer has a code that there is not");
        }
        if code == 101 {
            return bad(from.line, "the server wants to speak something else than HTTP/1.1");
        }
        // Only says that the answer comes later.
        if code < 200 {
            continue;
        }
        let end = match (encodings.as_slice(), lengths.as_slice()) {
            // HTTP/1.0 has no pieces, so somebody on the way has not understood what he handed on.
            ([_, ..], _) if first[7] == b'0' => return bad(from.line, "the answer comes in pieces, which HTTP/1.0 has not"),
            ([one], []) if one == b"chunked" => End::Chunks,
            // Two answers to one question, and each reader would believe another one.
            ([_, ..], [_, ..]) => return bad(from.line, "the answer says its length in two ways"),
            ([_, ..], []) => return bad(from.line, "the answer is packed in a way that nobody has asked for"),
            ([], []) => End::Connection,
            ([], [first, others @ ..]) => match core::str::from_utf8(first).ok().filter(|text| text.len() <= 18 && !text.is_empty() && text.bytes().all(|c| c.is_ascii_digit())).and_then(|text| text.parse().ok()) {
                Some(length) if others.iter().all(|other| other == first) => End::Length(length),
                _ => return bad(from.line, "the length of the answer is no number"),
            },
        };
        // These two have no text, whatever they say of its length.
        let end = if code == 204 || code == 304 { End::Length(0) } else { end };
        let is_good = (200..300).contains(&code);
        let is_redirect = matches!(code, 301 | 302 | 303 | 307 | 308) && !locations.is_empty();
        if is_redirect {
            // Nobody reads the rest.
            return match locations.as_slice() {
                [one] if one.iter().all(|c| (32..127).contains(c)) => Ok(Answer { code, location: one.clone(), body: Vec::new() }),
                _ => bad(from.line, "the answer leads elsewhere, but not to an address"),
            };
        }
        if is_packed && is_good {
            return bad(from.line, "the answer is packed in a way that nobody has asked for");
        }
        let most = if is_good { MOST_BODY } else { MOST_WHY };
        let mut body = Vec::new();
        let read = read_body(&mut from, end, &mut body, most);
        if is_good {
            read?;
            if body.len() > most {
                return Err(Wrong::Large);
            }
            if core::str::from_utf8(&body).is_err() {
                return Err(Wrong::Text);
            }
        } else {
            // The code is what counts, also if its words break off.
            if body.len() > most {
                body.truncate(most);
                // Not in the middle of a character.
                if let Err(why) = core::str::from_utf8(&body) && why.error_len().is_none() {
                    body.truncate(why.valid_up_to());
                }
            }
            body = if is_packed { Vec::new() } else { String::from_utf8_lossy(&body).into_owned().into_bytes() };
        }
        return Ok(Answer { code, location: Vec::new(), body });
    }
}

/// Stops one byte behind `most`.
fn read_body(from: &mut Reader, end: End, body: &mut Vec<u8>, most: usize) -> Result<(), Wrong> {
    match end {
        End::Length(length) if length > most as u64 && most == MOST_BODY => Err(Wrong::Large),
        End::Length(length) => from.take(body, length, most),
        End::Connection => {
            while body.len() <= most && (from.at < from.kept.len() || from.more()?) {
                let part = (from.kept.len() - from.at) as u64;
                from.take(body, part, most)?;
            }
            Ok(())
        }
        End::Chunks => {
            // Not 0: the answer has begun.
            from.head = 1;
            while body.len() <= most {
                // The lines between the pieces count together as those in front do, but each piece gives some room back: a long answer can come in many.
                let size = from.next_line()?;
                // 1a;name="value", also with blanks in front of the ; or at the end.
                let digits = trimmed(size.split(|c| *c == b';').next().unwrap_or_default());
                let count = core::str::from_utf8(digits).ok().filter(|text| (1..=15).contains(&text.len()) && text.bytes().all(|c| c.is_ascii_hexdigit())).and_then(|text| u64::from_str_radix(text, 16).ok());
                let Some(count) = count else { return bad(from.line, "a piece of the answer has no length") };
                if count == 0 {
                    // Lines behind the text, which nobody has asked for.
                    loop {
                        let one = from.next_line()?;
                        if one.is_empty() {
                            return Ok(());
                        }
                        if header(&one).is_none() {
                            return bad(from.line, "a line behind the answer is no header");
                        }
                    }
                }
                from.take(body, count, most)?;
                if body.len() > most {
                    return Ok(());
                }
                if !from.next_line()?.is_empty() {
                    return bad(from.line, "a piece of the answer is longer than it says");
                }
                from.head = 1;
            }
            Ok(())
        }
    }
}

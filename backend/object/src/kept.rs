//! The machine code of functions, kept for the next program: Cranelift takes most of the time of `tessera run`, and after an edit nearly all functions
//! are as they were. notes/kept-code.md has the reasons and the numbers.
//!
//! **The key** is a digest of this program, by the build ID that the linker gave it, and of the text of the function. That says all that its code
//! depends on: Cranelift, its settings and the target are part of this program, and the text has the signatures of all that it calls. Only the
//! numbers of functions and data are taken out, since they are different in each program: each becomes its place in the order in which they come, and
//! the machine code says "the third one" where an address goes.
//!
//! **The files.** `new` and `old` in one folder for all programs. What is made is written behind the rest of `new`. If that is full or a week old, it
//! becomes `old`, and what stood in `old` is gone. What is found in `old` is written into `new` again, so only what nobody uses goes away.
//!
//! ```text
//! 0      MAGIC, when it was made (seconds), how many functions
//! 4096   GROUPS × 16 slots of 16 bytes: half of the key, the place of the entry / 16 and its size; zeros: free
//! START  entries, each at a multiple of 16: see `Kept::to_bytes`
//! ```
//!
//! Nothing here is trusted. Each entry begins with a digest over all of it, its key included, and one that does not fit is as good as none. Whatever goes
//! wrong with the files only costs time: no error of theirs ends the program.

use cranelift_codegen::binemit::Reloc;
use cranelift_module::{ModuleReloc, ModuleRelocTarget};
use std::collections::HashMap;
use std::fs::{File, OpenOptions};
use std::hash::{DefaultHasher, Hasher};
use std::io::Write;
use std::os::unix::fs::{FileExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const MAGIC: &[u8; 16] = b"tessera code 1\n\0";
const SLOT: usize = 16;
const GROUP: usize = 16 * SLOT;
const GROUPS: u64 = 1 << 15;
/// So many groups are looked through for a free slot.
const NEXT: u64 = 4;
const SLOTS_AT: u64 = 4096;
const START: u64 = SLOTS_AT + GROUPS * GROUP as u64;
/// Half of the slots.
const MOST_FUNCTIONS: u64 = GROUPS * 8;
/// Of each of the two files.
const MOST_BYTES: u64 = 256 << 20;
const WEEK: u64 = 7 * 86400;
/// Of one entry. A damaged size may not make each build read hundreds of megabytes.
const LARGEST: usize = 4 << 20;
/// O_NONBLOCK: a pipe in place of one of our files is an error, and nobody waits for its other end.
const NO_WAITING: i32 = 0o4000;

unsafe extern "C" {
    fn signal(number: i32, handler: usize) -> usize;
}

pub type Key = [u64; 2];

/// Which function or data: namespace 0 or 1, and its number.
pub type Name = (u32, u32);

/// What an entry can say with a number. A function with another kind is not kept.
const KINDS: [Reloc; 5] = [Reloc::Abs8, Reloc::X86PCRel4, Reloc::X86CallPCRel4, Reloc::X86CallPLTRel4, Reloc::X86GOTPCRel4];

/// The build ID of this program: a digest of everything in it. build.rs asks the linker for it.
pub fn build_id() -> Option<Vec<u8>> {
    let mut first = [0; 4096];
    let count = File::open("/proc/self/exe").ok()?.read_at(&mut first, 0).ok()?;
    // The sizes of the name and of the ID, 3 for a build ID, the name.
    let head = b"\x04\0\0\0\x14\0\0\0\x03\0\0\0GNU\0";
    let at = first[..count].windows(head.len()).position(|bytes| bytes == head)? + head.len();
    first[..count].get(at..at + 20).map(<[u8]>::to_vec)
}

/// The key of a function, and the names in it in the order in which they come. None: a number that is none.
pub fn key(build: &[u8], text: &str) -> Option<(Key, Vec<Name>)> {
    let bytes = text.as_bytes();
    let mut plain: Vec<u8> = Vec::with_capacity(bytes.len());
    let mut names: Vec<Name> = Vec::new();
    let mut places: HashMap<Name, u32> = HashMap::new();
    let (mut at, mut from) = (0, 0);
    while at + 3 < bytes.len() {
        if !(bytes[at] == b'u' && matches!(bytes[at + 1], b'0' | b'1') && bytes[at + 2] == b':') {
            at += 1;
            continue;
        }
        let space = u32::from(bytes[at + 1] - b'0');
        at += 3;
        plain.extend(&bytes[from..at]);
        let digits = bytes[at..].iter().take_while(|c| c.is_ascii_digit()).count();
        let name = (space, text[at..at + digits].parse().ok()?);
        at += digits;
        from = at;
        let place = *places.entry(name).or_insert_with(|| {
            names.push(name);
            names.len() as u32 - 1
        });
        plain.extend(place.to_le_bytes());
    }
    plain.extend(&bytes[from..]);
    let mut digest = DefaultHasher::new();
    digest.write(build);
    digest.write(&plain);
    let first = digest.finish();
    digest.write_u8(1);
    Some(([first, digest.finish()], names))
}

/// The machine code of a function. `relocs`: where an address goes, its kind, of which name, and what is added.
#[derive(Clone)]
pub struct Kept {
    pub align: u64,
    pub code: Vec<u8>,
    relocs: Vec<(u32, u32, u32, i64)>,
}

impl Kept {
    /// None: there is something in it that an entry cannot say.
    pub fn new(align: u64, code: &[u8], relocs: &[ModuleReloc], names: &[Name]) -> Option<Kept> {
        let relocs = relocs.iter().map(|reloc| {
            let ModuleRelocTarget::User { namespace, index } = reloc.name else { return None };
            let kind = KINDS.iter().position(|kind| *kind == reloc.kind)?;
            let name = names.iter().position(|name| *name == (namespace, index))?;
            Some((reloc.offset, kind as u32, name as u32, reloc.addend))
        });
        Some(Kept { align, code: code.to_vec(), relocs: relocs.collect::<Option<_>>()? })
    }

    /// For a program in which these are the names.
    pub fn relocs(&self, names: &[Name]) -> Option<Vec<ModuleReloc>> {
        let one = |&(offset, kind, name, addend): &(u32, u32, u32, i64)| {
            let &(namespace, index) = names.get(name as usize)?;
            Some(ModuleReloc { offset, kind: *KINDS.get(kind as usize)?, name: ModuleRelocTarget::User { namespace, index }, addend })
        };
        self.relocs.iter().map(one).collect()
    }

    /// A digest of all that follows; the key; alignment, sizes of the code and of the list of addresses; that list; the code.
    fn to_bytes(&self, key: Key) -> Vec<u8> {
        let mut out = vec![0; 8];
        for n in [key[0], key[1], self.align, self.code.len() as u64, self.relocs.len() as u64] {
            out.extend(n.to_le_bytes());
        }
        for (offset, kind, name, addend) in &self.relocs {
            for n in [offset, kind, name] {
                out.extend(n.to_le_bytes());
            }
            out.extend(addend.to_le_bytes());
        }
        out.extend(&self.code);
        let digest = digest_of(&out[8..]);
        out[..8].copy_from_slice(&digest.to_le_bytes());
        out
    }

    /// None: damaged, or of another function.
    fn from_bytes(bytes: &[u8], key: Key) -> Option<Kept> {
        let word = |at: usize| Some(u64::from_le_bytes(bytes.get(at..at + 8)?.try_into().ok()?));
        let half = |at: usize| Some(u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?));
        if word(0)? != digest_of(bytes.get(8..)?) || [word(8)?, word(16)?] != key {
            return None;
        }
        let (align, size, count) = (word(24)?, word(32)? as usize, word(40)? as usize);
        let code_at = count.checked_mul(20)?.checked_add(48)?;
        let relocs = (48..code_at).step_by(20).map(|at| Some((half(at)?, half(at + 4)?, half(at + 8)?, word(at + 12)? as i64)));
        let relocs = relocs.collect::<Option<_>>()?;
        Some(Kept { align, code: bytes.get(code_at..code_at.checked_add(size)?)?.to_vec(), relocs })
    }
}

fn digest_of(bytes: &[u8]) -> u64 {
    let mut digest = DefaultHasher::new();
    digest.write(bytes);
    digest.finish()
}

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |time| time.as_secs())
}

fn created(path: &Path) -> std::io::Result<File> {
    OpenOptions::new().write(true).create(true).truncate(true).custom_flags(NO_WAITING).open(path)
}

/// One of the two files.
struct Part {
    file: File,
    size: u64,
    /// The last piece that was read: what one program made stands together.
    piece: Vec<u8>,
    piece_at: u64,
}

impl Part {
    /// None: it is not there, or not one of ours.
    fn open(path: &Path, writes: bool) -> Option<Part> {
        let file = OpenOptions::new().read(true).write(writes).custom_flags(NO_WAITING).open(path).ok()?;
        let size = file.metadata().ok()?.len();
        let mut magic = [0; 16];
        file.read_exact_at(&mut magic, 0).ok()?;
        (magic == *MAGIC && size >= START).then_some(Part { file, size, piece: Vec::new(), piece_at: 0 })
    }

    /// In one step, since others may be looking for it.
    fn create(path: &Path) -> std::io::Result<()> {
        let unfinished = path.with_extension("unfinished");
        let file = created(&unfinished)?;
        file.set_len(START)?;
        file.write_all_at(MAGIC, 0)?;
        file.write_all_at(&now().to_le_bytes(), 16)?;
        std::fs::rename(unfinished, path)
    }

    fn number(&self, at: u64) -> u64 {
        let mut bytes = [0; 8];
        self.file.read_exact_at(&mut bytes, at).map_or(0, |()| u64::from_le_bytes(bytes))
    }

    /// Too large or too old. Also if the clock was wrong when it was made.
    fn is_over(&self, most_bytes: u64) -> bool {
        self.size - START > most_bytes || self.number(24) >= MOST_FUNCTIONS || now().abs_diff(self.number(16)) > WEEK
    }

    fn entry(&mut self, at: u64, size: usize) -> Option<&[u8]> {
        if size > LARGEST || at < START || at.checked_add(size as u64)? > self.size {
            return None;
        }
        if at < self.piece_at || at + size as u64 > self.piece_at + self.piece.len() as u64 {
            let wanted = size.max(1 << 15).min((self.size - at) as usize);
            self.piece.resize(wanted, 0);
            self.piece_at = at;
            if self.file.read_exact_at(&mut self.piece, at).is_err() {
                self.piece.clear();
                return None;
            }
        }
        let from = (at - self.piece_at) as usize;
        self.piece.get(from..from + size)
    }

    /// The entry with this key, and the first free slot behind which it would have stood.
    fn find(&mut self, key: Key) -> (Option<Kept>, Option<u64>) {
        for i in 0..NEXT {
            let group_at = SLOTS_AT + (key[0] % GROUPS + i) % GROUPS * GROUP as u64;
            let mut group = [0; GROUP];
            if self.file.read_exact_at(&mut group, group_at).is_err() {
                return (None, None);
            }
            for (place, slot) in group.chunks_exact(SLOT).enumerate() {
                let [half, at, size] = [&slot[..8], &slot[8..12], &slot[12..]].map(|n| n.iter().rev().fold(0, |sum, byte| sum << 8 | u64::from(*byte)));
                if size == 0 {
                    return (None, Some(group_at + (place * SLOT) as u64));
                }
                // If it is damaged, another one may follow, which was made since.
                if half == key[1] && let Some(found) = self.entry(at * 16, size as usize).and_then(|bytes| Kept::from_bytes(bytes, key)) {
                    return (Some(found), None);
                }
            }
        }
        (None, None)
    }

    /// Only for whoever has the lock.
    fn add(&mut self, all: &[(Key, Kept)]) -> std::io::Result<()> {
        let from = self.size.next_multiple_of(16);
        let (mut out, mut slots) = (Vec::new(), Vec::new());
        for (key, kept) in all {
            let bytes = kept.to_bytes(*key);
            let at = (from + out.len() as u64) / 16;
            // Another process may have made the same ones meanwhile.
            if bytes.len() <= LARGEST && self.find(*key).0.is_none() && let (Ok(at), Ok(size)) = (u32::try_from(at), u32::try_from(bytes.len())) {
                slots.push((*key, at, size));
                out.extend(bytes);
                out.resize(out.len().next_multiple_of(16), 0);
            }
        }
        self.file.write_all_at(&out, from)?;
        self.size = from + out.len() as u64;
        let count = self.number(24) + slots.len() as u64;
        for (key, at, size) in slots {
            // Looked for once more: one of those before it may have taken the slot.
            if let (_, Some(slot)) = self.find(key) {
                let bytes = [&key[1].to_le_bytes()[..], &at.to_le_bytes(), &size.to_le_bytes()].concat();
                self.file.write_all_at(&bytes, slot)?;
            }
        }
        self.file.write_all_at(&count.to_le_bytes(), 24)
    }
}

pub struct Store {
    build: Vec<u8>,
    folder: PathBuf,
    new: Option<Part>,
    old: Option<Part>,
    /// What this program made (false) or found in `old` (true).
    fresh: HashMap<Key, (Kept, bool)>,
    /// How many functions came from the files.
    pub found: usize,
}

impl Store {
    /// None: this program does not know its build ID.
    pub fn open(folder: &str) -> Option<Store> {
        let folder = PathBuf::from(folder);
        let part = |name: &str| Part::open(&folder.join(name), false);
        Some(Store { build: build_id()?, new: part("new"), old: part("old"), folder, fresh: HashMap::new(), found: 0 })
    }

    pub fn key(&self, text: &str) -> Option<(Key, Vec<Name>)> {
        // Everything here takes the first name for that of the function itself.
        text.starts_with("function u0:").then(|| key(&self.build, text))?
    }

    pub fn find(&mut self, key: Key) -> Option<Kept> {
        if let Some((kept, was_there)) = self.fresh.get(&key) {
            self.found += usize::from(*was_there);
            return Some(kept.clone());
        }
        let mut found = self.new.as_mut().and_then(|new| new.find(key).0);
        if found.is_none() {
            found = self.old.as_mut().and_then(|old| old.find(key).0);
            if let Some(kept) = &found {
                self.fresh.insert(key, (kept.clone(), true));
            }
        }
        self.found += usize::from(found.is_some());
        found
    }

    pub fn add(&mut self, key: Key, kept: Kept) {
        self.fresh.insert(key, (kept, false));
    }

    /// Writes down what is new. Not for TESSERA_KEEP_CODE=old: programs that nobody makes a second time would push out what the next run needs.
    pub fn save(self) {
        if std::env::var_os("TESSERA_KEEP_CODE").is_some_and(|word| word == "old") {
            return;
        }
        let made = self.fresh.values().filter(|(_, was_there)| !was_there).count();
        let folder = self.folder.clone();
        // An error: without it, the next program has more to do. That is all.
        if !self.fresh.is_empty() && matches!(self.write(), Ok(true)) && made > 0 {
            say_made(made, &folder);
        }
    }

    /// Ok(false): somebody else has the lock, and nothing was written.
    fn write(self) -> std::io::Result<bool> {
        // SIGXFSZ, 1 to ignore it: behind the largest size that a file may have here (ulimit -f), writing is an error and not the end.
        // SAFETY: nothing of ours runs in a handler.
        unsafe { signal(25, 1) };
        std::fs::create_dir_all(&self.folder)?;
        let lock = created(&self.folder.join("lock"))?;
        // Each has it for a moment. If somebody was stopped with it, nobody waits for that.
        let mut tries = 0;
        while lock.try_lock().is_err() {
            tries += 1;
            if tries > 20 {
                return Ok(false);
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let most_bytes = std::env::var("TESSERA_KEPT_CODE_MOST").ok().and_then(|n| n.parse().ok()).unwrap_or(MOST_BYTES);
        let path = self.folder.join("new");
        let mut part = Part::open(&path, true);
        if part.as_ref().is_some_and(|part| part.is_over(most_bytes)) {
            std::fs::rename(&path, self.folder.join("old"))?;
            part = None;
        }
        if part.is_none() {
            Part::create(&path)?;
            part = Part::open(&path, true);
        }
        // In an order that hangs on nothing but the keys.
        let mut all: Vec<_> = self.fresh.into_iter().map(|(key, (kept, _))| (key, kept)).collect();
        all.sort_by_key(|(key, _)| *key);
        match part {
            Some(mut part) => part.add(&all).map(|()| true),
            None => Ok(false),
        }
    }
}

/// One line for each program that has got new machine code, in the file of this name: how many functions, and the folder where they are kept now. The tests say with
/// it that they had more to do than the next run will have.
fn say_made(count: usize, folder: &Path) {
    let Some(path) = std::env::var_os("TESSERA_KEPT_CODE_MADE") else { return };
    // In one piece at the end of the file, so that several at a time do not mix.
    if let Ok(mut file) = OpenOptions::new().create(true).append(true).open(path) {
        let _ = file.write_all(format!("{count} {}\n", folder.display()).as_bytes());
    }
}

//! SHA-256 (FIPS 180-4), for `std.hash.sha256`. The state between two pieces is an object like a text, so nobody has to close anything:
//!
//! ```text
//! [the eight numbers, 32 bytes] [how many bytes there were, 8 bytes] [those behind the last full block, fewer than 64]
//! ```
//!
//! The empty text is the state in front of the first piece.

use crate::{Word, bytes, text_of};

const START: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

#[rustfmt::skip]
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const BLOCK: usize = 64;
const HEAD: usize = 40;

/// `blocks`: a multiple of 64 bytes.
fn compress(state: &mut [u32; 8], blocks: &[u8]) {
    #[cfg(target_arch = "x86_64")]
    if x86::has_sha() {
        return unsafe { x86::compress(state, blocks) };
    }
    compress_plain(state, blocks)
}

/// With the instructions of the processor for it: five times as fast (2026-12-30).
#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::{BLOCK, K};
    use core::arch::x86_64::*;

    /// 0: nobody has asked yet. 1: no. 2: yes.
    static mut HAS: u8 = 0;

    /// These come with SHA: SSSE3 and SSE4.1 for the order of the bytes and the words.
    pub fn has_sha() -> bool {
        unsafe {
            if HAS == 0 {
                let has = __cpuid(0).eax >= 7 && __cpuid_count(7, 0).ebx >> 29 & 1 == 1 && __cpuid(1).ecx >> 9 & 1 == 1 && __cpuid(1).ecx >> 19 & 1 == 1;
                HAS = if has { 2 } else { 1 };
            }
            // For plain_digest in test/measured.ml.
            #[cfg(feature = "count")]
            if !libc::getenv(c"TESSERA_PLAIN_SHA".as_ptr()).is_null() {
                return false;
            }
            HAS == 2
        }
    }

    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    pub unsafe fn compress(state: &mut [u32; 8], blocks: &[u8]) {
        unsafe {
            let bytes = _mm_set_epi64x(0x0c0d0e0f08090a0b, 0x0405060700010203);
            // The instructions want the eight numbers as a b e f and c d g h, from the top down.
            let badc = _mm_shuffle_epi32(_mm_loadu_si128(state.as_ptr().cast()), 0xB1);
            let hgfe = _mm_shuffle_epi32(_mm_loadu_si128(state.as_ptr().add(4).cast()), 0x1B);
            let mut abef = _mm_alignr_epi8(badc, hgfe, 8);
            let mut cdgh = _mm_blend_epi16(hgfe, badc, 0xF0);
            for block in blocks.chunks_exact(BLOCK) {
                let before = (abef, cdgh);
                // The last 16 of the 64 words, four in each.
                let mut w = [_mm_setzero_si128(); 4];
                for (i, four) in w.iter_mut().enumerate() {
                    *four = _mm_shuffle_epi8(_mm_loadu_si128(block.as_ptr().add(16 * i).cast()), bytes);
                }
                for round in 0..16 {
                    let now = w[round % 4];
                    let sum = _mm_add_epi32(now, _mm_loadu_si128(K.as_ptr().add(4 * round).cast()));
                    cdgh = _mm_sha256rnds2_epu32(cdgh, abef, sum);
                    abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32(sum, 0x0E));
                    if round < 12 {
                        let (next, two, last) = (w[(round + 1) % 4], w[(round + 2) % 4], w[(round + 3) % 4]);
                        let part = _mm_add_epi32(_mm_sha256msg1_epu32(now, next), _mm_alignr_epi8(last, two, 4));
                        w[round % 4] = _mm_sha256msg2_epu32(part, last);
                    }
                }
                abef = _mm_add_epi32(abef, before.0);
                cdgh = _mm_add_epi32(cdgh, before.1);
            }
            let feba = _mm_shuffle_epi32(abef, 0x1B);
            let dchg = _mm_shuffle_epi32(cdgh, 0xB1);
            _mm_storeu_si128(state.as_mut_ptr().cast(), _mm_blend_epi16(feba, dchg, 0xF0));
            _mm_storeu_si128(state.as_mut_ptr().add(4).cast(), _mm_alignr_epi8(dchg, feba, 8));
        }
    }
}

fn compress_plain(state: &mut [u32; 8], blocks: &[u8]) {
    for block in blocks.chunks_exact(BLOCK) {
        let mut w = [0u32; 64];
        for (word, four) in w.iter_mut().zip(block.chunks_exact(4)) {
            *word = u32::from_be_bytes([four[0], four[1], four[2], four[3]]);
        }
        for i in 16..64 {
            let (a, b) = (w[i - 15], w[i - 2]);
            let s0 = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
            let s1 = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let one = h.wrapping_add(s1).wrapping_add((e & f) ^ (!e & g)).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let two = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(one), c, b, a, one.wrapping_add(two));
        }
        for (old, new) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *old = old.wrapping_add(new);
        }
    }
}

struct Digest {
    state: [u32; 8],
    count: u64,
    /// Behind the last full block.
    rest: [u8; BLOCK],
}

impl Digest {
    fn of(kept: &[u8]) -> Digest {
        let mut own = Digest { state: START, count: 0, rest: [0; BLOCK] };
        if kept.len() >= HEAD {
            for (word, four) in own.state.iter_mut().zip(kept.chunks_exact(4)) {
                *word = u32::from_be_bytes([four[0], four[1], four[2], four[3]]);
            }
            let mut count = [0; 8];
            count.copy_from_slice(&kept[32..HEAD]);
            own.count = u64::from_be_bytes(count);
            own.rest[..kept.len() - HEAD].copy_from_slice(&kept[HEAD..]);
        }
        own
    }

    fn used(&self) -> usize {
        (self.count % BLOCK as u64) as usize
    }

    fn add(&mut self, mut part: &[u8]) {
        let used = self.used();
        self.count += part.len() as u64;
        if used > 0 {
            let more = part.len().min(BLOCK - used);
            self.rest[used..used + more].copy_from_slice(&part[..more]);
            part = &part[more..];
            if used + more < BLOCK {
                return;
            }
            compress(&mut self.state, &self.rest);
        }
        let full = part.len() / BLOCK * BLOCK;
        compress(&mut self.state, &part[..full]);
        self.rest[..part.len() - full].copy_from_slice(&part[full..]);
    }

    fn head(&self) -> [u8; HEAD] {
        let mut head = [0; HEAD];
        for (four, word) in head.chunks_exact_mut(4).zip(self.state) {
            four.copy_from_slice(&word.to_be_bytes());
        }
        head[32..].copy_from_slice(&self.count.to_be_bytes());
        head
    }
}

/// The state behind this piece.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_hash_add(state: *const Word, part: *const Word) -> *mut Word {
    unsafe {
        let mut own = Digest::of(bytes(state));
        own.add(bytes(part));
        let mut kept = [0; HEAD + BLOCK];
        kept[..HEAD].copy_from_slice(&own.head());
        kept[HEAD..].copy_from_slice(&own.rest);
        text_of(&kept[..HEAD + own.used()])
    }
}

/// The digest in 64 digits.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_hash_finish(state: *const Word) -> *mut Word {
    unsafe {
        let mut own = Digest::of(bytes(state));
        let bits = own.count.wrapping_mul(8);
        let used = own.used();
        let mut end = [0; 2 * BLOCK];
        end[0] = 0x80;
        // Up to 8 bytes in front of the end of a block, where the number of bits goes.
        let zeros = if used < 56 { 56 - used } else { 120 - used };
        end[zeros..zeros + 8].copy_from_slice(&bits.to_be_bytes());
        own.add(&end[..zeros + 8]);
        let mut digits = [0; 64];
        for (two, byte) in digits.chunks_exact_mut(2).zip(own.head()) {
            two[0] = b"0123456789abcdef"[(byte >> 4) as usize];
            two[1] = b"0123456789abcdef"[(byte & 15) as usize];
        }
        text_of(&digits)
    }
}

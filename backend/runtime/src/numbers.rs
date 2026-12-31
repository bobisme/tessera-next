//! `F64.read`: a number from its text, in one pass if it is an ordinary one.

/// All that 19 digits need, one of them in front of the point. An F64 holds each of them exactly, up to 1e22.
const TENS: [f64; 19] = [1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18];

/// Goes over the digits at the front, adds them to `total`, and gives what stands behind them. The total is right for up to 19 digits.
fn digits<'a>(mut text: &'a [u8], total: &mut u64) -> &'a [u8] {
    while let [first, rest @ ..] = text {
        let digit = first.wrapping_sub(b'0');
        if digit > 9 {
            break;
        }
        *total = total.wrapping_mul(10).wrapping_add(digit as u64);
        text = rest;
    }
    text
}

/// Digits, with a sign, a point between digits and an exponent if you like. Rounded correctly, infinite if it is too large, and NaN if it is no such text.
pub fn read(text: &str) -> f64 {
    let (is_negative, unsigned) = match text.as_bytes() {
        [b'-', rest @ ..] => (true, rest),
        [b'+', rest @ ..] => (false, rest),
        all => (false, all),
    };
    let mut total = 0;
    let behind_whole = digits(unsigned, &mut total);
    let mut count = unsigned.len() - behind_whole.len();
    if count == 0 {
        return f64::NAN;
    }
    let mut places = 0;
    let mut rest = behind_whole;
    if let [b'.', fraction @ ..] = behind_whole {
        rest = digits(fraction, &mut total);
        places = fraction.len() - rest.len();
        if places == 0 {
            return f64::NAN;
        }
        count += places;
    }
    if !matches!(rest, [] | [b'e' | b'E', ..]) {
        return f64::NAN;
    }
    if rest.is_empty() && count <= 19 && total <= 1 << 53 && places < TENS.len() {
        // Both are exact, so the division rounds once: the nearest number, as below.
        let size = total as f64 / TENS[places];
        return if is_negative { -size } else { size };
    }
    // Rust takes more in front of an exponent, such as .5 and inf, but behind it the same.
    text.parse().unwrap_or(f64::NAN)
}

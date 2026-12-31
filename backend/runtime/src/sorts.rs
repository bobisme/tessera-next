//! `sort` and `sortBy` where the compiler makes the order itself: numbers, texts, and tuples, cases and arrays of them. For all others the library has a merge sort of
//! its own, since the sort of Rust may stop the program if an order contradicts itself. These cannot: no program has a NaN (notes/math.md).
//!
//! Equal items stay in their order, and 0.0 and -0.0 are equal. Beside the array, numbers take nothing, but for an F64 array with a -0.0 in it. Others take one word for each item, from 1,000,000 items
//! on half of that, and nothing up to 512. `sortBy` takes two words for each item, and as much again, from 500,000 items on half of that.
//!
//! Each kind of sort is 5 to 7 KB in the program. So there are two, by a whole number and by a function: an F64 becomes a whole number, and texts were no
//! slower through a function.

use crate::{Word, items, own, tes_String_compare};
use alloc::vec::Vec;

/// How two keys are compared. The address of a function value is larger than these: `Lower.order_in_runtime`.
const WHOLE: Word = 0;
const FLOAT: Word = 1;
const WRITTEN: Word = 2;

/// Below 0, 0 or above 0. It looks at both and keeps neither: `Core.is_for_the_runtime`.
type Order = unsafe extern "C" fn(*const Word, *const Word) -> Word;

unsafe extern "C" fn compare_floats(a: *const Word, b: *const Word) -> Word {
    let (a, b) = (f64::from_bits(a as u64), f64::from_bits(b as u64));
    (a > b) as Word - (a < b) as Word
}

unsafe fn function(order: Word) -> Order {
    match order {
        FLOAT => compare_floats,
        WRITTEN => tes_String_compare,
        // Its first word is the address of its code.
        _ => unsafe { core::mem::transmute::<Word, Order>(*(order as *const Word)) },
    }
}

/// The bits of an F64 as a whole number, in the order of the F64, and back. -0.0 is -1, just below 0.0.
#[inline(always)]
fn turned(bits: Word) -> Word {
    bits ^ ((bits >> 63) as u64 >> 1) as Word
}

const MINUS_ZERO: Word = Word::MIN;

/// The array itself if nobody else holds it, otherwise a copy.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_sortInPlace(array: *mut Word, order: Word) -> *mut Word {
    unsafe {
        let array = own(array);
        let all = core::slice::from_raw_parts_mut(*array.add(1) as *mut Word, *array as usize);
        // Nobody can tell two equal numbers apart, but 0.0 and -0.0.
        if order == WHOLE {
            all.sort_unstable()
        } else if order == FLOAT && !all.contains(&MINUS_ZERO) {
            all.iter_mut().for_each(|x| *x = turned(*x));
            all.sort_unstable();
            all.iter_mut().for_each(|x| *x = turned(*x));
        } else {
            let order = function(order);
            all.sort_by(|a, b| order(*a as *const Word, *b as *const Word).cmp(&0))
        }
        array
    }
}

/// The items in the order of their keys, of which there are as many.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tes_Array_sortByKeys(array: *mut Word, keys: *const Word, order: Word) -> *mut Word {
    unsafe {
        let array = own(array);
        let places = core::slice::from_raw_parts_mut(*array.add(1) as *mut Word, *array as usize);
        let mut both: Vec<(Word, Word)> = items(keys).iter().copied().zip(places.iter().copied()).collect();
        if order <= FLOAT {
            if order == FLOAT {
                both.iter_mut().for_each(|(key, _)| *key = if *key == MINUS_ZERO { 0 } else { turned(*key) })
            }
            both.sort_by_key(|(key, _)| *key)
        } else {
            let order = function(order);
            both.sort_by(|a, b| order(a.0 as *const Word, b.0 as *const Word).cmp(&0))
        }
        for (place, (_, item)) in places.iter_mut().zip(both) {
            *place = item
        }
        array
    }
}

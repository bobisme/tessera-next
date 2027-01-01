use std::io::Read;

pub fn input() -> String {
    let mut text = String::new();
    std::io::stdin()
        .read_to_string(&mut text)
        .expect("the input is no text");
    text
}

pub fn next(seed: i64) -> i64 {
    (seed * 1103515245 + 12345).rem_euclid(2147483648)
}

pub fn numbers(n: usize, seed: i64) -> impl Iterator<Item = i64> {
    std::iter::successors(Some(next(seed)), |&x| Some(next(x))).take(n)
}

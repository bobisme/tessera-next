use std::fmt::Write;

const CITIES: [&str; 5] = ["Oslo", "Lima", "Cairo", "Quito", "Hanoi"];

fn main() {
    let n = 300_000 + wide::input().len();
    let mut out = String::new();
    for (i, x) in wide::numbers(n, 42).enumerate() {
        if i > 0 {
            out.push('\n');
        }
        write!(
            out,
            "{i},{},{}.{:02}",
            CITIES[(x / 65536 % 5) as usize],
            x / 100,
            x % 100
        )
        .unwrap();
    }
    print!("{out}");
}

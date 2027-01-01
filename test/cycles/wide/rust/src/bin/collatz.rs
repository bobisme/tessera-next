fn steps(mut n: i64) -> i64 {
    let mut count = 0;
    while n != 1 {
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        count += 1;
    }
    count
}

fn main() {
    let (mut best, mut most) = (1, 0);
    for n in 1..1_000_000 + wide::input().len() as i64 {
        let count = steps(n);
        if count > most {
            (best, most) = (n, count);
        }
    }
    print!("{best} {most}");
}

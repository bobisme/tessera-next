fn histogram(xs: &[i64], width: i64) -> Vec<i64> {
    let mut counts = vec![0; (1000 / width + 1) as usize];
    for x in xs {
        counts[(x / width) as usize] += 1;
    }
    counts
}

fn main() {
    let n = 2_000_000 + wide::input().len();
    let xs: Vec<i64> = wide::numbers(n, 42).map(|x| x / 65536 % 1000).collect();
    let most: Vec<_> = (5..15)
        .map(|width| histogram(&xs, width).into_iter().max())
        .collect();
    print!("{most:?}");
}

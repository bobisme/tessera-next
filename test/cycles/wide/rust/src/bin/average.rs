fn smooth(xs: &[f64]) -> Vec<f64> {
    xs.windows(8)
        .map(|near| near.iter().sum::<f64>() / 8.0)
        .collect()
}

fn main() {
    let n = 1_000_000 + wide::input().len();
    let mut xs: Vec<f64> = wide::numbers(n, 42)
        .map(|x| (x / 65536 % 1000) as f64)
        .collect();
    for _ in 0..10 {
        xs = smooth(&xs);
    }
    print!("{:?}", xs.iter().sum::<f64>());
}

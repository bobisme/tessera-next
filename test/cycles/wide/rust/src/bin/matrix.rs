fn grid(n: usize, a: usize, b: usize) -> Vec<Vec<f64>> {
    (0..n)
        .map(|r| (0..n).map(|c| ((r * a + c * b) % 10) as f64).collect())
        .collect()
}

fn product(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    a.iter()
        .map(|row| {
            let mut out = vec![0.0; b[0].len()];
            for (x, other) in row.iter().zip(b) {
                for (sum, y) in out.iter_mut().zip(other) {
                    *sum += x * y;
                }
            }
            out
        })
        .collect()
}

fn main() {
    let n = 400 + wide::input().len();
    let found = product(&grid(n, 7, 3), &grid(n, 5, 11));
    print!("{:?}", found.iter().flatten().sum::<f64>());
}

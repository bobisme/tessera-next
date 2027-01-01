fn place(sorted: &[i64], wanted: i64) -> Option<usize> {
    let i = sorted.partition_point(|&x| x < wanted);
    (sorted.get(i) == Some(&wanted)).then_some(i)
}

fn main() {
    let sorted: Vec<i64> = (0..1_000_000 + wide::input().len() as i64)
        .map(|i| i * 3)
        .collect();
    let wanted: Vec<i64> = wide::numbers(2_000_000, 42)
        .map(|x| x % 3_000_000)
        .collect();
    let found: Vec<usize> = wanted.iter().filter_map(|&x| place(&sorted, x)).collect();
    print!("{} {}", found.len(), found.iter().sum::<usize>());
}

use std::collections::HashMap;

fn main() {
    let keys: Vec<i64> = wide::numbers(1_000_000 + wide::input().len(), 42).collect();
    let all: HashMap<i64, i64> = keys.iter().copied().zip(0..).collect();
    let found: i64 = keys
        .iter()
        .map(|key| all.get(key).unwrap_or(&0) + all.get(&(key + 1)).unwrap_or(&1))
        .sum();
    print!("{} {found} {}", all.len(), all.values().sum::<i64>());
}

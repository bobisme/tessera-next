use std::cmp::Reverse;
use std::collections::HashMap;

fn main() {
    let text = wide::input().to_lowercase();
    let mut counts: HashMap<&str, i64> = HashMap::new();
    for word in text.split_whitespace() {
        *counts.entry(word).or_default() += 1;
    }
    let mut sorted: Vec<_> = counts.into_iter().collect();
    sorted.sort_unstable_by_key(|&(word, n)| (Reverse(n), word));
    for (word, n) in &sorted[..20.min(sorted.len())] {
        println!("{word} {n}");
    }
}

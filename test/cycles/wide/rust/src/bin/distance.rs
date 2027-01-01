fn text(n: usize, seed: i64) -> String {
    wide::numbers(n, seed)
        .map(|x| ['a', 'c', 'g', 't'][(x / 65536 % 4) as usize])
        .collect()
}

fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for x in a.chars() {
        let mut corner = row[0];
        row[0] += 1;
        for (j, &y) in b.iter().enumerate() {
            let above = row[j + 1];
            row[j + 1] = (above.min(row[j]) + 1).min(corner + (x != y) as usize);
            corner = above;
        }
    }
    row[b.len()]
}

fn main() {
    let n = 3000 + wide::input().len();
    print!("{}", distance(&text(n, 1), &text(3000, 2)));
}

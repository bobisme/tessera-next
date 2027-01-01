fn shift(c: char, by: i64) -> char {
    let first = match c {
        'a'..='z' => b'a',
        'A'..='Z' => b'A',
        _ => return c,
    };
    (first + (c as i64 - first as i64 + by).rem_euclid(26) as u8) as char
}

fn moved(text: &str, by: i64) -> String {
    text.chars().map(|c| shift(c, by)).collect()
}

fn main() {
    let input = wide::input();
    let secret = moved(&input, 3);
    print!(
        "{} {} {:?}",
        secret.chars().count(),
        moved(&secret, -3) == input,
        secret.chars().take(30).collect::<Vec<_>>()
    );
}

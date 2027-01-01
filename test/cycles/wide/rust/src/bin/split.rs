use std::collections::BTreeMap;

struct Row<'a> {
    city: &'a str,
    cents: i64,
}

fn read_row(line: &str) -> Result<Row<'_>, String> {
    let parts: Vec<&str> = line.split(',').collect();
    let [_, city, amount] = parts[..] else {
        return Err(format!("{} parts instead of 3", parts.len()));
    };
    let (whole, part) = amount
        .split_once('.')
        .ok_or_else(|| format!("no point in {amount}"))?;
    let number = |text: &str| text.parse::<i64>().map_err(|_| "no number".to_string());
    Ok(Row {
        city: city.trim(),
        cents: number(whole)? * 100 + number(part)?,
    })
}

fn report(input: &str) -> Result<String, String> {
    let mut sums: BTreeMap<&str, i64> = BTreeMap::new();
    for line in input.lines() {
        let row = read_row(line)?;
        *sums.entry(row.city).or_default() += row.cents;
    }
    Ok(sums
        .iter()
        .map(|(city, cents)| format!("{city} {cents}\n"))
        .collect())
}

fn main() {
    print!("{}", report(&wide::input()).unwrap_or_else(|why| why));
}

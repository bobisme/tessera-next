fn fill(open: &mut [Vec<bool>], r: usize, c: usize, todo: &mut Vec<(usize, usize)>) -> usize {
    let mut size = 0;
    todo.push((r, c));
    while let Some((r, c)) = todo.pop() {
        // Left of 0 is a number too large for any row.
        if open.get(r).and_then(|row| row.get(c)) != Some(&true) {
            continue;
        }
        open[r][c] = false;
        size += 1;
        todo.extend([
            (r.wrapping_sub(1), c),
            (r + 1, c),
            (r, c.wrapping_sub(1)),
            (r, c + 1),
        ]);
    }
    size
}

fn main() {
    let n = 1000 + wide::input().len();
    let cells: Vec<bool> = wide::numbers(n * n, 42)
        .map(|x| x / 65536 % 100 >= 38)
        .collect();
    let mut open: Vec<Vec<bool>> = cells.chunks(n).map(<[bool]>::to_vec).collect();
    let (mut count, mut largest, mut todo) = (0, 0, Vec::new());
    for r in 0..n {
        for c in 0..n {
            if open[r][c] {
                count += 1;
                largest = largest.max(fill(&mut open, r, c, &mut todo));
            }
        }
    }
    print!("{count} {largest}");
}

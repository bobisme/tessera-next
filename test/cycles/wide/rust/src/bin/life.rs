fn step(grid: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let (height, width) = (grid.len(), grid[0].len());
    (0..height)
        .map(|r| {
            let rows = &grid[r.saturating_sub(1)..(r + 2).min(height)];
            (0..width)
                .map(|c| {
                    let columns = c.saturating_sub(1)..(c + 2).min(width);
                    let alive = rows
                        .iter()
                        .flat_map(|row| &row[columns.clone()])
                        .sum::<u8>()
                        - grid[r][c];
                    (alive == 3 || (alive == 2 && grid[r][c] == 1)) as u8
                })
                .collect()
        })
        .collect()
}

fn main() {
    let n = 256 + wide::input().len();
    let cells: Vec<u8> = wide::numbers(n * n, 42)
        .map(|x| (x / 65536 % 3 == 0) as u8)
        .collect();
    let mut grid: Vec<Vec<u8>> = cells.chunks(n).map(<[u8]>::to_vec).collect();
    for _ in 0..40 {
        grid = step(&grid);
    }
    print!(
        "{}",
        grid.iter().flatten().map(|&cell| cell as i64).sum::<i64>()
    );
}

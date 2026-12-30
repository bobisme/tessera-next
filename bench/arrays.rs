// The same work as bench.tes, plainly written: how far away is a language that turns loops into good machine code? rustc -O (checked arithmetic on).
fn mixed(n: i64, m: i64) -> Vec<i64> { (0..n).map(|i| (i * 7919 + i / 7) % m).collect() }
fn grid_of(n: i64) -> Vec<Vec<i64>> { (0..n).map(|r| (0..n).map(|c| (r * 31 + c * 17) % 10).collect()).collect() }
fn main() {
    let part = std::env::args().nth(1).unwrap();
    let r: i64 = match part.as_str() {
        "hist-0" | "scan-0" => mixed(5000000, 1000).len() as i64,
        "hist-rust" => { let mut t = vec![0i64; 1000]; for x in mixed(5000000, 1000) { t[x as usize] += 1 } t[..10].iter().sum() }
        "scan-rust" => { let mut s = 1; let v: Vec<i64> = mixed(5000000, 1000).iter().map(|x| { s = (s * 3 + x) % 1000; s - x }).collect(); v.iter().sum() }
        "cell-0" => mixed(200000, 1000).len() as i64,
        "cell-rust" => { let mut g = vec![vec![0i64; 1000]; 1000]; for i in mixed(200000, 1000) { g[i as usize][999 - i as usize] += 1 } g.iter().map(|r| r.iter().sum::<i64>()).sum() }
        "line-0" | "runs-0" | "keys-0" => mixed(2000000, 1000).len() as i64,
        "line-rust" => {
            let x = mixed(2000000, 1000);
            let v: Vec<i64> = (0..x.len()).map(|i| (if i > 0 { x[i - 1] } else { 0 }) + x.get(i + 1).unwrap_or(&0) - 2 * x[i]).collect();
            v.iter().sum()
        }
        "grid-0" => grid_of(1000).len() as i64,
        "grid-rust" => {
            let g = grid_of(1000);
            let at = |r: i64, c: i64| if r >= 0 && r < 1000 && c >= 0 && c < 1000 { g[r as usize][c as usize] } else { 0 };
            let v: Vec<Vec<i64>> = (0..1000).map(|r| (0..1000).map(|c| {
                at(r - 1, c - 1) + at(r - 1, c) + at(r - 1, c + 1) + at(r, c - 1) + at(r, c + 1) + at(r + 1, c - 1) + at(r + 1, c) + at(r + 1, c + 1) - 8 * at(r, c)
            }).collect()).collect();
            v.iter().map(|r| r.iter().sum::<i64>()).sum()
        }
        "pairs-0" => mixed(2000, 100000).len() as i64,
        "pairs-rust" => { let x = mixed(2000, 100000); let mut b = 0; for i in 0..x.len() { for j in i + 1..x.len() { b = b.max((x[i] - x[j]).abs()) } } b }
        "runs-rust" => { let x = mixed(2000000, 1000); let runs: Vec<Vec<i64>> = x.chunk_by(|a, b| b >= a).map(|s| s.to_vec()).collect(); runs.len() as i64 }
        "find-0" => { let mut x = mixed(200000, 1000000); x.sort(); x.len() as i64 }
        "find-rust" => { let mut x = mixed(200000, 1000000); x.sort(); (0..1000000).map(|v| x.partition_point(|y| *y < v) as i64).sum() }
        "keys-rust" => {
            let mut t = std::collections::HashMap::new(); let mut order = vec![];
            for x in mixed(2000000, 1000) { *t.entry(x).or_insert_with(|| { order.push(x); 0 }) += x }
            order[..10].iter().map(|k| t[k]).sum()
        }
        _ => -1,
    };
    println!("{r}");
}

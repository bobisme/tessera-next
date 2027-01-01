struct Player {
    name: String,
    points: i64,
    year: i64,
}

fn main() {
    let n = 300_000 + wide::input().len();
    let mut players: Vec<Player> = wide::numbers(n, 42)
        .map(|x| Player {
            name: format!("player{}", x / 1024 % 100000),
            points: x / 65536 % 1000,
            year: 1950 + x % 70,
        })
        .collect();
    players.sort_by(|a, b| b.points.cmp(&a.points).then_with(|| a.name.cmp(&b.name)));
    for p in &players[..10] {
        println!("{} {} {}", p.name, p.points, p.year);
    }
}

enum Tree {
    Leaf,
    Node(Box<Tree>, i64, Box<Tree>),
}
use Tree::*;

fn build(depth: usize, n: i64) -> Tree {
    if depth == 0 {
        Leaf
    } else {
        Node(
            Box::new(build(depth - 1, 2 * n)),
            n,
            Box::new(build(depth - 1, 2 * n + 1)),
        )
    }
}

fn total(tree: &Tree) -> i64 {
    match tree {
        Leaf => 0,
        Node(left, n, right) => total(left) + n + total(right),
    }
}

fn main() {
    let depth = 18 + wide::input().len();
    print!("{}", (1..=10).map(|n| total(&build(depth, n))).sum::<i64>());
}

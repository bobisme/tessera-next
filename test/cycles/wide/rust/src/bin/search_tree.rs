#[derive(Default)]
struct Tree(Option<Box<Node>>);

struct Node {
    left: Tree,
    n: i64,
    right: Tree,
}

impl Tree {
    fn insert(&mut self, n: i64) {
        match &mut self.0 {
            None => {
                self.0 = Some(Box::new(Node {
                    left: Tree(None),
                    n,
                    right: Tree(None),
                }))
            }
            Some(node) if n < node.n => node.left.insert(n),
            Some(node) if n > node.n => node.right.insert(n),
            Some(_) => {}
        }
    }

    fn depth(&self) -> i64 {
        self.0
            .as_ref()
            .map_or(0, |node| 1 + node.left.depth().max(node.right.depth()))
    }

    fn total(&self) -> i64 {
        self.0
            .as_ref()
            .map_or(0, |node| node.left.total() + node.n + node.right.total())
    }
}

fn main() {
    let mut tree = Tree::default();
    for n in wide::numbers(200_000 + wide::input().len(), 42) {
        tree.insert(n);
    }
    print!("{} {}", tree.depth(), tree.total());
}

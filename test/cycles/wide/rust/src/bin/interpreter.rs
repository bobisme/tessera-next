use std::collections::HashMap;

#[derive(Clone, Copy)]
enum Operator {
    Add,
    Multiply,
    Divide,
    Rest,
    Less,
    Equal,
}

enum Expression {
    Number(i64),
    Name(String),
    Both(Operator, Box<Expression>, Box<Expression>),
}

enum Statement {
    Set(String, Expression),
    While(Expression, Vec<Statement>),
    When(Expression, Vec<Statement>, Vec<Statement>),
}
use {Expression::*, Operator::*, Statement::*};

type Names = HashMap<String, i64>;

fn calculate(operator: Operator, a: i64, b: i64) -> Result<i64, String> {
    Ok(match operator {
        Add => a + b,
        Multiply => a * b,
        Divide | Rest if b == 0 => return Err("division by zero".into()),
        Divide => a / b,
        Rest => a % b,
        Less => (a < b) as i64,
        Equal => (a == b) as i64,
    })
}

fn value(expression: &Expression, names: &Names) -> Result<i64, String> {
    match expression {
        Number(n) => Ok(*n),
        Name(name) => names
            .get(name)
            .copied()
            .ok_or_else(|| format!("{name} has no value")),
        Both(operator, a, b) => calculate(*operator, value(a, names)?, value(b, names)?),
    }
}

fn run(names: &mut Names, statements: &[Statement]) -> Result<(), String> {
    for statement in statements {
        match statement {
            Set(name, expression) => {
                let found = value(expression, names)?;
                match names.get_mut(name) {
                    Some(old) => *old = found,
                    None => {
                        names.insert(name.clone(), found);
                    }
                }
            }
            When(condition, yes, no) => run(
                names,
                if value(condition, names)? != 0 {
                    yes
                } else {
                    no
                },
            )?,
            While(condition, body) => {
                while value(condition, names)? != 0 {
                    run(names, body)?;
                }
            }
        }
    }
    Ok(())
}

fn both(operator: Operator, a: Expression, b: Expression) -> Expression {
    Both(operator, Box::new(a), Box::new(b))
}

fn program(limit: i64) -> Vec<Statement> {
    let name = |text: &str| Name(text.into());
    let set = |text: &str, expression| Set(text.into(), expression);
    let step = When(
        both(Equal, both(Rest, name("n"), Number(2)), Number(0)),
        vec![set("n", both(Divide, name("n"), Number(2)))],
        vec![set(
            "n",
            both(Add, both(Multiply, name("n"), Number(3)), Number(1)),
        )],
    );
    vec![
        set("start", Number(1)),
        set("steps", Number(0)),
        While(
            both(Less, name("start"), Number(limit)),
            vec![
                set("n", name("start")),
                While(
                    both(Less, Number(1), name("n")),
                    vec![step, set("steps", both(Add, name("steps"), Number(1)))],
                ),
                set("start", both(Add, name("start"), Number(1))),
            ],
        ),
    ]
}

fn main() {
    let mut names = Names::new();
    match run(&mut names, &program(10000 + wide::input().len() as i64)) {
        Ok(()) => print!("{}", names["steps"]),
        Err(why) => print!("{why}"),
    }
}

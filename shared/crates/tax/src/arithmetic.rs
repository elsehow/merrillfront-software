//! Piecewise-linear tax arithmetic, shared by numeric assessment and the arithmetic bridge.
//! Scalars here are internal algebra; public jurisdiction adapters retain typed currencies.
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    ops::{Div, Mul, Sub},
    rc::Rc,
};

pub trait Scalar:
    Clone + Sub<Output = Self> + Mul<Decimal, Output = Self> + Div<Decimal, Output = Self>
{
    fn constant(value: Decimal) -> Self;
    fn positive(self) -> Self;
}
impl Scalar for Decimal {
    fn constant(value: Decimal) -> Self {
        value
    }
    fn positive(self) -> Self {
        self.max(Decimal::ZERO)
    }
}

#[derive(Clone, Debug)]
pub struct Expression(Rc<Tree>);
#[derive(Debug)]
enum Tree {
    Constant(Decimal),
    Input(String),
    Sub(Expression, Expression),
    Scale(Expression, Decimal),
    Divide(Expression, Decimal),
    Positive(Expression),
}
impl Expression {
    pub fn input(name: &str) -> Self {
        Self(Rc::new(Tree::Input(name.into())))
    }
}
impl Scalar for Expression {
    fn constant(value: Decimal) -> Self {
        Self(Rc::new(Tree::Constant(value)))
    }
    fn positive(self) -> Self {
        if let Tree::Constant(v) = *self.0 {
            return Self::constant(v.max(Decimal::ZERO));
        }
        Self(Rc::new(Tree::Positive(self)))
    }
}
impl Sub for Expression {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        if let (Tree::Constant(a), Tree::Constant(b)) = (&*self.0, &*rhs.0) {
            return Self::constant(*a - *b);
        }
        Self(Rc::new(Tree::Sub(self, rhs)))
    }
}
impl Mul<Decimal> for Expression {
    type Output = Self;
    fn mul(self, rhs: Decimal) -> Self {
        if rhs.is_zero() {
            return Self::constant(Decimal::ZERO);
        }
        if let Tree::Constant(v) = *self.0 {
            return Self::constant(v * rhs);
        }
        Self(Rc::new(Tree::Scale(self, rhs)))
    }
}

impl Div<Decimal> for Expression {
    type Output = Self;
    fn div(self, rhs: Decimal) -> Self {
        assert!(!rhs.is_zero(), "zero arithmetic divisor");
        if let Tree::Constant(v) = *self.0 {
            return Self::constant(v / rhs);
        }
        Self(Rc::new(Tree::Divide(self, rhs)))
    }
}

/// Versioned arithmetic-only wire format. No executable code crosses the boundary.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum Node {
    Constant { value: Decimal },
    Input { name: String },
    Sub { a: usize, b: usize },
    Scale { a: usize, value: Decimal },
    Divide { a: usize, value: Decimal },
    Positive { a: usize },
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Program {
    pub version: u32,
    pub nodes: Vec<Node>,
    pub outputs: BTreeMap<String, usize>,
}
impl Program {
    pub fn compile(outputs: BTreeMap<String, Expression>) -> Self {
        fn visit(
            e: &Expression,
            nodes: &mut Vec<Node>,
            seen: &mut BTreeMap<usize, usize>,
        ) -> usize {
            let key = Rc::as_ptr(&e.0) as usize;
            if let Some(id) = seen.get(&key) {
                return *id;
            }
            let node = match &*e.0 {
                Tree::Constant(value) => Node::Constant { value: *value },
                Tree::Input(name) => Node::Input { name: name.clone() },
                Tree::Sub(a, b) => Node::Sub {
                    a: visit(a, nodes, seen),
                    b: visit(b, nodes, seen),
                },
                Tree::Scale(a, value) => Node::Scale {
                    a: visit(a, nodes, seen),
                    value: *value,
                },
                Tree::Divide(a, value) => Node::Divide {
                    a: visit(a, nodes, seen),
                    value: *value,
                },
                Tree::Positive(a) => Node::Positive {
                    a: visit(a, nodes, seen),
                },
            };
            let id = nodes.len();
            nodes.push(node);
            seen.insert(key, id);
            id
        }
        let mut nodes = Vec::new();
        let mut seen = BTreeMap::new();
        let outputs = outputs
            .into_iter()
            .map(|(k, v)| (k, visit(&v, &mut nodes, &mut seen)))
            .collect();
        Self {
            version: 1,
            nodes,
            outputs,
        }
    }
    pub fn evaluate(
        &self,
        inputs: &BTreeMap<String, Decimal>,
    ) -> Result<BTreeMap<String, Decimal>, String> {
        if self.version != 1 {
            return Err("unsupported arithmetic version".into());
        }
        let mut values: Vec<Decimal> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let at = |i: &usize| {
                values
                    .get(*i)
                    .copied()
                    .ok_or("invalid forward node reference")
            };
            let value = match node {
                Node::Constant { value } => Some(*value),
                Node::Input { name } => Some(
                    *inputs
                        .get(name)
                        .ok_or_else(|| format!("missing input {name}"))?,
                ),
                Node::Sub { a, b } => at(a)?.checked_sub(at(b)?),
                Node::Scale { a, value } => at(a)?.checked_mul(*value),
                Node::Divide { a, value } => at(a)?.checked_div(*value),
                Node::Positive { a } => Some(at(a)?.max(Decimal::ZERO)),
            };
            values.push(value.ok_or("arithmetic overflow or zero divisor")?);
        }
        self.outputs
            .iter()
            .map(|(key, index)| {
                let value = values.get(*index).ok_or("invalid output reference")?;
                Ok((key.clone(), *value))
            })
            .collect()
    }
}

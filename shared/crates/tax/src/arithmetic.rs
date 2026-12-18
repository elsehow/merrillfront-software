//! Piecewise-linear tax arithmetic, shared by numeric assessment and the arithmetic bridge.
//! Scalars here are internal algebra; public jurisdiction adapters retain typed currencies.
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    ops::{Add, Div, Mul, Sub},
    rc::Rc,
};

pub trait Scalar:
    Clone
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Decimal, Output = Self>
    + Div<Decimal, Output = Self>
{
    fn constant(value: Decimal) -> Self;
    fn positive(self) -> Self;
    fn minimum(self, other: Self) -> Self {
        self.clone() - (self - other).positive()
    }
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
    Add(Expression, Expression),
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
impl Add for Expression {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        if let (Tree::Constant(a), Tree::Constant(b)) = (&*self.0, &*rhs.0) {
            return Self::constant(*a + *b);
        }
        Self(Rc::new(Tree::Add(self, rhs)))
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
    Add { a: usize, b: usize },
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
#[derive(Clone, Copy)]
struct ValueAndSlope {
    value: Decimal,
    slope: Decimal,
}

impl ValueAndSlope {
    fn constant(value: Decimal) -> Self {
        Self {
            value,
            slope: Decimal::ZERO,
        }
    }

    fn componentwise(self, rhs: Self, op: fn(Decimal, Decimal) -> Option<Decimal>) -> Option<Self> {
        Some(Self {
            value: op(self.value, rhs.value)?,
            slope: op(self.slope, rhs.slope)?,
        })
    }

    fn scaled(self, rhs: Decimal, op: fn(Decimal, Decimal) -> Option<Decimal>) -> Option<Self> {
        self.componentwise(
            Self {
                value: rhs,
                slope: rhs,
            },
            op,
        )
    }

    fn positive(self) -> Self {
        match self.value.cmp(&Decimal::ZERO) {
            std::cmp::Ordering::Less => Self::constant(Decimal::ZERO),
            std::cmp::Ordering::Equal => Self {
                value: Decimal::ZERO,
                slope: self.slope.max(Decimal::ZERO),
            },
            std::cmp::Ordering::Greater => self,
        }
    }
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
                Tree::Add(a, b) => Node::Add {
                    a: visit(a, nodes, seen),
                    b: visit(b, nodes, seen),
                },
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
        let values = self.evaluate_nodes(inputs, None)?;
        self.outputs
            .iter()
            .map(|(key, index)| {
                let value = values.get(*index).ok_or("invalid output reference")?;
                Ok((key.clone(), value.value))
            })
            .collect()
    }

    /// Slope as one input increases from its supplied value. At a positive
    /// part's kink, propagate the incoming slope only if it is positive.
    pub fn right_slope(
        &self,
        inputs: &BTreeMap<String, Decimal>,
        variable: &str,
        output: &str,
    ) -> Result<Decimal, String> {
        if !inputs.contains_key(variable) {
            return Err(format!("missing slope input {variable}"));
        }
        let index = *self
            .outputs
            .get(output)
            .ok_or_else(|| format!("unknown slope output {output}"))?;
        let values = self.evaluate_nodes(inputs, Some(variable))?;
        Ok(values.get(index).ok_or("invalid output reference")?.slope)
    }

    fn evaluate_nodes(
        &self,
        inputs: &BTreeMap<String, Decimal>,
        variable: Option<&str>,
    ) -> Result<Vec<ValueAndSlope>, String> {
        if self.version != 1 {
            return Err("unsupported arithmetic version".into());
        }
        let mut values: Vec<ValueAndSlope> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let at = |i: &usize| {
                values
                    .get(*i)
                    .copied()
                    .ok_or("invalid forward node reference")
            };
            let value = match node {
                Node::Constant { value } => Some(ValueAndSlope::constant(*value)),
                Node::Input { name } => Some(ValueAndSlope {
                    value: *inputs
                        .get(name)
                        .ok_or_else(|| format!("missing input {name}"))?,
                    slope: if variable == Some(name.as_str()) {
                        Decimal::ONE
                    } else {
                        Decimal::ZERO
                    },
                }),
                Node::Add { a, b } => at(a)?.componentwise(at(b)?, Decimal::checked_add),
                Node::Sub { a, b } => at(a)?.componentwise(at(b)?, Decimal::checked_sub),
                Node::Scale { a, value } => at(a)?.scaled(*value, Decimal::checked_mul),
                Node::Divide { a, value } => at(a)?.scaled(*value, Decimal::checked_div),
                Node::Positive { a } => Some(at(a)?.positive()),
            };
            values.push(value.ok_or("arithmetic overflow or zero divisor")?);
        }
        Ok(values)
    }
}

// Check decimal coefficients before multiplication, so an intermediate cannot
// silently lose low-order digits. This is deliberately bounded; unsupported
// magnitudes return an error instead of a zero or an amplified rounding error.
pub fn exact_nonnegative_product(a: Decimal, b: Decimal) -> Option<Decimal> {
    if a < Decimal::ZERO || b < Decimal::ZERO {
        return None;
    }
    crate::quantity::ExactUnits::from_decimal(a).multiply_decimal_exact(b)
}

/// Check the integer coefficients, rather than rounded inverse subtraction:
/// `(a + b) - a == b` can hold even when adding `b` discarded digits from `a`.
#[cfg(test)]
pub(crate) fn exact_nonnegative_sum(a: Decimal, b: Decimal) -> Option<Decimal> {
    exact_nonnegative_total([a, b])
}

/// Sum custody quantities exactly, independent of lot iteration order. Partial
/// sums may need more decimal digits than the final total. Only the final exact
/// integer coefficient is converted to Decimal; no shares are rounded away.
pub fn exact_nonnegative_total(values: impl IntoIterator<Item = Decimal>) -> Option<Decimal> {
    crate::quantity::ExactUnits::total(values)?.to_decimal()
}

#[cfg(test)]
mod precision_tests {
    use super::*;

    #[test]
    fn right_slope_at_a_kink_depends_on_the_input_direction() {
        let x = Expression::input("x");
        let y = Expression::input("y");
        let program = Program::compile(BTreeMap::from([(
            "half_excess".into(),
            (x - y).positive() / Decimal::TWO,
        )]));
        let mut inputs = BTreeMap::from([("x".into(), Decimal::ONE), ("y".into(), Decimal::ONE)]);
        assert_eq!(
            program.right_slope(&inputs, "x", "half_excess"),
            Ok(Decimal::new(5, 1))
        );
        assert_eq!(
            program.right_slope(&inputs, "y", "half_excess"),
            Ok(Decimal::ZERO)
        );
        inputs.insert("x".into(), Decimal::TWO);
        assert_eq!(
            program.right_slope(&inputs, "y", "half_excess"),
            Ok(Decimal::new(-5, 1))
        );
        inputs.insert("x".into(), Decimal::ZERO);
        assert_eq!(
            program.right_slope(&inputs, "x", "half_excess"),
            Ok(Decimal::ZERO)
        );
        assert!(
            program
                .right_slope(&inputs, "missing", "half_excess")
                .is_err()
        );
        assert!(program.right_slope(&inputs, "x", "missing").is_err());
    }

    #[test]
    fn exact_product_allows_wide_intermediates_but_never_rounding() {
        let a = Decimal::from_str_exact("0.9094947017729282379150390625").unwrap();
        let b = Decimal::from(1_099_511_627_776_u64);
        assert!(a.mantissa().checked_mul(b.mantissa()).is_none());
        let product = Some(Decimal::from(1_000_000_000_000_u64));
        assert_eq!(exact_nonnegative_product(a, b), product);
        assert_eq!(exact_nonnegative_product(b, a), product);
        assert_eq!(
            exact_nonnegative_product(Decimal::new(1, 28), Decimal::new(1, 1)),
            None
        );
        assert_eq!(exact_nonnegative_product(Decimal::MAX, Decimal::TWO), None);
        assert_eq!(exact_nonnegative_product(a, -b), None);
    }

    #[test]
    fn exact_sum_rejects_loss_hidden_by_rounded_subtraction() {
        let small = Decimal::new(1, 28);
        let large = Decimal::from(100_000_000_000_000_u64);
        let rounded = small.checked_add(large).unwrap();
        assert_eq!(rounded - small, large);
        assert_eq!(exact_nonnegative_sum(small, large), None);
        assert_eq!(exact_nonnegative_sum(large, small), None);
        assert_eq!(exact_nonnegative_sum(Decimal::MAX, Decimal::ONE), None);
        assert_eq!(
            exact_nonnegative_sum(small, small),
            Some(small * Decimal::TWO)
        );
        assert_eq!(exact_nonnegative_sum(Decimal::ZERO, large), Some(large));
    }

    #[test]
    fn custody_total_does_not_depend_on_lot_order_or_rounded_partial_sums() {
        let large = Decimal::from(800);
        let a = Decimal::new(6, 26);
        let b = Decimal::new(4, 26);
        assert_eq!(exact_nonnegative_sum(large, a), None);
        let expected = Decimal::from_str_exact("800.0000000000000000000000001").unwrap();
        for values in [
            [large, a, b],
            [large, b, a],
            [a, large, b],
            [b, large, a],
            [a, b, large],
            [b, a, large],
        ] {
            assert_eq!(exact_nonnegative_total(values), Some(expected));
        }
        assert_eq!(exact_nonnegative_total([]), Some(Decimal::ZERO));
        assert_eq!(exact_nonnegative_total([large, -a]), None);
        assert_eq!(exact_nonnegative_total([Decimal::MAX, Decimal::ONE]), None);
    }
}

//! Piecewise-linear tax arithmetic, shared by numeric assessment and solver export.
//! Scalars here are internal algebra; public jurisdiction adapters retain typed currencies.
use rust_decimal::Decimal;
mod allocation;
pub(crate) use allocation::proportional_split_exact;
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

/// Floating arithmetic for bounded Monte Carlo projections. Tax rules remain
/// generic; brokerage assessment and solver coefficients still use Decimal.
#[derive(Clone, Copy, Debug)]
pub struct Float(pub f64);
impl Add for Float {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self(self.0 + rhs.0)
    }
}
impl Sub for Float {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self(self.0 - rhs.0)
    }
}
impl Mul<Decimal> for Float {
    type Output = Self;
    fn mul(self, rhs: Decimal) -> Self {
        Self(self.0 * Self::constant(rhs).0)
    }
}
impl Div<Decimal> for Float {
    type Output = Self;
    fn div(self, rhs: Decimal) -> Self {
        Self(self.0 / Self::constant(rhs).0)
    }
}
impl Scalar for Float {
    fn constant(value: Decimal) -> Self {
        use rust_decimal::prelude::ToPrimitive;
        Self(value.to_f64().expect("finite Decimal coefficient"))
    }
    fn positive(self) -> Self {
        Self(self.0.max(0.0))
    }
}

/// A scalar that writes down what [`Float`] would compute instead of
/// computing it. Every coefficient is converted exactly as `Float` converts
/// it and nothing is folded or reordered, so replaying the record
/// ([`FloatProgram`]) performs `Float`'s own operations.
#[derive(Clone, Debug)]
pub struct Recorded(Rc<Step>);
#[derive(Debug)]
enum Step {
    Input(usize),
    Constant(f64),
    Add(Recorded, Recorded),
    Sub(Recorded, Recorded),
    Scale(Recorded, f64),
    Divide(Recorded, f64),
    Positive(Recorded),
}
impl Recorded {
    pub fn input(index: usize) -> Self {
        Self(Rc::new(Step::Input(index)))
    }
}
impl Add for Recorded {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self(Rc::new(Step::Add(self, rhs)))
    }
}
impl Sub for Recorded {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self(Rc::new(Step::Sub(self, rhs)))
    }
}
impl Mul<Decimal> for Recorded {
    type Output = Self;
    fn mul(self, rhs: Decimal) -> Self {
        Self(Rc::new(Step::Scale(self, Float::constant(rhs).0)))
    }
}
impl Div<Decimal> for Recorded {
    type Output = Self;
    fn div(self, rhs: Decimal) -> Self {
        Self(Rc::new(Step::Divide(self, Float::constant(rhs).0)))
    }
}
impl Scalar for Recorded {
    fn constant(value: Decimal) -> Self {
        Self(Rc::new(Step::Constant(Float::constant(value).0)))
    }
    fn positive(self) -> Self {
        Self(Rc::new(Step::Positive(self)))
    }
}

/// One generic rule under one policy, recorded once and replayed in `f64`.
///
/// The rules of this crate are written once over [`Scalar`]. [`Float`] runs
/// them directly and converts each Decimal coefficient every time it is used,
/// which a Monte Carlo ledger assessing one policy millions of times pays for
/// on every call. Recording runs the rule once over [`Recorded`]; replaying
/// performs the same floating operations on the same converted coefficients,
/// so the outputs are `Float`'s to the last bit. Work that feeds no requested
/// output is left out. The rule's branches may depend on the policy but never
/// on a scalar's value, which the `Scalar` interface cannot observe.
#[derive(Debug, Clone)]
pub struct FloatProgram {
    inputs: usize,
    /// Inputs, then constants, then one cell for each step.
    cells: Vec<f64>,
    steps: Vec<FloatStep>,
    outputs: Vec<u32>,
}
#[derive(Debug, Clone, Copy)]
enum FloatStep {
    Add(u32, u32),
    Sub(u32, u32),
    Scale(u32, f64),
    Divide(u32, f64),
    Positive(u32),
}
impl FloatProgram {
    /// The largest record [`FloatProgram::run`] replays without allocating.
    pub const CELLS: usize = 256;

    /// `outputs` computed by a generic rule from `Recorded::input(0..inputs)`.
    pub fn record(inputs: usize, outputs: &[Recorded]) -> Self {
        // Cell of each constant and step, by the identity of its record.
        fn constants(e: &Recorded, seen: &mut BTreeMap<usize, u32>, cells: &mut Vec<f64>) {
            let key = Rc::as_ptr(&e.0) as usize;
            if seen.contains_key(&key) {
                return;
            }
            match &*e.0 {
                Step::Input(_) => {}
                Step::Constant(value) => {
                    seen.insert(key, cells.len() as u32);
                    cells.push(*value);
                }
                Step::Add(a, b) | Step::Sub(a, b) => {
                    constants(a, seen, cells);
                    constants(b, seen, cells);
                }
                Step::Scale(a, _) | Step::Divide(a, _) | Step::Positive(a) => {
                    constants(a, seen, cells)
                }
            }
        }
        fn visit(
            e: &Recorded,
            inputs: usize,
            seen: &mut BTreeMap<usize, u32>,
            cells: &mut Vec<f64>,
            steps: &mut Vec<FloatStep>,
        ) -> u32 {
            let key = Rc::as_ptr(&e.0) as usize;
            if let Some(cell) = seen.get(&key) {
                return *cell;
            }
            let step = match &*e.0 {
                Step::Input(index) => {
                    assert!(
                        *index < inputs,
                        "a recorded input outside the declared inputs"
                    );
                    return *index as u32;
                }
                Step::Constant(_) => unreachable!("constants are placed first"),
                Step::Add(a, b) => FloatStep::Add(
                    visit(a, inputs, seen, cells, steps),
                    visit(b, inputs, seen, cells, steps),
                ),
                Step::Sub(a, b) => FloatStep::Sub(
                    visit(a, inputs, seen, cells, steps),
                    visit(b, inputs, seen, cells, steps),
                ),
                Step::Scale(a, by) => FloatStep::Scale(visit(a, inputs, seen, cells, steps), *by),
                Step::Divide(a, by) => FloatStep::Divide(visit(a, inputs, seen, cells, steps), *by),
                Step::Positive(a) => FloatStep::Positive(visit(a, inputs, seen, cells, steps)),
            };
            let cell = cells.len() as u32;
            cells.push(0.);
            steps.push(step);
            seen.insert(key, cell);
            cell
        }
        let mut seen = BTreeMap::new();
        let mut cells = vec![0.; inputs];
        let mut steps = Vec::new();
        for e in outputs {
            constants(e, &mut seen, &mut cells);
        }
        let outputs = outputs
            .iter()
            .map(|e| visit(e, inputs, &mut seen, &mut cells, &mut steps))
            .collect();
        assert!(
            cells.len() <= Self::CELLS,
            "a recorded rule of {} cells is larger than FloatProgram::CELLS",
            cells.len()
        );
        Self {
            inputs,
            cells,
            steps,
            outputs,
        }
    }

    /// Replay the record on `inputs` and return the requested outputs in order.
    pub fn run<const N: usize>(&self, inputs: &[f64]) -> [f64; N] {
        assert!(inputs.len() == self.inputs && N == self.outputs.len());
        let mut cells = [0.; Self::CELLS];
        let used = self.cells.len();
        cells[..used].copy_from_slice(&self.cells);
        cells[..self.inputs].copy_from_slice(inputs);
        for (next, step) in (used - self.steps.len()..).zip(&self.steps) {
            cells[next] = match *step {
                FloatStep::Add(a, b) => cells[a as usize] + cells[b as usize],
                FloatStep::Sub(a, b) => cells[a as usize] - cells[b as usize],
                FloatStep::Scale(a, by) => cells[a as usize] * by,
                FloatStep::Divide(a, by) => cells[a as usize] / by,
                FloatStep::Positive(a) => cells[a as usize].max(0.0),
            };
        }
        std::array::from_fn(|i| cells[self.outputs[i] as usize])
    }

    /// Floating operations replayed on each run.
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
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
        if self.version != 1 {
            return Err("unsupported arithmetic version".into());
        }
        let mut values: Vec<Decimal> = Vec::new();
        for node in &self.nodes {
            let at = |i: &usize| {
                values
                    .get(*i)
                    .copied()
                    .ok_or("invalid forward node reference".to_string())
            };
            let v = match node {
                Node::Constant { value } => *value,
                Node::Input { name } => *inputs.get(name).ok_or(format!("missing input {name}"))?,
                Node::Add { a, b } => at(a)? + at(b)?,
                Node::Sub { a, b } => at(a)? - at(b)?,
                Node::Scale { a, value } => at(a)? * *value,
                Node::Divide { a, value } => at(a)?
                    .checked_div(*value)
                    .ok_or("invalid arithmetic division")?,
                Node::Positive { a } => at(a)?.max(Decimal::ZERO),
            };
            values.push(v);
        }
        self.outputs
            .iter()
            .map(|(k, i)| {
                Ok((
                    k.clone(),
                    *values.get(*i).ok_or("invalid output reference")?,
                ))
            })
            .collect()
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

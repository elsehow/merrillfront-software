//! Exact coordinates within one purchase. Local lot custody can fit Decimal
//! while translating its endpoints into the original acquisition does not.
//! These are share coordinates, not money: never round or replenish capacity.
use tax::quantity::ExactUnits;

pub(crate) type ExactSpan = (ExactUnits, ExactUnits);

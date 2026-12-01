//! US capital-loss carryover (IRC §1211(b), §1212(b), §1222). Net short-term
//! and long-term losses net by character, cross-net against the opposite
//! bucket's gain, offset up to $3,000/yr of ordinary income (ST absorbed
//! first, §1211(b)), and carry forward indefinitely retaining ST/LT character
//! (§1212(b)). Loss buckets are stored as POSITIVE magnitudes.
use domain::currency::{Currency, USD};
use rust_decimal::Decimal;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UsCapitalLossCarryover {
    short_term: Currency<USD>,
    long_term: Currency<USD>,
}

impl Default for UsCapitalLossCarryover {
    fn default() -> Self {
        Self::zero()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Apply1212Result {
    pub taxable_st: Currency<USD>, // net ST gain after netting (>= 0; ordinary-rate)
    pub taxable_lt: Currency<USD>, // net LT gain after netting (>= 0; preferential)
    pub ordinary_offset: Currency<USD>, // <= $3,000 capital loss deducted against ordinary
    pub carryover: UsCapitalLossCarryover,
}

impl UsCapitalLossCarryover {
    /// Construct a carryover bank from prior-year ST/LT *loss* magnitudes,
    /// clamped to >= 0. Capital losses carry forward indefinitely retaining
    /// their short-/long-term character (IRC §1212(b), §1222).
    pub fn new(short_term: Currency<USD>, long_term: Currency<USD>) -> Self {
        Self {
            short_term: Currency::new(short_term.amount().max(Decimal::ZERO)),
            long_term: Currency::new(long_term.amount().max(Decimal::ZERO)),
        }
    }

    /// An empty carryover (no prior-year ST or LT loss). The starting point for
    /// a household with no IRC §1212(b) carryforward, and the per-path seed
    /// threaded through the settlement rewriter before any loss year banks in.
    pub fn zero() -> Self {
        Self {
            short_term: Currency::new(Decimal::ZERO),
            long_term: Currency::new(Decimal::ZERO),
        }
    }

    /// Short-term loss carryover magnitude (IRC §1212(b)).
    pub fn short_term(self) -> Currency<USD> {
        self.short_term
    }

    /// Long-term loss carryover magnitude (IRC §1212(b)).
    pub fn long_term(self) -> Currency<USD> {
        self.long_term
    }

    /// Apply one year's already-within-year-netted ST/LT figures (signed
    /// `Currency<USD>`: negative = net loss) plus this carryover. Net by
    /// character (IRC §1222), cross-net loss against the opposite bucket's gain,
    /// offset up to $3,000 of ordinary income with ST absorbed first (IRC
    /// §1211(b)), and carry the remainder forward retaining character (IRC
    /// §1212(b)).
    pub fn apply(self, net_st: Currency<USD>, net_lt: Currency<USD>) -> Apply1212Result {
        self.apply_with_limit(
            net_st,
            net_lt,
            Currency::new(crate::income::loss_cap(
                super::federal::FilingStatus::MarriedJoint,
            )),
        )
    }
    /// IRC §1211(b), §1212(b): the caller supplies the filing/income-limited deduction.
    pub fn apply_with_limit(
        self,
        net_st: Currency<USD>,
        net_lt: Currency<USD>,
        limit: Currency<USD>,
    ) -> Apply1212Result {
        let n = crate::income::netting(
            net_st.amount() - self.short_term.amount(),
            net_lt.amount() - self.long_term.amount(),
            limit.amount(),
        );
        Apply1212Result {
            taxable_st: Currency::new(n.taxable_st),
            taxable_lt: Currency::new(n.taxable_lt),
            ordinary_offset: Currency::new(n.ordinary_offset),
            carryover: Self::new(Currency::new(n.carry_st), Currency::new(n.carry_lt)),
        }
    }
}

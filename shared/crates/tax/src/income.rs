//! Canonical income-tax and loss-account arithmetic (IRC §§1,1211,1212,1411;
//! ITA §§38,111,117,118; BC ITA §§4,4.3). Numeric and symbolic callers share it.
use crate::arithmetic::Scalar;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

pub fn progressive<S: Scalar>(income: S, brackets: &[(Decimal, Decimal)]) -> S {
    let mut total = S::constant(Decimal::ZERO);
    let mut prior = Decimal::ZERO;
    for &(threshold, rate) in brackets {
        total = total + (income.clone() - S::constant(threshold)).positive() * (rate - prior);
        prior = rate;
    }
    total
}

pub struct Netting<S> {
    pub taxable_st: S,
    pub taxable_lt: S,
    pub ordinary_offset: S,
    pub carry_st: S,
    pub carry_lt: S,
}
pub fn netting<S: Scalar>(st: S, lt: S, cap: S) -> Netting<S> {
    let total = st.clone() + lt.clone();
    let taxable_st = st.clone().minimum(total.clone()).positive();
    let taxable_lt = lt.clone().minimum(total.clone()).positive();
    let ordinary_offset = cap.minimum((S::constant(Decimal::ZERO) - total.clone()).positive());
    let carry_total = (S::constant(Decimal::ZERO) - total - ordinary_offset.clone()).positive();
    let carry_st =
        (S::constant(Decimal::ZERO) - st - lt.positive() - ordinary_offset.clone()).positive();
    Netting {
        taxable_st,
        taxable_lt,
        ordinary_offset,
        carry_lt: carry_total - carry_st.clone(),
        carry_st,
    }
}
pub fn ca_loss_bank<S: Scalar>(included: S, bank: S) -> (S, S) {
    (
        (included.clone() - bank.clone()).positive(),
        (bank - included).positive(),
    )
}
pub fn niit<S: Scalar>(magi: S, nii: S, threshold: Decimal, rate: Decimal) -> S {
    (magi - S::constant(threshold))
        .positive()
        .minimum(nii.positive())
        * rate
}
pub fn bpa<S: Scalar>(income: S, max: Decimal, min: Decimal, start: Decimal, end: Decimal) -> S {
    if end <= start {
        return S::constant(max);
    }
    S::constant(max)
        - (income - S::constant(start))
            .positive()
            .minimum(S::constant(end - start))
            * (max - min)
            / (end - start)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UsPolicy {
    pub ordinary: Vec<(Decimal, Decimal)>,
    pub long_term: Vec<(Decimal, Decimal)>,
    pub deduction: Decimal,
    pub loss_cap: Decimal,
    pub niit_threshold: Decimal,
    pub niit_rate: Decimal,
}
pub fn loss_cap(filing: crate::us::federal::FilingStatus) -> Decimal {
    Decimal::from(
        if filing == crate::us::federal::FilingStatus::MarriedSeparate {
            1500
        } else {
            3000
        },
    )
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaPolicy {
    pub federal: Vec<(Decimal, Decimal)>,
    pub bc: Vec<(Decimal, Decimal)>,
    pub inclusion: Decimal,
    pub bpa_max: Decimal,
    pub bpa_min: Decimal,
    pub bpa_start: Decimal,
    pub bpa_end: Decimal,
    pub bc_bpa: Decimal,
}
impl UsPolicy {
    pub fn load(
        filing: crate::us::federal::FilingStatus,
        year: i32,
    ) -> Result<Self, crate::us::federal::UsTaxError> {
        use crate::us::{cap_gains, federal, niit};
        let table = federal::load_brackets(filing, year)?;
        let (niit_threshold, niit_rate) = niit::parameters(filing);
        Ok(Self {
            ordinary: table
                .brackets
                .iter()
                .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
                .collect(),
            long_term: cap_gains::ltcg_brackets_for(filing, year)?,
            deduction: federal::standard_deduction(filing, year)?.amount(),
            loss_cap: loss_cap(filing),
            niit_threshold,
            niit_rate,
        })
    }
}
impl CaPolicy {
    /// Return inputs use federal indexed-CAD units. Express BC thresholds in
    /// those SAME units; do not revalue income, payments or Canadian loss banks.
    pub fn load_at_indices(
        year: i32,
        federal: crate::numeraire::PriceLevel,
        bc: crate::numeraire::PriceLevel,
    ) -> Result<Self, crate::ca::CaTaxError> {
        let mut policy = Self::load(year)?;
        let relative = bc.value() / federal.value();
        for (threshold, _) in &mut policy.bc {
            *threshold *= relative;
        }
        policy.bc_bpa *= relative;
        Ok(policy)
    }

    pub fn load(year: i32) -> Result<Self, crate::ca::CaTaxError> {
        use crate::ca::{self, bc, federal};
        let f = federal::load_brackets(year)?;
        let b = bc::load_brackets(year)?;
        let bpa = &ca::brackets_doc_2026()["basic_personal_amount"];
        let read = |v: &serde_yaml::Value| {
            v.as_i64()
                .map(Decimal::from)
                .ok_or_else(|| ca::CaTaxError::Malformed("missing personal amount".into()))
        };
        Ok(Self {
            federal: f
                .brackets
                .iter()
                .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
                .collect(),
            bc: b
                .brackets
                .iter()
                .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
                .collect(),
            inclusion: ca::cap_gains::inclusion_rate(year)?,
            bpa_max: read(&bpa["max"])?,
            bpa_min: read(&bpa["min"])?,
            bpa_start: read(&bpa["phaseout_start"])?,
            bpa_end: read(&bpa["phaseout_end"])?,
            bc_bpa: read(&bc::brackets_doc_2026()["basic_personal_amount"])?,
        })
    }
}
pub struct UsIncome<S> {
    pub ordinary_tax: S,
    pub lt_tax: S,
    pub niit: S,
    pub magi: S,
    pub nii: S,
    pub ordinary_taxable: S,
    pub lt_taxable: S,
}
/// Compute tax on already-netted income. `deduction` includes the caller's
/// allowed standard/itemized deduction. Unused deduction shelters preferential income.
pub fn us_income<S: Scalar>(
    ordinary: S,
    preferential: S,
    nii: S,
    deduction: S,
    p: &UsPolicy,
) -> UsIncome<S> {
    let ordinary_taxable = (ordinary.clone() - deduction.clone()).positive();
    let lt_taxable = (preferential.clone() - (deduction - ordinary.clone()).positive()).positive();
    let ordinary_tax = progressive(ordinary_taxable.clone(), &p.ordinary);
    let lt_tax = progressive(ordinary_taxable.clone() + lt_taxable.clone(), &p.long_term)
        - progressive(ordinary_taxable.clone(), &p.long_term);
    let magi = ordinary + preferential;
    let niit = niit(magi.clone(), nii.clone(), p.niit_threshold, p.niit_rate);
    UsIncome {
        ordinary_tax,
        lt_tax,
        niit,
        magi,
        nii,
        ordinary_taxable,
        lt_taxable,
    }
}
pub struct UsAccount<S> {
    pub income: UsIncome<S>,
    pub net: Netting<S>,
}
/// Ordinary income excludes investment distributions, supplied separately.
pub fn us_account<S: Scalar>(
    salary: S,
    distributions: S,
    qualified: S,
    st: S,
    lt: S,
    p: &UsPolicy,
) -> UsAccount<S> {
    us_return(
        salary + distributions.clone() - qualified.clone(),
        qualified,
        distributions,
        st,
        lt,
        S::constant(p.deduction),
        p,
    )
}
/// IRC §§1211(b),1212(b), Schedule D carryover worksheet: the deduction
/// reduces AGI, but only the loss absorbed by income consumes the loss bank.
#[allow(clippy::too_many_arguments)]
pub fn us_return<S: Scalar>(
    ordinary: S,
    qualified: S,
    investment: S,
    st: S,
    lt: S,
    deduction: S,
    p: &UsPolicy,
) -> UsAccount<S> {
    let absorbed = S::constant(p.loss_cap)
        .minimum((ordinary.clone() + qualified.clone() - deduction.clone()).positive());
    let retained = netting(st.clone(), lt.clone(), absorbed);
    let mut net = netting(st, lt, S::constant(p.loss_cap));
    net.carry_st = retained.carry_st;
    net.carry_lt = retained.carry_lt;
    let income = us_income(
        ordinary + net.taxable_st.clone() - net.ordinary_offset.clone(),
        net.taxable_lt.clone() + qualified,
        (investment + net.taxable_st.clone() + net.taxable_lt.clone()
            - net.ordinary_offset.clone())
        .positive(),
        deduction,
        p,
    );
    UsAccount { income, net }
}

/// [`us_account`] for one policy, recorded once: what [`Float`] returns for
/// ordinary tax, long-term tax, NIIT and the two carried losses.
///
/// [`Float`]: crate::arithmetic::Float
#[derive(Debug, Clone)]
pub struct UsFloatAccount(crate::arithmetic::FloatProgram);
impl UsFloatAccount {
    pub fn new(p: &UsPolicy) -> Self {
        use crate::arithmetic::{FloatProgram, Recorded};
        let x = |i| Recorded::input(i);
        let a = us_account(x(0), x(1), x(2), x(3), x(4), p);
        Self(FloatProgram::record(
            5,
            &[
                a.income.ordinary_tax,
                a.income.lt_tax,
                a.income.niit,
                a.net.carry_st,
                a.net.carry_lt,
            ],
        ))
    }

    /// Ordinary tax, long-term tax, NIIT, carried short-term loss and
    /// carried long-term loss, for the arguments of [`us_account`].
    pub fn assess(
        &self,
        salary: f64,
        distributions: f64,
        qualified: f64,
        st: f64,
        lt: f64,
    ) -> [f64; 5] {
        self.0.run(&[salary, distributions, qualified, st, lt])
    }
}

pub struct CaIncome<S> {
    pub federal: S,
    pub bc: S,
}
/// Net income precedes the prior-year capital-loss deduction (BPA phaseout).
pub fn ca_income<S: Scalar>(taxable: S, net_income: S, p: &CaPolicy) -> CaIncome<S> {
    let fed_credit = bpa(net_income, p.bpa_max, p.bpa_min, p.bpa_start, p.bpa_end)
        * p.federal.first().map(|x| x.1).unwrap_or_default();
    let federal = (progressive(taxable.clone(), &p.federal) - fed_credit).positive();
    let bc = (progressive(taxable, &p.bc)
        - S::constant(p.bc_bpa * p.bc.first().map(|x| x.1).unwrap_or_default()))
    .positive();
    CaIncome { federal, bc }
}
/// Federal alternative-minimum-tax rate (ITA §127.51, taxation years after 2023).
pub const CA_MINIMUM_TAX_RATE: Decimal = Decimal::from_parts(205, 0, 0, false, 3);

/// Minimum tax payable in excess of regular tax for one year.
pub struct CaMinimumTax<S> {
    pub federal: S,
    pub bc: S,
}
/// Alternative minimum tax above regular federal tax (ITA §§127.5–127.55).
///
/// Adjusted taxable income restores the excluded fraction of a net capital
/// gain (§127.52(1)(d)) while the prior-year loss deduction stays at the
/// amount actually claimed (§127.52(1)(i)), so a carried-forward loss
/// shelters only half of a gain here. The exemption is the start of the
/// second-highest federal bracket (§127.53) and half the basic personal
/// credit is allowed (§127.531). BC charges its lowest rate over the federal
/// lowest rate times the federal excess (BC ITA §4.6).
///
/// Unsupported: the §120.2 seven-year carryover credit, dividend gross-up and
/// credit adjustments, and other preference items. Callers decide whether the
/// excess is a cost (departure) or a prepayment (continuing resident).
pub fn ca_minimum_tax<S: Scalar>(
    taxable: S,
    net_income: S,
    gain: S,
    regular_federal: S,
    p: &CaPolicy,
) -> CaMinimumTax<S> {
    let lowest = p.federal.first().map(|x| x.1).unwrap_or_default();
    let exemption = match p.federal.len() {
        0 | 1 => Decimal::ZERO,
        n => p.federal[n - 2].0,
    };
    let adjusted = taxable + gain.positive() * (Decimal::ONE - p.inclusion);
    let credit =
        bpa(net_income, p.bpa_max, p.bpa_min, p.bpa_start, p.bpa_end) * (lowest / Decimal::TWO);
    let minimum = (adjusted - S::constant(exemption)).positive() * CA_MINIMUM_TAX_RATE - credit;
    let federal = (minimum - regular_federal).positive();
    let share = if lowest > Decimal::ZERO {
        p.bc.first().map(|x| x.1).unwrap_or_default() / lowest
    } else {
        Decimal::ZERO
    };
    CaMinimumTax {
        bc: federal.clone() * share,
        federal,
    }
}
pub struct CaAccount<S> {
    pub income: CaIncome<S>,
    pub minimum_tax: CaMinimumTax<S>,
    pub taxable_gain: S,
    pub bank: S,
    pub included: S,
}
pub fn ca_account<S: Scalar>(ordinary: S, gain: S, bank: S, p: &CaPolicy) -> CaAccount<S> {
    let included = gain.clone() * p.inclusion;
    let (taxable_gain, bank) = ca_loss_bank(included.clone(), bank);
    let taxable = (ordinary.clone() + taxable_gain.clone()).positive();
    let net_income = ordinary + included.clone().positive();
    let income = ca_income(taxable.clone(), net_income.clone(), p);
    let minimum_tax = ca_minimum_tax(taxable, net_income, gain, income.federal.clone(), p);
    CaAccount {
        income,
        minimum_tax,
        taxable_gain,
        bank,
        included,
    }
}

/// [`ca_account`] for one policy, recorded once: what [`Float`] returns for
/// federal tax, British Columbia tax and the loss bank. The minimum tax is
/// not requested and is not computed.
///
/// [`Float`]: crate::arithmetic::Float
#[derive(Debug, Clone)]
pub struct CaFloatAccount(crate::arithmetic::FloatProgram);
impl CaFloatAccount {
    pub fn new(p: &CaPolicy) -> Self {
        use crate::arithmetic::{FloatProgram, Recorded};
        let x = |i| Recorded::input(i);
        let a = ca_account(x(0), x(1), x(2), p);
        Self(FloatProgram::record(
            3,
            &[a.income.federal, a.income.bc, a.bank],
        ))
    }

    /// Federal tax, British Columbia tax and the loss bank, for the
    /// arguments of [`ca_account`].
    pub fn assess(&self, ordinary: f64, gain: f64, bank: f64) -> [f64; 3] {
        self.0.run(&[ordinary, gain, bank])
    }
}

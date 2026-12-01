//! US principal-residence gain arithmetic. Eligibility is supplied explicitly
//! by the residence/ownership history adapter, never inferred from filing status
//! alone. IRS Publication 523, Eligibility Test and Figuring Gain or Loss:
//! https://www.irs.gov/publications/p523
//!
//! This is the fully personal-use, no-depreciation case. Partial exclusions,
//! nonqualified use, business depreciation and debt-side FX are separate inputs
//! or unsupported domains; this function must not fabricate their eligibility.
pub mod archive;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exclusion {
    None,
    QualifiedIndividual,
    QualifiedJointOrSurvivingSpouse,
}
impl Exclusion {
    /// Full limits under IRC §121(b)(1), (2), and (4); eligibility is explicit.
    pub fn dollars(self) -> f64 {
        match self {
            Self::None => 0.,
            Self::QualifiedIndividual => 250_000.,
            Self::QualifiedJointOrSurvivingSpouse => 500_000.,
        }
    }
}

/// Amount realized is net of selling expenses, BEFORE mortgage repayment.
/// Basis includes only supported capitalizable costs and basis adjustments.
/// Personal-use losses are not deductible. Classification as short/long-term
/// and exclusion eligibility belong to the caller's dated ownership history.
/// IRC §1001(a)-(b), §121 and §165(c) govern gain, exclusion and personal losses.
pub fn taxable_gain(
    amount_realized_usd: f64,
    adjusted_basis_usd: f64,
    exclusion: Exclusion,
) -> f64 {
    assert!(
        [amount_realized_usd, adjusted_basis_usd]
            .iter()
            .all(|x| x.is_finite() && *x >= 0.)
    );
    (amount_realized_usd - adjusted_basis_usd - exclusion.dollars()).max(0.)
}

/// Supported continuation: equal spousal joint ownership, continuous exclusive
/// principal-residence use, then sole ownership by the surviving spouse. No
/// remarriage, business use, partial exclusion or prior unreported exclusion.
/// Month indices are first-of-month dates from the common simulation origin.
#[derive(Clone, Debug, PartialEq)]
pub struct Residence {
    pub opened: usize,
    portions: Vec<Portion>,
    spouse_death: Option<usize>,
}
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Portion {
    share: f64,
    basis_usd: f64,
    inherited: bool,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SaleAssessment {
    pub adjusted_basis_usd: f64,
    pub exclusion_used_usd: f64,
    pub taxable_short_usd: f64,
    pub taxable_long_usd: f64,
}
impl Residence {
    /// Record cost basis under IRC §1012 for the explicitly assumed ownership.
    pub fn purchase(month: usize, capital_basis_usd: f64, spouses_alive: usize) -> Self {
        assert!(capital_basis_usd.is_finite() && capital_basis_usd >= 0.);
        assert!((1..=2).contains(&spouses_alive));
        Self {
            opened: month,
            portions: (0..spouses_alive)
                .map(|_| Portion {
                    share: 1. / spouses_alive as f64,
                    basis_usd: capital_basis_usd / spouses_alive as f64,
                    inherited: false,
                })
                .collect(),
            spouse_death: None,
        }
    }
    /// Equal joint tenancy: retain the survivor's own half basis and replace the
    /// inherited half with its date-of-death value (a step DOWN is also possible).
    /// This is not the community-property full-basis adjustment.
    /// IRC §1014(a), (b)(9) and §2040(b) govern the inherited joint interest.
    pub fn inherit_spousal_half(&mut self, month: usize, whole_home_value_usd: f64) {
        assert!(month >= self.opened && self.spouse_death.is_none());
        assert!(whole_home_value_usd.is_finite() && whole_home_value_usd >= 0.);
        assert_eq!(
            self.portions.len(),
            2,
            "inheritance requires the joint home"
        );
        self.portions[1] = Portion {
            share: 0.5,
            basis_usd: whole_home_value_usd * 0.5,
            inherited: true,
        };
        self.spouse_death = Some(month);
    }
    /// Sum retained cost and inherited basis under IRC §1012 and §1014.
    pub fn basis_usd(&self) -> f64 {
        self.portions.iter().map(|p| p.basis_usd).sum()
    }
    /// Evaluate the dated full-exclusion tests for this supported continuation.
    /// An early/distress sale receives no invented partial exclusion. A survivor
    /// receives the joint limit only within two years AND when the joint home
    /// already met the two-year ownership/use test before the spouse's death.
    /// IRC §121(a), (b)(2)-(4), (d)(2); holding periods under §1222 and §1223(9).
    pub fn assess(
        &self,
        month: usize,
        amount_realized_usd: f64,
        last_exclusion_month: Option<usize>,
    ) -> SaleAssessment {
        assert!(month >= self.opened);
        assert!(last_exclusion_month.is_none_or(|m| m <= month));
        let elapsed = month - self.opened;
        let repeat_ok = last_exclusion_month.is_none_or(|m| month - m >= 24);
        let exclusion = if elapsed < 24 || !repeat_ok {
            Exclusion::None
        } else if self.portions.len() == 2 && self.spouse_death.is_none()
            || self.spouse_death.is_some_and(|d| {
                month - d <= 24
                    && d - self.opened >= 24
                    && last_exclusion_month.is_none_or(|m| m <= d && d - m >= 24)
            })
        {
            Exclusion::QualifiedJointOrSurvivingSpouse
        } else {
            Exclusion::QualifiedIndividual
        };
        let basis = self.basis_usd();
        let gross_gain = (amount_realized_usd - basis).max(0.);
        let taxable = taxable_gain(amount_realized_usd, basis, exclusion);
        // No full exclusion is available on a home acquired within one year.
        // Allocate proceeds to each interest and use ITS basis: the inherited
        // interest is long-term, while the survivor's original interest is not.
        // An unrealized/personal-use loss cannot be deducted from another
        // interest's taxable gain.
        let (short, long) = if elapsed <= 12 {
            self.portions.iter().fold((0., 0.), |(short, long), p| {
                let gain = (amount_realized_usd * p.share - p.basis_usd).max(0.);
                if p.inherited {
                    (short, long + gain)
                } else {
                    (short + gain, long)
                }
            })
        } else {
            (0., taxable)
        };
        SaleAssessment {
            adjusted_basis_usd: basis,
            exclusion_used_usd: gross_gain - taxable,
            taxable_short_usd: short,
            taxable_long_usd: long,
        }
    }
}

#[cfg(test)]
mod residence_tests {
    use super::*;
    #[test]
    fn survivor_basis_retains_own_half_and_revalues_only_inherited_half() {
        let mut home = Residence::purchase(0, 1_000_000., 2);
        home.inherit_spousal_half(60, 1_600_000.);
        assert_eq!(home.basis_usd(), 1_300_000.);
        let soon = home.assess(72, 2_000_000., None);
        assert_eq!(soon.exclusion_used_usd, 500_000.);
        assert_eq!(soon.taxable_long_usd, 200_000.);
        let later = home.assess(85, 2_000_000., None);
        assert_eq!(later.exclusion_used_usd, 250_000.);
        assert_eq!(later.taxable_long_usd, 450_000.);
    }
    #[test]
    fn recent_purchase_or_exclusion_cannot_claim_the_joint_limit() {
        let home = Residence::purchase(0, 1_000_000., 2);
        assert_eq!(
            home.assess(12, 1_100_000., None).taxable_short_usd,
            100_000.
        );
        assert_eq!(home.assess(13, 1_100_000., None).taxable_long_usd, 100_000.);
        assert_eq!(home.assess(24, 1_100_000., None).taxable_long_usd, 0.);
        assert_eq!(
            home.assess(36, 1_100_000., Some(13)).taxable_long_usd,
            100_000.
        );
        let mut early_loss = Residence::purchase(0, 1_000_000., 2);
        early_loss.inherit_spousal_half(12, 800_000.);
        assert_eq!(early_loss.basis_usd(), 900_000.);
        assert_eq!(
            early_loss.assess(24, 1_500_000., None).exclusion_used_usd,
            250_000.
        );
    }
}

#[cfg(test)]
mod early_inheritance_tests {
    use super::*;
    #[test]
    fn inherited_gain_is_long_term_and_original_interest_keeps_its_basis() {
        let mut home = Residence::purchase(0, 1_000_000., 2);
        home.inherit_spousal_half(6, 1_400_000.);
        let sale = home.assess(10, 1_600_000., None);
        assert_eq!(sale.taxable_short_usd, 300_000.);
        assert_eq!(sale.taxable_long_usd, 100_000.);
        assert_eq!(sale.exclusion_used_usd, 0.);
        // A fall from the inherited value is a personal-use loss, not a
        // deduction against appreciation on the survivor's original interest.
        let loss = home.assess(10, 1_200_000., None);
        assert_eq!(loss.taxable_short_usd, 100_000.);
        assert_eq!(loss.taxable_long_usd, 0.);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exclusion_requires_explicit_eligibility_and_personal_loss_is_not_deductible() {
        assert_eq!(
            taxable_gain(1_700_000., 1_000_000., Exclusion::None),
            700_000.
        );
        assert_eq!(
            taxable_gain(1_700_000., 1_000_000., Exclusion::QualifiedIndividual),
            450_000.
        );
        assert_eq!(
            taxable_gain(
                1_700_000.,
                1_000_000.,
                Exclusion::QualifiedJointOrSurvivingSpouse
            ),
            200_000.
        );
        assert_eq!(taxable_gain(900_000., 1_000_000., Exclusion::None), 0.);
        assert_eq!(
            taxable_gain(
                1_500_000.,
                1_000_000.,
                Exclusion::QualifiedJointOrSurvivingSpouse
            ),
            0.
        );
    }
}

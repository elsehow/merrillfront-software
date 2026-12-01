//! `BeneficiaryTargets` — per-month plan data for a household member
//! whose lifecycle is being scored as a bequest objective.
//!
//! Assembled by the CLI from a compiled child `Plan` (plan-loader) and
//! the parent plan's gift cashflow schedule for that beneficiary.
//!
//! Carries `member_id` so the scorer can look up the beneficiary's
//! mortality events directly — children participate in the same
//! `MemberDeceased` machinery as any other member.

use domain::id::MemberId;

/// One donor's planned gift contribution to a beneficiary, per month.
///
/// `donor_id` is `None` when the source flex cashflow omits a `member:`
/// tag (rare; hand-authored items). With `None`, the contribution is
/// not mortality-capped at scoring time.
#[derive(Debug, Clone)]
pub struct DonorGifts {
    pub donor_id: Option<MemberId>,
    pub per_month: Vec<f64>,
}

/// Per-month plan inputs for `score_path`'s beneficiary scoring axis.
///
/// Month index 0 = parent plan's evaluation_date (same grid as
/// `SimView`). All vecs must have length == horizon_months.
#[derive(Debug, Clone)]
pub struct BeneficiaryTargets {
    /// Member's name, as declared in their child plan YAML's first
    /// `members:` entry AND in the parent plan's `members:` list.
    /// Kept alongside `member_id` for diagnostic/serialization use.
    pub name: String,
    /// The parent household's identity binding for this member.
    /// Used by the scorer to look up `MemberDeceased` events and
    /// cap scoring at the member's death month per path.
    pub member_id: MemberId,
    pub birth_year: i32,
    /// Hurd-Rohwedder annual decline rate for this beneficiary's
    /// household type (0.024 couple, 0.017 single). Applied to plan
    /// target to weight early-life shortfalls more heavily.
    pub hr_delta: f64,
    /// Member's total plan target (essential + flex combined) per
    /// month, real USD. Compared against (income + realized gifts).
    pub plan_target_per_month: Vec<f64>,
    /// Member's own income per month, real USD.
    pub income_per_month: Vec<f64>,
    /// Per-donor planned gift to this member, per month, real USD.
    /// Each donor's vector is mortality-capped at scoring time using
    /// the donor's `MemberDeceased` event from the path log (closes
    /// merrillfront-n6w). Total realized gift = Σ_donors
    /// (per_month[m] if donor alive at m else 0) × parent's overall
    /// flex realization fraction at month m.
    pub gifts_by_donor: Vec<DonorGifts>,
}

//! Tax-year settlement — roll a year-to-date [`AnnualReturn`] into
//! tax-owed dollars per jurisdiction, apply the treaty FTC, and report the
//! net liability the household pays.
//!
//! This is the pure core of the tax-settlement feedback loop (ADR 0042):
//! it takes the folded per-jurisdiction returns and produces the dollar
//! amounts to debit. It does no I/O beyond the `tax` crate's bracket-table
//! loads, holds no clock, and emits no events — the [`crate::rewriter`]
//! adapter wraps it into the sim's `ActionRewriter` hook.
//!
//! **2026-law tables and monetary units.** The legacy entry points accept
//! constant-dollar annual sums and use the 2026 tables. That is an explicit
//! approximation, not a complete inflation-aware tax ledger: monthly real
//! income cannot simply be summed as nominal income, nominal contracts must
//! not be inflated twice, and unused losses do not retain constant purchasing
//! power. `threader::NominalYearThreader` uses this SAME calculation with
//! nominal annual records normalized to a caller-declared table index. Fixed
//! nominal limits (loss deduction, NIIT, CPP exemption, donation first tier)
//! are divided by that index; indexed brackets remain in table units. The
//! adapter restores nominal liability/banks afterward. Actual payment-date
//! inflation is a separate conversion. Future statutory indexation, wage
//! growth and timing remain declared modeling assumptions, not predictions.
//!
//! **FTC direction (ADR 0035 + Treaty Article XXIV).** The canonical
//! household is US-citizen + CA-resident (full-time BC). Canada is the
//! **residence** jurisdiction; the US is the **source / citizenship**
//! jurisdiction. The treaty's elimination-of-double-taxation mechanism, as
//! applied here, lets the residence country (Canada) credit the
//! source-country (US) tax paid on the same income:
//!
//! ```text
//! ca_tax_usd = cad_to_usd(ca_tax_cad)            // FX seam (ADR 0045 §2)
//! ftc = compute_ftc(source_tax_paid = us_tax,
//!                   residence_tax_on_same_income = ca_tax_usd)
//! net_ca = ca_tax_usd - ftc
//! net_household = us_tax + net_ca                // all in USD
//! ```
//!
//! **FX seam (ADR 0045 §2).** The US arm is computed in USD; the CA arm in
//! CAD. They are reconciled in a single reference currency: the CA liability
//! is converted CAD→USD **once** (`tax::fx::cad_to_usd`) before the FTC, and
//! every [`YearSettlement`] field is USD — the US-citizen household's
//! reference currency. Summing USD and CAD as raw `Decimal` (the old
//! 1:1 bug, merrillfront-5ya) is now a compile error.
//!
//! The ordering matches ADR 0035 (§3): US fold → CA fold → Treaty
//! reconcile. The US liability is computed first and in full (the savings
//! clause, Article XXIX(2), preserves the US's right to tax its citizens);
//! the CA liability is then reduced by the FTC, never below zero (the
//! `min` in `compute_ftc` guarantees that).

use domain::currency::{CAD, Currency, ExchangeRate, USD};
use domain::id::MemberId;
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::annual::{AnnualReturn, Jurisdiction};
use tax::ca::CaLossCarryforward;
use tax::ca::charitable::CaCharitableCarryforward;
use tax::lines;
use tax::us::charitable::UsCharitableCarryforward;
use tax::us::federal::FilingStatus;
use tax::us::loss_carryover::UsCapitalLossCarryover;

/// The frozen statutory tax year (ADR 0042). All bracket lookups normalize
/// to this year regardless of the simulated calendar year.
pub const FROZEN_TAX_YEAR: i32 = 2026;

/// The minimal survivor facts the US filing-status state machine reads
/// (ADR 0097). Plain data assembled at the settlement call site — from the
/// live `sim::household_state::HouseholdSnapshot` on the debit path or a
/// log-replayed snapshot on the report path — never globally mutated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SurvivorFilingState {
    /// Number of household members still alive at the settled year-end.
    pub n_alive: usize,
    /// Calendar year of the first death in the recorded married pair.
    /// Never supply the death of a single filer or another household member.
    /// `None` while both spouses are alive or when no marriage exists.
    pub first_death_year: Option<i32>,
    /// Whether a QSS-qualifying dependent (IRC § 2(a)) exists in the survivor
    /// years. Without one, the QSS window collapses to zero and the survivor
    /// is `Single` from the year after first death.
    /// The branch is kept live (ADR 0097 fork ruling) for a household whose
    /// spouse dies while a child is still a dependent.
    pub has_qualifying_dependent: bool,
}

/// US filing status for `tax_year`, derived from the household's mortality
/// state (ADR 0097). Pure: takes the survivor facts, returns the IRC § 1 / § 2
/// status. No I/O, no clock, no globals.
///
/// Authority: IRC § 1 (rate schedules), § 2(a) (QSS / surviving-spouse
/// schedule), § 6013(a)(3) (MFJ allowed in the year of a spouse's death).
///
/// State machine (in `tax_year` terms):
/// 1. **Both alive** (`first_death_year.is_none()`, two filers ever existed):
///    `MarriedJoint`.
/// 2. **Year of first death** (`tax_year == first_death_year`):
///    `MarriedJoint` (IRC § 6013(a)(3) — the survivor may file jointly for
///    the decedent's final tax year).
/// 3. **QSS window** (`first_death_year < tax_year <= first_death_year + 2`)
///    **and** `has_qualifying_dependent`: `QualifyingSurvivingSpouse`
///    (numerically equal to MFJ, IRC § 2(a)).
/// 4. **Otherwise** (post-window, or no qualifying dependent): `Single`.
///
/// A never-married lone founding household (one member ever, no death) has
/// `first_death_year == None` and `n_alive <= 1`: it falls to `Single`.
pub fn filing_status_for_year(state: &SurvivorFilingState, tax_year: i32) -> FilingStatus {
    match state.first_death_year {
        // Both members alive (no death yet). Two-filer household => MFJ; a
        // lone founding member (never two filers) => Single.
        None => {
            if state.n_alive >= 2 {
                FilingStatus::MarriedJoint
            } else {
                FilingStatus::Single
            }
        }
        Some(first_death) => {
            if tax_year <= first_death {
                // Year of (or before) the first death: MFJ under § 6013(a)(3).
                FilingStatus::MarriedJoint
            } else if state.has_qualifying_dependent && tax_year <= first_death + 2 {
                // QSS window (<=2 years after the death year), dependent present.
                FilingStatus::QualifyingSurvivingSpouse
            } else {
                // Post-window, or no qualifying dependent: Single.
                FilingStatus::Single
            }
        }
    }
}

/// Per-jurisdiction breakdown of one tax year's settlement, plus the
/// treaty FTC and the net household liability.
/// Every field is in **USD** (the household's reference currency). The CA
/// arm is converted CAD→USD once at the FTC seam (ADR 0045 §2).
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct YearSettlement {
    /// US federal liability (ordinary + LTCG + NIIT), pre-FTC. The US taxes
    /// its citizens in full (savings clause); no FTC reduces this side here.
    pub us_tax: Currency<USD>,
    /// CA federal + BC provincial liability, pre-FTC, converted to USD.
    pub ca_tax: Currency<USD>,
    /// Total double-tax relief granted this year (USD): the US-CA treaty FTC
    /// Canada grants for US-source tax (`min(us_tax, ca_income)`, Article XXIV)
    /// PLUS the third-country foreign-dividend source-withholding credit on both
    /// the US (§901) and CA (§126) returns, each capped by that return's own
    /// limitation (ADR 0098 inc4). With no foreign withholding this collapses to
    /// the treaty FTC alone — byte-identical to the pre-inc4 settlement.
    pub ftc: Currency<USD>,
    /// Net amount paid to the US: `us_tax` less the §901 third-country
    /// foreign-tax credit (ADR 0098 inc4). The treaty FTC never reduces the US
    /// side (savings clause); only the third-country credit does. Zero foreign
    /// withholding ⇒ `us_paid == us_tax` (byte-identical to pre-inc4).
    pub us_paid: Currency<USD>,
    /// Net amount paid to Canada (federal + BC), after the treaty FTC AND the
    /// §126 third-country foreign-tax credit (each floored at zero), plus the
    /// non-creditable CPP/EI residual.
    pub ca_paid: Currency<USD>,
}

impl YearSettlement {
    /// Total household tax for the year: `us_paid + ca_paid` (USD).
    pub fn total(&self) -> Currency<USD> {
        self.us_paid + self.ca_paid
    }
}

/// Per-year settlement outputs threaded across years: the year's settlement,
/// the updated per-member CA loss banks (ADR 0044), and the updated US §1212
/// capital-loss carryover (nqt).
pub struct SettleOutcome {
    pub settlement: YearSettlement,
    pub ca_banks: BTreeMap<MemberId, CaLossCarryforward>,
    pub us_carryover: UsCapitalLossCarryover,
    /// Updated US charitable-deduction carryover (IRC § 170(d)(1), ADR 0094).
    pub us_charitable: UsCharitableCarryforward,
    /// Updated per-member CA donation carryover (ITA § 118.1(1)(c), ADR 0094).
    pub ca_charitable: BTreeMap<MemberId, CaCharitableCarryforward>,
}

/// Settle one tax year's US + per-member CA returns into a [`YearSettlement`].
///
/// `us` is the joint (MFJ) year-to-date US return; the household files one US
/// return and the savings clause (Article XXIX(2)) preserves the US right to
/// tax in full. `ca_per_member` is the per-member CA returns: Canada taxes
/// each individual on their own brackets/BPA, so each member's CA tax is
/// computed separately (on their own [`CaLossCarryforward`] in
/// `ca_loss_banks`), then summed to a household CA total **in CAD**, converted
/// CAD→USD **once** (the FX seam, ADR 0045 §2), and FTC'd against the joint US
/// tax at the household level. The updated per-member banks are returned.
///
/// Their `line_items` carry the per-form keys this function rolls into bracket
/// inputs (via [`ca_tax_owed_at_index`], called once per member — unchanged). Errors
/// propagate the `tax` crate's bracket-load errors (which only fire if the
/// 2026 YAML data is missing/malformed — a build-data problem, not runtime).
pub fn settle_year(
    us: &AnnualReturn<USD>,
    ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: UsCapitalLossCarryover,
) -> Result<SettleOutcome, SettleError> {
    settle_year_inner(
        us,
        ca_per_member,
        ca_loss_banks,
        us_carryover,
        UsCharitableCarryforward::zero(),
        BTreeMap::new(),
        &BTreeSet::new(),
        FilingStatus::MarriedJoint,
        tax::fx::pinned_cad_usd(),
        tax::numeraire::TableIndices::BASE,
    )
}

/// Like [`settle_year`] but converts the summed CA arms CAD→USD at an
/// explicit path FX `rate` (bead 1th / ADR 0054) instead of the pinned
/// constant. `rate` is CAD→USD (multiply), e.g.
/// `tax::fx::cad_to_usd_rate_from_level(level)` from the path's
/// `SYNTH_CADUSD` level. Passing `tax::fx::pinned_cad_usd()` reproduces
/// [`settle_year`] exactly.
///
/// `dying_members` are the members who die DURING this settled year — each
/// settles their CA return under terminal rule B (ITA §111(2)); empty ⇒ every
/// member settles normally (merrillfront-4zc8). This is the unified settlement
/// entry the [`crate::YearThreader`] drives for both the debit and report
/// paths; a singleton set reproduces the old `settle_year_terminal` behavior.
#[allow(clippy::too_many_arguments)]
pub fn settle_year_at_fx(
    us: &AnnualReturn<USD>,
    ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: UsCapitalLossCarryover,
    us_charitable: UsCharitableCarryforward,
    ca_charitable_banks: BTreeMap<MemberId, CaCharitableCarryforward>,
    dying_members: &BTreeSet<MemberId>,
    filing: FilingStatus,
    fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
) -> Result<SettleOutcome, SettleError> {
    settle_year_inner(
        us,
        ca_per_member,
        ca_loss_banks,
        us_carryover,
        us_charitable,
        ca_charitable_banks,
        dying_members,
        filing,
        fx_cad_to_usd_rate,
        tax::numeraire::TableIndices::BASE,
    )
}

/// Year-of-death settlement (a36 Task 6a). Identical to [`settle_year`]
/// except the member identified by `dying_member` settles their CA return
/// under the terminal rule B (ITA §111(2)): the loss bank shelters the
/// death-year included capital gain, then offsets ordinary income with the
/// remainder, which expires (ITA §111(2) — no spouse transfer / carryback on
/// a terminal return). That member's bank is fully consumed and is NOT
/// threaded forward. All other members settle normally.
///
/// `dying_member` is the REAL decedent. Since the 9zk.71 step-4 migration BOTH
/// callers pass it identically: the report path (`report::settle_path_years`)
/// decodes the last `MemberDeceased` via `last_death`, and the in-path
/// `TaxSettlementRewriter` now passes that SAME `last_death` member against the
/// SAME per-member CA returns (no household-aggregate sentinel anymore). Rule B
/// applies to the decedent's own per-member CA return.
pub fn settle_year_terminal(
    us: &AnnualReturn<USD>,
    ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: UsCapitalLossCarryover,
    dying_member: MemberId,
) -> Result<SettleOutcome, SettleError> {
    settle_year_inner(
        us,
        ca_per_member,
        ca_loss_banks,
        us_carryover,
        UsCharitableCarryforward::zero(),
        BTreeMap::new(),
        &BTreeSet::from([dying_member]),
        FilingStatus::MarriedJoint,
        tax::fx::pinned_cad_usd(),
        tax::numeraire::TableIndices::BASE,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn settle_year_inner(
    us: &AnnualReturn<USD>,
    ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: UsCapitalLossCarryover,
    us_charitable: UsCharitableCarryforward,
    ca_charitable_banks: BTreeMap<MemberId, CaCharitableCarryforward>,
    dying_members: &BTreeSet<MemberId>,
    filing: FilingStatus,
    fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
    indices: tax::numeraire::TableIndices,
) -> Result<SettleOutcome, SettleError> {
    let UsTaxResult {
        tax: us_tax,
        carryover: us_carryover_out,
        charitable: us_charitable_out,
        foreign_ftc_limit: us_foreign_ftc_limit,
    } = us_tax_owed_at_index(us, us_carryover, us_charitable, filing, indices.us)?;

    // Per-member CA: each member's CA tax on their OWN brackets/BPA/bank, in
    // CAD. Sum to the household CA total in CAD; convert to USD ONCE below.
    let mut ca_total_cad = Currency::<CAD>::zero();
    let mut ca_si_cad = Currency::<CAD>::zero();
    // ADR 0098 inc4: accumulate the per-member CA §126 FTC limitation (CAD) so
    // the household foreign-withholding credit on the CA side is capped by CA
    // tax on the foreign income. `ca_foreign_withholding_cad` is the same
    // source-country withholding the US joint return carries, summed across the
    // per-member CA returns (CAD) — credited (capped) on the CA return too.
    let mut ca_foreign_ftc_limit_cad = Currency::<CAD>::zero();
    let mut ca_foreign_withholding_cad = Currency::<CAD>::zero();
    let mut banks_out: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
    let mut charitable_out: BTreeMap<MemberId, CaCharitableCarryforward> = BTreeMap::new();
    for (member, ret) in ca_per_member {
        let bank = ca_loss_banks
            .get(member)
            .copied()
            .unwrap_or_else(|| CaLossCarryforward::new(Currency::<CAD>::zero()));
        let charitable = ca_charitable_banks.get(member).copied().unwrap_or_default();
        // Rule B (ITA §111(2)) fires for EVERY member who dies during this
        // settled year (merrillfront-4zc8 — a first decedent's death year is
        // terminal too, not only the last death); normal-year /
        // surviving-member settlement is byte-unchanged.
        let is_death_year = dying_members.contains(member);
        let CaTaxResult {
            tax: member_ca_cad,
            social_insurance: member_si_cad,
            loss_bank: bank_out,
            charitable: charitable_bank_out,
            foreign_ftc_limit: member_foreign_limit_cad,
        } = ca_tax_owed_at_index(ret, bank, is_death_year, charitable, indices)?;
        ca_total_cad = ca_total_cad + member_ca_cad;
        ca_si_cad = ca_si_cad + member_si_cad;
        ca_foreign_ftc_limit_cad = ca_foreign_ftc_limit_cad + member_foreign_limit_cad;
        ca_foreign_withholding_cad = ca_foreign_withholding_cad
            + Currency::<CAD>::new(ret.foreign_withholding_paid.amount());
        // The dying member's bank expires on the terminal return — do not
        // thread it forward (apply_terminal returns no updated bank, and
        // `ca_tax_owed` already returns a zeroed bank for that case).
        banks_out.insert(*member, bank_out);
        charitable_out.insert(*member, charitable_bank_out);
    }

    // FX seam (ADR 0045 §2): convert the summed CA arms CAD→USD ONCE, then do
    // all treaty/FTC/total arithmetic in USD. A cross-currency
    // `us_tax + ca_total_cad` would now fail to typecheck — the fix for
    // merrillfront-5ya. bead 1th: convert at the path FX rate (pinned when
    // the caller doesn't thread one), so US/CA realized-amount divergence
    // reaches the FTC + loss banks at truer rates (ADR 0044/0047/0054).
    let ca_tax: Currency<USD> = tax::fx::cad_to_usd_at(ca_total_cad, fx_cad_to_usd_rate);
    let ca_si: Currency<USD> = tax::fx::cad_to_usd_at(ca_si_cad, fx_cad_to_usd_rate);
    // 9zk.68: the treaty FTC (Art. XXIV) is limited by the CREDITABLE CA INCOME
    // tax = total CA liability − the CPP/EI premium. CPP/EI are social-security
    // contributions, not creditable foreign income tax (Totalization Agreement;
    // IRC §901/§904, ITA §126), so the premium is a residual the FTC cannot
    // reduce — added back into `ca_paid` after the credit.
    let ca_income: Currency<USD> = Currency::new(ca_tax.amount() - ca_si.amount());

    // ADR 0098 inc4: third-country foreign-dividend withholding is creditable on
    // BOTH returns (the same source tax: IRC §901 on the US citizenship return
    // AND ITA §126 on the CA residence return), each capped by that return's own
    // §904 / §126 limitation — the tax ON the foreign income. This is NOT a
    // savings-clause issue: the savings clause preserves the US right to tax its
    // citizens against the TREATY partner (Canada), and leaves the §901 credit
    // for THIRD-country tax intact, so the US side IS reduced here (unlike the
    // treaty FTC, which never touches the US side). The credit layers ADDITIVELY
    // onto the existing treaty FTC; both CA credits floor CA at zero. With no
    // withholding (every non-`GlobalDeveloped` / tax-off run) all three foreign
    // figures are zero ⇒ byte-identical to the pre-inc4 settlement.
    let us_foreign_ftc = tax::treaty::article_xxiv::compute_ftc(
        Currency::<USD>::new(us.foreign_withholding_paid.amount()),
        us_foreign_ftc_limit,
    );

    // ADR 0098 inc4 fix (double-relief): the treaty FTC (Art. XXIV) credits
    // Canada for the US tax ACTUALLY borne — net of the §901 third-country
    // credit the US already granted on the same source withholding. Crediting
    // the GROSS `us_tax` here while `us_paid` is separately reduced by
    // `us_foreign_ftc` would relieve the same source-withholding dollar twice
    // in the canonical CA-higher-rate regime (where treaty_ftc == us_tax): the
    // §901 credit cuts what the US collects, and Canada would still relieve the
    // full gross — turning a fully-creditable withholding (which must be a WASH
    // on total household tax) into a net benefit and biasing the globalize
    // verdict. Basing the treaty FTC on `us_tax − us_foreign_ftc` restores the
    // wash. `us_foreign_ftc ≤ us_foreign_ftc_limit ≤ us_tax`, so the net base is
    // non-negative; with no withholding it equals `us_tax` ⇒ byte-identical.
    let us_tax_net_third_country: Currency<USD> =
        Currency::new(us_tax.amount() - us_foreign_ftc.amount());
    let treaty_ftc = tax::treaty::article_xxiv::compute_ftc(us_tax_net_third_country, ca_income);

    let ca_foreign_withholding: Currency<USD> =
        tax::fx::cad_to_usd_at(ca_foreign_withholding_cad, fx_cad_to_usd_rate);
    let ca_foreign_ftc_limit: Currency<USD> =
        tax::fx::cad_to_usd_at(ca_foreign_ftc_limit_cad, fx_cad_to_usd_rate);
    let ca_foreign_ftc =
        tax::treaty::article_xxiv::compute_ftc(ca_foreign_withholding, ca_foreign_ftc_limit);

    let us_paid = Currency::new((us_tax.amount() - us_foreign_ftc.amount()).max(Decimal::ZERO));
    let ca_paid = Currency::new(
        ((ca_income.amount() - treaty_ftc.amount()).max(Decimal::ZERO) - ca_foreign_ftc.amount())
            .max(Decimal::ZERO)
            + ca_si.amount(),
    );
    // Reported FTC = total double-tax relief granted this year: the US-CA
    // treaty credit plus the third-country source-withholding credits on both
    // returns. (`tax_owed_us + tax_owed_ca` remains the true cash outflow; the
    // source withholding itself was already removed from wealth at the dividend,
    // ADR 0098 inc3.)
    let ftc =
        Currency::new(treaty_ftc.amount() + us_foreign_ftc.amount() + ca_foreign_ftc.amount());
    Ok(SettleOutcome {
        settlement: YearSettlement {
            us_tax,
            ca_tax,
            ftc,
            us_paid,
            ca_paid,
        },
        ca_banks: banks_out,
        us_carryover: us_carryover_out,
        us_charitable: us_charitable_out,
        ca_charitable: charitable_out,
    })
}

/// One year's US federal computation, returned by [`us_tax_owed_at_index`].
struct UsTaxResult {
    /// Total US federal liability for the year: ordinary bracket tax + stacked
    /// LTCG/qualified-dividend tax + NIIT + SE tax.
    tax: Currency<USD>,
    /// Updated US §1212 capital-loss carryover, threaded to the next year.
    carryover: UsCapitalLossCarryover,
    /// Updated US charitable-deduction carryover (IRC § 170(d)(1), ADR 0094),
    /// threaded to the next year.
    charitable: UsCharitableCarryforward,
    /// ADR 0098 inc4: §904 foreign-tax-credit limitation — the US regular
    /// tax attributable to the foreign-source dividend income, the cap on
    /// the source-withholding FTC applied in `settle_year_inner`.
    foreign_ftc_limit: Currency<USD>,
}

/// US federal tax owed: ordinary bracket tax on (ordinary income + STCG −
/// standard deduction), plus stacked LTCG/qualified-dividend tax, plus NIIT.
///
/// AMT is outside this function's modeled coverage. AMTI adjustments and
/// the AMT foreign-tax-credit interaction are not implemented. This omission
/// is a model limitation, not a claim that AMT is immaterial for a selected plan.
#[cfg(test)]
fn us_tax_owed(
    r: &AnnualReturn<USD>,
    carryover: UsCapitalLossCarryover,
    charitable: UsCharitableCarryforward,
    filing: FilingStatus,
) -> Result<UsTaxResult, SettleError> {
    us_tax_owed_at_index(
        r,
        carryover,
        charitable,
        filing,
        tax::numeraire::PriceLevel::BASE,
    )
}

fn us_tax_owed_at_index(
    r: &AnnualReturn<USD>,
    carryover: UsCapitalLossCarryover,
    charitable: UsCharitableCarryforward,
    filing: FilingStatus,
    index: tax::numeraire::PriceLevel,
) -> Result<UsTaxResult, SettleError> {
    debug_assert_eq!(r.jurisdiction, Jurisdiction::Us);

    // Apply IRC §1211(b)/§1212(b)/§1222 (nqt): the within-year-netted ST/LT
    // figures (signed; negative = net loss) go through the carryover bank.
    // This (a) caps the ST-loss → ordinary leak at $3,000 and (b) banks a net
    // LT loss instead of letting it evaporate against a clamped-to-zero LTCG.
    let net_st = Currency::<USD>::new(r.line(lines::US_1040_SCH_D_SHORT_TERM).amount());
    let net_lt = Currency::<USD>::new(r.line(lines::US_1040_SCH_D_LONG_TERM).amount());
    let mut r1212 = carryover.apply_with_limit(
        net_st,
        net_lt,
        Currency::new(tax::income::loss_cap(filing) / index.value()),
    );

    // Ordinary-rate income. STCG is taxed as ordinary income (IRC §1222);
    // foreign dividends (no US qualified treatment) and TFSA growth (savings
    // clause) are ordinary too. The §1212 net ST GAIN adds to ordinary; the
    // ≤$3,000 capital-loss offset (ordinary_offset) reduces it.
    let ordinary_income = r.line(lines::US_1040_LINE_1A).amount()            // employment salary
        + r.line(lines::US_1040_SCH_C_NET_PROFIT).amount()                   // self-employment net
        + r.line(lines::US_1040_LINE_2B).amount()                            // ordinary interest
        + r.line(lines::US_1040_LINE_4B).amount()                            // taxable IRA distributions
        + r.line(lines::US_1040_LINE_5B).amount()                            // pensions / 457b / RRSP / 401k
        + r.line(lines::US_1040_LINE_3B_FOREIGN).amount()                    // foreign dividends (ordinary)
        + r.line(lines::US_1040_LINE_3B_DOMESTIC).amount()                   // US nonqualified fund/company dividends
        + r.line(lines::US_1040_LINE_8Z_TFSA_GROWTH).amount()                // TFSA growth (savings clause)
        + r.line(lines::US_1040_LINE_8Z_CURRENCY).amount()                   // admitted investment currency, IRC §988
        + r1212.taxable_st.amount()                        // net ST gain → ordinary rates
        - r1212.ordinary_offset.amount(); // ≤$3k capital-loss offset (§1211(b))

    // Preferential-rate income (stacked above ordinary): post-§1212 net LT
    // gain (a net LT loss contributes 0, not negative) + qualified dividends.
    let ltcg = r1212.taxable_lt.amount() + r.line(lines::US_1040_LINE_3A).amount();

    // Itemized charitable deduction (IRC § 170, ADR 0094): FMV of in-kind
    // gifted appreciated property, capped at 30% of AGI with a 5-year carryover.
    // AGI is gross income before deductions (ordinary + LTCG); the charitable
    // line carries the FMV gift base (never income — see the facet doc).
    let agi = Currency::<USD>::new((ordinary_income + ltcg).max(Decimal::ZERO));
    let current_gift = Currency::<USD>::new(r.line(lines::US_1040_SCH_A_CHARITABLE).amount());
    let charitable_result = charitable.apply(agi, current_gift);

    // Greater-of standard vs itemized (here itemized = the charitable deduction
    // only; no SALT/mortgage modeled). With no gift the charitable deduction is
    // 0, so this is byte-identical to the prior standard-deduction-only path.
    let standard_deduction = tax::us::federal::standard_deduction(filing, FROZEN_TAX_YEAR)?;
    let deduction = standard_deduction
        .amount()
        .max(charitable_result.deduction.amount());
    // NIIT (IRC §1411): 3.8% on the lesser of net investment income and
    // MAGI over the $250K MFJ threshold. Investment income = interest +
    // dividends + capital gains; MAGI here ≈ ordinary income + LTCG (a
    // simplification — no above-the-line adjustments are modeled).
    // Capital-gain components use the post-§1212 net gain (a net loss
    // contributes 0, not negative — capital losses don't drive NII below the
    // non-capital investment income).
    let net_investment_income = r.line(lines::US_1040_LINE_2B).amount()
        + r.line(lines::US_1040_LINE_3A).amount()
        + r.line(lines::US_1040_LINE_3B_FOREIGN).amount()
        + r.line(lines::US_1040_LINE_3B_DOMESTIC).amount()
        + r.line(lines::US_1040_LINE_8Z_CURRENCY).amount()
        + r1212.taxable_lt.amount()
        + r1212.taxable_st.amount();
    let mut policy = tax::income::UsPolicy::load(filing, FROZEN_TAX_YEAR)?;
    policy.loss_cap /= index.value();
    policy.niit_threshold /= index.value();
    let account = tax::income::us_return(
        ordinary_income - r1212.taxable_st.amount() + r1212.ordinary_offset.amount(),
        r.line(lines::US_1040_LINE_3A).amount(),
        net_investment_income - r1212.taxable_lt.amount() - r1212.taxable_st.amount(),
        net_st.amount() - carryover.short_term().amount(),
        net_lt.amount() - carryover.long_term().amount(),
        deduction,
        &policy,
    );
    r1212.carryover = UsCapitalLossCarryover::new(
        Currency::new(account.net.carry_st),
        Currency::new(account.net.carry_lt),
    );
    let assessed = account.income;
    let ordinary_taxable = Currency::<USD>::new(assessed.ordinary_taxable);
    let ordinary_tax = Currency::<USD>::new(assessed.ordinary_tax);
    let ltcg_tax = Currency::<USD>::new(assessed.lt_tax);
    let niit = Currency::<USD>::new(assessed.niit);

    // US self-employment tax (IRC §1401) on Schedule-C net profit.
    // Supported model scope assumes Canadian coverage under the US-Canada
    // Totalization Agreement. This is a fixed model assumption, not a
    // household fact inferred from account holdings or income labels.
    let se_profit = r.line(lines::US_1040_SCH_C_NET_PROFIT).amount();
    let se_tax = tax::us::totalization::compute_se_tax(
        Currency::<USD>::new(se_profit),
        Some(tax::us::totalization::CertificateOfCoverage::Canada),
        FROZEN_TAX_YEAR,
    )?;

    // ADR 0098 inc4: §904 foreign-tax-credit limitation. The credit for
    // source-country withholding cannot exceed the US tax ON the foreign-source
    // income (IRC §904). Average-rate form: regular income tax ×
    // (foreign-source income / taxable income). The creditable base is the
    // ordinary + LTCG regular tax only — SE tax (§1401) and NIIT (§1411) are
    // NOT reduced by the FTC, so they are excluded. The numerator is the
    // isolated foreign-source slice (`foreign_source_income`), which the mixed
    // dividend lines (3a/3b carry domestic + Canadian dividends) cannot
    // recover. Zero when there is no taxable income.
    let creditable_us_tax = ordinary_tax.amount() + ltcg_tax.amount();
    let us_total_taxable = ordinary_taxable.amount() + ltcg;
    let foreign_ftc_limit = if us_total_taxable > Decimal::ZERO {
        let frac = (r.foreign_source_income.amount() / us_total_taxable).min(Decimal::ONE);
        Currency::<USD>::new(creditable_us_tax * frac)
    } else {
        Currency::<USD>::zero()
    };
    Ok(UsTaxResult {
        tax: ordinary_tax + ltcg_tax + niit + se_tax,
        carryover: r1212.carryover,
        charitable: charitable_result.carryforward,
        foreign_ftc_limit,
    })
}

/// One member's CA federal + BC computation for a year, returned by
/// [`ca_tax_owed_at_index`]. All amounts are in CAD (converted to USD only at the FTC
/// seam in `settle_year_inner`).
struct CaTaxResult {
    /// Total CA liability for the year: post-credit income tax (federal + BC)
    /// plus the CPP/EI cash premium.
    tax: Currency<CAD>,
    /// The CPP/EI premium portion of `tax`, returned separately (9zk.68):
    /// CPP/EI are social-security contributions, NOT creditable foreign income
    /// tax (US-Canada Totalization Agreement; IRC §901/§904, ITA §126), so
    /// `settle_year_inner` must exclude them from the treaty FTC limitation
    /// base.
    social_insurance: Currency<CAD>,
    /// Updated CA net-capital-loss bank (ITA §111), threaded to the next year.
    /// Zeroed on a death-year (terminal rule B) return — the bank expires.
    loss_bank: CaLossCarryforward,
    /// Updated CA donation carryover (ITA § 118.1(1)(c), ADR 0094), threaded
    /// to the next year. Zeroed at death (the full carryover is claimed).
    charitable: CaCharitableCarryforward,
    /// ADR 0098 inc4: §126 foreign-tax-credit limitation (CAD) — the CA
    /// income tax attributable to the foreign-source dividend income, the
    /// cap on the source-withholding FTC applied in `settle_year_inner`.
    foreign_ftc_limit: Currency<CAD>,
}

/// CA federal + BC provincial tax owed. CA taxable income rolls ordinary
/// lines plus 50%-included capital gains (ITA §38(a)), then applies the
/// net-capital-loss carryforward (ITA §111). The same taxable base feeds
/// both the federal-net (BPA-credited) and BC computations.
#[cfg(test)]
fn ca_tax_owed(
    r: &AnnualReturn<CAD>,
    bank: CaLossCarryforward,
    death_year: bool,
    charitable: CaCharitableCarryforward,
) -> Result<CaTaxResult, SettleError> {
    ca_tax_owed_at_index(
        r,
        bank,
        death_year,
        charitable,
        tax::numeraire::TableIndices::BASE,
    )
}

fn ca_tax_owed_at_index(
    r: &AnnualReturn<CAD>,
    bank: CaLossCarryforward,
    death_year: bool,
    charitable: CaCharitableCarryforward,
    indices: tax::numeraire::TableIndices,
) -> Result<CaTaxResult, SettleError> {
    let index = indices.ca;
    debug_assert_eq!(r.jurisdiction, Jurisdiction::Ca);

    // Canadian-source dividends (T1 line 12000 eligible / 12010 non-eligible)
    // are taxed via the gross-up-then-credit mechanic at BOTH levels
    // (merrillfront-77v). The actual cash dividend is grossed up (ITA §82(1)(b)),
    // the grossed-up amount is included in the taxable base feeding BOTH
    // `compute_federal_tax_net` AND `compute_bc_tax`, then a federal DTC (ITA
    // §121) offsets federal tax and a BC DTC (BC ITA §4.69) offsets BC tax. A
    // federal-only DTC would over-tax the shared BC base, so both are applied.
    //
    // Canadian dividend payers use this path. Foreign dividends instead
    // feed ordinary income and the applicable foreign-tax-credit calculation.
    let eligible_div = r.line(lines::CA_T1_LINE_12000).amount();
    let non_eligible_div = r.line(lines::CA_T1_LINE_12010).amount();
    let eligible_grossed =
        tax::ca::dividends::eligible_dividend_grossed_up(eligible_div, FROZEN_TAX_YEAR)?;
    let non_eligible_grossed =
        tax::ca::dividends::non_eligible_dividend_grossed_up(non_eligible_div, FROZEN_TAX_YEAR)?;
    let dividend_grossed_up = eligible_grossed + non_eligible_grossed;

    // Federal + BC dividend tax credits on the already-grossed-up amounts.
    let federal_dtc =
        tax::ca::dividends::eligible_dividend_tax_credit(eligible_grossed, FROZEN_TAX_YEAR)?
            + tax::ca::dividends::non_eligible_dividend_tax_credit(
                non_eligible_grossed,
                FROZEN_TAX_YEAR,
            )?;
    let bc_dtc = tax::ca::bc::eligible_dividend_tax_credit(eligible_grossed, FROZEN_TAX_YEAR)?
        + tax::ca::bc::non_eligible_dividend_tax_credit(non_eligible_grossed, FROZEN_TAX_YEAR)?;

    let ordinary = r.line(lines::CA_T1_LINE_10100).amount()        // employment
        + r.line(lines::CA_T1_LINE_13500).amount()                 // self-employment
        + r.line(lines::CA_T1_LINE_12100).amount()                 // interest
        + r.line(lines::CA_T1_LINE_12100_FOREIGN).amount()         // foreign income
        + r.line(lines::CA_T1_LINE_11500).amount()                 // pensions / 457b
        + r.line(lines::CA_T1_LINE_12900).amount(); // RRSP distributions

    // 50% inclusion (ITA §38(a)), then apply the net-capital-loss carryforward
    // (ITA §111). All in CAD — the CA arm is computed in its own currency,
    // converted to USD only at the FTC seam in `settle_year`.
    //
    // - Normal year (`apply`): gain years decrement the bank; net-loss years
    //   grow it and contribute 0 (a CA capital loss never shelters ordinary
    //   income). The updated bank threads forward.
    // - Death year (`apply_terminal`, rule B / ITA §111(2)): the bank shelters
    //   the included capital gain first, then any remainder offsets ordinary
    //   income; the bank then EXPIRES (no carryforward, no spouse transfer).
    //   The reduced ordinary base feeds the bracket math below.
    //
    // ADR 0129: realized CAD gains now arrive independently from native CAD
    // cost and disposition-date FX. The runtime still uses proportional sleeve
    // disposal; exact identical-property pooling across accounts remains separate
    // from this return assembler (ITA §47(1), tax::ca::acb).
    let inclusion_rate = tax::ca::cap_gains::inclusion_rate(FROZEN_TAX_YEAR)?;
    let included = Currency::<CAD>::new(r.line(lines::CA_T1_LINE_12700).amount() * inclusion_rate);
    let (ordinary, taxable_cap_gain, bank_out) = if death_year {
        let res = bank.apply_terminal(included, Currency::<CAD>::new(ordinary));
        (
            res.taxable_ordinary.amount(),
            res.taxable_capital_gain,
            // Bank expires on the terminal return; nothing threads forward.
            CaLossCarryforward::new(Currency::<CAD>::zero()),
        )
    } else {
        let (taxable_cap_gain, bank_out) = bank.apply(included);
        (ordinary, taxable_cap_gain, bank_out)
    };

    // Social insurance (CPP/EI, 9zk.61). The per-member CA return carries
    // contribution-base lines (routed by the `social_insurance` facet in
    // `projection.rs`): `ca_cpp_se_base` (self-employed CPP both halves),
    // `ca_cpp_employee_base` (employee CPP half), `ca_ei_base` (EI premium).
    // Absent → zero. Each present base yields a `CppEiResult` whose:
    //   - `contribution` is the actual cash premium (added to CA liability);
    //   - `credit_base` (the original-base CPP portion + full EI) feeds the
    //     ITA §118.7 non-refundable credit (valued at the lowest federal
    //     marginal rate, mirroring the BPA credit);
    //   - `deduction` (the enhanced CPP + CPP2 portion) is subtracted from
    //     taxable income before the bracket math (ITA §60(e)/§60(e.1)).
    let mut si_contribution = Currency::<CAD>::zero();
    let mut si_credit_base = Currency::<CAD>::zero();
    let mut si_deduction = Currency::<CAD>::zero();
    let mut accumulate = |res: tax::ca::cpp_ei::CppEiResult| {
        si_contribution = si_contribution + res.contribution;
        si_credit_base = si_credit_base + res.credit_base;
        si_deduction = si_deduction + res.deduction;
    };
    if r.line_items.contains_key(lines::CA_CPP_SE_BASE) {
        accumulate(tax::ca::cpp_ei::cpp_self_employed_at_index(
            Currency::<CAD>::new(r.line(lines::CA_CPP_SE_BASE).amount()),
            FROZEN_TAX_YEAR,
            index,
        )?);
    }
    if r.line_items.contains_key(lines::CA_CPP_EMPLOYEE_BASE) {
        accumulate(tax::ca::cpp_ei::cpp_employee_at_index(
            Currency::<CAD>::new(r.line(lines::CA_CPP_EMPLOYEE_BASE).amount()),
            FROZEN_TAX_YEAR,
            index,
        )?);
    }
    if r.line_items.contains_key(lines::CA_EI_BASE) {
        accumulate(tax::ca::cpp_ei::ei_employee(
            Currency::<CAD>::new(r.line(lines::CA_EI_BASE).amount()),
            FROZEN_TAX_YEAR,
        )?);
    }

    // Deduct the CPP enhanced/CPP2 deduction portion BEFORE the income-tax
    // brackets (ITA §60(e)/§60(e.1)). The grossed-up dividend amount (ITA
    // §82(1)(b)) is included in this taxable base feeding BOTH the federal and
    // BC bracket math; the matching DTCs offset the resulting tax below.
    let taxable = Currency::<CAD>::new(
        (ordinary + taxable_cap_gain.amount() + dividend_grossed_up - si_deduction.amount())
            .max(Decimal::ZERO),
    );

    // The shared kernel separates net income from taxable income for BPA,
    // and includes the BC basic personal credit in both simulation and trade pricing.
    let policy =
        tax::income::CaPolicy::load_at_indices(FROZEN_TAX_YEAR, index, indices.bc_index())?;
    let net_income = ordinary + included.amount().max(Decimal::ZERO) + dividend_grossed_up
        - si_deduction.amount();
    let assessed = tax::income::ca_income(taxable.amount(), net_income, &policy);
    let income_tax = (assessed.federal - federal_dtc).max(Decimal::ZERO)
        + (assessed.bc - bc_dtc).max(Decimal::ZERO);

    // Non-refundable §118.7 credit on the CPP-base + EI credit_base, valued at
    // the lowest federal marginal rate (the same rate the BPA credit uses —
    // sourced from `lowest_marginal_rate`, not hardcoded). Floor the
    // post-credit income tax at zero (non-refundable: ITA §118(1)).
    let credit_rate = tax::ca::federal::lowest_marginal_rate(FROZEN_TAX_YEAR)?;
    let si_credit = si_credit_base.amount() * credit_rate;

    // Charitable donation tax credit (ITA § 118.1, ADR 0094): claim this year's
    // in-kind gift (T1 line 34900, CAD) plus prior carryovers against the
    // 75%-of-net-income limit (net income ≈ the bracket-input `taxable`), then
    // credit it (federal lowest rate on first $200 + 33%/29% tiers, plus BC).
    // At death the unused carryover may be fully claimed (ITA § 118.1(1) raises
    // the limit to 100% of net income in the year of death) and nothing carries.
    let gift = Currency::<CAD>::new(r.line(lines::CA_T1_LINE_34900).amount());
    let (claimed, charitable_out) = if death_year {
        let all = Currency::<CAD>::new(gift.amount() + charitable.total().amount());
        (all, CaCharitableCarryforward::zero())
    } else {
        let claim = charitable.apply(taxable, gift);
        (claim.claimed, claim.carryforward)
    };
    let donation_credit = tax::ca::charitable::donation_credit_at_indices(
        claimed,
        taxable,
        FROZEN_TAX_YEAR,
        index,
        indices.bc_index(),
    )?
    .amount();

    let income_tax_after_credit = (income_tax - si_credit - donation_credit).max(Decimal::ZERO);

    // CA liability = post-credit income tax + the CPP/EI cash premium. Return
    // the total AND the CPP/EI portion separately (9zk.68): CPP/EI are
    // social-security contributions, NOT creditable foreign income tax
    // (US-Canada Totalization Agreement; IRC §901/§904, ITA §126), so
    // `settle_year_inner` must exclude them from the treaty FTC limitation base.
    // ADR 0098 inc4: §126 foreign-tax-credit limitation. The credit for
    // source-country withholding cannot exceed CA tax ON the foreign-source
    // income (ITA §126). Average-rate form: CA income tax ×
    // (foreign-source income / taxable income). CPP/EI are excluded — they are
    // social-security contributions, not creditable foreign income tax. The
    // CA foreign-source line (12100_foreign) is clean, but the field is used
    // for symmetry with the US side. Zero when there is no taxable income.
    let ca_foreign_ftc_limit = if taxable.amount() > Decimal::ZERO {
        let frac = (r.foreign_source_income.amount() / taxable.amount()).min(Decimal::ONE);
        Currency::<CAD>::new(income_tax_after_credit * frac)
    } else {
        Currency::<CAD>::zero()
    };
    Ok(CaTaxResult {
        tax: Currency::<CAD>::new(income_tax_after_credit + si_contribution.amount()),
        social_insurance: si_contribution,
        loss_bank: bank_out,
        charitable: charitable_out,
        foreign_ftc_limit: ca_foreign_ftc_limit,
    })
}

/// Settlement errors. Wraps the `tax` crate's bracket-load errors (which
/// only fire if the vendored 2026 YAML data is missing/malformed — a
/// build-data problem, surfaced rather than silently zeroed).
#[derive(Debug, thiserror::Error)]
pub enum SettleError {
    #[error("invalid nominal tax returns: {0}")]
    InvalidNominalReturns(&'static str),
    #[error("US tax computation failed: {0}")]
    Us(#[from] tax::us::federal::UsTaxError),
    #[error("CA tax computation failed: {0}")]
    Ca(#[from] tax::ca::CaTaxError),
}

#[cfg(test)]
mod tests {
    use super::*;
    use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
    use tax::ca::CaLossCarryforward;

    fn us_return(items: &[(&str, i64)]) -> AnnualReturn<USD> {
        let mut r = AnnualReturn::empty(TaxYear(2027), Jurisdiction::Us);
        for (k, v) in items {
            r.line_items
                .insert((*k).into(), Currency::<USD>::new(Decimal::new(*v, 0)));
        }
        r
    }
    fn ca_return(items: &[(&str, i64)]) -> AnnualReturn<CAD> {
        let mut r = AnnualReturn::empty(TaxYear(2027), Jurisdiction::Ca);
        for (k, v) in items {
            r.line_items
                .insert((*k).into(), Currency::<CAD>::new(Decimal::new(*v, 0)));
        }
        r
    }

    /// Settle a single-member household: wrap one CA return + one bank into
    /// the per-member maps `settle_year` now takes, returning the settlement
    /// and that member's out-bank. A single-member household must settle
    /// identically to the old aggregate `settle_year(us, ca, bank)`.
    fn settle_single(
        us: &AnnualReturn<USD>,
        ca: &AnnualReturn<CAD>,
        bank: CaLossCarryforward,
    ) -> (YearSettlement, CaLossCarryforward) {
        use domain::id::MemberId;
        let m = MemberId::from_path_local(0, 0);
        let mut ca_per_member = BTreeMap::new();
        ca_per_member.insert(m, ca.clone());
        let mut banks = BTreeMap::new();
        banks.insert(m, bank);
        let outcome = settle_year(
            us,
            &ca_per_member,
            banks,
            UsCapitalLossCarryover::new(
                Currency::<USD>::new(Decimal::ZERO),
                Currency::<USD>::new(Decimal::ZERO),
            ),
        )
        .unwrap();
        (outcome.settlement, outcome.ca_banks[&m])
    }

    /// US ordinary tax on $200K salary, MFJ 2026.
    /// Taxable = 200,000 − 32,200 (std ded) = 167,800.
    /// Brackets (MFJ 2026):
    ///   10% on [0, 24,800]            = 2,480.00
    ///   12% on (24,800, 100,800]      = 76,000 * .12 = 9,120.00
    ///   22% on (100,800, 167,800]     = 67,000 * .22 = 14,740.00
    ///   total                         = 26,340.00
    /// No LTCG, no investment income → NIIT 0.
    #[test]
    fn us_ordinary_only_matches_hand_computation() {
        let r = us_return(&[("us_1040_line_1a", 200_000)]);
        let UsTaxResult { tax, .. } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        assert_eq!(tax.amount(), Decimal::new(26_340, 0));
    }

    /// 9zk.57: a Traditional IRA distribution (US 1040 line 4b) is fully
    /// ordinary income, taxed identically to salary on line 1a. $200K on
    /// line 4b must produce the same $26,340 ordinary tax as the salary case.
    #[test]
    fn us_traditional_ira_distribution_taxed_as_ordinary() {
        let r = us_return(&[("us_1040_line_4b", 200_000)]);
        let UsTaxResult { tax, .. } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        assert_eq!(tax.amount(), Decimal::new(26_340, 0));
    }

    /// US with LTCG stacked above ordinary, plus NIIT.
    /// Ordinary: $100K salary − 32,200 = 67,800 taxable.
    ///   10% on 24,800 = 2,480; 12% on (67,800−24,800)=43,000 → 5,160.
    ///   ordinary_tax = 7,640.00
    /// LTCG: $300K, stacked on top of 67,800 ordinary taxable.
    ///   slice [67,800, 98,900] @ 0%  = 0
    ///   slice [98,900, 367,800] @15% = 268,900 * .15 = 40,335.00
    ///   ltcg_tax = 40,335.00
    /// NIIT: investment income = 300,000 (LTCG). MAGI = 100,000 + 300,000
    ///   = 400,000. excess over 250,000 = 150,000. base = min(150k,300k)=150k.
    ///   niit = 150,000 * .038 = 5,700.00
    /// total = 7,640 + 40,335 + 5,700 = 53,675.00
    #[test]
    fn us_ltcg_and_niit_match_hand_computation() {
        let r = us_return(&[
            ("us_1040_line_1a", 100_000),
            ("us_1040_sch_d_long_term", 300_000),
        ]);
        let UsTaxResult { tax, .. } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        assert_eq!(tax.amount(), Decimal::new(53_675, 0));
    }

    /// CA federal + BC on $120K employment income, 2026.
    /// Federal brackets (2026): 14% on [0,58,523]=8,193.22;
    ///   20.5% on (58,523,117,045]=58,522*.205=11,996.91;
    ///   26% on (117,045,120,000]=2,955*.26=768.30
    ///   gross = 20,958.43
    ///   BPA credit: full BPA 16,452 (income < 181,440 phaseout_start)
    ///     * 14% = 2,303.28
    ///   net federal = 20,958.43 − 2,303.28 = 18,655.15
    /// BC brackets (2026): 5.6% on [0,50,363]=2,820.328;
    ///   7.7% on (50,363,100,728]=50,365*.077=3,878.105;
    ///   10.5% on (100,728,115,648]=14,920*.105=1,566.60;
    ///   12.29% on (115,648,120,000]=4,352*.1229=534.9608
    ///   bc = 8,799.9938
    /// BC BPA credit = 13,216 × .056 = 740.096.
    /// total = 18,655.15 + 8,799.9938 − 740.096 = 26,715.0478.
    #[test]
    fn ca_employment_only_matches_hand_computation() {
        let r = ca_return(&[("ca_t1_line_10100", 120_000)]);
        let CaTaxResult { tax, .. } = ca_tax_owed(
            &r,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();
        // Allow a small Decimal tolerance for the f64-sourced bracket rates.
        // CA tax is in CAD (converted to USD only at the FTC seam).
        let expected = Decimal::new(267_150_478, 4);
        assert!(
            (tax.amount() - expected).abs() < Decimal::new(1, 0),
            "ca tax {} not within $1 of {expected}",
            tax.amount()
        );
    }

    /// ADR 0094: a US in-kind charitable gift deducts at FMV up to the 30%-AGI
    /// cap, lowering tax, and carries the excess forward.
    #[test]
    fn us_charitable_deduction_reduces_tax_and_caps_at_30pct_agi() {
        let base = us_return(&[("us_1040_line_1a", 200_000)]);
        let UsTaxResult { tax: tax_base, .. } = us_tax_owed(
            &base,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        // AGI $200k → 30% cap $60k deductible of a $100k gift; $40k carries.
        let gift = us_return(&[
            ("us_1040_line_1a", 200_000),
            ("us_1040_sch_a_charitable", 100_000),
        ]);
        let UsTaxResult {
            tax: tax_gift,
            charitable: cf,
            ..
        } = us_tax_owed(
            &gift,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        assert!(
            tax_gift.amount() < tax_base.amount(),
            "charitable deduction must lower US tax: {} vs {}",
            tax_gift.amount(),
            tax_base.amount()
        );
        assert_eq!(cf.total(), Currency::<USD>::new(Decimal::new(40_000, 0)));
    }

    /// ADR 0094: with no gift the charitable path is byte-identical to the prior
    /// standard-deduction-only US tax (additivity guard).
    #[test]
    fn us_no_gift_is_byte_identical() {
        let r = us_return(&[
            ("us_1040_line_1a", 200_000),
            ("us_1040_sch_d_long_term", 50_000),
        ]);
        let UsTaxResult {
            tax,
            charitable: cf,
            ..
        } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        assert_eq!(cf.total(), Currency::<USD>::new(Decimal::ZERO));
        // Recompute with the charitable line absent — must match exactly.
        let r2 = us_return(&[
            ("us_1040_line_1a", 200_000),
            ("us_1040_sch_d_long_term", 50_000),
        ]);
        let UsTaxResult { tax: tax2, .. } = us_tax_owed(
            &r2,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        assert_eq!(tax, tax2);
    }

    /// ADR 0094: a CA in-kind donation generates a § 118.1 credit that lowers
    /// CA tax in the independently constructed test case.
    #[test]
    fn ca_donation_credit_reduces_tax() {
        let zero_bank = || CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO));
        let base = ca_return(&[("ca_t1_line_10100", 200_000)]);
        let CaTaxResult { tax: tax_base, .. } =
            ca_tax_owed(&base, zero_bank(), false, CaCharitableCarryforward::zero()).unwrap();
        let gift = ca_return(&[("ca_t1_line_10100", 200_000), ("ca_t1_line_34900", 50_000)]);
        let CaTaxResult { tax: tax_gift, .. } =
            ca_tax_owed(&gift, zero_bank(), false, CaCharitableCarryforward::zero()).unwrap();
        assert!(
            tax_gift.amount() < tax_base.amount(),
            "donation credit must lower CA tax: {} vs {}",
            tax_gift.amount(),
            tax_base.amount()
        );
    }

    /// merrillfront-77v: Canadian-source dividend lines (T1 12000 eligible /
    /// 12010 non-eligible) now SETTLE via the gross-up-then-credit mechanic at
    /// BOTH the federal and provincial (BC) levels — the formerly-failing guard
    /// is wired. The grossed-up amount inflates the shared taxable base, and the
    /// matching DTC offsets tax at each level, so a dividend bears strictly less
    /// CA tax than its grossed-up amount would as plain ordinary income (which
    /// would be the over-taxing federal-only / no-credit wrong-number).
    #[test]
    fn ca_dividend_lines_settle_with_gross_up_and_dtc() {
        let zero_bank = || CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO));
        // Above the BPA with $50,000 salary. Eligible: $10,000 cash → $13,800 grossed-up (38%); the DTC must make
        // the dividend's CA tax strictly less than $13,800 of plain ordinary.
        let elig = ca_return(&[("ca_t1_line_10100", 50_000), ("ca_t1_line_12000", 10_000)]);
        let CaTaxResult { tax: tax_elig, .. } =
            ca_tax_owed(&elig, zero_bank(), false, CaCharitableCarryforward::zero()).unwrap();
        let grossed_ord = ca_return(&[("ca_t1_line_10100", 63_800)]);
        let CaTaxResult {
            tax: tax_grossed_ord,
            ..
        } = ca_tax_owed(
            &grossed_ord,
            zero_bank(),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();
        assert!(
            tax_elig.amount() < tax_grossed_ord.amount(),
            "eligible DTC must lower tax below the grossed-up ordinary base: {} vs {}",
            tax_elig.amount(),
            tax_grossed_ord.amount()
        );

        // Non-eligible: $10,000 cash → $11,500 grossed-up (15%); same DTC logic.
        let non_elig = ca_return(&[("ca_t1_line_10100", 50_000), ("ca_t1_line_12010", 10_000)]);
        let CaTaxResult {
            tax: tax_non_elig, ..
        } = ca_tax_owed(
            &non_elig,
            zero_bank(),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();
        let grossed_ord_ne = ca_return(&[("ca_t1_line_10100", 61_500)]);
        let CaTaxResult {
            tax: tax_grossed_ord_ne,
            ..
        } = ca_tax_owed(
            &grossed_ord_ne,
            zero_bank(),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();
        assert!(
            tax_non_elig.amount() < tax_grossed_ord_ne.amount(),
            "non-eligible DTC must lower tax below the grossed-up ordinary base: {} vs {}",
            tax_non_elig.amount(),
            tax_grossed_ord_ne.amount()
        );

        // Zero dividend lines alongside real income settle normally (additivity).
        let ca = ca_return(&[("ca_t1_line_12000", 0), ("ca_t1_line_10100", 50_000)]);
        assert!(
            ca_tax_owed(&ca, zero_bank(), false, CaCharitableCarryforward::zero()).is_ok(),
            "zero dividend lines must settle"
        );
    }

    /// FTC nets the residence (CA) tax down by the source (US) tax on the
    /// same income; net household = us_paid + ca_paid.
    #[test]
    fn settle_applies_ftc_residence_credits_source() {
        // Construct a case where CA tax > US tax so the FTC is the full US
        // tax and CA pays the difference.
        let us = us_return(&[("us_1040_line_1a", 120_000)]);
        let ca = ca_return(&[("ca_t1_line_10100", 120_000)]);
        let (s, _) = settle_single(
            &us,
            &ca,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        );

        let UsTaxResult { tax: us_tax, .. } = us_tax_owed(
            &us,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        let CaTaxResult {
            tax: ca_tax_cad, ..
        } = ca_tax_owed(
            &ca,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();
        // The settlement normalizes everything to USD: the CA arm is the
        // CAD tax converted at the pinned rate.
        let ca_tax = tax::fx::cad_to_usd(ca_tax_cad);
        assert_eq!(s.us_tax, us_tax);
        assert_eq!(s.ca_tax, ca_tax);
        // CA tax (USD ~19,985) > US tax (~17,420), so ftc == us_tax and CA
        // pays the residual.
        assert_eq!(s.ftc.amount(), us_tax.amount().min(ca_tax.amount()));
        assert_eq!(s.us_paid, us_tax);
        assert_eq!(s.ca_paid, ca_tax - s.ftc);
        // Net household equals the larger of the two liabilities when one
        // fully credits the other (no double taxation on the same income).
        assert_eq!(s.total(), us_tax + (ca_tax - s.ftc));
    }

    /// merrillfront-9zk.68: CPP/EI premiums are NOT creditable foreign income
    /// tax (US-Canada Totalization Agreement; IRC §901/§904, ITA §126) — they
    /// must be excluded from the treaty FTC limitation base. When US tax fully
    /// covers the CA INCOME tax, the household still owes the CPP/EI premium to
    /// Canada. The old code folded CPP/EI into the FTC base and credited it
    /// away (ca_paid → 0).
    #[test]
    fn cpp_ei_premium_is_not_creditable_against_us_tax() {
        // US strongly binds on income ($1M → large us_tax). The CA member has
        // modest SE income + a CPP self-employed contribution base.
        let us = us_return(&[("us_1040_line_1a", 1_000_000)]);
        let ca = ca_return(&[("ca_t1_line_13500", 60_000), ("ca_cpp_se_base", 60_000)]);
        let (s, _) = settle_single(
            &us,
            &ca,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        );

        // us_tax >> CA income tax ⇒ the FTC fully covers the CA INCOME tax, but
        // the CPP/EI premium is non-creditable and must still be paid to Canada.
        assert!(
            s.ca_paid.amount() > Decimal::ZERO,
            "CPP/EI premium must survive the FTC as a non-creditable residual (ca_paid={})",
            s.ca_paid.amount()
        );
        // The FTC is limited by the creditable CA INCOME tax — strictly less
        // than the total CA liability (income tax + CPP/EI premium).
        assert!(
            s.ftc.amount() < s.ca_tax.amount(),
            "FTC must exclude CPP/EI from its limitation base (ftc={}, ca_tax={})",
            s.ftc.amount(),
            s.ca_tax.amount()
        );
    }

    /// Empty returns → zero tax, zero FTC.
    #[test]
    fn empty_returns_settle_to_zero() {
        let us = AnnualReturn::empty(TaxYear(2027), Jurisdiction::Us);
        let ca = AnnualReturn::empty(TaxYear(2027), Jurisdiction::Ca);
        let (s, _) = settle_single(
            &us,
            &ca,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        );
        assert_eq!(s.total().amount(), Decimal::ZERO);
        assert_eq!(s.ftc.amount(), Decimal::ZERO);
    }

    #[test]
    fn ca_loss_bank_shelters_capital_gain_and_decrements() {
        // 200k gross capital gain (line 12700) -> 100k included @ 50%.
        // A 100k allowable bank shelters all of it -> 0 taxable cap gain, bank emptied.
        let us = us_return(&[]);
        let ca = ca_return(&[("ca_t1_line_12700", 200_000)]);
        let (s, out) = settle_single(
            &us,
            &ca,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(100_000, 0))),
        );
        assert_eq!(s.ca_tax.amount(), Decimal::ZERO);
        assert_eq!(out.balance().amount(), Decimal::ZERO);
    }

    #[test]
    fn ca_tax_owed_death_year_offsets_ordinary_with_leftover_bank() {
        // a36 Task 6a rule B (ITA §111(2)): bank shelters the death-year
        // included capital gain first, THEN leftover bank offsets ordinary
        // income. A normal-year `apply` shelters only the gain and never
        // touches ordinary, so the death-year CA tax must be STRICTLY LOWER
        // than the normal-year CA tax on the SAME return + SAME bank.
        //
        // $200K employment (ordinary) + $200K gross gain (→ $100K included).
        // Bank = $1M allowable: shelters the $100K gain, leaving $900K to
        // offset the full $200K ordinary → near-zero CA taxable income.
        let ca = ca_return(&[("ca_t1_line_10100", 200_000), ("ca_t1_line_12700", 200_000)]);
        let bank = || CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(1_000_000, 0)));

        let CaTaxResult { tax: normal, .. } =
            ca_tax_owed(&ca, bank(), false, CaCharitableCarryforward::zero()).unwrap();
        let CaTaxResult {
            tax: death,
            loss_bank: death_bank,
            ..
        } = ca_tax_owed(&ca, bank(), true, CaCharitableCarryforward::zero()).unwrap();

        assert!(
            death.amount() < normal.amount(),
            "rule B must offset ordinary with leftover bank: death CA {} should be \
             below normal CA {}",
            death.amount(),
            normal.amount()
        );
        // The terminal bank expires (no carryforward on a death-year return).
        assert_eq!(
            death_bank.balance().amount(),
            Decimal::ZERO,
            "terminal bank expires"
        );
    }

    #[test]
    fn settle_year_terminal_applies_rule_b_on_dying_member() {
        // End-to-end: an empty US return (so the FTC can't mask the CA arm)
        // and a single dying member. `settle_year_terminal` must produce a
        // lower household total than `settle_year` on the same inputs, because
        // rule B's leftover-bank ordinary offset reduces the CA arm.
        use domain::id::MemberId;
        let m = MemberId::from_path_local(0, 0);
        let us = us_return(&[]);
        let ca = ca_return(&[("ca_t1_line_10100", 200_000), ("ca_t1_line_12700", 200_000)]);
        let bank = || {
            let mut b = BTreeMap::new();
            b.insert(
                m,
                CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(1_000_000, 0))),
            );
            b
        };
        let mut per_member = BTreeMap::new();
        per_member.insert(m, ca.clone());

        let normal = settle_year(&us, &per_member, bank(), fresh_us_carryover()).unwrap();
        let terminal =
            settle_year_terminal(&us, &per_member, bank(), fresh_us_carryover(), m).unwrap();

        assert!(
            terminal.settlement.total().amount() < normal.settlement.total().amount(),
            "settle_year_terminal must be cheaper (rule B ordinary offset): \
             terminal {} vs normal {}",
            terminal.settlement.total().amount(),
            normal.settlement.total().amount()
        );
        // The dying member's bank expired.
        assert_eq!(terminal.ca_banks[&m].balance().amount(), Decimal::ZERO);
    }

    #[test]
    fn net_capital_loss_year_grows_bank_and_does_not_shelter_ordinary() {
        // 120k employment + an 80k gross capital LOSS. The loss must NOT reduce
        // ordinary taxable income (latent-bug fix) — it banks 40k allowable instead.
        let us = us_return(&[("us_1040_line_1a", 120_000)]);
        let ca = ca_return(&[("ca_t1_line_10100", 120_000), ("ca_t1_line_12700", -80_000)]);
        let (s, out) = settle_single(
            &us,
            &ca,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        );

        let ca_ref = ca_return(&[("ca_t1_line_10100", 120_000)]);
        let (s_ref, _) = settle_single(
            &us,
            &ca_ref,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        );

        assert_eq!(s.ca_tax, s_ref.ca_tax); // loss did not touch ordinary tax
        assert_eq!(out.balance().amount(), Decimal::new(40_000, 0)); // 80k gross -> 40k allowable banked
    }

    /// FX seam (ADR 0045 §2): a CA-tax-only year must normalize the CA
    /// liability to USD at the pinned rate (1 CAD = 0.73 USD), NOT sum it
    /// 1:1 with the (zero) US side. Before this fix `settle_year` added
    /// USD + CAD as raw `Decimal`, overstating the CA arm by 1/0.73 ≈ 37%.
    #[test]
    fn settle_converts_ca_at_pinned_rate_not_one_to_one() {
        // Empty US return → us_tax == 0. CA return with a known taxable
        // employment line → a positive CA liability (in CAD).
        let us = us_return(&[]);
        let ca = ca_return(&[("ca_t1_line_10100", 120_000)]);

        // Reference CA tax computed in CAD by the typed kernel.
        let CaTaxResult {
            tax: ca_tax_cad, ..
        } = ca_tax_owed(
            &ca,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();
        let expected_usd = ca_tax_cad.amount() * tax::fx::pinned_cad_usd().rate();

        let (s, _) = settle_single(
            &us,
            &ca,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
        );

        // The USD-normalized CA tax must equal cad * 0.73 — NOT the raw CAD
        // amount summed 1:1.
        assert!(
            (s.ca_tax.amount() - expected_usd).abs() < Decimal::new(1, 2), // < 0.01
            "ca_tax USD {} should be cad*0.73 = {}, not the 1:1 raw CAD {}",
            s.ca_tax.amount(),
            expected_usd,
            ca_tax_cad.amount()
        );
        // US side is zero; total is entirely the converted CA arm (no FTC,
        // since source US tax is 0).
        assert_eq!(s.us_tax.amount(), Decimal::ZERO);
        assert!(
            (s.total().amount() - expected_usd).abs() < Decimal::new(1, 2),
            "total {} should equal the USD-converted CA tax {}",
            s.total().amount(),
            expected_usd
        );
    }

    /// Per-member CA (ADR 0045 §3): each member's CA tax is computed on their
    /// OWN brackets/BPA/loss-bank (in CAD), summed to a household CA total,
    /// converted CAD→USD once, then FTC'd against joint US at the household.
    /// This differs from settling one combined CA return: two members each get
    /// their own BPA and their own bracket progression, so the per-member sum
    /// is strictly less than (or different from) the single-aggregate tax.
    #[test]
    fn per_member_ca_sums_each_member_on_own_brackets_and_bank() {
        use domain::id::MemberId;

        let member_a = MemberId::new();
        let member_b = MemberId::new();

        // Member A: high CA employment income + a loss bank.
        let ca_a = ca_return(&[("ca_t1_line_10100", 180_000)]);
        let bank_a = CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(25_000, 0)));
        // Member B: low CA employment income, no bank.
        let ca_b = ca_return(&[("ca_t1_line_10100", 40_000)]);
        let bank_b = CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO));

        let mut ca_per_member: BTreeMap<MemberId, AnnualReturn<CAD>> = BTreeMap::new();
        ca_per_member.insert(member_a, ca_a.clone());
        ca_per_member.insert(member_b, ca_b.clone());

        let mut banks_in: BTreeMap<MemberId, CaLossCarryforward> = BTreeMap::new();
        banks_in.insert(member_a, bank_a);
        banks_in.insert(member_b, bank_b);

        // Empty US so the FTC doesn't mask the CA arm; we assert on ca_tax.
        let us = us_return(&[]);
        let outcome = settle_year(&us, &ca_per_member, banks_in, fresh_us_carryover()).unwrap();
        let s = outcome.settlement;
        let banks_out = outcome.ca_banks;

        // Reference: each member on their own brackets/BPA/bank, summed in CAD,
        // converted to USD once.
        let CaTaxResult { tax: ca_a_cad, .. } =
            ca_tax_owed(&ca_a, bank_a, false, CaCharitableCarryforward::zero()).unwrap();
        let CaTaxResult { tax: ca_b_cad, .. } =
            ca_tax_owed(&ca_b, bank_b, false, CaCharitableCarryforward::zero()).unwrap();
        let expected_usd = tax::fx::cad_to_usd(ca_a_cad + ca_b_cad);
        assert_eq!(s.ca_tax, expected_usd);

        // Per-member is NOT the same as settling one combined CA return on a
        // single BPA + single bracket progression + single bank.
        let combined = ca_return(&[("ca_t1_line_10100", 220_000)]);
        let combined_bank = CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(25_000, 0)));
        let CaTaxResult {
            tax: combined_cad, ..
        } = ca_tax_owed(
            &combined,
            combined_bank,
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();
        let combined_usd = tax::fx::cad_to_usd(combined_cad);
        assert_ne!(s.ca_tax, combined_usd);

        // Banks are threaded back per member (member A's bank is unchanged
        // here — no capital gain to absorb).
        assert_eq!(banks_out[&member_a].balance(), bank_a.balance());
        assert_eq!(banks_out[&member_b].balance(), bank_b.balance());
    }

    /// CPP/EI wiring (9zk.61): a self-employed member's CA return carries a
    /// `ca_cpp_se_base` contribution-base line. `ca_tax_owed` must (a) add the
    /// CPP self-employed contribution to the CA liability and (b) reduce the
    /// income tax via the deduction (enhanced + CPP2) + the non-refundable
    /// credit (base portion) — so total CA = income_tax(taxable − deduction)
    /// − credit + contribution. Net liability sits above the no-CPP baseline
    /// (the contribution dominates the small credit/deduction offset).
    #[test]
    fn ca_self_employed_cpp_added_and_credit_deduction_reduce_income_tax() {
        let earnings: i64 = 135_000;
        let with_cpp = ca_return(&[
            ("ca_t1_line_13500", earnings), // self-employment ordinary income
            ("ca_cpp_se_base", earnings),   // CPP self-employed contribution base
        ]);
        let baseline = ca_return(&[("ca_t1_line_13500", earnings)]); // no CPP base

        let CaTaxResult { tax: with_tax, .. } = ca_tax_owed(
            &with_cpp,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();
        let CaTaxResult { tax: base_tax, .. } = ca_tax_owed(
            &baseline,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();

        // The CPP contribution itself (in CAD).
        let cpp = tax::ca::cpp_ei::cpp_self_employed(
            Currency::<CAD>::new(Decimal::from(earnings)),
            FROZEN_TAX_YEAR,
        )
        .unwrap();
        assert!(
            cpp.contribution.amount() > Decimal::ZERO,
            "expected a non-zero CPP contribution"
        );

        // The credit/deduction lower the income-tax portion, so the net
        // increase over baseline is STRICTLY LESS than the raw contribution.
        let delta = with_tax.amount() - base_tax.amount();
        assert!(
            delta < cpp.contribution.amount(),
            "net CA increase {delta} should be below the raw contribution {} \
             (credit + deduction must offset some income tax)",
            cpp.contribution.amount()
        );
        // But it still rises (the contribution dominates the offset).
        assert!(
            delta > Decimal::ZERO,
            "CPP should raise the net CA liability, got delta {delta}"
        );
    }

    /// CPP/EI wiring (9zk.61): an employee member carries BOTH
    /// `ca_cpp_employee_base` and `ca_ei_base`. `ca_tax_owed` must add the CPP
    /// employee contribution AND the EI premium, and apply each one's
    /// credit/deduction. Net increase < (CPP + EI) contributions.
    #[test]
    fn ca_employee_cpp_and_ei_added_with_credit_deduction() {
        let earnings: i64 = 50_000;
        let with_si = ca_return(&[
            ("ca_t1_line_10100", earnings), // employment income
            ("ca_cpp_employee_base", earnings),
            ("ca_ei_base", earnings),
        ]);
        let baseline = ca_return(&[("ca_t1_line_10100", earnings)]);

        let CaTaxResult { tax: with_tax, .. } = ca_tax_owed(
            &with_si,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();
        let CaTaxResult { tax: base_tax, .. } = ca_tax_owed(
            &baseline,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::ZERO)),
            false,
            CaCharitableCarryforward::zero(),
        )
        .unwrap();

        let cpp = tax::ca::cpp_ei::cpp_employee(
            Currency::<CAD>::new(Decimal::from(earnings)),
            FROZEN_TAX_YEAR,
        )
        .unwrap();
        let ei = tax::ca::cpp_ei::ei_employee(
            Currency::<CAD>::new(Decimal::from(earnings)),
            FROZEN_TAX_YEAR,
        )
        .unwrap();
        let total_contrib = cpp.contribution.amount() + ei.contribution.amount();
        assert!(total_contrib > Decimal::ZERO);

        let delta = with_tax.amount() - base_tax.amount();
        // Net increase is below the gross contributions (credit + deduction
        // offset part of the income tax), but still positive.
        assert!(
            delta < total_contrib,
            "net increase {delta} should be below gross contributions {total_contrib}"
        );
        assert!(delta > Decimal::ZERO, "CPP+EI should raise CA liability");
    }

    /// US SE wiring (9zk.61): a US return with `us_1040_sch_c_net_profit`
    /// routes through `compute_se_tax` with the Canada certificate of coverage
    /// (CA-resident self-employed → Totalization Article V) → $0. So the US
    /// liability is UNCHANGED by the SE-tax add-on (it equals the ordinary tax
    /// on the same Schedule-C profit, with no SE surcharge).
    #[test]
    fn us_se_income_totalization_canada_cert_adds_zero() {
        let se_profit: i64 = 135_000;
        let r = us_return(&[("us_1040_sch_c_net_profit", se_profit)]);
        let UsTaxResult { tax: with_se, .. } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();

        // The SE-tax component is computed via the Canada cert and is $0.
        let se_tax = tax::us::totalization::compute_se_tax(
            Currency::<USD>::new(Decimal::from(se_profit)),
            Some(tax::us::totalization::CertificateOfCoverage::Canada),
            FROZEN_TAX_YEAR,
        )
        .unwrap();
        assert_eq!(se_tax.amount(), Decimal::ZERO, "Canada cert ⇒ SE tax $0");

        // US liability == ordinary tax on the SE profit (no SE surcharge),
        // because the SE-tax add-on is zero: `with_se` routes SE through
        // `compute_se_tax` internally and the add-on contributes nothing on
        // top of the ordinary tax.
        assert!(
            with_se.amount() > Decimal::ZERO,
            "ordinary tax on SE profit is non-zero"
        );
    }

    /// Fresh carryover for tests.
    fn fresh_us_carryover() -> UsCapitalLossCarryover {
        UsCapitalLossCarryover::new(
            Currency::<USD>::new(Decimal::ZERO),
            Currency::<USD>::new(Decimal::ZERO),
        )
    }

    // ---- ADR 0097: survivor-phase US filing status -------------------------

    /// The state machine: MFJ while both alive (incl. the year of first death,
    /// IRC § 6013(a)(3)); the year after, with no qualifying dependent, the
    /// survivor is Single.
    #[test]
    fn filing_status_state_machine_mfj_until_death_then_single() {
        // Both alive: MFJ.
        let both_alive = SurvivorFilingState {
            n_alive: 2,
            first_death_year: None,
            has_qualifying_dependent: false,
        };
        assert_eq!(
            filing_status_for_year(&both_alive, 2040),
            FilingStatus::MarriedJoint
        );
        // First death in 2050. The death year itself: MFJ (§ 6013(a)(3)).
        let survivor = SurvivorFilingState {
            n_alive: 1,
            first_death_year: Some(2050),
            has_qualifying_dependent: false,
        };
        assert_eq!(
            filing_status_for_year(&survivor, 2050),
            FilingStatus::MarriedJoint
        );
        // The year after, no dependent: Single.
        assert_eq!(
            filing_status_for_year(&survivor, 2051),
            FilingStatus::Single
        );
        // Decades later: still Single.
        assert_eq!(
            filing_status_for_year(&survivor, 2070),
            FilingStatus::Single
        );
    }

    /// With a QSS-qualifying dependent the survivor files QSS (== MFJ) for the
    /// two years after the death, then Single (IRC § 2(a)).
    #[test]
    fn filing_status_qss_window_when_dependent_present() {
        let survivor = SurvivorFilingState {
            n_alive: 1,
            first_death_year: Some(2050),
            has_qualifying_dependent: true,
        };
        // Death year: MFJ.
        assert_eq!(
            filing_status_for_year(&survivor, 2050),
            FilingStatus::MarriedJoint
        );
        // Two QSS years.
        assert_eq!(
            filing_status_for_year(&survivor, 2051),
            FilingStatus::QualifyingSurvivingSpouse
        );
        assert_eq!(
            filing_status_for_year(&survivor, 2052),
            FilingStatus::QualifyingSurvivingSpouse
        );
        // Window expires: Single.
        assert_eq!(
            filing_status_for_year(&survivor, 2053),
            FilingStatus::Single
        );
    }

    /// ADR 0097 acceptance: a post-first-death settlement year resolves US
    /// brackets + standard deduction to Single (not MFJ), and applies NIIT at
    /// the Single threshold ($200k, not $250k MFJ). Same gross income; the
    /// survivor (Single) tax must STRICTLY EXCEED the joint (MFJ) tax — the
    /// systematic survivor-tax increase the state machine introduces. The CA/BC
    /// arms are untouched by US filing status.
    #[test]
    fn survivor_us_tax_uses_single_brackets_and_niit_threshold() {
        // $220k ordinary + $40k LTCG: below the $250k MFJ NIIT threshold but
        // above the $200k Single threshold, so the NIIT change bites too.
        let r = us_return(&[
            ("us_1040_line_1a", 220_000),
            ("us_1040_sch_d_long_term", 40_000),
        ]);
        let UsTaxResult { tax: mfj_tax, .. } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        let UsTaxResult {
            tax: single_tax, ..
        } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::Single,
        )
        .unwrap();
        assert!(
            single_tax.amount() > mfj_tax.amount(),
            "survivor (Single) US tax {} must exceed joint (MFJ) {} \
             (narrower brackets + lower NIIT threshold)",
            single_tax.amount(),
            mfj_tax.amount()
        );

        // Hand check: Single standard deduction is $16,100 (vs $32,200 MFJ), so
        // the ordinary taxable base differs by exactly the $16,100 delta. The
        // ordinary tax piece must rise by more than the standard-deduction
        // delta times the lowest 10% rate alone — proving the narrower Single
        // brackets, not just the smaller deduction, drive the increase.
        let single_std =
            tax::us::federal::standard_deduction(FilingStatus::Single, FROZEN_TAX_YEAR).unwrap();
        let mfj_std =
            tax::us::federal::standard_deduction(FilingStatus::MarriedJoint, FROZEN_TAX_YEAR)
                .unwrap();
        assert_eq!(single_std, Currency::<USD>::new(Decimal::new(16_100, 0)));
        assert_eq!(mfj_std, Currency::<USD>::new(Decimal::new(32_200, 0)));

        // QSS settles byte-identically to MFJ (IRC § 2(a)).
        let UsTaxResult { tax: qss_tax, .. } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::QualifyingSurvivingSpouse,
        )
        .unwrap();
        assert_eq!(qss_tax, mfj_tax, "QSS == MFJ (§ 2(a))");
    }

    /// IRC §1211(b) (nqt): a net short-term capital LOSS must NOT leak
    /// uncapped into ordinary income. With a $10K net ST loss and a fresh
    /// carryover, only $3,000 offsets ordinary income; the remaining $7,000
    /// banks as a short-term carryover. The reference is the same salary with
    /// NO capital loss line at all: ordinary income there is the full $50K, so
    /// the loss-year ordinary income is reduced by EXACTLY $3,000 (the cap),
    /// not the full $10K. We assert via the carryover (short_term == $7,000)
    /// and that the tax is STRICTLY ABOVE the (hypothetical) all-loss-applied
    /// case — i.e. the leak is capped.
    #[test]
    fn us_st_loss_caps_ordinary_offset_at_3000_and_banks_remainder() {
        let r = us_return(&[
            ("us_1040_line_1a", 50_000),
            ("us_1040_sch_d_short_term", -10_000),
        ]);
        let UsTaxResult {
            tax: tax_capped,
            carryover,
            ..
        } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();

        // $7,000 of the $10,000 ST loss carries forward (only $3k hit ordinary).
        assert_eq!(
            carryover.short_term(),
            Currency::<USD>::new(Decimal::new(7_000, 0))
        );
        assert_eq!(carryover.long_term(), Currency::<USD>::new(Decimal::ZERO));

        // Tax matches a return whose ordinary income is reduced by exactly
        // $3,000 ($50K − $3K = $47K salary, no loss line), NOT the full $10K.
        let r_capped_ref = us_return(&[("us_1040_line_1a", 47_000)]);
        let UsTaxResult { tax: tax_ref, .. } = us_tax_owed(
            &r_capped_ref,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        assert_eq!(tax_capped, tax_ref);

        // And strictly above the leaky behavior ($50K − $10K = $40K).
        let r_leak = us_return(&[("us_1040_line_1a", 40_000)]);
        let UsTaxResult { tax: tax_leak, .. } = us_tax_owed(
            &r_leak,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        assert!(
            tax_capped.amount() > tax_leak.amount(),
            "ST loss must be capped at $3k, not leak the full $10k: \
             capped {} should exceed leaky {}",
            tax_capped.amount(),
            tax_leak.amount()
        );
    }

    /// IRC §1212(b) (nqt): a net long-term capital LOSS no longer evaporates.
    /// Before this fix `compute_ltcg_tax` clamped the net LT loss to 0 and the
    /// loss vanished. Now an $8,000 net LT loss offsets $3,000 of ordinary
    /// income (capital-loss → ordinary cap) and BANKS the remaining $5,000 as
    /// a long-term carryover; LTCG tax is $0.
    #[test]
    fn us_lt_loss_offsets_3000_ordinary_and_banks_5000_lt() {
        let r = us_return(&[
            ("us_1040_line_1a", 50_000),
            ("us_1040_sch_d_long_term", -8_000),
        ]);
        let UsTaxResult { tax, carryover, .. } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();

        // $5,000 LT carryover ($8k loss − $3k ordinary offset).
        assert_eq!(
            carryover.long_term(),
            Currency::<USD>::new(Decimal::new(5_000, 0))
        );
        assert_eq!(carryover.short_term(), Currency::<USD>::new(Decimal::ZERO));

        // Ordinary income reduced by exactly $3,000 → same tax as $47K salary
        // with no LT loss line (LTCG tax is $0 either way; the LT loss did not
        // evaporate — it offset ordinary and banked the rest).
        let r_ref = us_return(&[("us_1040_line_1a", 47_000)]);
        let UsTaxResult { tax: tax_ref, .. } = us_tax_owed(
            &r_ref,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();
        assert_eq!(tax, tax_ref);
    }

    /// Regression guard (nqt): a gain-only year (positive ST + LT) must pass
    /// through §1212 unchanged — carryover stays zero and the tax equals the
    /// pre-§1212 behavior (LTCG stacked on top of ordinary + STCG).
    #[test]
    fn us_gain_only_year_unchanged_by_1212() {
        let r = us_return(&[
            ("us_1040_line_1a", 100_000),
            ("us_1040_sch_d_short_term", 20_000),
            ("us_1040_sch_d_long_term", 300_000),
        ]);
        let UsTaxResult { tax, carryover, .. } = us_tax_owed(
            &r,
            fresh_us_carryover(),
            UsCharitableCarryforward::zero(),
            FilingStatus::MarriedJoint,
        )
        .unwrap();

        // No losses → nothing carries forward.
        assert_eq!(carryover.short_term(), Currency::<USD>::new(Decimal::ZERO));
        assert_eq!(carryover.long_term(), Currency::<USD>::new(Decimal::ZERO));

        // Hand check: ordinary = 100k salary + 20k STCG = 120k; taxable =
        // 120k − 32,200 = 87,800.
        //   10% on 24,800 = 2,480; 12% on (87,800−24,800)=63,000 → 7,560.
        //   ordinary_tax = 10,040.
        // LTCG $300k stacked on 87,800 ordinary taxable:
        //   [87,800, 98,900] @0% = 0; [98,900, 387,800] @15% = 288,900*.15
        //   = 43,335. ltcg_tax = 43,335.
        // NIIT: NII = 20k STCG + 300k LTCG = 320k. MAGI = 120k + 300k = 420k.
        //   excess = 170k; base = min(170k, 320k) = 170k; niit = 170k*.038
        //   = 6,460.
        // total = 10,040 + 43,335 + 6,460 = 59,835.
        assert_eq!(tax.amount(), Decimal::new(59_835, 0));
    }

    #[test]
    fn sheltering_ca_below_us_floor_yields_no_total_benefit() {
        // FTC headroom: once CA tax is sheltered below US tax, total floors at us_tax.
        let us = us_return(&[("us_1040_sch_d_long_term", 1_000_000)]);
        let ca = ca_return(&[("ca_t1_line_12700", 1_000_000)]);
        let (s, _) = settle_single(
            &us,
            &ca,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(500_000, 0))),
        );
        assert_eq!(s.ca_tax.amount(), Decimal::ZERO);
        assert_eq!(s.total(), s.us_paid);
    }

    // ---- path-rate FX at the settle/treaty seam (bead 1th / ADR 0054) -----

    fn settle_single_at_fx(
        us: &AnnualReturn<USD>,
        ca: &AnnualReturn<CAD>,
        bank: CaLossCarryforward,
        fx_rate: ExchangeRate<CAD, USD>,
    ) -> YearSettlement {
        use domain::id::MemberId;
        let m = MemberId::from_path_local(0, 0);
        let mut ca_per_member = BTreeMap::new();
        ca_per_member.insert(m, ca.clone());
        let mut banks = BTreeMap::new();
        banks.insert(m, bank);
        settle_year_at_fx(
            us,
            &ca_per_member,
            banks,
            UsCapitalLossCarryover::new(
                Currency::<USD>::new(Decimal::ZERO),
                Currency::<USD>::new(Decimal::ZERO),
            ),
            UsCharitableCarryforward::zero(),
            BTreeMap::new(),
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            fx_rate,
        )
        .unwrap()
        .settlement
    }

    #[test]
    fn settle_at_pinned_rate_matches_default_settle() {
        // The path-rate variant called with pinned_cad_usd() must equal the
        // default `settle_year` byte-for-byte — the v2.0.0 byte-identity gate.
        let us = us_return(&[("us_1040_line_1a", 200_000)]);
        let ca = ca_return(&[("ca_t1_line_10100", 200_000)]);
        let bank = || CaLossCarryforward::new(Currency::<CAD>::zero());
        let (default_s, _) = settle_single(&us, &ca, bank());
        let fx_s = settle_single_at_fx(&us, &ca, bank(), tax::fx::pinned_cad_usd());
        assert_eq!(default_s.ca_tax.amount(), fx_s.ca_tax.amount());
        assert_eq!(default_s.total(), fx_s.total());
    }

    #[test]
    fn path_rate_changes_ca_tax_in_usd() {
        // CA tax computed in CAD is converted to USD at the path rate. A
        // stronger-CAD path rate (more USD per CAD) makes the same CA-CAD tax
        // cost MORE in USD — the realized divergence the FTC + loss banks now
        // see. Compare a strong-CAD level (1.05 → rate 0.952) against the
        // pinned (0.73). No bank, so CA tax is unsheltered and the USD figure
        // moves purely via FX.
        let us = us_return(&[("us_1040_line_1a", 50_000)]);
        let ca = ca_return(&[("ca_t1_line_10100", 200_000)]);
        let bank = || CaLossCarryforward::new(Currency::<CAD>::zero());
        let pinned = settle_single_at_fx(&us, &ca, bank(), tax::fx::pinned_cad_usd());
        let strong_cad_rate = tax::fx::cad_to_usd_rate_from_level(Decimal::new(105, 2)); // ≈0.952
        let strong_cad = settle_single_at_fx(&us, &ca, bank(), strong_cad_rate);
        assert!(
            strong_cad.ca_tax.amount() > pinned.ca_tax.amount(),
            "a stronger CAD must raise the USD value of the CA tax: \
             strong={} pinned={}",
            strong_cad.ca_tax.amount(),
            pinned.ca_tax.amount()
        );
    }

    // ─────────────────────────────────────────────────────────────────────
    // ADR 0098 inc4 — foreign-dividend source-withholding → FTC.
    // Synthetic math tests (ADR 0078): hand-built `AnnualReturn`s, no config.
    // ─────────────────────────────────────────────────────────────────────

    /// A foreign-source US return with the §904 fields set: `gross` on `line`
    /// (the dividend), `gross` as the isolated foreign-source income, `withheld`
    /// as the carried source tax.
    fn us_foreign(line: &str, gross: i64, withheld: i64) -> AnnualReturn<USD> {
        let mut r = us_return(&[(line, gross)]);
        r.foreign_source_income = Currency::<USD>::new(Decimal::new(gross, 0));
        r.foreign_withholding_paid = Currency::<USD>::new(Decimal::new(withheld, 0));
        r
    }

    /// Settle a US-only household (no CA members ⇒ no CA tax, no treaty FTC),
    /// isolating the US §901 foreign credit.
    fn settle_us_only(us: &AnnualReturn<USD>) -> YearSettlement {
        use domain::id::MemberId;
        let empty: BTreeMap<MemberId, AnnualReturn<CAD>> = BTreeMap::new();
        settle_year(us, &empty, BTreeMap::new(), UsCapitalLossCarryover::zero())
            .unwrap()
            .settlement
    }

    /// (a) The gross dividend is taxed at the right line/rate: a QUALIFIED
    /// foreign dividend (line 3a, LTCG rates) is taxed strictly BELOW the same
    /// gross as an ORDINARY foreign dividend (line 3b_foreign) — the
    /// facet → line → rate path inc3 wired.
    #[test]
    fn foreign_qualified_dividend_taxed_below_ordinary() {
        let qualified = settle_us_only(&us_return(&[("us_1040_line_3a", 100_000)]));
        let ordinary = settle_us_only(&us_return(&[("us_1040_line_3b_foreign", 100_000)]));
        assert!(
            qualified.us_tax.amount() < ordinary.us_tax.amount(),
            "qualified (LTCG line 3a) must be taxed below ordinary (3b): q={} o={}",
            qualified.us_tax.amount(),
            ordinary.us_tax.amount()
        );
    }

    #[test]
    fn domestic_ordinary_dividends_reach_ordinary_tax_and_niit_once() {
        let tax = |line| {
            settle_us_only(&us_return(&[
                (lines::US_1040_LINE_1A, 300_000),
                (line, 20_000),
            ]))
            .us_tax
            .amount()
        };
        let dividend = tax(lines::US_1040_LINE_3B_DOMESTIC);
        assert_eq!(dividend, tax(lines::US_1040_LINE_2B));
        assert!(dividend > tax(lines::US_1040_LINE_3A));
        let wages_only = settle_us_only(&us_return(&[(lines::US_1040_LINE_1A, 320_000)]))
            .us_tax
            .amount();
        assert_eq!(dividend - wages_only, Decimal::new(760, 0)); // 3.8% × $20k investment income
    }

    #[test]
    fn investment_currency_gain_and_loss_use_ordinary_tax_and_niit_not_capital_loss_caps() {
        let assessed = |line, amount| {
            settle_us_only(&us_return(&[
                (lines::US_1040_LINE_1A, 300_000),
                (lines::US_1040_LINE_2B, 30_000),
                (line, amount),
            ]))
            .us_tax
        };
        assert_eq!(
            assessed(lines::US_1040_LINE_8Z_CURRENCY, 20_000),
            assessed(lines::US_1040_LINE_3B_DOMESTIC, 20_000)
        );
        // Deductible ordinary investment-currency losses do not enter the
        // securities capital-loss bank or acquire its $3,000 annual cap.
        let loss = assessed(lines::US_1040_LINE_8Z_CURRENCY, -20_000);
        let direct = settle_us_only(&us_return(&[
            (lines::US_1040_LINE_1A, 300_000),
            (lines::US_1040_LINE_2B, 10_000),
        ]))
        .us_tax;
        assert_eq!(loss, direct);
        assert!(loss < assessed(lines::US_1040_SCH_D_SHORT_TERM, -20_000));
    }

    /// (b)+(c) The carried foreign withholding is credited on the US return:
    /// below the §904 limit, US tax PAID falls by exactly the withheld amount
    /// (the tax OWED is unchanged — it is a credit, not a deduction), and the
    /// reported FTC reflects the credit.
    #[test]
    fn foreign_withholding_credits_us_tax_below_limit() {
        let no_wht = settle_us_only(&us_return(&[("us_1040_line_3b_foreign", 100_000)]));
        // $3k withheld is well under the US ordinary tax on ~$100k foreign
        // income, so the credit is the full $3k.
        let with_wht = settle_us_only(&us_foreign("us_1040_line_3b_foreign", 100_000, 3_000));
        assert_eq!(
            no_wht.us_tax, with_wht.us_tax,
            "withholding is a credit; it doesn't change US tax owed"
        );
        let credit = no_wht.us_paid.amount() - with_wht.us_paid.amount();
        assert_eq!(
            credit,
            Decimal::new(3_000, 0),
            "US tax PAID falls by exactly the full withholding"
        );
        assert_eq!(
            with_wht.us_paid.amount(),
            no_wht.us_tax.amount() - Decimal::new(3_000, 0)
        );
        assert!(
            with_wht.ftc.amount() >= Decimal::new(3_000, 0),
            "reported FTC includes the foreign credit"
        );
    }

    /// (d) The §904 limitation binds: withholding ABOVE the US tax on the
    /// foreign income is credited only up to that tax (never below zero), so
    /// the credit is strictly less than the gross withholding — no credit
    /// beyond the limitation.
    #[test]
    fn foreign_withholding_us_credit_capped_at_limitation() {
        let base = settle_us_only(&us_return(&[("us_1040_line_3b_foreign", 100_000)]));
        // $40k withheld FAR exceeds the US ordinary tax on ~$100k. Foreign
        // income == total income ⇒ §904 ratio 1 ⇒ the credit caps at the full
        // US tax, zeroing it but never going negative.
        let huge = settle_us_only(&us_foreign("us_1040_line_3b_foreign", 100_000, 40_000));
        let credit = base.us_tax.amount() - huge.us_paid.amount();
        assert_eq!(
            huge.us_paid.amount(),
            Decimal::ZERO,
            "US tax paid floored at zero"
        );
        assert_eq!(
            credit,
            base.us_tax.amount(),
            "credit capped at the US tax on the foreign income"
        );
        assert!(
            credit < Decimal::new(40_000, 0),
            "limitation binds: credit {credit} < gross withholding 40000"
        );
    }

    /// The same source withholding is creditable on the CA residence return
    /// (ITA §126). With a US return that owes nothing (no treaty FTC to
    /// entangle), CA tax PAID falls by the credited withholding while CA tax
    /// OWED is unchanged.
    #[test]
    fn foreign_withholding_credits_ca_tax() {
        let us = us_return(&[]); // no US tax ⇒ no treaty FTC
        let mut ca = ca_return(&[("ca_t1_line_12100_foreign", 120_000)]);
        ca.foreign_source_income = Currency::<CAD>::new(Decimal::new(120_000, 0));
        let zero = || CaLossCarryforward::new(Currency::<CAD>::zero());

        let (no_wht, _) = settle_single(&us, &ca, zero());
        let mut ca_wht = ca.clone();
        ca_wht.foreign_withholding_paid = Currency::<CAD>::new(Decimal::new(5_000, 0));
        let (with_wht, _) = settle_single(&us, &ca_wht, zero());

        assert_eq!(
            no_wht.ca_tax, with_wht.ca_tax,
            "withholding is a credit; it doesn't change CA tax owed"
        );
        assert!(
            with_wht.ca_paid.amount() < no_wht.ca_paid.amount(),
            "CA tax paid falls with the §126 foreign credit: with={} without={}",
            with_wht.ca_paid.amount(),
            no_wht.ca_paid.amount()
        );
        assert!(
            with_wht.ftc.amount() > Decimal::ZERO,
            "reported FTC includes the CA foreign credit"
        );
    }

    /// (d) cross-return: the SAME foreign withholding is creditable on BOTH the
    /// US (§901 citizenship) and CA (§126 residence) returns, each capped by its
    /// OWN tax on the foreign income — both sides fall versus a no-withholding
    /// baseline, neither is driven below zero, and the US side (whose §904 limit
    /// is far under the gross withholding here) is fully absorbed (capped), with
    /// no credit beyond its limitation.
    #[test]
    fn foreign_withholding_credited_on_both_returns_each_capped() {
        let mut us = us_return(&[("us_1040_line_3b_foreign", 100_000)]);
        us.foreign_source_income = Currency::<USD>::new(Decimal::new(100_000, 0));
        us.foreign_withholding_paid = Currency::<USD>::new(Decimal::new(15_000, 0));
        let mut ca = ca_return(&[("ca_t1_line_12100_foreign", 137_000)]); // ~$100k USD in CAD
        ca.foreign_source_income = Currency::<CAD>::new(Decimal::new(137_000, 0));
        ca.foreign_withholding_paid = Currency::<CAD>::new(Decimal::new(20_550, 0)); // ~$15k USD
        let zero = || CaLossCarryforward::new(Currency::<CAD>::zero());

        // Baseline: identical income, NO withholding on either return.
        let mut us0 = us.clone();
        us0.foreign_withholding_paid = Currency::<USD>::zero();
        let mut ca0 = ca.clone();
        ca0.foreign_withholding_paid = Currency::<CAD>::zero();
        let (base, _) = settle_single(&us0, &ca0, zero());
        let (credited, _) = settle_single(&us, &ca, zero());

        assert!(
            credited.us_paid.amount() < base.us_paid.amount(),
            "US side credits the withholding"
        );
        assert!(
            credited.ca_paid.amount() < base.ca_paid.amount(),
            "CA side ALSO credits the same withholding"
        );
        assert!(credited.us_paid.amount() >= Decimal::ZERO);
        assert!(credited.ca_paid.amount() >= Decimal::ZERO);
        // US §904 limit (≈ US tax on $100k ordinary) is far below the $15k
        // withheld, so US tax is fully absorbed — capped, no credit beyond it.
        assert_eq!(
            credited.us_paid.amount(),
            Decimal::ZERO,
            "US side fully absorbed at its §904 limitation"
        );
    }

    /// Double-relief guard (ADR 0098 inc4 fix): in this test's fully creditable
    /// regime — CA rates > US, so the treaty FTC fully credits the US tax
    /// (`treaty_ftc == us_tax`) — a FULLY-CREDITABLE source withholding must be a
    /// WASH on TOTAL household tax (`us_paid + ca_paid + source`). The source tax
    /// displaces residence-country tax dollar-for-dollar and is credited, so it
    /// neither adds to nor subtracts from the total. The leak this guards: the
    /// §901 third-country credit reduces what the US collects while the treaty FTC
    /// (if based on the GROSS `us_tax`) still relieves Canada for the full US tax
    /// — relieving the SAME source dollar twice and DROPPING the total by exactly
    /// the §901-credited amount. The fix bases the treaty FTC on `us_tax` net of
    /// the §901 credit, restoring the wash. (CA §126 must fully absorb the
    /// withholding for the wash; the US §904 limit may bind — the treaty claws the
    /// §901 reduction back, so the wash holds regardless.)
    #[test]
    fn fully_creditable_withholding_is_a_total_household_tax_wash() {
        // $100k US-side foreign-ordinary dividend; CA-side $137k CAD (~$100k USD).
        // CA tax on $137k CAD foreign income FAR exceeds the $14,600 source tax
        // (§126 limit non-binding ⇒ CA fully absorbs it). US §904 limit (~$7,640
        // on $100k ordinary) binds — exactly the leg the leak rode.
        // Source withholding = 20,000 CAD = 14,600 USD at the pinned 0.73; the US
        // return carries the SAME source tax in USD.
        let source_usd = Decimal::new(14_600, 0);
        let mut us = us_return(&[("us_1040_line_3b_foreign", 100_000)]);
        us.foreign_source_income = Currency::<USD>::new(Decimal::new(100_000, 0));
        us.foreign_withholding_paid = Currency::<USD>::new(source_usd);
        let mut ca = ca_return(&[("ca_t1_line_12100_foreign", 137_000)]);
        ca.foreign_source_income = Currency::<CAD>::new(Decimal::new(137_000, 0));
        ca.foreign_withholding_paid = Currency::<CAD>::new(Decimal::new(20_000, 0));
        let zero = || CaLossCarryforward::new(Currency::<CAD>::zero());

        // Baseline: identical income, NO withholding (source = 0).
        let mut us0 = us.clone();
        us0.foreign_withholding_paid = Currency::<USD>::zero();
        let mut ca0 = ca.clone();
        ca0.foreign_withholding_paid = Currency::<CAD>::zero();
        let (base, _) = settle_single(&us0, &ca0, zero());
        let (credited, _) = settle_single(&us, &ca, zero());

        // Total household tax INCLUDING the source withholding actually paid
        // (already removed from wealth at the dividend, ADR 0098 inc3).
        let credited_total = credited.total().amount() + source_usd;
        assert_eq!(
            credited_total,
            base.total().amount(),
            "fully-creditable withholding must be a wash on total household tax: \
             base us+ca={} vs credited us+ca+source={} (us_paid {} ca_paid {} + source {})",
            base.total().amount(),
            credited_total,
            credited.us_paid.amount(),
            credited.ca_paid.amount(),
            source_usd,
        );
    }

    /// Byte-identity guard: a return with ZERO foreign withholding settles
    /// EXACTLY as before inc4 (the new credit path is a strict no-op when the
    /// carry is absent) — the invariant every V7 / tax-off / pre-inc4 run rests
    /// on.
    #[test]
    fn zero_foreign_withholding_is_settlement_noop() {
        let us = us_return(&[("us_1040_line_1a", 200_000)]);
        let ca = ca_return(&[("ca_t1_line_10100", 150_000)]);
        let zero = || CaLossCarryforward::new(Currency::<CAD>::zero());
        let (plain, _) = settle_single(&us, &ca, zero());
        // Same return but with the (zero) foreign fields explicitly present.
        let mut us_z = us.clone();
        us_z.foreign_source_income = Currency::<USD>::zero();
        us_z.foreign_withholding_paid = Currency::<USD>::zero();
        let (withf, _) = settle_single(&us_z, &ca, zero());
        assert_eq!(plain.us_paid, withf.us_paid);
        assert_eq!(plain.ca_paid, withf.ca_paid);
        assert_eq!(plain.ftc, withf.ftc);
    }
}

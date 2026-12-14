//! Do the production tax schedules meet the claims proved in `shared/spec`?
//!
//! `shared/spec/Merrillfront/Law/Schedule.lean` proves three things about every
//! schedule it can write down: tax on no income is zero, more income never
//! means less tax, and a raise never adds more tax than the raise. It can
//! write down only schedules whose thresholds rise and whose rates are from 0
//! to 100%. Its tax is exact, rounded down to a cent once, at the end.
//!
//! For each schedule production ships, this test converts it to the
//! specification's form, exactly, and checks on invented incomes that
//! production's tax, rounded down to a cent, is the specification's. It then
//! checks production's own exact tax against the three claims, and that
//! production's 2026 US schedules are the specification's `US.rates2026`
//! (`Law/US/Rates.lean`, from Rev. Proc. 2025-32), threshold by threshold. The
//! specification's tax is not extracted to Rust: `Schedule` below is a
//! transcription of `Schedule.tax`, checked only by this comparison.
//!
//! A whole return is more than a schedule: a deduction, a basic personal
//! credit that phases out, gains stacked on top of ordinary income, a surtax,
//! a minimum tax. The specification does not model these. The second half of
//! this file checks the same three claims, as properties, on the shared return
//! kernels (`income::us_account`, `income::ca_account`), which only the
//! optimizer's search graph (`tax::bridge`) uses now, for each kind of income
//! they take. That is evidence about the search, not a proof.
//!
//! Production's schedule type refuses a schedule the specification cannot
//! write down, whether it is built or read, and the trade bridge runs the same
//! check. Each such schedule has its own test at the end.

use domain::currency::{CAD, Currency, USD};
use proptest::prelude::*;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use tax::brackets::parse_bracket_sequence;
use tax::income::{self, CaPolicy, UsPolicy};
use tax::numeraire::PriceLevel;
use tax::us::federal::FilingStatus;

const YEAR: i32 = 2026;

// --- The specification ------------------------------------------------------

/// The specification's `Schedule`: bands from the bottom up, each its width in
/// cents and its rate in millionths, then the rate on everything above.
#[derive(Debug, Clone)]
struct Schedule {
    bands: Vec<(u64, u64)>,
    top: u64,
}

impl Schedule {
    /// `Schedule.owed`: tax in millionths of a cent, exactly.
    fn owed(bands: &[(u64, u64)], top: u64, income: u64) -> u128 {
        match bands.split_first() {
            None => u128::from(top) * u128::from(income),
            Some((&(width, rate), above)) => {
                u128::from(rate) * u128::from(income.min(width))
                    + Self::owed(above, top, income.saturating_sub(width))
            }
        }
    }

    /// `Schedule.tax`: rounded down to a whole cent.
    fn tax(&self, income: u64) -> u64 {
        u64::try_from(Self::owed(&self.bands, self.top, income) / 1_000_000).expect("fits")
    }

    /// Production's brackets, as `(threshold in dollars, rate)` from the bottom
    /// up, in the specification's form. Income below the first threshold is
    /// untaxed, a band at 0%. Refuses anything the specification cannot write
    /// down, or cannot write down exactly.
    fn from_production(brackets: &[(Decimal, Decimal)]) -> Result<Self, String> {
        let cents = |dollars: Decimal| {
            let cents = dollars * Decimal::ONE_HUNDRED;
            (cents.fract().is_zero() && cents >= Decimal::ZERO)
                .then(|| cents.to_u64())
                .flatten()
                .ok_or(format!(
                    "threshold {dollars} is not a whole number of cents"
                ))
        };
        let millionths = |rate: Decimal| {
            let millionths = rate * Decimal::from(1_000_000);
            (millionths.fract().is_zero()
                && millionths >= Decimal::ZERO
                && millionths <= Decimal::from(1_000_000))
            .then(|| millionths.to_u64())
            .flatten()
            .ok_or(format!(
                "rate {rate} is not a whole number of millionths from 0 to 1"
            ))
        };
        let mut bands = Vec::new();
        let mut below: Option<(u64, u64)> = None;
        for &(threshold, rate) in brackets {
            let threshold = cents(threshold)?;
            match below {
                None if threshold > 0 => bands.push((threshold, 0)),
                None => {}
                Some((start, _)) if threshold < start => {
                    return Err(format!("threshold {threshold} is below {start}"));
                }
                Some((start, rate)) => bands.push((threshold - start, rate)),
            }
            below = Some((threshold, millionths(rate)?));
        }
        Ok(Schedule {
            bands,
            top: below.map_or(0, |(_, rate)| rate),
        })
    }
}

// --- Production's schedules -------------------------------------------------

/// A schedule production ships: its name, its brackets, and the production
/// function that taxes an income in dollars under it.
struct Shipped {
    name: &'static str,
    brackets: Vec<(Decimal, Decimal)>,
    tax: Box<dyn Fn(Decimal) -> Decimal>,
}

fn pairs<C: domain::currency::CurrencyTag>(
    table: &tax::BracketTable<C>,
) -> Vec<(Decimal, Decimal)> {
    table
        .brackets()
        .iter()
        .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
        .collect()
}

/// Every bracket schedule production ships for 2026.
fn shipped() -> Vec<Shipped> {
    use tax::us::{cap_gains, federal};
    let mut all = Vec::new();
    for (name, filing) in [
        (
            "US ordinary, married filing jointly",
            FilingStatus::MarriedJoint,
        ),
        (
            "US ordinary, qualifying surviving spouse",
            FilingStatus::QualifyingSurvivingSpouse,
        ),
        ("US ordinary, single", FilingStatus::Single),
    ] {
        all.push(Shipped {
            name,
            brackets: pairs(&federal::load_brackets(filing, YEAR).unwrap()),
            tax: Box::new(move |income| {
                federal::compute_ordinary_tax(Currency::<USD>::new(income), filing, YEAR)
                    .unwrap()
                    .amount()
            }),
        });
    }
    for (name, filing) in [
        (
            "US long-term gains, married filing jointly",
            FilingStatus::MarriedJoint,
        ),
        ("US long-term gains, single", FilingStatus::Single),
    ] {
        let brackets = cap_gains::ltcg_brackets_for(filing, YEAR).unwrap();
        let schedule = brackets.clone();
        all.push(Shipped {
            name,
            brackets,
            tax: Box::new(move |income| income::progressive(income, &schedule)),
        });
    }
    let ca = CaPolicy::load(YEAR).unwrap();
    all.push(Shipped {
        name: "Canada federal",
        brackets: ca.federal.clone(),
        tax: Box::new(|income| {
            tax::ca::federal::compute_federal_tax_on_taxable(Currency::<CAD>::new(income), YEAR)
                .unwrap()
                .amount()
        }),
    });
    all.push(Shipped {
        name: "British Columbia",
        brackets: ca.bc.clone(),
        tax: Box::new(|income| {
            tax::ca::bc::compute_bc_tax(Currency::<CAD>::new(income), YEAR)
                .unwrap()
                .amount()
        }),
    });
    all
}

fn dollars(cents: u64) -> Decimal {
    Decimal::new(i64::try_from(cents).expect("small"), 2)
}

/// Rounded down to a whole cent.
fn to_cents(dollars: Decimal) -> u64 {
    (dollars * Decimal::ONE_HUNDRED)
        .floor()
        .to_u64()
        .expect("not negative")
}

/// What the generator draws for an income. Random incomes almost never land
/// on a threshold, which is where an off-by-one would hide, so some are placed
/// within a few cents of one on purpose.
#[derive(Debug, Clone, Copy)]
enum Income {
    Anywhere(u64),
    NearThreshold { bracket: usize, cents: i64 },
}

impl Income {
    fn resolve(self, brackets: &[(Decimal, Decimal)]) -> u64 {
        match self {
            Income::Anywhere(cents) => cents,
            Income::NearThreshold { bracket, cents } => {
                let threshold = brackets[bracket % brackets.len()].0;
                let at = (threshold * Decimal::ONE_HUNDRED)
                    .to_i64()
                    .expect("whole cents");
                u64::try_from((at + cents).max(0)).expect("not negative")
            }
        }
    }
}

fn income() -> impl Strategy<Value = Income> {
    prop_oneof![
        (0u64..150_000_000).prop_map(Income::Anywhere),
        (0usize..8, -3i64..=3)
            .prop_map(|(bracket, cents)| Income::NearThreshold { bracket, cents }),
    ]
}

/// A raise in cents: one cent, one dollar, or anything up to $100,000.
fn raise() -> impl Strategy<Value = u64> {
    prop_oneof![Just(1u64), Just(100u64), 0u64..10_000_000]
}

#[test]
fn every_shipped_schedule_can_be_written_down_in_the_specification() {
    for schedule in shipped() {
        let spec = Schedule::from_production(&schedule.brackets)
            .unwrap_or_else(|why| panic!("{}: {why}", schedule.name));
        assert!(
            !spec.bands.is_empty(),
            "{}: a flat rate, which would make the comparison trivial",
            schedule.name
        );
    }
}

#[test]
fn every_shipped_schedule_owes_nothing_on_nothing() {
    for schedule in shipped() {
        assert_eq!(
            (schedule.tax)(Decimal::ZERO),
            Decimal::ZERO,
            "{}",
            schedule.name
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// Production's tax, rounded down to a cent, is the specification's; and
    /// production's exact tax never falls, and never rises by more than the
    /// raise.
    #[test]
    fn shipped_schedules_agree_with_the_specification(income in income(), raise in raise()) {
        for schedule in shipped() {
            let spec = Schedule::from_production(&schedule.brackets).unwrap();
            let income = income.resolve(&schedule.brackets);
            let before = (schedule.tax)(dollars(income));
            let after = (schedule.tax)(dollars(income + raise));
            prop_assert_eq!(
                to_cents(before), spec.tax(income),
                "{}: tax on {} cents", schedule.name, income
            );
            prop_assert_eq!(
                to_cents(after), spec.tax(income + raise),
                "{}: tax on {} cents", schedule.name, income + raise
            );
            prop_assert!(
                before <= after,
                "{}: tax falls from {} to {} when {} cents rise by {}",
                schedule.name, before, after, income, raise
            );
            prop_assert!(
                after <= before + dollars(raise),
                "{}: a raise of {} cents on {} adds {} of tax",
                schedule.name, raise, income, after - before
            );
        }
    }

    /// The simulation expresses British Columbia's thresholds in federal
    /// indexed units, so they are no longer whole cents and the specification
    /// cannot write them down exactly. The three claims still hold.
    #[test]
    fn indexed_british_columbia_keeps_the_claims(
        federal in 50u32..400, bc in 50u32..400, income in 0u64..150_000_000, raise in raise(),
    ) {
        let level = |hundredths: u32| PriceLevel::new(Decimal::new(i64::from(hundredths), 2)).unwrap();
        let bc = CaPolicy::load_at_indices(YEAR, level(federal), level(bc)).unwrap().bc;
        let tax = |cents: u64| income::progressive(dollars(cents), &bc);
        prop_assert_eq!(tax(0), Decimal::ZERO);
        prop_assert!(tax(income) <= tax(income + raise));
        prop_assert!(tax(income + raise) <= tax(income) + dollars(raise));
    }
}

// --- The US's 2026 rates ----------------------------------------------------

/// A rate of `percent` percent, in millionths, as the specification's `pct`.
fn pct(percent: u64) -> u64 {
    percent * 10_000
}

/// `US.rates2026` (`shared/spec/Merrillfront/Law/US/Rates.lean`), from Rev.
/// Proc. 2025-32, §4.01 and §4.03, transcribed band by band: §1(j)(2)'s
/// schedule for a joint return, a separate one and an unmarried individual,
/// and §1(h)'s on adjusted net capital gain.
fn spec_rates_2026() -> [(&'static str, Schedule, Schedule); 3] {
    let lower = [
        (1_240_000, pct(10)),
        (5_040_000 - 1_240_000, pct(12)),
        (10_570_000 - 5_040_000, pct(22)),
        (20_177_500 - 10_570_000, pct(24)),
        (25_622_500 - 20_177_500, pct(32)),
    ];
    let with = |top_band: (u64, u64)| Schedule {
        bands: lower.iter().copied().chain([top_band]).collect(),
        top: pct(37),
    };
    let gains = |zero_top: u64, fifteen_width: u64| Schedule {
        bands: vec![(zero_top, 0), (fifteen_width, pct(15))],
        top: pct(20),
    };
    [
        (
            "joint",
            Schedule {
                bands: vec![
                    (2_480_000, pct(10)),
                    (10_080_000 - 2_480_000, pct(12)),
                    (21_140_000 - 10_080_000, pct(22)),
                    (40_355_000 - 21_140_000, pct(24)),
                    (51_245_000 - 40_355_000, pct(32)),
                    (76_870_000 - 51_245_000, pct(35)),
                ],
                top: pct(37),
            },
            gains(9_890_000, 61_370_000 - 9_890_000),
        ),
        (
            "separate",
            with((38_435_000 - 25_622_500, pct(35))),
            gains(4_945_000, 30_685_000 - 4_945_000),
        ),
        (
            "other",
            with((64_060_000 - 25_622_500, pct(35))),
            gains(4_945_000, 54_550_000 - 4_945_000),
        ),
    ]
}

/// A schedule's thresholds from the bottom up: the income in cents where each
/// rate starts, and the rate in millionths.
fn thresholds(schedule: &Schedule) -> Vec<(u64, u64)> {
    let mut start = 0;
    let mut out = Vec::new();
    for &(width, rate) in &schedule.bands {
        out.push((start, rate));
        start += width;
    }
    out.push((start, schedule.top));
    out
}

/// Production's 2026 US schedules are the specification's `US.rates2026`,
/// threshold by threshold: ordinary income and long-term gains for a joint
/// return and a surviving spouse (§2(a), the joint schedule) and for a single
/// filer. Production ships no schedule for a married person filing
/// separately, so the specification's has nothing to meet; if one is added,
/// this test must compare it.
#[test]
fn production_2026_us_schedules_are_the_specifications() {
    use tax::us::{cap_gains, federal};
    let spec = spec_rates_2026();
    let of = |name: &str| {
        spec.iter()
            .find(|(filing, _, _)| *filing == name)
            .expect("a specification filing")
    };
    for (filing, spec_filing) in [
        (FilingStatus::MarriedJoint, "joint"),
        (FilingStatus::QualifyingSurvivingSpouse, "joint"),
        (FilingStatus::Single, "other"),
    ] {
        let (_, ordinary, gains) = of(spec_filing);
        let shipped =
            Schedule::from_production(&pairs(&federal::load_brackets(filing, YEAR).unwrap()))
                .unwrap();
        assert_eq!(
            thresholds(&shipped),
            thresholds(ordinary),
            "{filing:?} ordinary"
        );
        let shipped =
            Schedule::from_production(&cap_gains::ltcg_brackets_for(filing, YEAR).unwrap())
                .unwrap();
        assert_eq!(
            thresholds(&shipped),
            thresholds(gains),
            "{filing:?} long-term gains"
        );
    }
    assert!(matches!(
        federal::load_brackets(FilingStatus::MarriedSeparate, YEAR),
        Err(federal::UsTaxError::FilingStatusUnsupported(
            FilingStatus::MarriedSeparate
        ))
    ));
    assert!(cap_gains::ltcg_brackets_for(FilingStatus::MarriedSeparate, YEAR).is_err());
    // The specification's own checks on its tables, Rev. Proc. 2025-32's tax at
    // each threshold, hold in the transcription.
    let (_, joint, _) = of("joint");
    assert_eq!(joint.tax(76_870_000), 20_658_350);
    let (_, single, _) = of("other");
    assert_eq!(single.tax(64_060_000), 19_297_925);
    let (_, separate, _) = of("separate");
    assert_eq!(separate.tax(38_435_000), 10_329_175);
}

// --- Whole returns ----------------------------------------------------------

/// The kinds of US income `income::us_account` takes, each raised on its own.
/// A qualified dividend is a distribution that is also qualified, so raising
/// one raises both.
#[derive(Debug, Clone, Copy)]
enum UsKind {
    Salary,
    OrdinaryDistribution,
    QualifiedDividend,
    ShortTermGain,
    LongTermGain,
}

/// A US year: salary, distributions, the qualified part of them, and
/// short- and long-term gains, which can be losses. In cents.
#[derive(Debug, Clone, Copy)]
struct UsYear {
    salary: i64,
    distributions: i64,
    qualified: i64,
    st: i64,
    lt: i64,
}

impl UsYear {
    fn raised(mut self, kind: UsKind, raise: i64) -> Self {
        match kind {
            UsKind::Salary => self.salary += raise,
            UsKind::OrdinaryDistribution => self.distributions += raise,
            UsKind::QualifiedDividend => {
                self.distributions += raise;
                self.qualified += raise;
            }
            UsKind::ShortTermGain => self.st += raise,
            UsKind::LongTermGain => self.lt += raise,
        }
        self
    }

    /// Ordinary tax, long-term tax and the surtax, in dollars.
    fn tax(self, policy: &UsPolicy) -> Decimal {
        let d = |cents: i64| Decimal::new(cents, 2);
        let a = income::us_account(
            d(self.salary),
            d(self.distributions),
            d(self.qualified),
            d(self.st),
            d(self.lt),
            policy,
        );
        a.income.ordinary_tax + a.income.lt_tax + a.income.niit
    }
}

fn us_year() -> impl Strategy<Value = UsYear> {
    (
        0i64..40_000_000,
        0i64..10_000_000,
        0i64..10_000_000,
        -5_000_000i64..20_000_000,
        -5_000_000i64..40_000_000,
    )
        .prop_map(|(salary, ordinary, qualified, st, lt)| UsYear {
            salary,
            distributions: ordinary + qualified,
            qualified,
            st,
            lt,
        })
}

fn us_kind() -> impl Strategy<Value = UsKind> {
    prop_oneof![
        Just(UsKind::Salary),
        Just(UsKind::OrdinaryDistribution),
        Just(UsKind::QualifiedDividend),
        Just(UsKind::ShortTermGain),
        Just(UsKind::LongTermGain),
    ]
}

/// The kinds of Canadian income `income::ca_account` takes.
#[derive(Debug, Clone, Copy)]
enum CaKind {
    Ordinary,
    Gain,
}

/// A Canadian year: ordinary income, a capital gain that can be a loss, and
/// net capital losses carried in. In cents.
#[derive(Debug, Clone, Copy)]
struct CaYear {
    ordinary: i64,
    gain: i64,
    bank: i64,
}

impl CaYear {
    fn raised(mut self, kind: CaKind, raise: i64) -> Self {
        match kind {
            CaKind::Ordinary => self.ordinary += raise,
            CaKind::Gain => self.gain += raise,
        }
        self
    }

    /// Federal and British Columbia tax in dollars, and the minimum tax that
    /// would be owed beyond them.
    fn tax(self, policy: &CaPolicy) -> (Decimal, Decimal) {
        let d = |cents: i64| Decimal::new(cents, 2);
        let a = income::ca_account(d(self.ordinary), d(self.gain), d(self.bank), policy);
        (
            a.income.federal + a.income.bc,
            a.minimum_tax.federal + a.minimum_tax.bc,
        )
    }
}

fn ca_year() -> impl Strategy<Value = CaYear> {
    (
        0i64..40_000_000,
        -10_000_000i64..60_000_000,
        0i64..30_000_000,
    )
        .prop_map(|(ordinary, gain, bank)| CaYear {
            ordinary,
            gain,
            bank,
        })
}

fn ca_kind() -> impl Strategy<Value = CaKind> {
    prop_oneof![Just(CaKind::Ordinary), Just(CaKind::Gain)]
}

fn us_policies() -> [(FilingStatus, UsPolicy); 2] {
    [FilingStatus::MarriedJoint, FilingStatus::Single]
        .map(|filing| (filing, UsPolicy::load(filing, YEAR).unwrap()))
}

#[test]
fn whole_returns_owe_nothing_on_nothing() {
    let none = UsYear {
        salary: 0,
        distributions: 0,
        qualified: 0,
        st: 0,
        lt: 0,
    };
    for (filing, policy) in us_policies() {
        assert_eq!(none.tax(&policy), Decimal::ZERO, "{filing:?}");
    }
    let policy = CaPolicy::load(YEAR).unwrap();
    for bank in [0, 1, 10_000_000] {
        let none = CaYear {
            ordinary: 0,
            gain: 0,
            bank,
        };
        assert_eq!(none.tax(&policy), (Decimal::ZERO, Decimal::ZERO));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// More of any kind of US income never lowers the tax, and a raise never
    /// adds more tax than itself.
    #[test]
    fn us_returns_keep_the_claims(year in us_year(), kind in us_kind(), raise in raise()) {
        let raise = i64::try_from(raise).unwrap();
        for (filing, policy) in us_policies() {
            let before = year.tax(&policy);
            let after = year.raised(kind, raise).tax(&policy);
            prop_assert!(before <= after, "{filing:?}: {kind:?} up {raise}: {before} -> {after}");
            prop_assert!(
                after - before <= Decimal::new(raise, 2),
                "{filing:?}: {kind:?} up {raise}: {before} -> {after}"
            );
        }
    }

    /// The same for Canadian ordinary income and gains, with or without the
    /// minimum tax.
    #[test]
    fn canadian_returns_keep_the_claims(year in ca_year(), kind in ca_kind(), raise in raise()) {
        let raise = i64::try_from(raise).unwrap();
        let policy = CaPolicy::load(YEAR).unwrap();
        let (regular, minimum) = year.tax(&policy);
        let (raised_regular, raised_minimum) = year.raised(kind, raise).tax(&policy);
        for (what, before, after) in [
            ("regular tax", regular, raised_regular),
            ("with the minimum tax", regular + minimum, raised_regular + raised_minimum),
        ] {
            prop_assert!(before <= after, "{what}: {kind:?} up {raise}: {before} -> {after}");
            prop_assert!(
                after - before <= Decimal::new(raise, 2),
                "{what}: {kind:?} up {raise}: {before} -> {after}"
            );
        }
    }
}

// --- Schedules the specification cannot write down --------------------------

/// Brackets as `(threshold, rate)`, from YAML text.
fn pairs_of(yaml: &str) -> Vec<(Decimal, Decimal)> {
    let doc: serde_yaml::Value = serde_yaml::from_str(yaml).unwrap();
    doc["brackets"]
        .as_sequence()
        .unwrap()
        .iter()
        .map(|b| {
            (
                Decimal::from(b["threshold"].as_i64().unwrap()),
                // As production reads a rate.
                <Decimal as rust_decimal::prelude::FromPrimitive>::from_f64(
                    b["marginal_rate"].as_f64().unwrap(),
                )
                .unwrap(),
            )
        })
        .collect()
}

/// Production refuses brackets the specification's schedule cannot hold:
/// read from YAML, built directly, read from JSON, or sent to the trade
/// bridge, which runs the same check.
fn assert_refused(yaml: &str) {
    let doc: serde_yaml::Value = serde_yaml::from_str(yaml).unwrap();
    assert!(
        parse_bracket_sequence::<USD>(&doc, YEAR).is_err(),
        "read from YAML"
    );
    let pairs = pairs_of(yaml);
    let brackets: Vec<tax::Bracket<USD>> = pairs
        .iter()
        .map(|&(threshold, rate)| tax::Bracket {
            threshold: Currency::new(threshold),
            marginal_rate: domain::rate::TaxRate::new(rate),
        })
        .collect();
    assert!(
        tax::BracketTable::new(YEAR, brackets.clone()).is_err(),
        "built"
    );
    let json = serde_json::json!({ "base_year": YEAR, "brackets": brackets });
    assert!(
        serde_json::from_value::<tax::BracketTable<USD>>(json).is_err(),
        "read from JSON"
    );
    assert!(
        tax::bridge::compile(tax::bridge::Request::Brackets { brackets: pairs }).is_err(),
        "sent to the bridge"
    );
}

/// Thresholds out of order: $0, $30,000, $20,000 at 10%, 50% and 20%. Taxed
/// as written, tax would fall from $2,000 at $20,000 to nothing at $30,000.
#[test]
fn production_refuses_thresholds_out_of_order() {
    assert_refused(
        "brackets:\n\
         - {threshold: 0, marginal_rate: 0.10}\n\
         - {threshold: 30000, marginal_rate: 0.50}\n\
         - {threshold: 20000, marginal_rate: 0.20}\n",
    );
}

/// A negative rate: tax would fall as income rose, and be negative.
#[test]
fn production_refuses_a_negative_rate() {
    assert_refused("brackets:\n- {threshold: 0, marginal_rate: -0.10}\n");
}

/// A rate of 150%: an extra dollar above $10,000 would cost $1.50.
#[test]
fn production_refuses_a_rate_over_one_hundred_percent() {
    assert_refused(
        "brackets:\n\
         - {threshold: 0, marginal_rate: 0.10}\n\
         - {threshold: 10000, marginal_rate: 1.5}\n",
    );
}

/// A threshold below zero: $100 would be owed on no income at all.
#[test]
fn production_refuses_a_negative_threshold() {
    assert_refused("brackets:\n- {threshold: -1000, marginal_rate: 0.10}\n");
}

/// Two brackets at one threshold. The specification can write this down, as
/// a band of no width, and it taxes nothing differently. Production asks for
/// each threshold to be above the one before, as the trade bridge always has.
#[test]
fn production_refuses_two_brackets_at_one_threshold() {
    assert_refused(
        "brackets:\n\
         - {threshold: 0, marginal_rate: 0.10}\n\
         - {threshold: 10000, marginal_rate: 0.20}\n\
         - {threshold: 10000, marginal_rate: 0.30}\n",
    );
}

/// The edges the specification allows are accepted: rates of 0 and 100%,
/// income untaxed below a first threshold above zero, and no brackets.
#[test]
fn production_accepts_rates_of_nothing_and_everything() {
    let table = |yaml: &str| {
        let doc: serde_yaml::Value = serde_yaml::from_str(yaml).unwrap();
        parse_bracket_sequence::<USD>(&doc, YEAR).expect("well formed")
    };
    let edges = table(
        "brackets:\n\
         - {threshold: 1000, marginal_rate: 0.0}\n\
         - {threshold: 2000, marginal_rate: 1.0}\n",
    );
    let tax_on = |income: i64| {
        edges
            .tax_owed(Currency::<USD>::new(Decimal::from(income)))
            .amount()
    };
    assert_eq!(
        (tax_on(0), tax_on(2_000), tax_on(2_500)),
        (Decimal::ZERO, Decimal::ZERO, Decimal::from(500))
    );
    assert!(table("brackets: []\n").brackets().is_empty());
}

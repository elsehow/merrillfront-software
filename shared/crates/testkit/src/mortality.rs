//! Mortality-table fixtures: the vendored StatCan bare table + a synthetic
//! high-hazard table, and the default-overlay pricing sampler.

use sim::mortality::{MortalityMetadata, MortalityTable, PerSexQx};
use std::collections::BTreeMap;
use std::path::PathBuf;

/// Path to the vendored StatCan life table under `crates/sim/data`.
pub fn bare_table_path() -> PathBuf {
    // testkit's CARGO_MANIFEST_DIR is crates/testkit; the vendored table lives
    // under crates/sim/data.
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../sim/data/mortality/statcan_life_table_2026.toml")
}

/// A high-hazard in-memory table (`q_annual = 0.5` at every age) — forces a
/// `MemberDeceased` within the horizon with near-certainty, so the fire-order /
/// sole-emitter property (P2) is NOT vacuous. Mirrors
/// `mortality.rs::high_hazard_table_kills_member_within_horizon`.
pub fn high_hazard_table() -> MortalityTable {
    let mut male = BTreeMap::new();
    let mut female = BTreeMap::new();
    for age in 0..=110u32 {
        male.insert(age, 0.5_f64);
        female.insert(age, 0.5_f64);
    }
    MortalityTable {
        metadata: MortalityMetadata {
            source_id: "high-hazard".into(),
            source_description: "synthetic high-hazard (rygi P2)".into(),
            source_csv_path: "".into(),
            source_csv_sha256: "".into(),
            conversion_date: "2026-05-30".into(),
            ages_covered: vec![0, 110],
            units_q_x: "annual probability".into(),
        },
        q_x: PerSexQx { male, female },
        improvement: None,
        select: None,
    }
}

/// The default-overlay mortality sampler over the vendored StatCan table (the
/// v3.0.0 default), shared via `Arc` for `conditional_survival`. Same table the
/// canonical chain's `MortalitySpec::DefaultOverlays` resolves.
pub fn pricing_mortality_sampler() -> std::sync::Arc<sim::mortality::MortalitySampler> {
    use sim::mortality::MortalitySampler;
    let table = MortalityTable::load_default_overlays(&bare_table_path())
        .expect("load default-overlay mortality table");
    std::sync::Arc::new(MortalitySampler::new(
        table,
        events::SamplerId("intervention-pricing-mortality".into()),
    ))
}

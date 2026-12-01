//! Keep restricted housing snapshots outside the software distribution.
use std::{env, fs, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-env-changed=MERRILLFRONT_HOUSING_DATA_DIR");
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo OUT_DIR"));
    if env::var_os("CARGO_FEATURE_SYNTHETIC_DATA").is_some() {
        // Independently invented arithmetic fixture, not perturbed vendor rows.
        // Existing geographic keys exercise the same loader routes; no number
        // estimates the market in those locations.
        let mut snapshot = String::from(
            r#"
[meta]
source = "SYNTHETIC development fixture; not market observations"
source_url = "urn:merrillfront:invented-housing:v1"
price_vintage = "invented"
rent_vintage = "invented"
price_vintage_ym = "2026-10"
rent_vintage_ym = "2026-10"
price_uncertainty_pct = 0.10
rent_uncertainty_pct = 0.20
"#,
        );
        let mut houses = String::from(
            r#"
[meta]
source = "SYNTHETIC development fixture; no listings used"
vintage = "invented"
vintage_ym = "2026-10"
[anchor]
neighbourhood = "riley_park"
property_type = "detached"
bedrooms = 4
niceness_percentile = 50
"#,
        );
        for neighbourhood in ["riley_park", "mount_pleasant", "burnaby", "example_town"] {
            for beds in 0..=6 {
                let rent = 1000 + beds * 400;
                for (kind, base) in [
                    ("condo", 300000),
                    ("townhouse", 450000),
                    ("detached", 600000),
                ] {
                    let price = base + beds * 100000;
                    snapshot.push_str(&format!("\n[[price]]\nneighbourhood = {neighbourhood:?}\nproperty_type = {kind:?}\nbedrooms = {beds}\nn = 100\nquantiles = [{{p=10,cad={}}},{{p=50,cad={price}}},{{p=90,cad={}}}]\n", price * 4 / 5, price * 6 / 5));
                    if kind != "detached" {
                        snapshot.push_str(&format!("\n[[rent]]\nneighbourhood = {neighbourhood:?}\nproperty_type = {kind:?}\nbedrooms = {beds}\nn = 100\nquantiles = [{{p=10,cad={}}},{{p=50,cad={rent}}},{{p=90,cad={}}}]\n", rent * 4 / 5, rent * 6 / 5));
                    }
                }
                snapshot.push_str(&format!("\n[[spec_rent]]\nneighbourhood = {neighbourhood:?}\nbedrooms = {beds}\nn = 100\nquantiles = [{{p=10,cad={}}},{{p=50,cad={rent}}},{{p=90,cad={}}}]\n", rent * 4 / 5, rent * 6 / 5));
                houses.push_str(&format!("\n[[whole_house]]\nneighbourhood = {neighbourhood:?}\nbeds_min = {beds}\nn = 100\nlow = {}\nmid = {}\nhigh = {}\n", rent, rent * 2, rent * 3));
            }
        }
        fs::write(out.join("snapshot.toml"), snapshot).expect("write invented snapshot");
        fs::write(out.join("whole_house_rent.toml"), houses).expect("write invented house bands");
        return;
    }
    let root = PathBuf::from(env::var_os("MERRILLFRONT_HOUSING_DATA_DIR")
        .expect("Private build requires an explicit MERRILLFRONT_HOUSING_DATA_DIR; use home-cost/synthetic-data for development"));
    assert!(
        root.is_absolute() && root.is_dir(),
        "Housing dataset must be an explicit absolute directory"
    );
    for name in ["snapshot.toml", "whole_house_rent.toml"] {
        let source = root.join(name);
        println!("cargo:rerun-if-changed={}", source.display());
        fs::copy(source, out.join(name)).expect("read declared housing dataset");
    }
}

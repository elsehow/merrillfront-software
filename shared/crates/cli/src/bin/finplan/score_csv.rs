//! Validation shared by offline readers of retained Monte Carlo scores.
//! Seed IDs are integers, never floating-point measurements: rounding them
//! changes which simulated worlds a paired comparison joins.

use anyhow::{Context, bail};
use std::collections::HashSet;

pub(crate) fn parse_seed(text: &str) -> anyhow::Result<u64> {
    let text = text.trim();
    // Retain compatibility with integer IDs written as "42.0", without a
    // lossy f64 round trip (u64 IDs routinely exceed 2^53).
    let integer = if let Some((whole, fraction)) = text.split_once('.') {
        if fraction.is_empty() || !fraction.bytes().all(|b| b == b'0') {
            bail!("seed {text:?} must be an unsigned integer");
        }
        whole
    } else {
        text
    };
    if integer.is_empty() || !integer.bytes().all(|b| b.is_ascii_digit()) {
        bail!("seed {text:?} must be an unsigned integer");
    }
    integer
        .parse()
        .with_context(|| format!("seed {text:?} is outside the u64 range"))
}

pub(crate) fn validate_columns(columns: &[&str]) -> anyhow::Result<()> {
    let mut seen = HashSet::new();
    for column in columns {
        if column.is_empty() || !seen.insert(column) {
            bail!("empty or duplicate CSV column {column:?}");
        }
    }
    Ok(())
}

pub(crate) fn finite_number(text: &str) -> anyhow::Result<f64> {
    let value: f64 = text.trim().parse().context("parsing score CSV number")?;
    if !value.is_finite() {
        bail!("score CSV number must be finite, got {text:?}");
    }
    Ok(value)
}

pub(crate) fn goal_score(text: &str) -> anyhow::Result<f64> {
    let value = finite_number(text)?;
    if !(0.0..=1.0).contains(&value) {
        bail!("goal score must lie in [0, 1], got {value}");
    }
    Ok(value)
}

pub(crate) fn require_paired_paths(count: usize) -> anyhow::Result<()> {
    if count < 2 {
        bail!(
            "paired comparison requires at least two common seeds to estimate uncertainty; found {count}"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seed_ids_remain_exact_across_the_full_u64_range() {
        for seed in [
            0,
            42,
            9_007_199_254_740_992,
            9_007_199_254_740_993,
            u64::MAX,
        ] {
            assert_eq!(parse_seed(&seed.to_string()).unwrap(), seed);
            assert_eq!(parse_seed(&format!("{seed}.00")).unwrap(), seed);
        }
    }

    #[test]
    fn invalid_seeds_cannot_alias_real_worlds() {
        for value in [
            "",
            "NaN",
            "inf",
            "-1",
            "1.5",
            "1e3",
            "1.",
            "18446744073709551616",
        ] {
            assert!(parse_seed(value).is_err(), "accepted {value}");
        }
    }

    #[test]
    fn invalid_scores_and_ambiguous_columns_are_rejected() {
        for value in ["NaN", "inf", "-inf", "-0.01", "1.01"] {
            assert!(goal_score(value).is_err(), "accepted {value}");
        }
        assert!(validate_columns(&["seed", "goal", "goal"]).is_err());
        assert!(validate_columns(&["seed", ""]).is_err());
        assert!(require_paired_paths(0).is_err());
        assert!(require_paired_paths(1).is_err());
        assert!(require_paired_paths(2).is_ok());
    }
}

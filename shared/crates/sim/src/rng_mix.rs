//! `rng_mix` — the single home for the cross-sampler RNG **domain-mix**
//! constants (ADR 0052).
//!
//! Each sub-sampler of [`crate::joint_mc::JointMCSamplerChain`] receives an
//! independently-mixed seed derived from the path seed via XOR with a distinct
//! irrational-derived odd constant. Same path seed → reproducible draws per
//! marginal, but the marginals are de-correlated by the mix. Adding a sampler =
//! adding one more constant *here*; it does NOT perturb the existing samplers'
//! seeds (market and mortality keep the SAME mixed seed they got pre-3.0.0), so
//! adding a sampler cannot move a golden via seed-stream reshuffling — only via
//! its own coupling/hazard actually firing.
//!
//! **Determinism note — these VALUES are load-bearing and frozen.** Changing
//! any constant below reshuffles every downstream RNG stream and silently breaks
//! every golden and Layer-1 parity fixture. They MUST only ever be *added* to,
//! never edited. They live in one module precisely so the contract is auditable
//! in one place rather than scattered across the sampler files.
//!
//! ## Why these particular constants
//!
//! `0x9E37_79B9_7F4A_7C15` is the hex digits of 1/φ (the golden-ratio
//! reciprocal), the same constant Knuth's multiplicative hash uses — chosen for
//! its irrational decimal expansion, which avoids accidentally aliasing with
//! structured path seeds like sequential u64s. The disability/unemployment
//! constants are likewise irrational-derived odd constants (√3, √5 fractional
//! digits) distinct from each other and from mortality.
//!
//! ## Mortality's raw-seed exception (intentional — documented at the constant)
//!
//! There are TWO seed-mixing layers in this codebase, and they must not be
//! conflated:
//!
//! 1. The **cross-sampler domain mix** lives here: the joint chain hands each
//!    sub-sampler `seed ^ <SAMPLER>_DOMAIN_MIX`. Mortality participates fully —
//!    it is seeded with `seed ^ MORTALITY_DOMAIN_MIX` ([`MORTALITY_DOMAIN_MIX`]).
//!
//! 2. An optional **per-draw intra-sampler mix** (e.g. disability's
//!    `ONSET_MIX`/`DURATION_MIX`/`RESIDUAL_MIX`, unemployment's
//!    `SEP_MIX`/`DUR_MIX`/`SCAR_MIX`) splits a single sampler's *internal*
//!    streams so its multiple draw-kinds don't alias each other. Those are an
//!    implementation detail of each sampler and stay local to it.
//!
//! **Mortality has NO layer-2 per-draw mix — by design.** It draws a single
//! death-month stream per path, so it seeds exactly one `ChaCha8Rng` directly
//! from the *raw* (already domain-mixed) seed it receives, with no further XOR
//! (see [`crate::mortality::MortalitySampler::predraw_deaths`]). This is the
//! "raw seed" path: raw relative to layer-2, NOT relative to layer-1 — mortality
//! is still domain-separated via [`MORTALITY_DOMAIN_MIX`] at the chain seam.
//! Introducing a per-draw mix for mortality would reshuffle its draw stream and
//! break the v3.0.0 mortality calibration + golden contract; that is why this
//! exception is explicit and must be preserved.

/// Domain-separation constant for mortality's seed. Hex digits of 1/φ (the
/// golden-ratio reciprocal), the same constant Knuth's multiplicative hash uses
/// — chosen for its irrational decimal expansion, which avoids accidentally
/// aliasing with structured path seeds like sequential u64s.
///
/// NOTE: mortality applies NO further per-draw mix on top of this — it seeds one
/// `ChaCha8Rng` directly from `seed ^ MORTALITY_DOMAIN_MIX` and advances it
/// across the sorted member loop. See the module-level "raw-seed exception".
pub const MORTALITY_DOMAIN_MIX: u64 = 0x9E37_79B9_7F4A_7C15;

/// Domain-separation constant for disability's seed. A distinct
/// irrational-derived odd constant (√3 fractional digits) so the disability
/// marginal is de-correlated from both market (unmixed) and mortality. Added in
/// v3.0.0 (bead 34ie); does not change the market/mortality mixes, so the joint
/// chain's existing marginals are seed-stable.
pub const DISABILITY_DOMAIN_MIX: u64 = 0xBB67_AE85_84CA_A73B;

/// Domain-separation constant for unemployment's seed. A distinct
/// irrational-derived odd constant (√5 fractional digits) so the unemployment
/// marginal is de-correlated from market (unmixed), disability, and mortality.
/// Added in v3.0.0 (bead nvf, ADR 0060); does not change the existing mixes, so
/// the chain's market/disability/mortality marginals are seed-stable.
pub const UNEMPLOYMENT_DOMAIN_MIX: u64 = 0x3C6E_F372_FE94_F82A;

/// Domain-separation constant for the forced-move (housing rent-risk) sampler's
/// seed. A distinct irrational-derived odd constant (√7 fractional digits, the
/// SHA-512 `H4` initial-hash value) so the forced-move marginal is de-correlated
/// from market (unmixed), disability, unemployment, and mortality. Added in
/// v4.0.0 (ADR 0074 inc2b, tk 6rjdxt); does not change the existing mixes, so the
/// chain's other marginals are seed-stable. Like mortality, the forced-move
/// sampler applies NO further per-draw mix on top of this (single draw-kind: the
/// per-month move Bernoulli) — it seeds one `ChaCha8Rng` directly from
/// `seed ^ FORCED_MOVE_DOMAIN_MIX` (the raw-seed exception, relative to layer-2).
pub const FORCED_MOVE_DOMAIN_MIX: u64 = 0xA54F_F53A_5F1D_36F1;

#[cfg(test)]
mod tests {
    use super::*;

    /// Frozen-value guard. These constants are part of the determinism
    /// contract: any edit reshuffles RNG streams and breaks every golden. This
    /// test pins the exact literals so an accidental edit fails loudly here
    /// rather than silently in a golden diff.
    #[test]
    fn domain_mix_values_are_frozen() {
        assert_eq!(MORTALITY_DOMAIN_MIX, 0x9E37_79B9_7F4A_7C15);
        assert_eq!(DISABILITY_DOMAIN_MIX, 0xBB67_AE85_84CA_A73B);
        assert_eq!(UNEMPLOYMENT_DOMAIN_MIX, 0x3C6E_F372_FE94_F82A);
        assert_eq!(FORCED_MOVE_DOMAIN_MIX, 0xA54F_F53A_5F1D_36F1);
    }

    /// The three domain mixes must be pairwise distinct — that distinctness is
    /// what de-correlates the marginals. A copy-paste collision would silently
    /// correlate two samplers.
    #[test]
    fn domain_mixes_are_pairwise_distinct() {
        assert_ne!(MORTALITY_DOMAIN_MIX, DISABILITY_DOMAIN_MIX);
        assert_ne!(MORTALITY_DOMAIN_MIX, UNEMPLOYMENT_DOMAIN_MIX);
        assert_ne!(DISABILITY_DOMAIN_MIX, UNEMPLOYMENT_DOMAIN_MIX);
        assert_ne!(MORTALITY_DOMAIN_MIX, FORCED_MOVE_DOMAIN_MIX);
        assert_ne!(DISABILITY_DOMAIN_MIX, FORCED_MOVE_DOMAIN_MIX);
        assert_ne!(UNEMPLOYMENT_DOMAIN_MIX, FORCED_MOVE_DOMAIN_MIX);
    }
}

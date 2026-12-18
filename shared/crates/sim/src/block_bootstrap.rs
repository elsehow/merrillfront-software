//! Historical block-bootstrap index sequences.

use rand::Rng;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

/// Compute the block-bootstrap index sequence for a single run.
///
/// Byte-identical to upstream `bengmathew/tpaw`'s
/// `generate_sampling_indices` for `SamplingSpec::MonteCarlo` with one run,
/// given the same `(seed, block_size, stagger, num_months, series_len)`.
///
/// **Stagger discipline:** caller is responsible for translating any
/// run-index-derived stagger (TPAW's `stagger_run_starts: bool` mode) into a
/// concrete `stagger` value. Phase 1c callers always pass `stagger = 0`.
pub fn block_bootstrap_indices(
    seed: u64,
    block_size: u32,
    stagger: u32,
    num_months: u32,
    series_len: u32,
) -> Vec<u32> {
    let mut rng = ChaCha8Rng::seed_from_u64(seed);
    let mut indices = Vec::with_capacity(num_months as usize);

    // Mirrors upstream: initial pre-loop draw + stagger burn + main emit loop.
    // The initial draw is observable in the RNG state even when block_pos
    // overwrites block_start at month 0 — preserving byte-identity requires
    // making the draw.
    let mut block_pos: u32 = 0;
    let mut block_start: u32 = rng.gen_range(0..series_len);

    for _ in 0..stagger {
        block_pos += 1;
        if block_pos >= block_size {
            block_pos = 0;
            block_start = rng.gen_range(0..series_len);
        }
    }

    for _ in 0..num_months {
        if block_pos == 0 {
            block_start = rng.gen_range(0..series_len);
        }
        indices.push((block_start + block_pos) % series_len);
        block_pos += 1;
        if block_pos >= block_size {
            block_pos = 0;
        }
    }

    indices
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn produces_num_months_indices() {
        let out = block_bootstrap_indices(42, 5, 0, 12, 100);
        assert_eq!(out.len(), 12);
    }

    #[test]
    fn indices_in_range() {
        let out = block_bootstrap_indices(42, 5, 0, 24, 50);
        for &i in &out {
            assert!(i < 50, "index {i} out of range");
        }
    }

    #[test]
    fn deterministic_in_seed() {
        let a = block_bootstrap_indices(42, 5, 0, 24, 100);
        let b = block_bootstrap_indices(42, 5, 0, 24, 100);
        assert_eq!(a, b);
    }

    #[test]
    fn different_seed_produces_different_indices() {
        let a = block_bootstrap_indices(42, 5, 0, 24, 100);
        let b = block_bootstrap_indices(43, 5, 0, 24, 100);
        assert_ne!(a, b, "different seeds should diverge almost certainly");
    }

    #[test]
    fn block_structure_within_run() {
        // Within a run, consecutive months within a block share block_start.
        // i.e. for block_size = 5, months 0..5 should all be at consecutive
        // offsets from a single block_start. Check that
        // indices[1] = indices[0] + 1, indices[2] = indices[0] + 2, etc.
        let out = block_bootstrap_indices(7, 5, 0, 10, 100);
        for offset in 1..5u32 {
            assert_eq!(
                (out[offset as usize] + 100 - offset) % 100,
                out[0],
                "month {offset} should be {offset} ahead of month 0 within the first block"
            );
        }
    }
}

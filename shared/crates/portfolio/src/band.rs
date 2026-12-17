//! One trigger rule for a scheduled review and the broker's exact-decimal review.
//! An observation at either boundary stays in the band.

use serde::Deserialize;

#[derive(Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Band<T> {
    pub lower_trigger: T,
    pub lower_destination: T,
    pub upper_destination: T,
    pub upper_trigger: T,
}

impl<T: PartialOrd + Copy> Band<T> {
    /// The destination after a breach. None means leave the weight alone.
    pub fn destination(&self, weight: T) -> Option<T> {
        if weight > self.upper_trigger {
            Some(self.upper_destination)
        } else if weight < self.lower_trigger {
            Some(self.lower_destination)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn both_triggers_are_inclusive() {
        let band = Band {
            lower_trigger: 55,
            lower_destination: 57,
            upper_destination: 63,
            upper_trigger: 65,
        };
        for weight in [55, 57, 60, 63, 65] {
            assert_eq!(band.destination(weight), None);
        }
        assert_eq!(band.destination(54), Some(57));
        assert_eq!(band.destination(66), Some(63));
    }
}

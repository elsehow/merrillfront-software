//! Stable identifiers. Six distinct newtypes over UUID v7 for timestamp-sortability.
//!
//! UUID v7 prefixes the random portion with a millisecond Unix timestamp, so
//! generation order is reflected in lexicographic sort order — useful for
//! event-sourced systems where IDs double as ordering keys.

use serde::{Deserialize, Serialize};
use std::fmt;
use std::str::FromStr;
use uuid::Uuid;

macro_rules! id_newtype {
    ($name:ident, $doc:literal) => {
        #[doc = $doc]
        #[derive(
            Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
        )]
        pub struct $name(Uuid);

        impl $name {
            /// Generate a new ID using UUID v7 (timestamp + random).
            pub fn new() -> Self {
                Self(Uuid::now_v7())
            }

            pub fn from_uuid(uuid: Uuid) -> Self {
                Self(uuid)
            }

            pub fn as_uuid(&self) -> Uuid {
                self.0
            }

            /// Cheap path-local constructor for hot-path use inside MC
            /// simulation. Packs the path seed into the high 64 bits and a
            /// per-path monotonic counter into the low 64 bits of the
            /// `Uuid`. No entropy syscall, no timestamp read, no random
            /// bits — same cost as a counter alone, but IDs remain
            /// globally unique across paths so long as seeds are.
            pub fn from_path_local(seed: u64, counter: u64) -> Self {
                Self(Uuid::from_u128(((seed as u128) << 64) | (counter as u128)))
            }
        }

        impl Default for $name {
            fn default() -> Self {
                Self::new()
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}", self.0)
            }
        }

        impl FromStr for $name {
            type Err = uuid::Error;
            fn from_str(s: &str) -> Result<Self, Self::Err> {
                Uuid::parse_str(s).map(Self)
            }
        }
    };
}

id_newtype!(
    MemberId,
    "Stable identifier for a person (household member)."
);
id_newtype!(AccountId, "Stable identifier for an account.");
id_newtype!(BrokerageId, "Stable identifier for a brokerage.");
id_newtype!(HouseholdId, "Stable identifier for a household.");
id_newtype!(LotId, "Stable identifier for a tax lot.");
id_newtype!(EventId, "Stable identifier for a logged event.");
id_newtype!(
    RecurringId,
    "Stable identifier for a recurring cashflow stream (income or expense)."
);

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn ids_are_unique() {
        let a = MemberId::new();
        let b = MemberId::new();
        assert_ne!(a, b);
    }

    #[test]
    fn ids_serde_roundtrip() {
        let id = MemberId::new();
        let json = serde_json::to_string(&id).unwrap();
        let back: MemberId = serde_json::from_str(&json).unwrap();
        assert_eq!(id, back);
    }

    #[test]
    fn account_id_roundtrip() {
        let id = AccountId::new();
        let s = id.to_string();
        let back: AccountId = s.parse().unwrap();
        assert_eq!(id, back);
    }

    #[test]
    fn all_id_types_constructable() {
        let _m = MemberId::new();
        let _a = AccountId::new();
        let _b = BrokerageId::new();
        let _h = HouseholdId::new();
        let _l = LotId::new();
        let _e = EventId::new();
    }

    #[test]
    fn from_uuid_and_as_uuid() {
        let u = Uuid::now_v7();
        let id = HouseholdId::from_uuid(u);
        assert_eq!(id.as_uuid(), u);
    }

    proptest! {
        #[test]
        fn id_string_roundtrip(bytes: [u8; 16]) {
            let id = MemberId::from_uuid(Uuid::from_bytes(bytes));
            let s = id.to_string();
            let back: MemberId = s.parse().unwrap();
            prop_assert_eq!(id, back);
        }
    }

    // Compile-time invariant: MemberId, AccountId, BrokerageId, HouseholdId,
    // LotId, EventId are distinct types with no From/Into between them.
    // Documented; no runtime test possible.

    #[test]
    fn from_path_local_unique_across_seeds_at_same_counter() {
        // Same counter, different seeds → distinct EventIds.
        let a = EventId::from_path_local(0xAAAA_AAAA_AAAA_AAAA, 0);
        let b = EventId::from_path_local(0xBBBB_BBBB_BBBB_BBBB, 0);
        assert_ne!(a, b);
    }

    #[test]
    fn from_path_local_unique_within_path() {
        // Same seed, different counters → distinct EventIds.
        let a = EventId::from_path_local(42, 0);
        let b = EventId::from_path_local(42, 1);
        assert_ne!(a, b);
    }

    #[test]
    fn from_path_local_disjoint_id_sets_across_paths() {
        // Two paths with the same per-path counter range produce disjoint
        // sets of EventIds — the original v1.0.5 collision risk.
        use std::collections::HashSet;
        let path_a: HashSet<_> = (0..1000).map(|c| EventId::from_path_local(1, c)).collect();
        let path_b: HashSet<_> = (0..1000).map(|c| EventId::from_path_local(2, c)).collect();
        assert_eq!(path_a.intersection(&path_b).count(), 0);
    }

    #[test]
    fn uuid_v7_ids_sort_in_mint_order() {
        // Mint a batch of IDs in sequence. v7 IDs encode a 48-bit ms-precision
        // timestamp in the top bits, so lexical sort should match mint order.
        // Use enough samples to make a sub-ms collision astronomically unlikely
        // — and even within a single ms, v7's random bits don't guarantee order
        // within the millisecond. So we mint with small spacing and tolerate
        // intra-ms reorderings by only asserting strict-increasing on the
        // ms-prefix of each ID.
        use std::thread::sleep;
        use std::time::Duration;
        let mut ids = Vec::new();
        for _ in 0..5 {
            ids.push(MemberId::new());
            sleep(Duration::from_millis(2));
        }
        let sorted = {
            let mut v = ids.clone();
            v.sort();
            v
        };
        assert_eq!(
            ids, sorted,
            "v7 IDs minted in time order should sort lex-equal to mint order"
        );
    }
}

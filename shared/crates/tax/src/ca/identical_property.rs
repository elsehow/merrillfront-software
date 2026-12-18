//! Which broker symbols name one identical property for a Canadian cost
//! pool (ITA §47(1)).
//!
//! Sources write a share class three ways: "BRK B", "BRK.B" and "BRK-B".
//! A company that changes its ticker keeps its shares and so its pool.
//! A merger or spin-off that allocates cost is a dated event with its own
//! evidence. It does not belong in this table.

/// Earlier symbol and current symbol of one continuous position.
const RENAMES: &[(&str, &str)] = &[
    ("ANTM", "ELV"),  // Anthem to Elevance Health, June 2022
    ("FB", "META"),   // Facebook to Meta Platforms, June 2022
    ("VIAC", "PARA"), // ViacomCBS to Paramount, February 2022
    ("NLOK", "GEN"),  // NortonLifeLock to Gen Digital, November 2022
    ("FISV", "FI"),   // Fiserv, June 2023
    ("ABC", "COR"),   // AmerisourceBergen to Cencora, August 2023
    // Discovery to Warner Bros. Discovery, April 2022: one WBD share for each
    // DISCA or DISCK share. Brokers report sales of the earlier classes under
    // WBD, so all three share a pool. Shares of WBD distributed to holders
    // of another company are a spin-off, outside this table.
    ("DISCA", "WBD"),
    ("DISCK", "WBD"),
    // Fortune Brands Home & Security to Fortune Brands Innovations,
    // December 2022. The spin-off of the same date allocates cost only for
    // shares still held then.
    ("FBHS", "FBIN"),
];

/// The cost pool for a broker symbol. Identical properties share one pool
/// (ITA § 47(1)).
pub fn pool_key(symbol: &str) -> String {
    let class = symbol.replace([' ', '.'], "-").to_uppercase();
    match RENAMES.iter().find(|(earlier, _)| *earlier == class) {
        Some((_, current)) => (*current).to_owned(),
        None => class,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn share_class_spellings_share_a_pool() {
        for spelling in ["BRK B", "BRK.B", "BRK-B", "brk b"] {
            assert_eq!(pool_key(spelling), "BRK-B");
        }
        assert_ne!(pool_key("BRK A"), pool_key("BRK B"));
    }

    #[test]
    fn renamed_companies_keep_their_pool() {
        assert_eq!(pool_key("FB"), "META");
        assert_eq!(pool_key("META"), "META");
        assert_eq!(pool_key("disca"), "WBD");
        assert_eq!(pool_key("DISCK"), pool_key("WBD"));
    }

    #[test]
    fn other_symbols_are_their_own_pool() {
        assert_eq!(pool_key("VTI"), "VTI");
        assert_ne!(pool_key("FBIN"), pool_key("FB"));
    }

    #[test]
    fn no_current_symbol_is_itself_renamed() {
        for (earlier, current) in RENAMES {
            assert_eq!(pool_key(current), *current, "{earlier}");
            assert_eq!(pool_key(&pool_key(earlier)), pool_key(earlier));
        }
    }
}

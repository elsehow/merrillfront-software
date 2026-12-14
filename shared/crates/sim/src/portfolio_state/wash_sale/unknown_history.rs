//! What a run reports of the Canadian losses it could not settle. On the
//! proved books each loss is matched as the law matches it, Canada's at the
//! end of the period after its sale (ITA s. 54), and deferred on the books;
//! what is left unresolved is a loss sold within 30 days after a custody
//! opening whose history does not say what may replace it
//! (`opening_sales::history::missing`). Such a run is not published.
use super::PortfolioState;
use crate::opening_sales::history::missing::{HistoryGaps, UnknownSale};
use domain::{
    currency::{CAD, Currency},
    id::{AccountId, LotId, MemberId},
    quantity::{Quantity, Share},
    time::Date,
};
use std::collections::BTreeMap;

/// Which accounting a path's Canadian losses are settled by.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CanadianFinalizationMode {
    /// A path without a custody opening: its losses are matched on its own
    /// purchases, with no history before it.
    LegacyMatcher,
    /// A custody opening on the proved books: each loss matched at the end
    /// of its period (ITA s. 54) and deferred on the books; only a loss whose
    /// window the opening's history does not cover is unresolved.
    ProvedBooks,
}

/// Execution diagnostics, not certification of legal scope or deductibility.
/// These count sales, not dollars of loss or tax savings.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct CanadianFinalizationStatus {
    pub mode: CanadianFinalizationMode,
    pub policy_sha256: Option<String>,
    pub open_sale_windows: usize,
    pub closed_unresolved_sales: usize,
    pub unbound_opening_sales: usize,
}

/// The sale an unresolved loss came from. Its gain is the raw gain in
/// Canadian dollars, not a denied loss, a tax saving or a welfare bound.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct RecordedSale {
    pub transaction: u64,
    pub at: Date,
    pub member: MemberId,
    pub account: AccountId,
    pub lot: LotId,
    pub native_units: Quantity<Share>,
    pub proceeds: Currency<CAD>,
    pub gain: Currency<CAD>,
}

/// One property's first unresolved sale.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct CanadianFinalizationBlocker {
    pub transaction: Option<u64>,
    pub at: Date,
    pub reason: &'static str,
    pub source: Option<RecordedSale>,
    pub property: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub missing_history: Option<HistoryGaps>,
}

/// One property's unresolved sales, the first of them included in the count.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct CanadianPropertyBlocker {
    pub pending_sales: usize,
    pub first: CanadianFinalizationBlocker,
}

/// A loss whose window the custody opening's history does not cover.
fn unknown_blocker(sale: &UnknownSale) -> CanadianFinalizationBlocker {
    CanadianFinalizationBlocker {
        transaction: Some(sale.order),
        at: sale.at,
        reason: "incomplete_replacement_evidence",
        source: Some(RecordedSale {
            transaction: sale.order,
            at: sale.at,
            member: sale.member,
            account: sale.account,
            lot: sale.lot,
            native_units: sale.native_units,
            proceeds: sale.proceeds,
            gain: sale.gain,
        }),
        property: Some(sale.property.clone()),
        missing_history: Some(sale.gaps.clone()),
    }
}

impl PortfolioState {
    /// The first loss left unresolved, if any.
    pub fn canadian_finalization_blocker(&self) -> Option<CanadianFinalizationBlocker> {
        self.replacement_journal
            .unknown_history
            .first()
            .map(unknown_blocker)
    }

    /// Each property's unresolved losses, headed by its first.
    pub fn canadian_property_blockers(&self) -> Vec<CanadianPropertyBlocker> {
        let mut groups: BTreeMap<&str, (usize, &UnknownSale)> = BTreeMap::new();
        for sale in &self.replacement_journal.unknown_history {
            groups.entry(&sale.property).or_insert((0, sale)).0 += 1;
        }
        groups
            .into_values()
            .map(|(pending_sales, first)| CanadianPropertyBlocker {
                pending_sales,
                first: unknown_blocker(first),
            })
            .collect()
    }

    /// Which accounting settled the path's Canadian losses, and how many it
    /// left unresolved.
    pub fn canadian_finalization_status(&self) -> CanadianFinalizationStatus {
        CanadianFinalizationStatus {
            mode: if self.opened_from_custody() {
                CanadianFinalizationMode::ProvedBooks
            } else {
                CanadianFinalizationMode::LegacyMatcher
            },
            policy_sha256: None,
            open_sale_windows: 0,
            closed_unresolved_sales: self.replacement_journal.unknown_history.len(),
            unbound_opening_sales: 0,
        }
    }
}

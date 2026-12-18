//! Explicit household facts supplement date coverage, never broker records or
//! tax rules. A declaration does not seed replacement capacity or post basis.
use super::AcquisitionHistory;
use domain::{id::AccountId, time::Date};
use events::EventLog;
use serde::Serialize;
use std::{collections::BTreeSet, sync::Arc};
use tax::custody::Custody;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NoAcquisitionDeclaration {
    pub(super) account: AccountId,
    pub(super) properties: BTreeSet<String>,
    pub(super) from: Date,
    pub(super) through: Date,
    pub(super) checkpoint: Date,
    pub(super) source_sha256: String,
}

impl NoAcquisitionDeclaration {
    pub fn new(
        account: AccountId,
        properties: BTreeSet<String>,
        from: Date,
        through: Date,
        checkpoint: Date,
        source_sha256: String,
    ) -> Result<Self, &'static str> {
        if properties.is_empty() || properties.iter().any(|p| p.trim().is_empty()) {
            return Err("history declaration requires explicit properties");
        }
        if from > through || through > checkpoint {
            return Err("history declaration must end at or before the opening checkpoint");
        }
        if source_sha256.len() != 64
            || !source_sha256
                .bytes()
                .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
        {
            return Err("history declaration requires a source SHA256");
        }
        Ok(Self {
            account,
            properties,
            from,
            through,
            checkpoint,
            source_sha256,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, serde::Deserialize)]
pub(crate) struct DeclarationReference {
    pub(crate) from: Date,
    pub(crate) through: Date,
    pub(crate) source_sha256: String,
}

impl AcquisitionHistory {
    /// Bind a supplied no-acquisition statement to the unexecuted opening.
    /// Known acquisitions contradict it; uncertain recorded events remain
    /// unresolved in the property-window query rather than being waived.
    pub fn admit_no_acquisitions(
        &mut self,
        declaration: NoAcquisitionDeclaration,
        log: &EventLog,
        book: &Custody,
        checkpoint: Date,
    ) -> Result<(), String> {
        if declaration.checkpoint != checkpoint {
            return Err("history declarations require the unexecuted opening checkpoint".into());
        }
        book.custody_owner(declaration.account)?;
        let holdings = portfolio::project_holdings(log).map_err(|e| e.to_string())?;
        let includes = |at: Date| declaration.from <= at && at <= declaration.through;
        if let Some(holding) = holdings.per_account.get(&declaration.account) {
            for lot in &holding.lots {
                let (property, _) = book.property_units(declaration.account, lot.id)?;
                if declaration.properties.contains(property)
                    && lot.purchased_at.is_some_and(includes)
                {
                    return Err(
                        "household history declaration contradicts a known lot purchase".into(),
                    );
                }
            }
        }
        if let Some(history) = self.0.get(&declaration.account) {
            if history.opening().opening_date != checkpoint {
                return Err("declaration and report checkpoints differ".into());
            }
            for purchase in &history.inventory().purchases {
                if includes(purchase.purchased_at)
                    && bound_property(history, book, &purchase.security)?
                        .is_some_and(|p| declaration.properties.contains(&p))
                {
                    return Err(
                        "household history declaration contradicts a reported purchase".into(),
                    );
                }
            }
        }
        if self.1.contains(&declaration) {
            return Err("duplicate household history declaration".into());
        }
        Arc::make_mut(&mut self.1).push(declaration);
        Ok(())
    }

    pub(super) fn declaration_references(
        &self,
        account: AccountId,
        property: &str,
        from: Date,
        checkpoint: Date,
    ) -> Result<Vec<DeclarationReference>, &'static str> {
        self.1
            .iter()
            .filter(|d| {
                d.account == account
                    && d.properties.contains(property)
                    && d.from <= checkpoint
                    && d.through >= from
            })
            .map(|d| {
                if d.checkpoint != checkpoint {
                    return Err("household history declaration checkpoint differs");
                }
                Ok(DeclarationReference {
                    from: d.from,
                    through: d.through,
                    source_sha256: d.source_sha256.clone(),
                })
            })
            .collect()
    }
}

/// The property a reported instrument is, through the opening lots its
/// report binds it to; None when its report binds it to none.
pub(super) fn bound_property(
    history: &portfolio::acquisition_history::opening::BoundHistory,
    custody: &Custody,
    security: &portfolio::acquisition_history::Security,
) -> Result<Option<String>, &'static str> {
    let Some(conid) = security.conid.as_deref().filter(|s| !s.trim().is_empty()) else {
        return Ok(None);
    };
    let mut matched: Option<String> = None;
    for position in &history.opening().positions {
        let original = &history.reported_positions()[position.position_row];
        if original.security.conid.as_deref() != Some(conid) {
            continue;
        }
        original
            .security
            .same_reported_instrument(security)
            .map_err(|_| "reported instrument fields conflict")?;
        let (property, _) = custody.property_units(history.opening().account, position.lot_id)?;
        if matched.as_ref().is_some_and(|p| p != property) {
            return Err("one reported instrument has conflicting property bindings");
        }
        matched = Some(property.into());
    }
    Ok(matched)
}

/// Closed day intervals. Integer offsets avoid date-overflow at the edges.
pub(super) fn covers(
    declarations: &[DeclarationReference],
    origin: Date,
    mut first: i64,
    last: i64,
) -> bool {
    let mut intervals: Vec<_> = declarations
        .iter()
        .map(|d| (origin.days_until(&d.from), origin.days_until(&d.through)))
        .collect();
    intervals.sort_unstable();
    for (start, end) in intervals {
        if first > last {
            return true;
        }
        if start > first {
            return false;
        }
        first = first.max(end + 1);
    }
    first > last
}

#[cfg(test)]
mod tests {
    use super::*;
    fn day(d: u32) -> Date {
        Date::from_ymd(2026, 10, d).unwrap()
    }
    fn reference(a: u32, b: u32) -> DeclarationReference {
        DeclarationReference {
            from: day(a),
            through: day(b),
            source_sha256: "a".repeat(64),
        }
    }
    #[test]
    fn closed_intervals_require_every_day_and_allow_adjacent_statements() {
        assert!(!covers(&[], day(1), 0, 11));
        assert!(covers(&[reference(1, 6), reference(7, 12)], day(1), 0, 11));
        assert!(!covers(&[reference(1, 6), reference(8, 12)], day(1), 0, 11));
        assert!(!covers(&[reference(2, 12)], day(1), 0, 11));
        assert!(covers(&[reference(3, 12)], day(1), 2, 11));
        assert!(!covers(&[reference(1, 11)], day(1), 0, 11));
    }
}

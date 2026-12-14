//! AnnualReturn — per-jurisdiction, per-year folded tax state.

use domain::currency::{Currency, CurrencyTag};
use serde::{Deserialize, Serialize};
use smol_str::SmolStr;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct TaxYear(pub i32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Jurisdiction {
    Us,
    Ca,
    Bc, // provincial sub-jurisdiction of Ca
}

/// Opaque external tax-form line identifier (e.g. `us_1040_line_1a`,
/// `ca_t1_line_10100`), validated at the boundary; tax lines are an open,
/// versioned, jurisdiction-specific vocabulary — a newtype, not an enum
/// (ADR 0065).
///
/// Backed by `SmolStr` (≤23-byte inline cap): the per-event-hottest keys
/// (`us_1040_line_1a`, `ca_t1_line_10100`, the CPP/EI bases) stay inline /
/// zero-heap on the scored MC hot path; a few longer form-line keys
/// (e.g. `us_1040_line_8z_tfsa_growth`, 27 bytes) still heap-allocate — but
/// no key is worse than the old `String`'s unconditional per-insert alloc,
/// so the retype is a net win. `Borrow<str>` lets a
/// `BTreeMap<TaxLineKey, _>` be queried with `&str` keys
/// (`.get("...")` / `.contains_key("...")`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TaxLineKey(SmolStr);

impl TaxLineKey {
    pub fn new(s: impl Into<SmolStr>) -> Self {
        Self(s.into())
    }
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

impl From<&str> for TaxLineKey {
    fn from(s: &str) -> Self {
        Self(s.into())
    }
}

impl From<String> for TaxLineKey {
    fn from(s: String) -> Self {
        Self(s.into())
    }
}

impl std::borrow::Borrow<str> for TaxLineKey {
    fn borrow(&self) -> &str {
        self.0.as_str()
    }
}

impl std::fmt::Display for TaxLineKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0.as_str())
    }
}

// Manual serde to guarantee a BARE STRING wire form (not a newtype wrapper):
// `line_items` is a serde_json MAP KEY, and JSON map keys must be strings.
// A bare string also keeps the existing roundtrip test + JSON goldens
// byte-identical.
impl serde::Serialize for TaxLineKey {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(self.0.as_str())
    }
}

impl<'de> serde::Deserialize<'de> for TaxLineKey {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(Self(SmolStr::deserialize(d)?))
    }
}

/// Per-jurisdiction, per-year tax return. Folded from the EventLog
/// by `TaxReturnProjection<C>`. Line items are jurisdiction-specific
/// (US 1040 line numbers; CA T1 line numbers) and currency-tagged: US
/// returns are `AnnualReturn<USD>`, CA/BC returns `AnnualReturn<CAD>`
/// (ADR 0065). The `jurisdiction` tag is retained to distinguish Ca from
/// Bc, which is finer than currency.
#[derive(Debug, PartialEq, Serialize, Deserialize)]
#[serde(bound = "")]
pub struct AnnualReturn<C: CurrencyTag> {
    pub year: TaxYear,
    pub jurisdiction: Jurisdiction,
    pub line_items: BTreeMap<TaxLineKey, Currency<C>>,
    pub tax_owed: Currency<C>,
    pub ftc_claimed: Currency<C>,
    pub foreign_withholding_paid: Currency<C>,
    /// Foreign-source income (this return's currency) that bears the
    /// `foreign_withholding_paid` source tax — the gross of the two
    /// withholding-bearing foreign-dividend legs (`ForeignDividendQualified` +
    /// `ForeignDividendWithheld`), accumulated by `TaxReturnProjection::observe`
    /// (ADR 0098 inc4). It is the numerator of the §904 (US) / §126 (CA)
    /// foreign-tax-credit limitation `total_tax × foreign_source / taxable`,
    /// which caps the credit at the return's own tax on that foreign income.
    /// Distinct from the `line_items` routing (the same gross also lands on the
    /// dividend line) — this is the isolated foreign-source slice the line keys
    /// can't recover (US line 3a/3b mix domestic + Canadian dividends).
    pub foreign_source_income: Currency<C>,
    /// Already-paid opening-year tax, including modeled social contributions.
    #[serde(default = "Currency::zero", skip_serializing_if = "currency_is_zero")]
    pub opening_tax_paid: Currency<C>,
    /// Past earned income included in this return, never withheld again by the
    /// forward cashflow view. Used to reconcile future withholding at settlement.
    #[serde(default = "Currency::zero", skip_serializing_if = "currency_is_zero")]
    pub opening_earned_income: Currency<C>,
}

fn currency_is_zero<C: CurrencyTag>(amount: &Currency<C>) -> bool {
    amount.amount().is_zero()
}

// Manual `Clone` to avoid the spurious `C: Clone` bound a derive would add:
// `C` is a phantom tag (`Currency<C>` is itself `Clone` for any
// `C: CurrencyTag`), so the struct is unconditionally cloneable.
impl<C: CurrencyTag> Clone for AnnualReturn<C> {
    fn clone(&self) -> Self {
        // `Currency<C>` is `Clone`/`Copy` only when `C: Clone`/`Copy`; keep the
        // impl over the bare `CurrencyTag` bound by reconstructing each money
        // value from its `Decimal` amount (the established `brackets.rs`
        // pattern). `TaxLineKey` clones freely.
        Self {
            year: self.year,
            jurisdiction: self.jurisdiction,
            line_items: self
                .line_items
                .iter()
                .map(|(k, v)| (k.clone(), Currency::<C>::new(v.amount())))
                .collect(),
            tax_owed: Currency::<C>::new(self.tax_owed.amount()),
            ftc_claimed: Currency::<C>::new(self.ftc_claimed.amount()),
            foreign_withholding_paid: Currency::<C>::new(self.foreign_withholding_paid.amount()),
            foreign_source_income: Currency::<C>::new(self.foreign_source_income.amount()),
            opening_tax_paid: Currency::<C>::new(self.opening_tax_paid.amount()),
            opening_earned_income: Currency::<C>::new(self.opening_earned_income.amount()),
        }
    }
}

impl<C: CurrencyTag> AnnualReturn<C> {
    pub fn empty(year: TaxYear, jurisdiction: Jurisdiction) -> Self {
        Self {
            year,
            jurisdiction,
            line_items: BTreeMap::new(),
            tax_owed: Currency::zero(),
            ftc_claimed: Currency::zero(),
            foreign_withholding_paid: Currency::zero(),
            foreign_source_income: Currency::zero(),
            opening_tax_paid: Currency::zero(),
            opening_earned_income: Currency::zero(),
        }
    }

    /// The form lines, without the proved engine's tallies by member and
    /// facet (`crate::engine::facet_key`).
    pub fn form_lines(&self) -> impl Iterator<Item = (&TaxLineKey, &Currency<C>)> {
        self.line_items
            .iter()
            .filter(|(k, _)| !crate::engine::is_tally(k.as_str()))
    }

    /// Value folded onto `line_items[key]`, or zero if that key was never
    /// observed. The ubiquitous read pattern in the settlement bracket math.
    /// Takes `&str` (resolved via `Borrow<str>`) so call sites need not
    /// construct a `TaxLineKey` to read.
    pub fn line(&self, key: &str) -> Currency<C> {
        // `Currency<C>` is `Copy` only when `C: Copy`; reconstruct from the
        // amount to keep the impl over the bare `CurrencyTag` bound.
        self.line_items
            .get(key)
            .map(|v| Currency::<C>::new(v.amount()))
            .unwrap_or_else(Currency::zero)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::USD;
    use rust_decimal::Decimal;

    #[test]
    fn annual_return_serde_roundtrip() {
        let mut r = AnnualReturn::<USD>::empty(TaxYear(2026), Jurisdiction::Us);
        r.line_items.insert(
            TaxLineKey::from("us_1040_line_1a"),
            Currency::<USD>::new(Decimal::new(135000, 0)),
        );
        r.tax_owed = Currency::new(Decimal::new(25000, 0));
        let json = serde_json::to_string(&r).unwrap();
        let back: AnnualReturn<USD> = serde_json::from_str(&json).unwrap();
        assert_eq!(r, back);
    }
}

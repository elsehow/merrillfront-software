//! merrillfront-7iky Task 1: the `insurance-cash-value` account type.
//!
//! Whole-life-insurance cash value is modeled as a non-market, tax-deferred
//! account. These tests pin the YAML → domain mapping for the new variant.

use domain::account_type::AccountType;
use plan_loader::schema::AccountTypeYaml;

#[test]
fn yaml_variant_maps_to_domain_insurance_cash_value() {
    let mapped: AccountType = AccountTypeYaml::InsuranceCashValue.into();
    assert_eq!(mapped, AccountType::InsuranceCashValue);
}

#[test]
fn yaml_string_deserializes_insurance_cash_value() {
    // `type:` on an accounts entry. `AccountTypeYaml` is `rename_all =
    // "snake_case"` (cf. `ca_non_registered`), so the wire token is
    // `insurance_cash_value`.
    let parsed: AccountTypeYaml = serde_yaml::from_str("insurance_cash_value").unwrap();
    assert_eq!(parsed, AccountTypeYaml::InsuranceCashValue);
}

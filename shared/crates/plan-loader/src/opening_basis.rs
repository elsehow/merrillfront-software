//! Provisional opening costs: validated separately from market value.
use crate::{
    CompileError, LoaderError,
    schema::{AccountSpec, Plan},
};
use chrono::Datelike;
use domain::time::Date;
use rust_decimal::prelude::ToPrimitive;
use sha2::{Digest, Sha256};
use std::path::Path;

pub(crate) fn materialize(plan: &mut Plan, base: Option<&Path>) -> Result<(), LoaderError> {
    for account in plan.accounts.iter_mut().flatten() {
        if let Some(path) = &account.opening_basis_file {
            let path = base.unwrap_or(Path::new(".")).join(path);
            account.opening_basis = Some(serde_yaml::from_str(&std::fs::read_to_string(path)?)?);
        }
    }
    Ok(())
}

pub(crate) fn validate(account: &AccountSpec, as_of: Date) -> Result<(), CompileError> {
    let bad = |s: &str| CompileError::OpeningBasis(format!("{}: {s}", account.name));
    let Some(basis) = &account.opening_basis else {
        return if account.opening_basis_file.is_some() {
            Err(bad("basis file has not been loaded"))
        } else {
            Ok(())
        };
    };
    if (basis.as_of.year(), basis.as_of.month(), basis.as_of.day())
        != (as_of.year(), as_of.month(), as_of.day())
        || basis.provenance.trim().is_empty()
    {
        return Err(bad(
            "as_of must match evaluation_date and provenance must be stated",
        ));
    }
    if !matches!(
        account.account_type,
        crate::schema::AccountTypeYaml::Taxable
    ) {
        return Err(bad(
            "opening taxable cost is only supported on taxable accounts",
        ));
    }
    if account.lots_file.is_some() {
        if basis.equity.is_some() || basis.bond.is_some() || basis.lots_sha256.is_none() {
            return Err(bad(
                "imported costs need a source hash and per-row CAD costs, without sleeve overrides",
            ));
        }
    } else if !basis.lots.is_empty() || basis.lots_sha256.is_some() {
        return Err(bad("imported costs require lots_file"));
    }
    for sleeve in [&basis.equity, &basis.bond].into_iter().flatten() {
        for amount in [&sleeve.us_per_usd, &sleeve.cad_per_usd] {
            crate::compile::validate_planning_amount(amount, false)
                .map_err(|e| bad(&e.to_string()))?;
        }
    }
    for (index, lot) in basis.lots.iter().enumerate() {
        if lot.row != index || lot.symbol.trim().is_empty() {
            return Err(bad(
                "lot rows must be consecutive, unique, ordered from zero, with symbols",
            ));
        }
        crate::compile::validate_planning_amount(&lot.cad_per_usd, false)
            .map_err(|e| bad(&e.to_string()))?;
    }
    Ok(())
}

pub(crate) fn validate_import(
    account: &AccountSpec,
    path: &Path,
    count: usize,
) -> Result<(), CompileError> {
    if let Some(basis) = &account.opening_basis {
        let bytes = std::fs::read(path).map_err(|e| CompileError::OpeningBasis(e.to_string()))?;
        let hash = format!("{:x}", Sha256::digest(bytes));
        if basis.lots_sha256.as_deref() != Some(hash.as_str()) || basis.lots.len() != count {
            return Err(CompileError::OpeningBasis(format!(
                "{}: source CSV hash or imported lot count mismatch",
                account.name
            )));
        }
    }
    Ok(())
}

pub(crate) fn imported_cost(
    account: &AccountSpec,
    row: usize,
    symbol: &str,
    us: f64,
) -> Result<f64, CompileError> {
    if let Some(basis) = &account.opening_basis {
        let cost = &basis.lots[row]; // complete ordered coverage validated first
        if cost.symbol != symbol {
            return Err(CompileError::OpeningBasis(format!(
                "{}: symbol mismatch at row {row}",
                account.name
            )));
        }
        Ok(cost.cad_per_usd.value)
    } else {
        Ok(us
            / domain::currency::REFERENCE_CAD_USD
                .to_f64()
                .expect("reference FX fits f64"))
    }
}

//! Opportunity generation has no access to goal ranks, weights or utilities.
//! Saved price estimates, not listings/availability or mortgage approval.
use super::policy::Choice;
use home_cost::{AnchorTable, Percentile, PropertyType};
use serde::Serialize;

// Search the supported quantile span; include the original p80 aspiration.
pub const PERCENTILES: [u16; 9] = [10, 20, 30, 40, 50, 60, 70, 80, 90];
pub const NEIGHBOURHOOD: &str = "burnaby";

#[derive(Clone, Debug, Serialize)]
pub struct Offer {
    pub choice: Choice,
    pub bedrooms: u32,
    pub niceness: u32,
    pub property_type: String,
    pub pricing_method: String,
    pub owned: bool,
    /// Sale price for a buy offer; monthly rent for a rental, in snapshot CAD.
    pub cost_mid_cad: f64,
    pub cost_low_cad: f64,
    pub cost_high_cad: f64,
    pub service_cad: f64,
}

#[derive(Serialize)]
pub struct Unpriced {
    pub choice: Choice,
    pub bedrooms: u8,
    pub percentile: u16,
    pub property_type: String,
    pub owned: bool,
    pub reason: String,
}

#[derive(Serialize)]
pub struct Catalogue {
    pub neighbourhood: String,
    pub requested: usize,
    pub offers: Vec<Offer>,
    pub unpriced: Vec<Unpriced>,
}

pub fn generate(table: &AnchorTable, neighbourhood: &str) -> Catalogue {
    let mut result = Catalogue {
        neighbourhood: neighbourhood.into(),
        requested: 0,
        offers: Vec::new(),
        unpriced: Vec::new(),
    };
    for owned in [false, true] {
        for property in [
            PropertyType::Condo,
            PropertyType::Townhouse,
            PropertyType::Detached,
        ] {
            for bedrooms in 1..=4 {
                for percentile in PERCENTILES {
                    // Stable position in the declared complete grid, including
                    // gaps. Removing a missing quote cannot relabel other homes.
                    let choice = Choice::Priced(
                        u8::try_from(result.requested).expect("catalogue identity overflow"),
                    );
                    result.requested += 1;
                    let p = Percentile::new(percentile).unwrap();
                    let estimate = if owned {
                        table.price(neighbourhood, property, bedrooms, p)
                    } else if property == PropertyType::Detached {
                        // Existing whole-house yield model; typed vendor rent
                        // curves deliberately do not claim detached lease comps.
                        (|| {
                            Ok(home_cost::Estimate {
                                low: table.imputed_house_rent(
                                    neighbourhood,
                                    property,
                                    bedrooms,
                                    p,
                                    home_cost::BandEdge::Low,
                                )?,
                                mid: table.imputed_house_rent(
                                    neighbourhood,
                                    property,
                                    bedrooms,
                                    p,
                                    home_cost::BandEdge::Mid,
                                )?,
                                high: table.imputed_house_rent(
                                    neighbourhood,
                                    property,
                                    bedrooms,
                                    p,
                                    home_cost::BandEdge::High,
                                )?,
                            })
                        })()
                    } else {
                        table.rent(neighbourhood, property, bedrooms, p)
                    };
                    let priced = estimate.and_then(|cost| {
                        let service = if owned {
                            table.owned_home_rent(
                                neighbourhood,
                                property,
                                bedrooms,
                                p,
                                home_cost::BandEdge::Mid,
                            )?
                        } else {
                            cost.mid
                        };
                        Ok((cost, service))
                    });
                    match priced {
                        Ok((cost, service)) => result.offers.push(Offer {
                            choice,
                            bedrooms: u32::from(bedrooms),
                            niceness: u32::from(percentile),
                            property_type: property.to_string(),
                            owned,
                            pricing_method: if owned {
                                "sale_price_curve"
                            } else if property == PropertyType::Detached {
                                "whole_house_yield_imputation"
                            } else {
                                "typed_rent_curve"
                            }
                            .into(),
                            cost_mid_cad: cost.mid.to_f64_lossy(),
                            cost_low_cad: cost.low.to_f64_lossy(),
                            cost_high_cad: cost.high.to_f64_lossy(),
                            service_cad: service.to_f64_lossy(),
                        }),
                        Err(error) => result.unpriced.push(Unpriced {
                            choice,
                            bedrooms,
                            percentile,
                            property_type: property.to_string(),
                            owned,
                            reason: error.to_string(),
                        }),
                    }
                }
            }
        }
    }
    result
}

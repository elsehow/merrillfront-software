//! Preserve already admitted principal-residence history. This decoder does
//! not establish actual ownership, use, inheritance or exclusion eligibility.
use super::*;

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    opened: usize,
    portions: Vec<Portion>,
    spouse_death: Option<usize>,
}
impl Residence {
    /// Persists residence history used by IRC §121; adds no exclusion eligibility.
    pub fn archive(&self) -> Archive {
        Archive {
            schema_version: 1,
            opened: self.opened,
            portions: self.portions.clone(),
            spouse_death: self.spouse_death,
        }
    }
}
impl Archive {
    /// Restores admitted IRC §121 residence history; ownership/use remain source facts.
    pub fn restore(&self, month: usize, spouses_alive: usize) -> Result<Residence, &'static str> {
        if self.schema_version != 1
            || self.opened > month
            || !(1..=2).contains(&spouses_alive)
            || self
                .portions
                .iter()
                .any(|p| !p.basis_usd.is_finite() || p.basis_usd < 0.)
            || self
                .spouse_death
                .is_some_and(|d| d < self.opened || d > month)
        {
            return Err("invalid archived residence history");
        }
        let ownership_valid = match self.portions.as_slice() {
            [sole] => {
                spouses_alive == 1
                    && self.spouse_death.is_none()
                    && sole.share == 1.
                    && !sole.inherited
            }
            [own, other] => {
                own.share == 0.5
                    && other.share == 0.5
                    && !own.inherited
                    && match self.spouse_death {
                        None => spouses_alive == 2 && !other.inherited,
                        Some(_) => spouses_alive == 1 && other.inherited,
                    }
            }
            _ => false,
        };
        if !ownership_valid {
            return Err("archived residence ownership differs from surviving household");
        }
        Ok(Residence {
            opened: self.opened,
            portions: self.portions.clone(),
            spouse_death: self.spouse_death,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    fn restored(home: &Residence, month: usize, owners: usize) -> Residence {
        let bytes = serde_json::to_vec(&home.archive()).unwrap();
        let archive: Archive = serde_json::from_slice(&bytes).unwrap();
        let result = archive.restore(month, owners).unwrap();
        assert_eq!(&result, home);
        assert_eq!(serde_json::to_vec(&result.archive()).unwrap(), bytes);
        result
    }
    #[test]
    fn retained_residence_keeps_original_cost_inherited_basis_and_sale_classification() {
        let mut original = Residence::purchase(0, 1_000_000., 2);
        let mut copy = restored(&original, 12, 2);
        for value in [&mut original, &mut copy] {
            value.inherit_spousal_half(36, 600_000.);
        }
        copy = restored(&copy, 36, 1);
        assert_eq!(copy.basis_usd(), 800_000.);
        for month in [36, 37, 59, 60, 61, 85] {
            for prior in [None, Some(month - 1)] {
                assert_eq!(
                    original.assess(month, 1_200_000., prior),
                    copy.assess(month, 1_200_000., prior)
                );
            }
        }
        let sole = Residence::purchase(86, 750_000., 1);
        assert_eq!(
            restored(&sole, 110, 1)
                .assess(110, 1_100_000., Some(85))
                .taxable_long_usd,
            100_000.
        );
    }
    #[test]
    fn inconsistent_residence_dates_and_ownership_cannot_restore() {
        let mut home = Residence::purchase(3, 100., 2);
        home.inherit_spousal_half(30, 200.);
        assert!(home.archive().restore(30, 2).is_err());
        let value = serde_json::to_value(home.archive()).unwrap();
        for (path, replacement) in [
            ("/schema_version", json!(2)),
            ("/opened", json!(31)),
            ("/spouse_death", json!(2)),
            ("/spouse_death", json!(31)),
            ("/portions/0/basis_usd", json!(-1.)),
            ("/portions/0/share", json!(0.6)),
            ("/portions/0/inherited", json!(true)),
            ("/portions/1/inherited", json!(false)),
        ] {
            let mut changed = value.clone();
            *changed.pointer_mut(path).unwrap() = replacement;
            assert!(
                serde_json::from_value::<Archive>(changed)
                    .unwrap()
                    .restore(30, 1)
                    .is_err(),
                "{path}"
            );
        }
    }
}

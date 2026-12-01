//! Restore residence tax history against the actual settled housing ledger.
//! The full continuation must additionally bind the same household identities,
//! admitted ownership assumptions and engine; this is not source attestation.
use super::*;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    homes: Vec<(String, tax::us::home_sale::archive::Archive)>,
    owners: BTreeSet<MemberId>,
    last_exclusion: Option<usize>,
}

impl History {
    pub fn archive(&self) -> Archive {
        Archive {
            schema_version: 1,
            homes: self
                .homes
                .iter()
                .map(|(key, h)| (key.clone(), h.archive()))
                .collect(),
            owners: self.owners.clone(),
            last_exclusion: self.last_exclusion,
        }
    }
}
impl Archive {
    pub fn restore(&self, book: &sim::housing_accounting::Book) -> Result<History, &'static str> {
        let month = book.last_settled_month();
        if self.schema_version != 1
            || !(1..=2).contains(&self.owners.len())
            || self
                .last_exclusion
                .is_some_and(|at| month.is_none_or(|m| at > m))
        {
            return Err("invalid archived household residence history");
        }
        let owned: BTreeMap<_, _> = book.owned_homes().collect();
        let mut homes = BTreeMap::new();
        for (key, archived) in &self.homes {
            let home = archived.restore(
                month.ok_or("home history precedes housing accounting")?,
                self.owners.len(),
            )?;
            if owned.get(key.as_str()) != Some(&home.opened)
                || homes.insert(key.clone(), home).is_some()
            {
                return Err(
                    "residence history differs from funded home identity or acquisition month",
                );
            }
        }
        if homes.len() != owned.len() {
            return Err("funded home lacks archived tax history");
        }
        Ok(History {
            homes,
            owners: self.owners.clone(),
            last_exclusion: self.last_exclusion,
        })
    }
}

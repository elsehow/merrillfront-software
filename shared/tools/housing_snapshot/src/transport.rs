use std::io::Write;
use std::process::{Command, Stdio};
use std::thread;
use std::time::Duration;

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};

use crate::{POOL, Stratum};

const HOUSKI: &str = "https://api.houski.ca/aggregate";
const CPI: &str = "https://www150.statcan.gc.ca/t1/wds/rest/getDataFromVectorsAndLatestNPeriods";
pub const RENT_CPI_VECTOR: u32 = 41692932;

pub struct Houski {
    key: String,
    live: bool,
    pub calls: usize,
    pub cost_cents: f64,
}

impl Houski {
    pub fn new(key: String, live: bool) -> Self {
        Self {
            key,
            live,
            calls: 0,
            cost_cents: 0.0,
        }
    }

    pub fn query(&mut self, stratum: Stratum, aggregation: &str) -> Result<Option<f64>> {
        let config = houski_request(stratum, aggregation, &self.key, self.live);
        let response = curl(&config, 60, 3)?;
        let result = aggregate(&response, self.live, &self.key).with_context(|| {
            format!(
                "aggregate {}/{} for {}/{}BR",
                stratum.kind.field(),
                aggregation,
                stratum.geography.key,
                stratum.bedrooms
            )
        })?;
        self.cost_cents += result.0;
        self.calls += 1;
        thread::sleep(Duration::from_millis(100));
        Ok(result.1)
    }
}

fn setting(config: &mut String, option: &str, value: &str) {
    config.push_str(option);
    config.push_str(" = \"");
    for character in value.chars() {
        match character {
            '"' | '\\' => {
                config.push('\\');
                config.push(character);
            }
            '\n' => config.push_str("\\n"),
            '\r' => config.push_str("\\r"),
            '\t' => config.push_str("\\t"),
            '\u{b}' => config.push_str("\\v"),
            _ => config.push(character),
        }
    }
    config.push_str("\"\n");
}

fn houski_request(stratum: Stratum, aggregation: &str, key: &str, live: bool) -> String {
    let mut config = String::from("get\n");
    setting(&mut config, "url", HOUSKI);
    let bedrooms = stratum.bedrooms.to_string();
    let mut argument =
        |name, value| setting(&mut config, "data-urlencode", &format!("{name}={value}"));
    argument("country_abbreviation", "ca");
    argument("province_abbreviation", "bc");
    argument("city", stratum.geography.city);
    if let Some(community) = stratum.geography.community {
        argument("community", community);
    }
    argument("field", stratum.kind.field());
    argument("aggregation", aggregation);
    if let Some(property) = stratum.property {
        argument("property_type_eq", property.vendor);
    } else {
        argument("property_type_in", POOL);
    }
    argument("bedroom_eq", &bedrooms);
    argument("api_key", key);
    if !live {
        argument("price_quote", "true");
    }
    config
}

struct Response {
    status: u16,
    body: Value,
}

fn curl(config: &str, timeout: u32, attempts: usize) -> Result<Response> {
    for attempt in 1..=attempts {
        // The API key lives in the request written to stdin. It is unavailable
        // through the subprocess argument list and omitted from diagnostics.
        let mut process = Command::new("curl")
            .args([
                "--disable",
                "--silent",
                "--location",
                "--proto",
                "=https",
                "--proto-redir",
                "=https",
                "--max-time",
                &timeout.to_string(),
                "--user-agent",
                "merrillfront-capture/1.0",
                "--write-out",
                "\n%{http_code}",
                "--config",
                "-",
            ])
            .env_remove("HOUSKI_API_KEY")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .context("starting curl for housing capture")?;
        let sent = process
            .stdin
            .take()
            .context("missing curl input")?
            .write_all(config.as_bytes());
        let output = process
            .wait_with_output()
            .context("waiting for housing API response")?;
        if output.status.success() {
            sent.context("sending housing API request")?;
            let text =
                std::str::from_utf8(&output.stdout).context("housing API response encoding")?;
            let (body, status) = text
                .rsplit_once('\n')
                .context("housing API omitted HTTP status")?;
            let status = status.parse().context("invalid housing API HTTP status")?;
            let body = serde_json::from_str(body)
                .with_context(|| format!("invalid housing API JSON (HTTP {status})"))?;
            return Ok(Response { status, body });
        }
        if attempt == attempts {
            bail!(
                "housing API request failed ({}, {attempt} attempt(s))",
                output.status
            );
        }
        thread::sleep(Duration::from_secs(2));
    }
    unreachable!("housing transport has at least one attempt")
}

fn number(value: &Value) -> Result<Option<f64>> {
    if value.is_null() || value.as_str() == Some("") {
        return Ok(None);
    }
    let value = value
        .as_f64()
        .or_else(|| value.as_str()?.parse().ok())
        .filter(|value| value.is_finite())
        .context("housing API returned an invalid number")?;
    Ok(Some(value))
}

fn aggregate(response: &Response, live: bool, key: &str) -> Result<(f64, Option<f64>)> {
    let error = &response.body["error"];
    if !error.is_null() && error.as_bool() != Some(false) && error.as_str() != Some("") {
        let error = error
            .as_str()
            .map_or_else(|| error.to_string(), str::to_owned);
        bail!("housing API error: {}", error.replace(key, "[redacted]"));
    }
    ensure!(
        (200..300).contains(&response.status),
        "housing API returned HTTP {}",
        response.status
    );
    let cost = number(&response.body["cost_cents"])?.unwrap_or_default();
    let value = if live {
        number(&response.body["data"][0]["value"])?
    } else {
        None
    };
    Ok((cost, value))
}

pub struct RentCpi {
    pub value: f64,
    pub year_month: String,
}

pub fn rent_cpi() -> Option<RentCpi> {
    let mut request = String::new();
    setting(&mut request, "url", CPI);
    setting(&mut request, "header", "Content-Type: application/json");
    setting(
        &mut request,
        "data",
        &json!([{"vectorId": RENT_CPI_VECTOR, "latestN": 1}]).to_string(),
    );
    let response = curl(&request, 30, 1).ok()?;
    if !(200..300).contains(&response.status) {
        return None;
    }
    let point = &response.body[0]["object"]["vectorDataPoint"][0];
    let year_month = point["refPer"].as_str()?.get(..7)?;
    chrono::NaiveDate::parse_from_str(&format!("{year_month}-01"), "%Y-%m-%d").ok()?;
    Some(RentCpi {
        value: number(&point["value"]).ok()??,
        year_month: year_month.to_owned(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{GEOGRAPHIES, Kind, PROPERTIES};

    #[test]
    fn constructs_the_quote_and_live_queries_for_typed_and_pooled_strata() {
        let mut stratum = Stratum {
            kind: Kind::Price,
            geography: GEOGRAPHIES[0],
            property: Some(PROPERTIES[0]),
            bedrooms: 4,
        };
        let request = houski_request(stratum, "count", "invented\"\nkey", false);
        assert!(request.contains("community=Riley Park"));
        assert!(request.contains("field=estimate_sale_price"));
        assert!(request.contains("property_type_eq=House"));
        assert!(request.contains("bedroom_eq=4"));
        assert!(request.contains("price_quote=true"));
        assert!(request.contains("api_key=invented\\\"\\nkey"));
        stratum.kind = Kind::SpecRent;
        stratum.geography = GEOGRAPHIES[2];
        stratum.property = None;
        let request = houski_request(stratum, "median", "invented", true);
        assert!(request.contains("field=estimate_rent_monthly"));
        assert!(request.contains("property_type_in=House,Townhouse,Apartment,Duplex"));
        assert!(request.contains("city=burnaby"));
        assert!(!request.contains("price_quote"));
        assert!(!request.contains("community="));
    }

    #[test]
    fn interprets_invented_api_receipts_and_redacts_echoed_credentials() {
        let response = Response {
            status: 200,
            body: json!({"cost_cents":"1", "data":[{"value":"2940.5"}]}),
        };
        assert_eq!(aggregate(&response, false, "key").unwrap(), (1.0, None));
        assert_eq!(
            aggregate(&response, true, "key").unwrap(),
            (1.0, Some(2940.5))
        );
        let response = Response {
            status: 402,
            body: json!({"error":"bad invented-key"}),
        };
        let error = aggregate(&response, true, "invented-key")
            .unwrap_err()
            .to_string();
        assert_eq!(error, "housing API error: bad [redacted]");
    }
}

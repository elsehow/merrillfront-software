//! Live market-data fetchers for the `refresh_calibration` binary.
//!
//! Gated to the `refresh-bin` feature so the recommender hot path never pulls
//! in tokio/reqwest. Two fetchers:
//!   - Treasury 20yr TIPS yield (keyless public CSV)
//!   - FRED SP500 closing value (free API key required)

use chrono::NaiveDate;

#[derive(Clone, Debug)]
pub struct FetchedInputs {
    pub sp500_closing_value: f64,
    pub sp500_closing_time_ms: i64,
    pub tips_yield_20yr: f64,
    pub tips_closing_time_ms: i64,
}

const TREASURY_URL_TEMPLATE: &str = "https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv/{year}/all";

/// Parse the Treasury daily-real-yield-curve CSV. The latest row by date wins.
/// Returns (20yr yield as decimal, ms-timestamp at 4pm NY close on row date).
pub(super) fn parse_latest_20yr_from_treasury_csv(body: &str) -> (f64, i64) {
    let mut lines = body.lines();
    let header = lines.next().expect("treasury CSV has header");
    assert!(
        header.starts_with("Date,\"5 YR\",\"7 YR\",\"10 YR\",\"20 YR\",\"30 YR\""),
        "treasury CSV header changed: {}",
        header
    );
    let mut latest: Option<(NaiveDate, f64)> = None;
    for line in lines {
        if line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split(',').collect();
        if cols.len() < 5 {
            continue;
        }
        let date = NaiveDate::parse_from_str(cols[0], "%m/%d/%Y").expect("treasury date parse");
        let value = cols[4].parse::<f64>().expect("treasury 20yr parse") / 100.0;
        if latest.is_none_or(|(d, _)| date > d) {
            latest = Some((date, value));
        }
    }
    let (date, value) = latest.expect("treasury CSV had at least one data row");
    let ts = date
        .and_hms_opt(16, 0, 0)
        .unwrap()
        .and_utc()
        .timestamp_millis();
    (value, ts)
}

use serde::Deserialize;

#[derive(Deserialize)]
struct FredResponse {
    observations: Vec<FredObservation>,
}

#[derive(Deserialize)]
struct FredObservation {
    date: String,
    value: String,
}

/// Parse FRED's observations JSON, picking the latest valid (non-".") closing value.
pub(super) fn parse_latest_sp500_from_fred_json(body: &str) -> (f64, i64) {
    let parsed: FredResponse = serde_json::from_str(body).expect("FRED JSON parse");
    let mut latest: Option<(NaiveDate, f64)> = None;
    for obs in parsed.observations {
        // FRED returns "." for non-trading days (holidays, etc.) — skip.
        let v: f64 = match obs.value.parse() {
            Ok(v) => v,
            Err(_) => continue,
        };
        let d = NaiveDate::parse_from_str(&obs.date, "%Y-%m-%d").expect("FRED date parse");
        if latest.is_none_or(|(ld, _)| d > ld) {
            latest = Some((d, v));
        }
    }
    let (date, value) = latest.expect("FRED response had at least one valid observation");
    let ts = date
        .and_hms_opt(16, 0, 0)
        .unwrap()
        .and_utc()
        .timestamp_millis();
    (value, ts)
}

pub async fn fetch_fred_sp500(
    api_key: &str,
    lookback_days: i64,
) -> Result<(f64, i64), reqwest::Error> {
    let start = chrono::Utc::now().date_naive() - chrono::Duration::days(lookback_days);
    let body = reqwest::Client::new()
        .get("https://api.stlouisfed.org/fred/series/observations")
        .query(&[
            ("api_key", api_key),
            ("series_id", "SP500"),
            ("file_type", "json"),
            ("observation_start", &start.format("%Y-%m-%d").to_string()),
        ])
        .header("Cache-Control", "no-cache")
        .send()
        .await?
        .text()
        .await?;
    Ok(parse_latest_sp500_from_fred_json(&body))
}

/// Shiller's data landing page. The old direct Yale URL
/// (`econ.yale.edu/~shiller/data/ie_data.xls`) was deprecated; the file
/// is now served from a CDN under a UUID-laden path whose `?ver=` query
/// parameter rotates on every upload. We scrape the landing page to
/// resolve the current CDN URL at fetch time.
const SHILLER_DATA_PAGE_URL: &str = "https://shillerdata.com/";

/// Fetch Shiller's `ie_data.xls`. Two-step:
///   1. GET the landing page at [`SHILLER_DATA_PAGE_URL`].
///   2. Parse out the `href` ending in `ie_data.xls?ver=...`.
///   3. GET that URL and return the raw xls bytes.
///
/// Returns `(resolved_xls_url, bytes)` so the caller can record the CDN
/// URL in snapshot provenance. The URL changes on every Shiller upload
/// (the cache-buster), so we don't pin it as a constant.
///
/// Fails loudly if the landing page omits the expected href or if the
/// returned xls is smaller than 100 KB (catches silently-empty bodies
/// and error-page redirects).
pub async fn fetch_shiller_xls() -> anyhow::Result<(String, Vec<u8>)> {
    let client = reqwest::Client::new();

    let html = client
        .get(SHILLER_DATA_PAGE_URL)
        .header("Cache-Control", "no-cache")
        .send()
        .await?
        .error_for_status()?
        .text()
        .await?;

    let xls_url = extract_ie_data_xls_url(&html)?;

    let bytes = client
        .get(&xls_url)
        .header("Cache-Control", "no-cache")
        .send()
        .await?
        .error_for_status()?
        .bytes()
        .await?;
    if bytes.len() < 100_000 {
        anyhow::bail!(
            "Shiller xls fetch returned only {} bytes from {} — too small, expected >= 100 KB. \
             The CDN URL may be wrong; rescrape {}.",
            bytes.len(),
            xls_url,
            SHILLER_DATA_PAGE_URL,
        );
    }
    Ok((xls_url, bytes.to_vec()))
}

/// Extract the `ie_data.xls` href from a copy of shillerdata.com's HTML.
/// Returns an absolute https URL (prepending `https:` to the protocol-
/// relative `//img1.wsimg.com/...` link Shiller publishes).
///
/// Scans every `href="..."` attribute and returns the first whose value
/// contains `ie_data.xls`. This avoids being fooled by description text
/// that mentions `ie_data.xls` outside an anchor.
pub(super) fn extract_ie_data_xls_url(html: &str) -> anyhow::Result<String> {
    const HREF_OPEN: &str = "href=\"";
    let mut cursor = 0usize;
    while let Some(rel) = html[cursor..].find(HREF_OPEN) {
        let value_start = cursor + rel + HREF_OPEN.len();
        let value_end_rel = html[value_start..]
            .find('"')
            .ok_or_else(|| anyhow::anyhow!("unterminated href attribute"))?;
        let value = &html[value_start..value_start + value_end_rel];
        if value.contains("ie_data.xls") {
            return normalize_xls_url(value);
        }
        cursor = value_start + value_end_rel + 1;
    }
    anyhow::bail!(
        "shillerdata.com landing page has no href containing 'ie_data.xls'. \
         Page format changed; manual investigation required."
    )
}

fn normalize_xls_url(raw: &str) -> anyhow::Result<String> {
    if let Some(stripped) = raw.strip_prefix("//") {
        Ok(format!("https://{}", stripped))
    } else if raw.starts_with("http://") || raw.starts_with("https://") {
        Ok(raw.to_string())
    } else {
        anyhow::bail!(
            "ie_data.xls href is not protocol-relative or absolute: {:?}",
            raw
        )
    }
}

pub async fn fetch_treasury_20yr_tips(year: i32) -> Result<(f64, i64), reqwest::Error> {
    let url = TREASURY_URL_TEMPLATE.replace("{year}", &year.to_string());
    let body = reqwest::Client::new()
        .get(&url)
        .query(&[("type", "daily_treasury_real_yield_curve")])
        .header("Cache-Control", "no-cache")
        .send()
        .await?
        .text()
        .await?;
    Ok(parse_latest_20yr_from_treasury_csv(&body))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_TREASURY_CSV: &str = "\
Date,\"5 YR\",\"7 YR\",\"10 YR\",\"20 YR\",\"30 YR\"
05/13/2026,1.85,1.97,2.10,2.34,2.45
05/12/2026,1.84,1.96,2.09,2.33,2.44";

    #[test]
    fn parses_treasury_csv_picks_latest() {
        let (val, _ts) = parse_latest_20yr_from_treasury_csv(SAMPLE_TREASURY_CSV);
        // 2.34% -> 0.0234 decimal
        assert!((val - 0.0234).abs() < 1e-9, "got {}", val);
    }

    const SAMPLE_FRED_JSON: &str = r#"{
        "observations": [
            {"date": "2026-05-12", "value": "5940.10"},
            {"date": "2026-05-13", "value": "5950.12"},
            {"date": "2026-05-14", "value": "."}
        ]
    }"#;

    #[test]
    fn parses_fred_sp500_picks_latest_valid() {
        let (val, _ts) = parse_latest_sp500_from_fred_json(SAMPLE_FRED_JSON);
        assert!((val - 5950.12).abs() < 1e-9, "got {}", val);
    }

    #[test]
    fn fred_handles_all_dots_panics_with_clear_message() {
        let csv = r#"{"observations":[{"date":"2026-05-12","value":"."}]}"#;
        let result = std::panic::catch_unwind(|| parse_latest_sp500_from_fred_json(csv));
        assert!(result.is_err(), "expected panic when no valid observations");
    }

    #[test]
    fn extracts_protocol_relative_wsimg_url() {
        let html = r#"
            <a href="//img1.wsimg.com/blobby/go/UUID/downloads/UUID/ie_data.xls?ver=12345">
                U.S. Stock Markets 1871-Present and CAPE Ratio (Excel Spreadsheet)
            </a>
        "#;
        let url = extract_ie_data_xls_url(html).unwrap();
        assert_eq!(
            url,
            "https://img1.wsimg.com/blobby/go/UUID/downloads/UUID/ie_data.xls?ver=12345"
        );
    }

    #[test]
    fn extracts_absolute_https_url_if_shiller_changes_format() {
        let html = r#"<a href="https://example.com/path/ie_data.xls?v=1">link</a>"#;
        let url = extract_ie_data_xls_url(html).unwrap();
        assert_eq!(url, "https://example.com/path/ie_data.xls?v=1");
    }

    #[test]
    fn errors_clearly_when_landing_page_lacks_xls_link() {
        let html = "<html><body>nothing here</body></html>";
        let err = extract_ie_data_xls_url(html).unwrap_err();
        assert!(err.to_string().contains("no href containing 'ie_data.xls'"));
    }

    #[test]
    fn ignores_ie_data_xls_in_body_text_outside_href() {
        // The shillerdata.com landing page mentions "ie_data.xls" in
        // description prose *before* the actual download href. We must
        // not match those mentions.
        let html = r#"
            <p>File is ie_data.xls below:</p>
            <a data-ux="Link" href="/some-unrelated/" class="nav">Home</a>
            <p>The ie_data.xls file contains 1871-present data.</p>
            <a data-ux="DownloadLink" href="//img1.wsimg.com/blobby/go/UUID/ie_data.xls?ver=99">
                Download
            </a>
        "#;
        let url = extract_ie_data_xls_url(html).unwrap();
        assert_eq!(
            url,
            "https://img1.wsimg.com/blobby/go/UUID/ie_data.xls?ver=99"
        );
    }

    #[test]
    fn treasury_csv_handles_out_of_order_dates() {
        let csv = "\
Date,\"5 YR\",\"7 YR\",\"10 YR\",\"20 YR\",\"30 YR\"
05/12/2026,1.84,1.96,2.09,2.33,2.44
05/13/2026,1.85,1.97,2.10,2.50,2.45
05/11/2026,1.83,1.95,2.08,2.20,2.43";
        let (val, _) = parse_latest_20yr_from_treasury_csv(csv);
        assert!((val - 0.025).abs() < 1e-9, "got {}", val);
    }
}

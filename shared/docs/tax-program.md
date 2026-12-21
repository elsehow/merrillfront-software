# The tax program

`finplan-tax` reads one JSON request on standard input and prints one JSON
result. The `operation` field names the question. Every result is
`{"schema_version": 1, "engine": "merrillfront-tax", "scope": <operation>, "result": ...}`.
A request the program refuses prints an error and no result.

Operations: `canadian_pools`, `canadian_opening_basis`, `canadian_loss_bank`
(Canadian cost questions about imported positions) and `year`.

## `year`

What the proved engine assesses of one year, for a household of one or two US
citizens resident in Canada: the tax in each country, and the household's tax
once each country has credited the other's. The request is the engine's
`Trial`; unknown fields are refused.

Request fields:

- `year`: the tax year.
- `usd_per_cad`: US dollars to the Canadian dollar for the year; it must be
  positive.
- `joint`: whether the household files a joint US return. A joint return needs
  two people, married to each other.
- `people`: one or two people, each with `born` (date of birth, `YYYY-MM-DD`),
  `us` and `canada` (lists of `[facet, amount]` pairs: what each country reads
  of their year, in US and in Canadian dollars; a gain is signed; both lists
  may be omitted) and `canada_losses` (net capital loss carried into the year,
  in Canadian dollars at the inclusion rate; default 0).
- `us_losses`: the household's US capital losses carried in, `[short, long]`
  in US dollars (default zeros).

Result fields:

- `us_before_credits`: the US returns' tax before foreign tax credits, in US
  dollars; `us_regular`, `us_credit`, `us_minimum` and `us_niit` are its parts
  (tax under section 1 with 1(h), the foreign tax credit, the minimum tax and
  the net investment income tax), added over the returns.
- `us_losses`: the US capital losses carried out, `[short, long]`.
- `canada`: each person's Canadian return, in the order of `people`:
  `before_credits` (federal and BC tax and the OAS recovery tax, in Canadian
  dollars, before the foreign tax credit) and `losses` (net capital loss carried
  out).
- `tax`: the household's tax in both countries, in US dollars.

Amounts are decimal strings. Example, with invented figures:

```
{"operation":"year","year":2026,"usd_per_cad":"0.73","joint":true,
 "people":[
  {"born":"1975-03-01","us":[["EmploymentSalary","90000"],["OrdinaryInterest","1200"]],
   "canada":[["EmploymentSalary","123000"],["OrdinaryInterest","1600"]],"canada_losses":"4000"},
  {"born":"1977-09-30","us":[["QualifiedDividendUS","3000"]],
   "canada":[["QualifiedDividendUS","4100"]]}],
 "us_losses":["500","2500"]}
```

gives

```
{"engine":"merrillfront-tax","result":{"canada":[{"before_credits":"26924.78","losses":"4000.00"},{"before_credits":"0","losses":"0.00"}],"tax":"24071.57","us_before_credits":"6224.00","us_credit":"6019.26","us_losses":["0.00","0.00"],"us_minimum":"0.00","us_niit":"0.00","us_regular":"6224.00"},"schema_version":1,"scope":"year"}
```

### What it is not

- It gives the totals the proved engine assesses for US citizens resident in
  Canada, under the rate tables the repository carries. Those exist for tax
  year 2026 only (`shared/data/tax`: US, federal Canada and British Columbia,
  and CPP and EI). A request for any other year is refused: assessing an
  earlier return or an amendment needs that year's tables added first.
- It does not fill in forms, name form lines or check a filed return.
- It reads only the facets the engine reads. Others are accepted and taxed in
  neither country. The engine reads these facets: `EmploymentSalary`,
  `SelfEmploymentNet` (as wages), `OrdinaryInterest`, `OIDAccrual`,
  `TfsaGrowth`, `QualifiedDividendUS`, `OrdinaryDividendUS`,
  `ForeignDividendQualified`, `ForeignDividendWithheld`,
  `EligibleDividendCanadian`, `NonEligibleDividendCA`,
  `CapitalGainDistributionUS`, `UcrpPension`, `Plan457bDistribution`,
  `Plan401kDistribution`, `NonQualifiedAnnuityPayout`,
  `TraditionalIraDistribution`, `RrspDistribution`, `LTCG`, `RealizedLTCGUS`,
  `RealizedGainCA`, `DeemedDispositionGain`, `PrincipalResidenceGainUS`,
  `CurrencyCapitalGainCA`, `CurrencyInvestmentGainUS`, `STCG`,
  `RealizedSTCGUS` and `CharitableContribution`. These are read as nothing:
  `RothIraDistribution`, `HsaDistribution`, `TaxFree`, `ROCDistribution`,
  `ForeignWithholdingPaid`, `InvestmentIncomeUS` and `InvestmentIncomeCA`.
- It takes no sales and no tax payments; the year is assessed as given.

module

public import Mathlib.Data.Nat.Notation

/-!
# What the US and Canadian law read

The facts the encodings in `Law/US` and `Law/Canada` read: what kind of
account an account is (`Wrapper`), what is known about a person (`Status`),
and what a payment into the household is (`Item`). Each is given. Nothing here
checks them against the law.

The invented facts at the end are for the examples.
-/

@[expose] public section

namespace Merrillfront.Law

/-- How an account is registered for tax, as the treatments know it: an
ordinary, taxable account, and eight that one country or both shelter. -/
inductive Wrapper where
  | ordinary
  | rrsp
  | tfsa
  | ira
  | plan529
  | hsa
  /-- A US employer's plan whose elective deferrals §402(g) limits: a 401(k)
  (§401(a), (k)) or a 403(b) ((g)(3)(A), (C)). -/
  | elective
  /-- An eligible deferred compensation plan of a US governmental employer
  (§457(b), (e)(1)(A)). -/
  | governmental
  /-- A Roth IRA (§408A), with the two facts Canada's treatment of it turns
  on: whether its owner's election under Art. XVIII(7) of the treaty, to defer
  Canadian tax on income accrued in it until it is distributed, is in force
  (`deferred`); and whether a contribution to it, other than a rollover from
  another Roth IRA, has been made by or for its owner while resident in Canada
  (`contributed`), from which time its accretions are no pension
  (Art. XVIII(3)(b)); and whether what it pays is a qualified distribution
  (`qualified`, §408A(d)(2)): paid on or after the day its owner attains 59½,
  after their death or on their disability, and not within the five taxable
  years beginning with the first for which a contribution was made to a Roth
  IRA for them. -/
  | rothIra (deferred contributed qualified : Bool)
deriving DecidableEq, Repr

/-- What the encodings need to know about a person. Each is given: nothing
here works out citizenship or residence from birth, days present or ties. -/
structure Status where
  /-- A citizen of the United States. -/
  usCitizen : Bool
  residentInCanada : Bool
deriving DecidableEq, Repr

/-- Which program pays a social security benefit: the US's Social Security
Act, the Canada Pension Plan or the Old Age Security Act. The two countries
read them apart: Canada taxes US social security as though it were a CPP
benefit, 15% exempt (treaty Art. XVIII(5)(a)), and recovers OAS at high
incomes (ITA s. 180.2); the US includes its own under §86 and a Canadian one
as an annuity (`CanadaUS.benefit`). -/
inductive Program where
  | socialSecurity
  | cpp
  | oas
deriving DecidableEq, Repr

/-- **What a payment into the household is**, as the two returns and the
treaty read it: wages, for an employment exercised in the US or not (`inUS`),
and under the conditions of treaty Art. XV(2)(b) or not (`brief`); interest,
paid by a resident of the US or not (Art. XI(4)); a dividend, from a company
resident in the US or not (Art. X), eligible for Canada's enhanced gross-up
(ITA s. 82(1)(a.1)), and qualified for §1(h)(11); a social security
benefit; and a pension that a US employer's plan pays for life. A gain is no
payment: the books realize it. Neither is a withdrawal from one of the
household's own accounts: its wrapper says what pays it. -/
inductive Item where
  | wages (inUS brief : Bool)
  | interest (usPayer : Bool)
  | dividends (usPayer eligible qualified : Bool)
  | benefits (program : Program)
  /-- Paid each month for life by a US employer's plan, in which the household
  holds no account. -/
  | usPension
  /-- Maternity or parental Employment Insurance. -/
  | parentalEi
  /-- A pensionable employer supplement exempt from EI premiums. -/
  | qualifyingTopUp
deriving DecidableEq, Repr

/-! ## Invented facts, for the examples -/

/-- A US citizen resident in Canada. -/
def usCitizenInCanada : Status := { usCitizen := true, residentInCanada := true }

end Merrillfront.Law

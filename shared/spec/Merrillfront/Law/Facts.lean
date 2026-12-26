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

/-- **How an account is registered for tax.** Each country taxes what an
ordinary account earns when it is paid and a gain in it when it is realized.
Neither taxes anything in the other four before it is paid out. The country a
plan is not in defers under Article XVIII(7) of the treaty, for "a trust ...
operated exclusively to provide pension or employee benefits ... until such time
as and to the extent that a distribution is made". **Our reading:** its owner has
elected so, for which Canada has prescribed no rules, and the plans that the
General Note of 2007 names (¶10(b)) are such trusts. -/
inductive Wrapper where
  | ordinary
  /-- A Canadian plan (ITA s. 146). A US citizen is taken to have elected in the
  US (Rev. Proc. 2014-55 §4.02). -/
  | rrsp
  /-- A US employer's plan whose elective deferrals §402(g) limits: a 401(k)
  (§401(a), (k)) or a 403(b) ((g)(3)(A), (C)). What its trust distributes is
  taxed in the year it is distributed (§402(a)). -/
  | elective
  /-- An eligible deferred compensation plan of a US governmental employer
  (§457(b), (e)(1)(A)), taxed in the year it pays (§457(a)(1)(A)). -/
  | governmental
  /-- A Roth IRA (§408A) of which three things are given:
  * its owner has elected under Article XVIII(7);
  * nothing was contributed to it while they were resident in Canada, from which
    day what it earns would be no pension (XVIII(3)(b)) and taxed as it accrues;
  * all it pays is a qualified distribution (§408A(d)(2)): made after its owner
    attains 59½ or dies, and not within the five taxable years beginning with the
    first for which they contributed to one.
  So the US includes nothing it pays (§408A(d)(1)), nor does Canada (Art.
  XVIII(1)). -/
  | roth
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

/-- **What a payment into the household is**, as the two returns and the treaty
read it: wages, for work in Canada; interest, paid by a resident of the US or
not (Art. XI(4)); a dividend, from a company resident in the US or not (Art.
X), and qualified for §1(h)(11) or not; a social security benefit; and a
pension that a US employer's plan pays for life. A gain is no payment: the
books realize it. Neither is a withdrawal from one of the household's own
accounts: its wrapper says what pays it. -/
inductive Item where
  | wages
  | interest (usPayer : Bool)
  | dividends (usPayer qualified : Bool)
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

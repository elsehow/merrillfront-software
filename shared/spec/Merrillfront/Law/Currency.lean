module

public import Merrillfront.Core.Money.Spec
public import Merrillfront.Law.TaxYear

/-!
# Currencies: what each country measures in, which rate translates what, and its currency gains

A household of US citizens resident in Canada holds and is paid in US and
Canadian dollars (`Currency`). Each country measures everything in one of
them, its functional currency, translates every other amount into it at a
rate its law names, and taxes the gain or loss on disposing of the other
currency as its law says. The core keeps the amounts and the records
(`../Core/Cash/Spec.lean`); this module is the law it is told.

**What each country measures in.**

* The US: "all determinations under this subtitle shall be made in the
  taxpayer's functional currency" (IRC §985(a)), which is "the dollar"
  (§985(b)(1)(A)) but for a qualified business unit ((b)(1)(B)); "Unless you
  are self-employed, your functional currency is the U.S. dollar" (Pub. 514,
  "Translating foreign currency into U.S. dollars"; Pub. 54, "Foreign
  Currency"). The household has no business unit (`US.functional`).
* Canada: "In determining the Canadian tax results of a taxpayer ...
  Canadian currency is to be used" (ITA s. 261(2)(a)); another currency is
  only for a corporation that elects it (s. 261(3)(a), (5)) (`Canada.functional`).

**Which rate translates an amount** (`US.quote`, `Canada.quote`). Rates come
from outside: each day's quotes, and each year's average (`Rates`).

* The US: "If your functional currency is the U.S. dollar, you must
  immediately translate into dollars all items of income, expense, etc., that
  you receive, pay, or accrue in a foreign currency" (Pub. 514): an amount at
  its day's rate. A foreign income tax the household takes into account when
  accrued (the year's Canadian tax, credited on that year's return) at "the
  average exchange rate for the taxable year to which such taxes relate"
  (§986(a)(1)(A)), unless paid more than two years after that year closes or
  before it begins ((B)), or the household elects otherwise ((D)), and then
  at the rate "as of the time such taxes were paid" ((a)(2)(A)).
* Canada: "the particular amount is to be converted to an amount expressed in
  Canadian currency using the relevant spot rate for the day on which the
  particular amount arose" (s. 261(2)(b)), the Bank of Canada's for that day
  or the closest day before it that it quotes (s. 261(1), "relevant spot
  rate"): every amount at its day's rate, a foreign tax at the day it is paid
  (s. 126(1): "tax paid"). That the day a tax arises is the day it is paid is
  **our reading**; Folio S5-F2-C1 ¶1.42 also accepts the rate the income was
  converted at, which the Act does not name.

**Currency gains.**

* The US (§988): "any foreign currency gain or loss attributable to a section
  988 transaction shall be computed separately and treated as ordinary income
  or loss" ((a)(1)(A)), and a disposition of nonfunctional currency is one
  ((c)(1)(C)), but not "a personal transaction" ((e)(1)): one whose expenses
  do not meet §162 or §212 ((e)(3)). Of a personal one, "no gain shall be
  recognized ... The preceding sentence shall not apply if the gain which
  would otherwise be recognized on the transaction exceeds $200" ((e)(2)): a
  gain of $200 or less is not recognized, and one over $200 is, all of it.
  Cash spent is a personal transaction; cash exchanged in an account held to
  invest is one under §212, ordinary (`US.recognized`). **Our reading**: a
  personal transaction's loss is not recognized, as a loss on property held
  for personal use; §165(c) was not supplied.
* Canada (s. 39(1.1)): an individual's gains and losses in a year from
  dispositions of currency other than Canadian currency are netted, and the
  first $200 of the net either way is not counted: the gains less the losses
  and $200 is a capital gain, the losses less the gains and $200 a capital
  loss (`Canada.currencyNet`). It is per year and per person; the US's $200 is
  per transaction.

Each $200 is in its country's currency: US dollars in §988(e)(2), Canadian
dollars in s. 39(1.1)(b), C (`Money`).

What is proved:

1. **An amount in a country's own currency is read as it is**, at any rate
   (`translate_home`).
2. **The US recognizes a personal transaction's gain only above $200, and
   then all of it** (`US.recognized_personal`); an investment one's gain or
   loss in full.
3. **Canada counts no more than a year's net currency gain, and nothing of the
   first $200 of it either way** (`Canada.currencyNet_le`,
   `Canada.currencyNet_small`), and the net beyond $200 in full
   (`Canada.currencyNet_large`).

No official example gives numbers: Pub. 54's currency sections, Pub. 514's
translation rules and the Form 1116 instructions' conversion paragraphs have
none. The examples below are the statutes' arithmetic on invented amounts.

`CurrencyReturns.lean` applies these rules to a year's returns. The US
sources a currency gain by tax home (§988(a)(3)(A)), passive under the
Form 1116 instructions ("excess of gains over losses from foreign currency
... transactions").
-/

@[expose] public section

namespace Merrillfront.Law

/-- The currencies the household holds and is paid in. -/
inductive Currency where
  | usd
  | cad
deriving DecidableEq, Repr

/-- The US measures in US dollars (§985(a), (b)(1)(A)). -/
def US.functional : Currency := .usd

/-- Canada measures in Canadian dollars (ITA s. 261(2)(a)). -/
def Canada.functional : Currency := .cad

/-- The rates translation reads, from outside: each day's quotes and each
year's average. -/
structure Rates where
  spot : Date → Quotes Currency
  average : TaxYear → Quotes Currency

/-- When an amount arises, as far as which rate translates it: an amount
received, paid or realized on a day, or a foreign income tax for a tax year,
paid on a day. -/
inductive Arising where
  | on (day : Date)
  | foreignTax (year : TaxYear) (paid : Date)
deriving DecidableEq, Repr

/-- The quotes the US translates an amount at: its day's, and for a foreign
tax taken into account when accrued, its year's average if paid in that year
or the two after it (§986(a)(1)(A), (B)), unless the household elects the
rate on the day paid ((D), (a)(2)(A)). -/
def US.quote (r : Rates) (electsPaymentRate : Bool) : Arising → Quotes Currency
  | .on day => r.spot day
  | .foreignTax year paid =>
    if !electsPaymentRate ∧ year.year ≤ paid.year ∧ paid.year ≤ year.year + 2 then r.average year else r.spot paid

/-- The quotes Canada translates an amount at: the spot rate for the day it
arose (s. 261(2)(b)), a tax's being the day it is paid. -/
def Canada.quote (r : Rates) : Arising → Quotes Currency
  | .on day => r.spot day
  | .foreignTax _ paid => r.spot paid

/-- **An amount in a country's own currency is read as it is**, whatever the
rates. -/
theorem translate_home (q : Quotes Currency) (m : Money c) : q.translate m c = m := Quotes.translate_self q m

/-- A disposition of currency to the US: personal, as cash spent, or under
§212, as cash exchanged in an account held to invest. -/
inductive Purpose where
  | personal
  | investment
deriving DecidableEq, Repr

/-- §988(e)(2)'s $200, in US cents. -/
def US.personalExclusion : Money Currency.usd := ⟨200_00⟩

/-- What the US recognizes of the gain, in US cents, on one disposition of
Canadian dollars: of a personal transaction, a gain over $200, all of it, and
nothing else (§988(e)(2); a loss **our reading**); of an investment one, the
gain or loss, ordinary (§988(a)(1)(A), (c)(1)(C)). -/
def US.recognized : Purpose → ℤ → ℤ
  | .personal, gain => if (US.personalExclusion.cents : ℤ) < gain then gain else 0
  | .investment, gain => gain

/-- **The US recognizes a personal transaction's gain only above $200, and then
all of it.** -/
theorem US.recognized_personal (gain : ℤ) :
    US.recognized .personal gain = if 200_00 < gain then gain else 0 := rfl

/-- s. 39(1.1)'s $200, in Canadian cents. -/
def Canada.threshold : Money Currency.cad := ⟨200_00⟩

/-- What Canada counts for a year of a person's gains and losses on disposing
of currency other than Canadian, in Canadian cents (s. 39(1.1)): the gains
(A) less the losses (B) and $200 (C), a capital gain, or the losses (D) less
the gains (E) and $200 (F), a capital loss, negative; nothing if neither is
positive. -/
def Canada.currencyNet (gains losses : ℕ) : ℤ :=
  if gains > losses + Canada.threshold.cents then (gains : ℤ) - (losses + Canada.threshold.cents)
  else if losses > gains + Canada.threshold.cents then -((losses : ℤ) - (gains + Canada.threshold.cents))
  else 0

/-- Each disposition's gain, positive, and loss, negative, summed apart: A and
B of s. 39(1.1)(b), which are E and D of (c). -/
def Canada.gainsOf (each : List ℤ) : ℕ := (each.map Int.toNat).sum
def Canada.lossesOf (each : List ℤ) : ℕ := (each.map fun g => (-g).toNat).sum

/-- **Canada counts no more than the year's net**, either way: a counted gain
is at most the gains less the losses, and a counted loss at most the losses
less the gains. -/
theorem Canada.currencyNet_le (gains losses : ℕ) :
    (0 < Canada.currencyNet gains losses → Canada.currencyNet gains losses ≤ (gains : ℤ) - losses) ∧
      (Canada.currencyNet gains losses < 0 → -Canada.currencyNet gains losses ≤ (losses : ℤ) - gains) := by
  simp only [currencyNet, threshold]
  split_ifs <;> omega

/-- **Nothing of the first $200 of the net counts**, either way. -/
theorem Canada.currencyNet_small (gains losses : ℕ) (small : gains ≤ losses + 200_00 ∧ losses ≤ gains + 200_00) :
    Canada.currencyNet gains losses = 0 := by
  simp only [currencyNet, threshold]
  split_ifs <;> omega

/-- **Beyond $200 the net counts in full**: a capital gain of the net less
$200, or a capital loss of it. -/
theorem Canada.currencyNet_large (gains losses : ℕ) :
    (losses + 200_00 < gains → Canada.currencyNet gains losses = (gains : ℤ) - losses - 200_00) ∧
      (gains + 200_00 < losses → Canada.currencyNet gains losses = -((losses : ℤ) - gains - 200_00)) := by
  simp only [currencyNet, threshold]
  constructor
  · intro large; simp only [show gains > losses + 200_00 from large, ite_true]; omega
  · intro large
    have : ¬ gains > losses + 200_00 := by omega
    simp only [this, ite_false, show losses > gains + 200_00 from large, ite_true]
    omega

/-! ## Examples: the statutes' arithmetic on invented amounts -/

/-- §988(e)(2): spending Canadian dollars at a $200.00 gain recognizes
nothing; at $200.01, all of it; a personal loss nothing; an investment
exchange's $150.00 gain or loss in full. -/
example : US.recognized .personal 200_00 = 0 ∧ US.recognized .personal 200_01 = 200_01 ∧
    US.recognized .personal (-50_00) = 0 ∧ US.recognized .investment 150_00 = 150_00 ∧
    US.recognized .investment (-150_00) = -150_00 := by decide

/-- s. 39(1.1): a year with $500.00 of currency gains and $100.00 of losses
counts a $200.00 capital gain; $350.00 of gains alone, $150.00; $300.00 of
losses and $50.00 of gains, a $50.00 capital loss; $150.00 of gains, nothing. -/
example : Canada.currencyNet 500_00 100_00 = 200_00 ∧ Canada.currencyNet 350_00 0 = 150_00 ∧
    Canada.currencyNet 50_00 300_00 = -50_00 ∧ Canada.currencyNet 150_00 0 = 0 := by decide

/-- Gains and losses summed apart from each disposition. -/
example : Canada.gainsOf [300_00, -100_00, 200_00] = 500_00 ∧ Canada.lossesOf [300_00, -100_00, 200_00] = 100_00 := by
  decide

/-- Claiming the $200 is per disposition in Canada fails: two $150.00 gains
count $100.00 in the year, not nothing. -/
example : Canada.currencyNet (Canada.gainsOf [150_00, 150_00]) 0 ≠ 0 := by decide

/-- §986(a)(1): the 2026 Canadian tax paid on April 30, 2027 is translated at
2026's average; paid in 2029, at the day's rate; and with the election, at
the day's rate. -/
example (r : Rates) :
    US.quote r false (.foreignTax 2026 (Date.mk 2027 4 30)) = r.average 2026 ∧
      US.quote r false (.foreignTax 2026 (Date.mk 2029 1 2)) = r.spot (Date.mk 2029 1 2) ∧
      US.quote r true (.foreignTax 2026 (Date.mk 2027 4 30)) = r.spot (Date.mk 2027 4 30) := by
  have year : (2026 : TaxYear).year = 2026 := rfl
  simp [US.quote, year]

/-- s. 261(2)(b): Canada translates the same tax at the day it is paid. -/
example (r : Rates) : Canada.quote r (.foreignTax 2026 (Date.mk 2027 4 30)) = r.spot (Date.mk 2027 4 30) := rfl

end Merrillfront.Law

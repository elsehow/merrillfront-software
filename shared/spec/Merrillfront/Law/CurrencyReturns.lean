module

public import Merrillfront.Law.Currency
public import Merrillfront.Law.Engine.Spec
public import Merrillfront.Law.US
public import Merrillfront.Law.Canada

/-!
# A year of returns in two currencies

Each payment is translated on its own date. Each country's books already
measured proceeds and cost in its own currency, on their respective dates.
Translating the difference on the day of sale would lose the change in
value of the purchase currency. A gift of shares likewise carries the
Canadian books' gain in Canadian dollars.

Each member gives the payment date of each country's tax for the year.
This covers a single payment per country and member. Apportioning taxes
among instalments paid at different rates remains open. US credits read
Canadian taxes translated under §986(a), Canadian credits read US taxes at
payment under s. 261(2)(b). Each allocation is made in its own country's
currency before translation. The treaty's US$10,000 wage test always reads
US dollars, including when allocating Canada's income by source.

§988(e)(1) takes personal transactions out of ordinary §988 treatment.
We count a recognized personal gain with capital gains (our reading for
personal property, subject to the same holding-period limitation as shares).
Investment currency gains and losses are ordinary. We include the latter
in net investment income and source them using the year-end tax home,
as for §865 (our reading, no move during the year).

`assess` uses the same return computation as `Engine.Input.assess`.
The Rust annual assembler agrees with `assembleAt` given aligned native
payment amounts, declared gains, selected per-person credit quotes, and the
bounds of the Rust engine. The date selection and recognition in `assess`
are inputs to that agreement. Native settlement remains open.
-/

@[expose] public section

namespace Merrillfront.Law.CurrencyReturns

variable {Person Account : Type} {year : TaxYear}

/-- All monetary fields of the flow, including a deferral and a plan's
pre-withdrawal value, use the payment currency. The recorded capital gain
on a securities gift is always in CAD (ITA s. 38). -/
structure Paid (Person Account : Type) where
  person : Person
  date : Date
  account : Account
  currency : Currency
  amount : Money currency
  flow : Flow Account Item

def Paid.read (x : Paid Person Account) (r : Rates) (target : Currency) : Payment Person Account Item :=
  let q := r.spot x.date
  let convert := fun cents => (q.translate (⟨cents⟩ : Money x.currency) target).cents
  ⟨x.person, x.date, x.account, convert x.amount.cents, match x.flow with
    | .income item d => .income item (d.map fun z => { z with amount := convert z.amount })
    | .withdrawn worth => .withdrawn (convert worth)
    | other => other⟩

/-- All of a domestic payment, including any deferral or account value,
is unchanged. -/
theorem Paid.home (x : Paid Person Account) (r : Rates) :
    x.read r x.currency = ⟨x.person, x.date, x.account, x.amount.cents, x.flow⟩ := by
  cases x with
  | mk person date account currency amount flow =>
    cases flow <;> simp [Paid.read]

/-- Signed results in the reporting country's currency, including losses. -/
structure Gain (c : Currency) (Account : Type) where
  record : Realized Account

/-- A member's realized gain on foreign cash, measured in the US books.
The personal exclusion is tested on each disposition before summing. -/
structure Disposition (Account : Type) where
  purpose : Purpose
  gain : Gain .usd Account

def usNet (us : TaxTreatment year Person Wrapper Status US.Rates) (wrapper : Account → Wrapper)
    (xs : List (Disposition Account)) (purpose : Purpose) : ℤ :=
  us.taxed wrapper ((xs.filter (·.purpose = purpose)).map fun d =>
    { d.gain.record with gain := US.recognized purpose d.gain.record.gain })

/-- An eligible transaction adds exactly its own recognized amount to
the year's result of its kind. No other transaction affects it. -/
theorem usNet_append (us : TaxTreatment year Person Wrapper Status US.Rates) (wrapper : Account → Wrapper)
    (xs : List (Disposition Account)) (purpose : Purpose) (d : Disposition Account) :
    usNet us wrapper (xs ++ [d]) purpose = usNet us wrapper xs purpose +
      if d.purpose = purpose ∧ d.gain.record.date.taxYear = year ∧
          us.shelters (wrapper d.gain.record.account) = false then
        US.recognized purpose d.gain.record.gain else 0 := by
  by_cases same : d.purpose = purpose <;> simp [usNet, same, TaxTreatment.taxed_append]

/-- Apply the annual exclusion once after netting all eligible dispositions
for this member, including those from different accounts. -/
def canadaNet (ca : TaxTreatment year Person Wrapper Status Canada.Rates) (wrapper : Account → Wrapper)
    (xs : List (Gain .cad Account)) : ℤ :=
  let net := ca.taxed wrapper (xs.map Gain.record)
  Canada.currencyNet net.toNat (-net).toNat

theorem canadaNet_eq (ca : TaxTreatment year Person Wrapper Status Canada.Rates) (wrapper : Account → Wrapper)
    (xs : List (Gain .cad Account)) :
    let net := ca.taxed wrapper (xs.map Gain.record)
    canadaNet ca wrapper xs = if 200_00 < net then net - 200_00 else if net < -200_00 then net + 200_00 else 0 := by
  simp only [canadaNet, Canada.currencyNet, Canada.threshold]
  split_ifs <;> omega

/-- Payment dates for this person's taxes and their §986(a)(1)(D) election. -/
structure TaxDates where
  us : Date
  canada : Date
  electsPaymentRate : Bool

def TaxDates.toUS (d : TaxDates) (r : Rates) (y : TaxYear) (tax : Money Currency.cad) : Money Currency.usd :=
  (US.quote r d.electsPaymentRate (.foreignTax y d.canada)).translate tax .usd

def TaxDates.toCanada (d : TaxDates) (r : Rates) (y : TaxYear) (tax : Money Currency.usd) : Money Currency.cad :=
  (Canada.quote r (.foreignTax y d.us)).translate tax .cad

theorem TaxDates.average (d : TaxDates) (r : Rates) (y : TaxYear) (tax : Money Currency.cad)
    (normal : d.electsPaymentRate = false) (whenPaid : y.year ≤ d.canada.year ∧ d.canada.year ≤ y.year + 2) :
    d.toUS r y tax = (r.average y .cad .usd).convert tax := by
  simp [toUS, US.quote, normal, whenPaid, Quotes.translate]

theorem TaxDates.spot (d : TaxDates) (r : Rates) (y : TaxYear) (tax : Money Currency.usd) :
    d.toCanada r y tax = (r.spot d.us .usd .cad).convert tax := rfl

/-- What the year's two returns read from the books and the household. -/
structure Report (Person Account : Type) where
  paid : List (Paid Person Account)
  usShares : Person → List (Gain .usd Account)
  caShares : Person → List (Gain .cad Account)
  usCash : Person → List (Disposition Account)
  caCash : Person → List (Gain .cad Account)
  dates : Person → TaxDates
  carried : Person → Carry Account
  withheld : Person → Money Currency.cad

/-- The two tax bills and their instalment bases are in different currencies.
Only a payment at an actual quote could combine them. -/
structure Assessed (Person Account : Type) where
  us : List (USReturn Person)
  canada : List (CanadaReturn Person)
  refund : Money Currency.usd
  usBase : Money Currency.usd
  canadaBase : Money Currency.cad
  carried : Person → Carry Account

def Assessed.usDue (a : Assessed Person Account) : Money Currency.usd := ⟨total a.us USReturn.due⟩
def Assessed.canadaDue (a : Assessed Person Account) : Money Currency.cad := ⟨total a.canada CanadaReturn.due⟩

/-- Read the two bills, refund, instalment bases and carry from completed
returns. All Canadian amounts, including withholding, stay in Canadian cents. -/
def Report.bills [DecidableEq Person] (x : Report Person Account) (rates : Canada.Rates)
    (result : Returns Person Account) : Assessed Person Account :=
  let withheld := fun p => (x.withheld p).cents
  ⟨result.us, result.canada, ⟨result.refund⟩, ⟨Engine.usBase result⟩,
    ⟨Engine.canadaBase rates result withheld x.carried⟩, Engine.carriedOut result withheld⟩

variable [DecidableEq Person] [DecidableEq Account] [FinEnum Person]

/-- The year in treaty order. Carries retain the currency of the return
that produced them. Currency losses cannot become US capital losses. -/
def assess (g : Given Person Account) (us : TaxTreatment year Person Wrapper Status US.Rates)
    (ca : TaxTreatment year Person Wrapper Status Canada.Rates) (r : Rates) (x : Report Person Account) :
    Assessed Person Account :=
  let paid := fun c => Returns.paidTo year (x.paid.map (·.read r c))
  let usGain := fun p => us.taxed g.wrapper ((x.usShares p).map Gain.record) +
    usNet us g.wrapper (x.usCash p) .personal
  let caGain := fun p => ca.taxed g.wrapper ((x.caShares p).map Gain.record) +
    canadaNet ca g.wrapper (x.caCash p) - Returns.donated (paid .cad p) true
  -- The dated records replace any summary of the same gains or losses.
  let given := { g with usCurrency := fun _ p => usNet us g.wrapper (x.usCash p) .investment }
  let result := Returns.assembleAt given us ca (paid .usd) (paid .cad) usGain caGain x.carried
    (fun p n => ((x.dates p).toUS r year ⟨n⟩).cents)
    (fun p n => ((x.dates p).toCanada r year ⟨n⟩).cents)
  x.bills ca.rates result

/-- When both countries read the same payments and credit foreign taxes at
parity, the common-unit engine gives exactly the tagged bills, refund,
instalment bases and carries. This allows different gains in the two
countries and ordinary investment currency gains or losses. The engine
receives the recognized capital gains in its records and the ordinary net
in the member's facts. -/
theorem common_unit (e : Engine.Input) (g : Given (Fin e.people) ℕ)
    (us : TaxTreatment e.year (Fin e.people) Wrapper Status US.Rates)
    (ca : TaxTreatment e.year (Fin e.people) Wrapper Status Canada.Rates)
    (r : Rates) (x : Report (Fin e.people) ℕ)
    (payments : ∀ c, x.paid.map (·.read r c) = e.paid)
    (usGains : ∀ p, us.taxed g.wrapper ((x.usShares p).map Gain.record) +
      usNet us g.wrapper (x.usCash p) .personal = us.taxed g.wrapper (e.usGains p))
    (caGains : ∀ p, ca.taxed g.wrapper ((x.caShares p).map Gain.record) +
      canadaNet ca g.wrapper (x.caCash p) = ca.taxed g.wrapper (e.canadaGains p))
    (usCredit : ∀ p n, ((x.dates p).toUS r e.year ⟨n⟩).cents = n)
    (caCredit : ∀ p n, ((x.dates p).toCanada r e.year ⟨n⟩).cents = n)
    (carry : x.carried = e.carried) (held : ∀ p, (x.withheld p).cents = e.withheld p) :
    let facts := { g with usCurrency := fun _ p => usNet us g.wrapper (x.usCash p) .investment }
    let a := e.assess facts us ca
    assess g us ca r x = ⟨a.returns.us, a.returns.canada, ⟨a.refund⟩, ⟨a.usBase⟩, ⟨a.canadaBase⟩, a.carried⟩ := by
  simp only [assess, Report.bills, payments, usGains, caGains, usCredit, caCredit, carry, held]
  rfl

/-! ## One invented year

Canadian dollars fetch 75 US cents on the day of payment, 70 US cents on
average. The second payment and one disposition fall in another year. -/

namespace Example

def quotes (cents : ℕ) (pos : 0 < cents) : Quotes Currency
  | .usd, .cad => ⟨100, cents, by decide, pos⟩
  | .cad, .usd => ⟨cents, 100, pos, by decide⟩
  | .usd, .usd | .cad, .cad => ⟨1, 1, by decide, by decide⟩

def rates : Rates := ⟨fun _ => quotes 75 (by decide), fun _ => quotes 70 (by decide)⟩
def today := Date.mk 2026 10 5
def nextYear := Date.mk 2027 4 15

def facts : Given (Fin 1) ℕ where
  facts _ := ⟨true, none, usCitizenInCanada⟩
  born _ := Date.mk 1990 3 2
  wrapper _ := .ordinary
  joint _ := false

def report : Report (Fin 1) ℕ where
  paid := [⟨0, today, 0, .cad, ⟨80_000_00⟩, .income (.wages false false) none⟩,
           ⟨0, nextYear, 0, .usd, ⟨50_000_00⟩, .income (.wages false false) none⟩]
  usShares _ := []
  caShares _ := []
  usCash _ := [⟨.personal, ⟨⟨today, 0, 200_00⟩⟩⟩, ⟨.investment, ⟨⟨today, 0, -500_00⟩⟩⟩]
  caCash _ := [⟨⟨today, 0, 150_00⟩⟩, ⟨⟨today, 1, 150_00⟩⟩, ⟨⟨nextYear, 0, -300_00⟩⟩]
  dates _ := ⟨nextYear, nextYear, false⟩
  carried _ := .none
  withheld _ := 0

def result := assess facts US.y2026 Canada.y2026 rates report

/-- The US reads US$60,000 wages less the US$500 ordinary loss. The
personal gain at the exclusion does not count. -/
example : result.us.map (·.agi) = [59_500_00] := by decide

example : (result.us.flatMap (·.years)).map (·.2.currencyLoss) = [500_00] := by decide

/-- Canada reads C$80,000 wages and one C$100 gain across both accounts. -/
example : result.canada.map (fun x => (x.filed.income.employment, x.filed.income.gains))
    = [(80_000_00, 100_00)] := by decide

/-- C$100 of Canadian tax at the year's average, US$75 of US tax at spot. -/
example : ((report.dates 0).toUS rates 2026 ⟨100_00⟩).cents = 70_00 ∧
          ((report.dates 0).toCanada rates 2026 ⟨75_00⟩).cents = 100_00 := by decide

end Example

end Merrillfront.Law.CurrencyReturns

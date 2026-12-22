module

public import Merrillfront.Simulator.Ledger.TieDeathLift

/-!
# A death keeps the whole correspondence

`death_keeps_corr` (in `TieDeath.lean`) carries the cash side of the correspondence (`Corr`) across a
death, and `death_keeps_lotsCorr_month` (in `TieDeathLift.lean`) the taxable lots (`LotsCorr`). Here the
two are one statement, `death_keeps_corrAll`: from a state that stands for the household with its dues
(`CorrAll`) and a death with a survivor that the ledger accepts, the ledger's death phase returns, the
specification's death is never refused, and the state after stands for the household after, to the same
dues.

The tax year of the figures `Corr` reads and the tax year of the law the death applies are kept apart:
the month's law is the law of the month's tax year, and the figures' year is the month tie's own
parameter. `corr_of_same` is the cash side for any two years.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Aeneas Aeneas.Std Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger.Lots
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
  {L S : Type}

omit [DecidableEq J] in
/-- **`Corr` reads only the ledger's cash, figures and payout tallies, and the household's cash, shares,
what it owes, what it was paid and what was withheld.** Two states alike in the first and two households
alike in the second correspond alike. -/
theorem corr_of_same {M : Spec J P Sec W N L} {person : Fin 2 → P} {year : TaxYear}
    {R : Readings J P (Fin N) Item} {s s' : MState M S} {g g' : Household J P (Fin N) Sec W Status Item Carry}
    {dues : List (TaxDue J)} {ow : books.ledger.Owing} (hc : Corr M person year R s g dues ow)
    (cash : s'.g.cash = s.g.cash) (pay : s'.g.pay = s.g.pay) (annual : s'.g.annual = s.g.annual)
    (payouts : s'.g.tallies.payouts = s.g.tallies.payouts) (owing : s'.g.owing = s.g.owing)
    (hcash : g'.books.holdings.cash = g.books.holdings.cash)
    (hsh : ∀ a sec, blockShares g' a sec = blockShares g a sec) (howed : g'.owed = g.owed)
    (hpaid : g'.paid = g.paid) (hwith : g'.withheld = g.withheld) :
    Corr M person year R s' g' dues ow := by
  obtain ⟨hc, hf, hp, hq⟩ := hc
  refine ⟨?_, ?_, ?_, by rw [owing]; exact hq⟩
  · show CashCorr M.taxable M.held s'.g.cash g' dues
    rw [cash]
    exact ⟨hc.accounts, fun a => by rw [hcash]; exact hc.cash a,
      fun a ha k => (hc.units a ha k).trans (hsh a _).symm, hc.bill, by rw [howed]; exact hc.overdue,
      by rw [howed]; exact hc.carried_first⟩
  · show FigureCorr person year R s'.g.pay s'.g.annual g'
    exact ⟨fun i k => by rw [pay, hpaid]; exact hf.pay i k,
      fun i k => by rw [annual, hpaid]; exact hf.leave i k,
      fun i k => by rw [annual, hpaid]; exact hf.benefits i k,
      fun i k => by rw [annual, hwith]; exact hf.withheld i k⟩
  · show PayoutCorr person year R s'.g.tallies g'
    exact ⟨fun i k => by rw [payouts, hpaid]; exact hp.payouts i k⟩

variable [FinEnum J] [FinEnum P] {Rates : J → Type} {Z : Type}

/-- **A death with a survivor keeps the whole correspondence.** The ledger's state `s` stands for the
household `h` with the dues `dues`, cash and lots (`CorrAll`); the ledger is told a death `ev` of its owner
`m` (`hev`, `hm`), which it accepts (`DeathPre`). Then the ledger's death phase returns a state `s'`, the
specification's death of `Rl.person m`, under any law, prices, rates and date, is never refused and leaves a
household `h'`, and `s'` stands for `h'` with the same dues.

The cash side needs nothing more (`death_keeps_corr`'s argument). The lots side takes what
`death_keeps_lotsCorr_month` does: of the current household and the death's inputs, `common`, `share`,
`deemed_iff`, `hprice`, `us_cents`, `fx_pos` and `ca_cents`; of the law, `nodeem`, `nostep` and `counts`
(proved of the 2026 treatments in `TieDeathLaw.lean`). -/
theorem death_keeps_corrAll (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ) (R : Readings J P (Fin N) Item)
    {year : TaxYear} {s : MState (inheritingSpec (W := W) (Z := Z) Rl pool) S} {a : DeathArgs}
    {ev : books.ledger.Death} (hev : a.death = some ev)
    (hpre : DeathPre inheritingBI (inheritingSpec (W := W) (Z := Z) Rl pool) s a)
    {h : Household J P (Fin N) Sec W Status Item Carry} {dues : List (TaxDue J)}
    {ow : books.ledger.Owing} (hc : CorrAll (inheritingSpec (W := W) (Z := Z) Rl pool) Rl.person year R s h dues ow)
    {lawYear : TaxYear} (law : Laws J P W Status Rates lawYear) (price : Sec → ℕ) (exchange : J → ℕ → ℕ)
    (date : Date) (m : Fin 2) (hm : ev.decedent.val = m.val)
    (common : ∀ c, h.books.holdings.holding Rl.taxable = .inCommon c →
      (h.death (Rl.person m)).successors.owners = [(Rl.person (1 - m), 1)])
    (share : ∀ (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ), s.lots.Stand bs →
      Rl.Agree slotOf (fun k => (s.lots.sleeves k).shards.length) bs h.books →
      StepShares Rl slotOf s.lots bs h law m)
    (deemed_iff : ev.deemed = true ↔ ((law Rl.canada).shelters (h.books.holdings.wrapper Rl.taxable) = false ∧
      (law Rl.canada).passing (h.factsAt (Rl.person m) (law Rl.canada).moment) (Rl.person m)
        (h.successorsAt (h.death (Rl.person m))) Rl.taxable = .deemSale))
    (hprice : ∀ k p, price (Rl.secOf k p) = quoteAt a.quote k.val)
    (us_cents : exchange Rl.us = id) (fx_pos : 0 < s.lots.fx.val)
    (ca_cents : exchange Rl.canada =
      Quote.count (Currency := Unit) (c := ()) (d := ()) ⟨rate, s.lots.fx.val, by simp [rate], fx_pos⟩)
    (nodeem : ∀ st sp, (law Rl.us).atDeath st sp ≠ .deemSale)
    (nostep : ∀ st sp, (law Rl.canada).atDeath st sp ≠ .stepUp)
    (counts : ∀ holding owners surv, (law Rl.canada).counts holding owners (Rl.person m) surv = owners) :
    ∃ (s' : MState (inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (h' : Household J P (Fin N) Sec W Status Item Carry) (ops : List (Books.Op J P (Fin N) Sec)),
      deathPhase inheritingBI s a = Result.ok s' ∧
      h.die law price exchange date (Rl.person m) = some (h', ops) ∧
      CorrAll (inheritingSpec (W := W) (Z := Z) Rl pool) Rl.person year R s' h' dues ow := by
  obtain ⟨s', hs'⟩ := deathPhase_returns inheritingBI (inheritingBequest (W := W) (Z := Z) Rl pool) s a hpre
  obtain ⟨⟨h', ops⟩, hd⟩ := Option.isSome_iff_exists.mp (h.die_isSome law price exchange date (Rl.person m))
  obtain ⟨hcash, hsh, howed, hpaid, hwith⟩ := die_keeps h law price exchange date _ hd
  obtain ⟨hg, hpay, hann, hpo, how⟩ := deathPhase_keeps hs'
  exact ⟨s', h', ops, hs', hd, corr_of_same hc.1 hg hpay hann hpo how hcash hsh howed hpaid hwith,
    death_keeps_lotsCorr_month Rl pool hev hpre hc.2 hs' m hm hd common share deemed_iff hprice us_cents
      fx_pos ca_cents nodeem nostep counts⟩

end Merrillfront.Simulator.Ledger.Tie

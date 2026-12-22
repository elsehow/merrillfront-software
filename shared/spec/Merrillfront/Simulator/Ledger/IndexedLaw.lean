module

public import Merrillfront.Simulator.Ledger.Corr

/-!
# The forecast's assumption about future tax law: today's law, indexed

This is an assumption of the forecast, not a statute. The specification's step is told the law of its
month's tax year and assesses each year under that year's law (`Laws`, `Assess`), whatever that law is;
it does not say what the law of a later year will be. A forecast must, and the simulator assumes one
thing: **the law of tax year `y` is today's law indexed by `L_y`**, the price level of the year's first
month. The year's amounts are deflated by `L_y`, assessed under today's law, and the assessment is
indexed back by `L_y` with the ledger's rounding: the ledger's assessor gives the year's tax in real
cents (`ledger::Assessor`), and `ledger.close` takes it as nominal cents (`Closes.nominalV`).

It is exact by construction: the simulator's assessment of a later year is this computation, so the
statement defines the law the forecast runs under rather than estimating the law that will be enacted.
It is stated once, here (`TodaysLawIndexed`); a proof of a month that assesses a year takes it as a
hypothesis about the run's inputs.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.IndexedLaw

open Merrillfront Merrillfront.Simulator.Ledger

/-- **A country's assessment of a year, indexed back from real cents**: of what the ledger's assessor
gives for the year (`tax`, in real cents), the ledger's country `k`'s tax less what it refunds and the
base of the next year's instalments, each taken as nominal cents at the year's price level `level` as
`ledger.close` takes them (`Closes.nominalV`; the base no less than nothing, as the close keeps it). The
tax is split into what is due and what is refunded, one of them nothing. None when either does not fit
the ledger's range, which the close refuses. -/
def indexedAssessment (tax : books.ledger.Tax) (level : ℕ) (k : Fin 2) : Option Assessment :=
  match Closes.nominalV (tax.due.val[k.val]!).val level,
      Closes.nominalV (UScalar.hcast .I64 (tax.base.val[k.val]!)).val level with
  | some due, some base => some ⟨due.toNat, (-due).toNat, base.toNat⟩
  | _, _ => none

/-- **The forecast's assumption about future tax law, not a statute: the law of tax year `y` is today's
law indexed by the year's price level `level`** (`L_y`). Each country's assessment of the year under the
law of the year, as the specification's engine gives it (`assessed`, the `tax` of
`assess y law h elections`), is what today's law assesses on the year's amounts deflated by `level`, as
the ledger's assessor gives it in real cents on the state that stands for the household (`tax`), indexed
back by `level` with the ledger's rounding (`indexedAssessment`). `country k` is the ledger's country
`k`: the US, then Canada.

Exact by construction: it is how the simulator assesses a later year, so it defines the law the forecast
assumes and approximates nothing. Taken as a hypothesis by a month that assesses a year. -/
def TodaysLawIndexed {J : Type} (country : Fin 2 → J) (assessed : J → Assessment)
    (tax : books.ledger.Tax) (level : ℕ) : Prop :=
  ∀ k : Fin 2, indexedAssessment tax level k = some (assessed (country k))

/-- Under the assumption, each country's tax less what it refunds is the assessor's, indexed back. -/
theorem TodaysLawIndexed.net {J : Type} {country : Fin 2 → J} {assessed : J → Assessment}
    {tax : books.ledger.Tax} {level : ℕ} (h : TodaysLawIndexed country assessed tax level) (k : Fin 2) :
    ∃ due, Closes.nominalV (tax.due.val[k.val]!).val level = some due ∧
      ((assessed (country k)).due : ℤ) - (assessed (country k)).refund = due := by
  have hk := h k
  unfold indexedAssessment at hk
  split at hk
  · rename_i due base hd hb
    refine ⟨due, hd, ?_⟩
    rw [← Option.some.inj hk]
    simp only
    omega
  · cases hk

end Merrillfront.Simulator.Ledger.IndexedLaw

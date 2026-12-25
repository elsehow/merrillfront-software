module

public import Merrillfront.Program.Proof.Truths

/-! # Two plain truths of the tax law

They hold for every household. The steps are in `Proof/Truths.lean`. -/

@[expose] public section

namespace Domain.Tax.Facts
variable (f : Facts) (h : Household)

/-- **Moving money between ordinary accounts changes no tax**, whichever of the household owns them. Had such a move been something the law
does not read, every bill would be the same. (It is replaced, and not left out, because a sale names its purchase by its place in the
history.) A move into a plan or out of one is a contribution or a withdrawal. -/
theorem moving_money_changes_no_tax (i : ℕ) (e : Event) (there : h.history[i]? = some e) (move : e.word = .move)
    (money : ∀ c ∈ e.changes, (c.asset = .dollar ∨ c.asset = f.loonie) ∧ f.wrapper c.account = .ordinary) :
    f.law { h with history := h.history.set i { e with word := .other 0, changes := [] } } = f.law h :=
  Proof.moving there move fun c mem => (money c mem).2

/-- **A past year's tax is settled.** Whatever happens after the January that follows a year, whatever month it is by then and whatever
today's prices are, the year's tax stays what it was, and so does what the next year's instalments are figured on. (January, because
shares bought then can still take away a loss of December's.)

Something must have happened in each year, or its prices are today's. The household pays its bills every month, so something has. And the
first year is 2027 or earlier, because later amounts grow from that year's prices. -/
theorem past_year_is_settled (later : List Event) (month : ℕ) (market : Market) (year : ℕ) (late : ∀ e ∈ later, 12 * (year + 1) < e.month)
    (lived : ∀ y, f.first ≤ y → y ≤ year → ∃ e ∈ h.history, e.month / 12 = y) (begun : f.first ≤ year) (early : f.first ≤ 2027) :
    let after : Household := ⟨h.history ++ later, month, market⟩
    f.ofYear after year = f.ofYear h year ∧ f.base after (year + 1) = f.base h (year + 1) :=
  Proof.past_year lived late early begun

end Domain.Tax.Facts

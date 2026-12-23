module

public import Merrillfront.Law.US.HoldingPeriod
public import Merrillfront.Simulator.Register.Spec

/-!
# Holding periods on dated trades

`Books.makeWithHolding` attaches a member's US holding evidence to the gain
or loss booked by the existing dated trade. The evidence must name the sold
block's actual purchase date. The adjusted start can come from an ordinary
purchase, an eligible inheritance, or a wash-sale match. The existing trade
and register remain the source of the realized amount, disposition date, and
account. The caller supplies the lot's holding period from its history.
-/

@[expose] public section

namespace Merrillfront.Books

open Law.US

variable {Jurisdiction Person Account Security Wrapper Status : Type}
  {Rates : Jurisdiction → Type} [DecidableEq Person] [DecidableEq Account] [DecidableEq Security]
  [Fintype Account] {year : TaxYear}

/-- Attach the holding period to the realization of a single dated trade. -/
def attachHolding (b : Books Jurisdiction Person Account Security Wrapper)
    (trade : Trade Jurisdiction Account Security) (period : Option HoldingPeriod) :
    List (Realized Account) → Option (List (CapitalRealization Account))
  | [] => some []
  | [gain] => do
    let .sell account slot _ _ _ := trade | none
    let held ← ((b.holdings.lots account)[slot]?.join)
    let period ← period
    if valid : period.acquired = held.acquired ∧ period.acquired ≤ gain.date then
      some [⟨gain, period, valid.2⟩]
    else none
  | _ :: _ :: _ => none

private theorem attachHolding_realized (b : Books Jurisdiction Person Account Security Wrapper)
    (trade : Trade Jurisdiction Account Security) (period : Option HoldingPeriod) (gains : List (Realized Account))
    (classified : List (CapitalRealization Account)) (attached : attachHolding b trade period gains = some classified) :
    classified.map (·.realized) = gains := by
  cases gains with
  | nil => simp [attachHolding] at attached; simp [← attached]
  | cons gain tail =>
    cases tail with
    | nil =>
      cases trade with
      | acquire => simp [attachHolding] at attached
      | sell account slot =>
        cases found : ((b.holdings.lots account)[slot]?.join) <;>
          cases period <;> simp [attachHolding, found] at attached
        obtain ⟨_, rfl⟩ := attached
        rfl
    | cons _ _ => simp [attachHolding] at attached

/-- Book a dated trade with the US member's classified realizations. A
nonzero realization requires holding evidence for the sold block. -/
def makeWithHolding (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (date : Date) (trade : Trade Jurisdiction Account Security) (us : Jurisdiction) (member : Person)
    (period : Option HoldingPeriod) :
    Option ((Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security Wrapper ×
      List (Op Jurisdiction Person Account Security)) × List (CapitalRealization Account)) :=
  (b.make r law date trade).bind fun made =>
    let gains := (made.2.1.realized us member).drop (r.realized us member).length
    (attachHolding b trade period gains).map fun classified => (made, classified)

/-- The classified trade projects to the same books, register and operations
as the original trade. The two character nets sum to the member's recorded
gain or loss on that trade. -/
theorem makeWithHolding_realized [DecidableEq Jurisdiction] (b after : Books Jurisdiction Person Account Security Wrapper)
    (r next : Register Jurisdiction Person Account Security Wrapper)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (date : Date)
    (trade : Trade Jurisdiction Account Security) (us : Jurisdiction) (member : Person)
    (period : Option HoldingPeriod) (ops : List (Op Jurisdiction Person Account Security))
    (classified : List (CapitalRealization Account))
    (made : b.makeWithHolding r law date trade us member period = some ((after, next, ops), classified)) :
    b.make r law date trade = some (after, next, ops) ∧
      ∃ changes : Jurisdiction → Person → Change,
        b.run ops = some (after, changes) ∧
        next.realized us member = r.realized us member ++ classified.map (·.realized) ∧
        CapitalRealization.net .shortTerm classified + CapitalRealization.net .longTerm classified =
          (changes us member).gain := by
  simp only [makeWithHolding, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at made
  obtain ⟨_, ran, _, attached, rfl, rfl⟩ := made
  have projected := attachHolding_realized _ _ _ _ _ attached
  obtain ⟨changes, booked, recorded, -⟩ := make_recorded _ _ _ _ _ _ _ _ ran
  obtain ⟨added, saved, total⟩ := recorded us member
  rw [saved, List.drop_left] at projected
  exact ⟨ran, changes, booked, projected.symm ▸ saved, by
    rw [CapitalRealization.net_sum]
    simpa [← projected, List.map_map, Function.comp_def] using total⟩

end Merrillfront.Books

module

public import Merrillfront.Law.Canada.Death

/-!
# Capital property passing to a Canadian testamentary spouse trust

Income Tax Act s. 70(6)(b), (c), (d)(ii) and s. 70(6.2), Justice Canada
consolidation of November 13, 2026. This calculation applies to taxable,
non-depreciable capital property subject to s. 70(5) that is transferred or
distributed to the trust as a consequence of death. The property carries
at adjusted cost base if the trust qualifies and the legal representative
makes no election for it. Otherwise s. 70(5)(a), (b) uses fair market
value immediately before death for the deceased's deemed disposition and
the trust's acquisition. The spouse or common-law partner has rights under
the trust's terms.

The eligibility facts are supplied for the property and its recipient.
The model reads an effective election for that property and accepts
evidence of timely proof of indefeasible vesting, including a Ministerial
extension. It covers direct eligibility under s. 70(6)(b). Deeming under
s. 70(7), partnership interests, depreciable property and assessment of
the trust's later return are outside this calculation.

[Income Tax Act, s. 70](https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-70.html).
[CRA Folio S6-F4-C1, effective March 17, 2023, ¶¶1.3–1.5](https://www.canada.ca/en/revenue-agency/services/tax/technical-information/income-tax/income-tax-folios-index/series-6-trusts/folio-4-testamentary-trusts/income-tax-folio-s6-f4-c1-testamentary-spouse-common-law-partner-trusts.html).
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- Facts for a property transferred or distributed to a trust. The two
beneficiary conditions concern the deceased's spouse or common-law partner
and apply until that beneficiary dies. -/
structure SpouseTrustEvidence where
  /-- The deceased was resident in Canada immediately before death. -/
  deceasedResident : Bool
  /-- The deceased's will created the trust. -/
  createdByWill : Bool
  /-- The trust was resident in Canada immediately after indefeasible vesting. -/
  residentAfterVesting : Bool
  /-- The beneficiary is entitled to all trust income arising before their death. -/
  partnerEntitledToIncome : Bool
  /-- No other person may receive or use the trust's income or capital
  before the spouse or partner dies. -/
  partnerExclusiveUse : Bool
  /-- The property's indefeasible vesting can be shown within 36 months of
  death or an extension accepted by the Minister on a timely application. -/
  timelyProofOfVesting : Bool

namespace SpouseTrustEvidence

def qualifies (facts : SpouseTrustEvidence) : Bool :=
  facts.deceasedResident && facts.createdByWill &&
    facts.residentAfterVesting && facts.partnerEntitledToIncome && facts.partnerExclusiveUse && facts.timelyProofOfVesting

/-- The s. 70(6.2) election is for this property, in the deceased's regular
return. It applies even when the trust and transfer would otherwise qualify. -/
def passing (facts : SpouseTrustEvidence) (electedOut : Bool) : Passing :=
  if facts.qualifies && !electedOut then .carryOver else .deemSale

theorem passing_carryOver_iff (facts : SpouseTrustEvidence) (electedOut : Bool) :
    facts.passing electedOut = .carryOver ↔ facts.qualifies = true ∧ electedOut = false := by
  simp [passing]

/-- On the whole property, the existing book valuation carries either its
adjusted cost base with zero gain or its fair market value with the
decedent's gain or loss. -/
theorem basis_and_gain (facts : SpouseTrustEvidence) (electedOut : Bool) (shares acb value : ℕ)
    (held : 0 < shares) :
    let rule := facts.passing electedOut
    let valuation := rule.valued shares value
    Valued.carry valuation shares acb = (if rule = .carryOver then acb else value) ∧
      (Valued.report valuation shares acb).gain = (if rule = .carryOver then 0 else (value : ℤ) - acb) := by
  dsimp only [passing]
  split <;> simp [Passing.valued, Valued.carry, Valued.report, held, Nat.mul_div_cancel _ held]

end SpouseTrustEvidence

namespace SpouseTrustExamples

inductive Owner where
  | deceased
  | spouse
  | trust
deriving DecidableEq, Repr

inductive Asset where
  | first
  | second
deriving DecidableEq, Repr

/-- Both properties have vested and the trust's terms satisfy the
ordinary testamentary spouse-trust conditions. -/
def eligible : SpouseTrustEvidence where
  deceasedResident := true
  createdByWill := true
  residentAfterVesting := true
  partnerEntitledToIncome := true
  partnerExclusiveUse := true
  timelyProofOfVesting := true

/-- Two non-depreciable securities go to the trust on the Canadian books.
The property-specific election is supplied separately for each. -/
def transfers (facts : SpouseTrustEvidence) (elect : Asset → Bool) :
    Option (Option Lot × Option Lot × ℕ × ℤ) :=
  let opening : Books Unit Owner Unit Asset Wrapper :=
    .opening (fun _ => .ordinary) (fun _ => .inCommon (.sole .deceased)) (fun _ => 0) (fun _ => pools)
  let acquired := Date.mk 2020 1 1
  (opening.run
    [.acquire () .first acquired 1 0 (fun _ => 100_00),
     .acquire () .second acquired 1 0 (fun _ => 200_00),
     .pass () 0 .deceased (.sole .trust) (fun _ => (facts.passing (elect .first)).valued 1 180_00),
     .pass () 1 .deceased (.sole .trust) (fun _ => (facts.passing (elect .second)).valued 1 160_00),
     .retitle (fun _ => .inCommon (.sole .trust))]).map fun (after, changes) =>
    ((after.records () .trust).get (.pool .first), (after.records () .trust).get (.pool .second),
      (after.records () .spouse).basis, (changes () .deceased).gain)

/-- The two securities roll over at their cost, with no change to the
spouse beneficiary's basis. Electing out for the second leaves the first's
rollover in place and gives the trust fair market value on the second. -/
example : transfers eligible (fun _ => false) = some (some ⟨1, 100_00, by decide⟩, some ⟨1, 200_00, by decide⟩, 0, 0) ∧
    transfers eligible (fun asset => asset = .second) =
      some (some ⟨1, 100_00, by decide⟩, some ⟨1, 160_00, by decide⟩, 0, -40_00) := by decide

/-- Without the exclusive-use condition, both properties take fair market
value in the trust, and the deceased realizes the net $40.00 gain. -/
example : transfers { eligible with partnerExclusiveUse := false } (fun _ => false) =
    some (some ⟨1, 180_00, by decide⟩, some ⟨1, 160_00, by decide⟩, 0, 40_00) := by decide

end SpouseTrustExamples

end Merrillfront.Law.Canada

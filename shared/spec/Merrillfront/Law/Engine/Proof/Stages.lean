module

public import Merrillfront.Law.Engine.Proof.Reading

/-!
# A year's returns, stage by stage

`Returns.assemble` names each step of the treaty's order with a `let`; the
Rust computes each as a table per person before the returns. Here each step
is a definition of its own, with the same body (`Stages`), and those the
specification's `Returns.Stage` shares with them are proved the same
(`before_eq` and the like), so the proof of the Rust can
take the steps one at a time. Nothing here is new law: every definition is a
`let` of `assemble`, word for word.
-/

@[expose] public section

namespace Merrillfront.Law.RustTaxes

/-- The people `Fin n` lists, in order. -/
theorem finEnum_toList (n : ℕ) : FinEnum.toList (Fin n) = List.finRange n := by
  have nodup : (List.ofFn fun i : Fin n => i).Nodup := List.nodup_ofFn.mpr fun _ _ h => h
  apply List.ext_getElem
  · simp [FinEnum.toList, FinEnum.equiv]
  · intro i h1 h2
    simp [FinEnum.toList, FinEnum.equiv, nodup.dedup, List.finRange]

namespace Stages

open Returns

section

variable {n : ℕ} {year : TaxYear} (g : Given (Fin n) ℕ) (us : TaxTreatment year (Fin n) Wrapper Status US.Rates)
  (ca : TaxTreatment year (Fin n) Wrapper Status Canada.Rates) (paid : Fin n → List (Payment (Fin n) ℕ Item))
  (usGain caGain : Fin n → ℤ) (carried : Fin n → Carry ℕ)

def xsUS (p : Fin n) := items g us.shelters (paid p)
def xsCA (p : Fin n) := items g ca.shelters (paid p)
def groups := usGroups g us (filers g us paid usGain true)
def groupOf (p : Fin n) := (groups g us paid usGain).find? (p ∈ ·.1)
def first (p : Fin n) := usReceived g (year := year) p (xsUS g us paid p) (usGain p) .canada (carried p).investment
  (contributedTo g.wrapper (paid p) .ira) (carried p).sponsorWages (carried p).usLosses (givenOf (paid p) true)
def usTax (p : Fin n) (k : Kind) := (groupOf g us paid usGain p).elim 0 fun grp =>
  let t := US.totals us.rates.limits (grp.1.map (first g us paid usGain carried))
  share (US.regularTax us.rates grp.2 t) (usFromUS (first g us paid usGain carried p) k)
    (US.gross grp.2 t - t.capital.absorbed)
def married (p : Fin n) := (us.view (g.facts p)).spouse.isSome
def atSource (p : Fin n) (k : Kind) := CanadaUS.nonCitizenTax us.rates (married g us p)
  (((xsUS g us paid p).filter fun e => e.2.kind = k ∧ Returns.source g p (xsUS g us paid p) e.2 = .us).map fun e => (e.1.amount, e.2))
end

/-- The two payment views and their tax-credit translations. -/
structure Views (n : ℕ) where
  us : Fin n → List (Payment (Fin n) ℕ Item)
  canada : Fin n → List (Payment (Fin n) ℕ Item)
  toUS : Fin n → ℕ → ℕ
  toCA : Fin n → ℕ → ℕ

abbrev Views.common {n : ℕ} (paid : Fin n → List (Payment (Fin n) ℕ Item)) : Views n :=
  ⟨paid, paid, fun _ => id, fun _ => id⟩

namespace At

variable {n : ℕ} {year : TaxYear} (g : Given (Fin n) ℕ) (us : TaxTreatment year (Fin n) Wrapper Status US.Rates)
  (ca : TaxTreatment year (Fin n) Wrapper Status Canada.Rates) (view : Views n)
  (usGain caGain : Fin n → ℤ) (carried : Fin n → Carry ℕ)


def caFromUS (p : Fin n) (k : Kind) := (caBaseAt g p (xsCA g ca view.canada p) (xsCA g ca view.us p) 0 .canada 0).amount k .us
def deducted (p : Fin n) := total fromUS fun k => Canada.overFifteen k (caFromUS g ca view p k)
  (view.toCA p (usTax g us view.us usGain carried p k))
def creditable (p : Fin n) (k : Kind) := min (Canada.nonBusinessIncomeTax k (caFromUS g ca view p k)
  (view.toCA p (usTax g us view.us usGain carried p k)) 0) (view.toCA p (atSource g us view.us p k))
def filed (p : Fin n) : Canada.Return :=
  { income := caIncome (xsCA g ca view.canada p) (caGain p) (deducted g us ca view usGain carried p), aged := 65 ≤ g.age p year, deathYear := !(g.facts p).member,
    carried := (carried p).minimum.left.sum, netCapitalLosses := (carried p).canadaLosses,
    gifts := claimedGifts g ca carried view.canada p, donated := donated (view.canada p) false,
    rrspDeduction := Canada.deduction (contributedTo g.wrapper (view.canada p) .rrsp)
      (contributedTo g.wrapper (view.canada p) .rrsp) (carried p).rrspRoom,
    foreign := total fromUS (caFromUS g ca view p) - deducted g us ca view usGain carried p,
    foreignTax := total fromUS (creditable g us ca view usGain carried p) }
def before (p : Fin n) := Canada.Return.tax ca.rates { filed g us ca view usGain caGain carried p with foreignTax := 0 }
def after (p : Fin n) := Canada.Return.tax ca.rates (filed g us ca view usGain caGain carried p)
def netGain (p : Fin n) := netCapital (filed g us ca view usGain caGain carried p)
def gainAt (p : Fin n) := CanadaUS.source (g.abroad p) (usGain p + g.usShort year p).toNat
  (.gains (view.toUS p (share (before g us ca view usGain caGain carried p) (netGain g us ca view usGain caGain carried p)
    (caBaseAt g p (xsCA g ca view.canada p) (xsCA g ca view.us p) (netGain g us ca view usGain caGain carried p) .canada (deducted g us ca view usGain carried p)).total)))
def base (p : Fin n) := caBaseAt g p (xsCA g ca view.canada p) (xsCA g ca view.us p) (netGain g us ca view usGain caGain carried p)
  (gainAt g us ca view usGain caGain carried p)
  (deducted g us ca view usGain carried p)
def canadaOn (p : Fin n) (k : Kind) := view.toUS p (share (before g us ca view usGain caGain carried p)
  ((base g us ca view usGain caGain carried p).amount k .us) (base g us ca view usGain caGain carried p).total)
def credited (p : Fin n) (k : Kind) := view.toUS p (share
  (before g us ca view usGain caGain carried p - after g us ca view usGain caGain carried p)
  (creditable g us ca view usGain carried p k) (total fromUS (creditable g us ca view usGain carried p)))
def treaty (p : Fin n) (k : Kind) := CanadaUS.usCredit (usTax g us view.us usGain carried p k) (atSource g us view.us p k)
  (canadaOn g us ca view usGain caGain carried p k) (credited g us ca view usGain caGain carried p k)
def left (p : Fin n) (k : Kind) := CanadaUS.leftover (usTax g us view.us usGain carried p k) (atSource g us view.us p k)
  (canadaOn g us ca view usGain caGain carried p k) (credited g us ca view usGain caGain carried p k)
def canadaPaid (p : Fin n) (c : US.Category) (s : Source) :=
  if s = .us then total (fromUS.filter (US.category · = c)) (left g us ca view usGain caGain carried p)
  else view.toUS p (US.taxOn (before g us ca view usGain caGain carried p) (base g us ca view usGain caGain carried p) c s)
def received (p : Fin n) := usReceived g (year := year) p (xsUS g us view.us p) (usGain p)
  (gainAt g us ca view usGain caGain carried p) (carried p).investment (contributedTo g.wrapper (view.us p) .ira)
  (carried p).sponsorWages (carried p).usLosses (givenOf (view.us p) true)

/-- A group's return given the member rows and the baskets supplied to the
credit calculations. The regular and minimum calculations share the same
group totals. -/
def usReturnPrepared (receipts : Fin n → US.Received) (memberTotals : Fin n → US.Totals)
    (paid : Fin n → US.Category → Source → ℕ) (credit : Fin n → Kind → ℕ)
    (grp : List (Fin n) × US.Filing) : USReturn (Fin n) :=
  let t := (grp.1.map memberTotals).foldr US.Totals.add US.Totals.zero
  let limit := US.basketLimit us.rates grp.2 t
  let paidOn := fun m c s => if s = .us then 0 else paid m c s + if s = .canada then paid m c .us else 0
  let moved := carriedOn carried grp.1 (g.joint ⟨year.year - 1⟩) limit
    (fun m => (memberTotals m).foreign) paidOn
  let foreignPaid := fun c s => total grp.1 (paid · c s) + total moved fun e => (e.2 c s).2.absorbed
  ⟨grp.1, grp.2, grp.1.map fun m => (m, receipts m),
    US.owedOn us.rates grp.2 t foreignPaid (total grp.1 fun m => total fromUS (credit m)),
    US.agi grp.2 t, moved, lossesOn grp.1 (US.lossesOut us.rates grp.2 t) fun m => (memberTotals m).capital⟩

/-- One person's Canadian return. -/
def caReturn (p : Fin n) : CanadaReturn (Fin n) :=
  let f := filed g us ca view usGain caGain carried p
  ⟨p, f, Canada.Return.federal ca.rates f, Canada.Return.provincial ca.rates f,
    Canada.Return.recovery ca.rates f,
    let w := f.income.employment
    ca.rates.payroll.baseCpp.tax w + ca.rates.payroll.enhanced.tax w + ca.rates.payroll.premium.tax (w - f.income.topUp),
    (carried p).minimum.year (f.carryRoom ca.rates) (f.additionalTax ca.rates),
    giftsOut g ca carried view.canada (fun c => (filed g us ca view usGain caGain carried c).totalGifts ca.rates) p⟩

def caReturns := (filers g ca view.canada caGain).map (caReturn g us ca view usGain caGain carried)

/-- What each person carries out of the year. -/
def carriedOutWith (usReturns : List (USReturn (Fin n))) (p : Fin n) : Carry ℕ :=
  let caReturns := caReturns g us ca view usGain caGain carried
  ⟨((usReturns.flatMap (·.carried)).find? (·.1 = p)).elim (carried p).foreign fun x c s => (x.2 c s).1,
    (distributionsOf g p (carried p).investment (xsUS g us view.us p)).2,
    ((caReturns.find? (·.person = p)).map (·.carried.1)).getD (carried p).minimum,
    ((caReturns.find? (·.person = p)).map fun r => (carried p).rrspRoom - r.filed.rrspDeduction +
      Canada.newRoom ca.rates.rrspLimit r.filed.income.employment 0).getD (carried p).rrspRoom,
    sponsoredWages g (view.us p), 0,
    ((usReturns.flatMap (·.losses)).find? (·.1 = p)).elim (carried p).usLosses (·.2),
    ((caReturns.find? (·.person = p)).map (·.filed.lossesOut)).getD (carried p).canadaLosses,
    ((caReturns.find? (·.person = p)).map (·.gifts.1)).getD (carried p).gifts⟩

end At

variable {n : ℕ} {year : TaxYear} (g : Given (Fin n) ℕ) (us : TaxTreatment year (Fin n) Wrapper Status US.Rates)
  (ca : TaxTreatment year (Fin n) Wrapper Status Canada.Rates) (paid : Fin n → List (Payment (Fin n) ℕ Item))
  (usGain caGain : Fin n → ℤ) (carried : Fin n → Carry ℕ)


abbrev caFromUS := At.caFromUS g ca (Views.common paid)
abbrev deducted := At.deducted g us ca (Views.common paid) usGain carried
abbrev creditable := At.creditable g us ca (Views.common paid) usGain carried
abbrev filed := At.filed g us ca (Views.common paid) usGain caGain carried
abbrev before := At.before g us ca (Views.common paid) usGain caGain carried
abbrev after := At.after g us ca (Views.common paid) usGain caGain carried
abbrev netGain := At.netGain g us ca (Views.common paid) usGain caGain carried
abbrev gainAt := At.gainAt g us ca (Views.common paid) usGain caGain carried
abbrev base := At.base g us ca (Views.common paid) usGain caGain carried
abbrev canadaOn := At.canadaOn g us ca (Views.common paid) usGain caGain carried
abbrev credited := At.credited g us ca (Views.common paid) usGain caGain carried
abbrev treaty := At.treaty g us ca (Views.common paid) usGain caGain carried
abbrev left := At.left g us ca (Views.common paid) usGain caGain carried
abbrev canadaPaid := At.canadaPaid g us ca (Views.common paid) usGain caGain carried
abbrev received := At.received g us ca (Views.common paid) usGain caGain carried
abbrev caReturn := At.caReturn g us ca (Views.common paid) usGain caGain carried
abbrev caReturns := At.caReturns g us ca (Views.common paid) usGain caGain carried

/-! ### The specification's stages, read in the common view

`Returns.assemble` is built from the stages of `Returns.Stage`; those it
shares with the treaty's tables are the ones above, in the common view. -/

theorem xsUS_eq (p : Fin n) : Returns.Stage.xsUS g us paid p = xsUS g us paid p := rfl
theorem xsCA_eq (p : Fin n) : Returns.Stage.xsCA g ca paid p = xsCA g ca paid p := rfl
theorem groups_eq : Returns.Stage.groups g us paid usGain = groups g us paid usGain := rfl
theorem usTax_eq (p : Fin n) (k : Kind) :
    Returns.Stage.usTax g us paid usGain carried p k = Stages.usTax g us paid usGain carried p k := rfl
theorem atSource_eq (p : Fin n) (k : Kind) : Returns.Stage.atSource g us paid p k = Stages.atSource g us paid p k := rfl
theorem deducted_eq (p : Fin n) :
    Returns.Stage.deducted g us ca paid usGain carried p = deducted g us ca paid usGain carried p := rfl
theorem creditable_eq (p : Fin n) (k : Kind) :
    Returns.Stage.creditable g us ca paid usGain carried p k = creditable g us ca paid usGain carried p k := rfl
theorem filed_eq (p : Fin n) :
    Returns.Stage.filed g us ca paid usGain caGain carried p = filed g us ca paid usGain caGain carried p := rfl
theorem before_eq (p : Fin n) :
    Returns.Stage.before g us ca paid usGain caGain carried p = before g us ca paid usGain caGain carried p := rfl
theorem after_eq (p : Fin n) :
    Returns.Stage.after g us ca paid usGain caGain carried p = after g us ca paid usGain caGain carried p := rfl
theorem netGain_eq (p : Fin n) :
    Returns.Stage.netGain g us ca paid usGain caGain carried p = netGain g us ca paid usGain caGain carried p := rfl
theorem caReturns_eq :
    Returns.Stage.caReturns g us ca paid usGain caGain carried = caReturns g us ca paid usGain caGain carried := rfl

end Stages

end Merrillfront.Law.RustTaxes

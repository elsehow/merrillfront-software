module

public import Merrillfront.Core.Time.Calendar
public import Merrillfront.Law.Taxed
public import Merrillfront.Law.US.WashSale

/-!
# Character of US securities sales

IRC §1222(1)–(4) distinguishes periods of one year or less from periods of
more than one year, for both gains and losses. IRS Publication 550,
"Holding Period", counts from the day after acquisition through disposition
and uses trade dates for securities traded on an established market.
`holdingAnniversary` implements the production calendar convention. For a
February 29 acquisition, February 28 of the next year completes one year.

IRC §1223(9) deems an eligible §1014 disposition within one year of death
long-term. `inheritedHoldingStart` gives the production coordinate for that
treatment and `HoldingPeriod.inherit` uses it if it predates the existing
coordinate. IRC §1223(3) and Treas. Reg. §1.1223-1(d) include the duration of a
sold lot in the replacement's period. `replacementHoldingStart` counts that
duration back from the replacement purchase, matching production for
admitted purchases before, on or after the loss sale.

Each operation takes eligibility as given. The coordinate arithmetic is over
the Core calendar, which starts in year 0. Production uses a bounded calendar.
-/

@[expose] public section

namespace Merrillfront.Law.US

inductive GainCharacter where
  | shortTerm
  | longTerm
deriving DecidableEq, Repr

/-- The last day of a one-year holding period. -/
def holdingAnniversary (start : Date) : Date := start.withYear (start.year + 1)

/-- IRC §1222(1)–(4): a sale after the anniversary is long-term. -/
def classifyHoldingPeriod (start sold : Date) : GainCharacter :=
  if (holdingAnniversary start).days < sold.days then .longTerm else .shortTerm

theorem longTerm_iff (start sold : Date) :
    classifyHoldingPeriod start sold = .longTerm ↔ (holdingAnniversary start).days < sold.days := by
  simp [classifyHoldingPeriod]

theorem shortTerm_iff (start sold : Date) :
    classifyHoldingPeriod start sold = .shortTerm ↔ sold ≤ holdingAnniversary start := by
  change _ ↔ sold.days ≤ (holdingAnniversary start).days
  simp [classifyHoldingPeriod]

theorem anniversary_shortTerm (start : Date) :
    classifyHoldingPeriod start (holdingAnniversary start) = .shortTerm := by
  simp [classifyHoldingPeriod]

theorem afterAnniversary_longTerm (start : Date) :
    classifyHoldingPeriod start (holdingAnniversary start).next = .longTerm := by
  rw [longTerm_iff, Date.days_next]
  omega

theorem anniversary_day (start : Date) :
    (holdingAnniversary start).day = if start.month = 2 ∧ start.day = 29 then 28 else start.day := by
  rw [holdingAnniversary, Date.withYear_day]
  by_cases feb : start.month = 2 ∧ start.day = 29
  · have leapStart : leap start.year = true := by
      have bound := start.day_valid.2
      rw [feb.1, feb.2] at bound
      cases h : leap start.year <;> simp_all [daysIn]
    have nextNotLeap : leap (start.year + 1) = false := by
      have divisible : start.year % 4 = 0 := by
        simp only [leap, Bool.and_eq_true, beq_iff_eq] at leapStart
        exact leapStart.1
      have notDivisible : (start.year + 1) % 4 ≠ 0 := by omega
      simp [leap, notDivisible]
    simp [feb, nextNotLeap]
  · have notClamped : ¬ (start.month = 2 ∧ start.day = 29 ∧ leap (start.year + 1) = false) :=
      fun ⟨month, day, _⟩ => feb ⟨month, day⟩
    rw [ite_eq_right notClamped, ite_eq_right feb]

/-- The simulator's fast path in years other than the anniversary year. -/
theorem yearGap_longTerm (start sold : Date) (later : start.year + 1 < sold.year) :
    classifyHoldingPeriod start sold = .longTerm :=
  (longTerm_iff start sold).2 ((Date.days_lt_iff _ _).2 (Or.inl later))

theorem sameOrEarlierYear_shortTerm (start sold : Date) (earlier : sold.year ≤ start.year) :
    classifyHoldingPeriod start sold = .shortTerm := by
  apply (shortTerm_iff _ _).2
  change sold.days ≤ (holdingAnniversary start).days
  have dateEarlier : sold.days < (holdingAnniversary start).days :=
    (Date.days_lt_iff _ _).2 (Or.inl (show sold.year < start.year + 1 by omega))
  omega

theorem laterSale_longTerm {start sold later : Date} (after : sold ≤ later)
    (long : classifyHoldingPeriod start sold = .longTerm) :
    classifyHoldingPeriod start later = .longTerm :=
  (longTerm_iff _ _).2 (lt_of_lt_of_le ((longTerm_iff _ _).1 long) after)

theorem anniversary_mono {a b : Date} (earlier : a ≤ b) :
    holdingAnniversary a ≤ holdingAnniversary b := by
  change (holdingAnniversary a).days ≤ (holdingAnniversary b).days
  apply le_of_not_gt
  intro later
  apply Nat.not_lt_of_ge earlier
  apply (Date.days_lt_iff _ _).2
  have fields := (Date.days_lt_iff _ _).1 later
  change b.year + 1 < a.year + 1 ∨ (b.year + 1 = a.year + 1 ∧
    (b.month < a.month ∨ (b.month = a.month ∧
      min b.day (daysIn (b.year + 1) b.month) < min a.day (daysIn (a.year + 1) a.month)))) at fields
  rcases fields with year | ⟨year, month | ⟨month, day⟩⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, Or.inl month⟩
  · have sameYear : b.year = a.year := by omega
    have earlierDay : b.day < a.day := by
      rw [sameYear, month] at day
      exact lt_of_not_ge (fun ge => (Nat.not_lt_of_ge (min_le_min_right _ ge)) day)
    exact Or.inr ⟨sameYear, Or.inr ⟨month, earlierDay⟩⟩

/-- The day before the corresponding date in the previous year. Available
when both the previous year and the additional day exist in the calendar. -/
def inheritedHoldingStart (death : Date) : Option Date :=
  let prior := death.withYear (death.year - 1)
  if 0 < death.year ∧ 0 < prior.days then some prior.previous else none

/-- The inherited coordinate is long-term on the day of death and on every
later day. The prior year's clamped date may itself be February 28. -/
theorem inheritedHoldingStart_longTerm {death start sold : Date}
    (inherited : inheritedHoldingStart death = some start) (after : death ≤ sold) :
    classifyHoldingPeriod start sold = .longTerm := by
  apply laterSale_longTerm after
  apply (longTerm_iff _ _).2
  dsimp only [inheritedHoldingStart] at inherited
  split at inherited
  · rename_i available
    have startEq := Option.some.inj inherited
    let prior := death.withYear (death.year - 1)
    have earlier : start.days < prior.days := by
      rw [← startEq, Date.days_previous]
      change prior.days - 1 < prior.days
      have : 0 < prior.days := available.2
      omega
    have dayLe : prior.day ≤ death.day := min_le_left _ _
    have priorYear : prior.year + 1 = death.year := by
      change death.year - 1 + 1 = death.year
      have := available.1
      omega
    have priorMonth : prior.month = death.month := rfl
    apply (Date.days_lt_iff _ _).2
    rcases (Date.days_lt_iff _ _).1 earlier with year | ⟨year, month | ⟨month, day⟩⟩
    · exact Or.inl (show start.year + 1 < death.year by omega)
    · exact Or.inr ⟨show start.year + 1 = death.year by omega, Or.inl (priorMonth ▸ month)⟩
    · exact Or.inr ⟨show start.year + 1 = death.year by omega,
        Or.inr ⟨priorMonth ▸ month, lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le day dayLe)⟩⟩
  · simp at inherited

/-- Tack an admitted wash-sale replacement's original holding duration onto
its purchase date. The result is absent if the original holding period ends
before it starts or the adjusted coordinate predates the epoch. -/
def replacementHoldingStart (oldStart sold acquired : Date) : Option Date :=
  let duration := sold.days - oldStart.days
  if oldStart ≤ sold ∧ duration ≤ acquired.days then
    some (acquired.subDays duration)
  else none

/-- The coordinate subtracts the old duration, which is equivalent to
shifting the old start by the signed gap from sale to replacement purchase. -/
theorem replacementHoldingStart_iff (oldStart sold acquired start : Date) :
    replacementHoldingStart oldStart sold acquired = some start ↔
      oldStart ≤ sold ∧ start.days + sold.days = oldStart.days + acquired.days := by
  let duration := sold.days - oldStart.days
  change (if oldStart ≤ sold ∧ duration ≤ acquired.days then some (acquired.subDays duration) else none) = some start ↔ _
  change _ ↔ oldStart.days ≤ sold.days ∧ _
  by_cases fits : oldStart ≤ sold ∧ duration ≤ acquired.days
  · rw [ite_eq_left fits, Option.some.injEq]
    have available := fits.2
    have ordered : oldStart.days ≤ sold.days := fits.1
    unfold duration at available ⊢
    constructor
    · intro same
      have date := Date.days_subDays acquired (sold.days - oldStart.days)
      rw [same] at date
      exact ⟨ordered, by omega⟩
    · intro ⟨_, days⟩
      apply Date.days_injective
      rw [Date.days_subDays]
      omega
  · rw [ite_eq_right fits]
    simp only [reduceCtorEq, false_iff]
    intro ⟨ordered, days⟩
    apply fits
    exact ⟨ordered, by unfold duration; omega⟩

/-- For a subsequent sale the coordinate counts the replacement's own days
and the original holding period. A post-sale gap contributes zero days. -/
theorem replacementHoldingStart_tacks {oldStart sold acquired start on : Date}
    (tacked : replacementHoldingStart oldStart sold acquired = some start) (after : acquired ≤ on) :
    on.days - start.days = heldDays oldStart sold acquired on := by
  obtain ⟨ordered, days⟩ := (replacementHoldingStart_iff _ _ _ _).1 tacked
  change oldStart.days ≤ sold.days at ordered
  change acquired.days ≤ on.days at after
  unfold heldDays
  omega

/-- The lot's actual purchase and the possibly adjusted US holding start. -/
structure HoldingPeriod where
  acquired : Date
  start : Date
  start_le_acquired : start ≤ acquired
deriving DecidableEq, Repr

namespace HoldingPeriod

def purchased (acquired : Date) : HoldingPeriod := ⟨acquired, acquired, Nat.le_refl _⟩

/-- Apply an eligible §1014 step-up to an entire lot. Keeping the earlier
coordinate preserves an already longer period and leaves the purchase date
available to the rules that use it. -/
def inherit (p : HoldingPeriod) (death : Date) : Option HoldingPeriod :=
  (inheritedHoldingStart death).map fun start =>
    if earlier : start ≤ p.start then
      { p with start, start_le_acquired := Nat.le_trans earlier p.start_le_acquired }
    else p

theorem inherit_acquired {p next : HoldingPeriod} {death : Date} (somePeriod : p.inherit death = some next) :
    next.acquired = p.acquired := by
  unfold inherit at somePeriod
  cases h : inheritedHoldingStart death with
  | none => simp [h] at somePeriod
  | some start =>
    simp only [h, Option.map_some, Option.some.injEq] at somePeriod
    split at somePeriod <;> simp [← somePeriod]

theorem inherit_longTerm {p next : HoldingPeriod} {death sold : Date} (somePeriod : p.inherit death = some next)
    (after : death ≤ sold) : classifyHoldingPeriod next.start sold = .longTerm := by
  unfold inherit at somePeriod
  cases h : inheritedHoldingStart death with
  | none => simp [h] at somePeriod
  | some start =>
    have long := (longTerm_iff _ _).1 (inheritedHoldingStart_longTerm h after)
    simp only [h, Option.map_some, Option.some.injEq] at somePeriod
    split at somePeriod
    · rw [← somePeriod]
      exact (longTerm_iff _ _).2 long
    · rename_i later
      rw [← somePeriod]
      have earlier : p.start ≤ start := Nat.le_of_lt (Nat.lt_of_not_ge later)
      exact (longTerm_iff _ _).2 (lt_of_le_of_lt (anniversary_mono earlier) long)

/-- The replacement period for matched shares only, using the sold lot's
adjusted start so a chain retains previously tacked duration. -/
def replacement (previous : HoldingPeriod) (sold acquired : Date) : Option HoldingPeriod :=
  (replacementHoldingStart previous.start sold acquired).attach.map fun ⟨start, valid⟩ =>
    ⟨acquired, start, by
      obtain ⟨ordered, days⟩ := (replacementHoldingStart_iff _ _ _ _).1 valid
      change previous.start.days ≤ sold.days at ordered
      change start.days ≤ acquired.days
      omega⟩

theorem replacement_dates (previous : HoldingPeriod) (sold acquired : Date) :
    ((previous.replacement sold acquired).map (·.acquired) = (replacementHoldingStart previous.start sold acquired).map
      (fun _ => acquired)) ∧
    ((previous.replacement sold acquired).map (·.start) = replacementHoldingStart previous.start sold acquired) := by
  simp only [replacement, Option.map_map]
  exact ⟨Option.attach_map_val _ (fun _ => acquired), Option.attach_map_subtype_val _⟩

end HoldingPeriod

/-- A signed realization together with its lot's US holding period. -/
structure CapitalRealization (Account : Type) where
  realized : Realized Account
  holding : HoldingPeriod
  acquired_le_sold : holding.acquired ≤ realized.date
deriving DecidableEq, Repr

namespace CapitalRealization

variable {Account : Type}

def character (sale : CapitalRealization Account) : GainCharacter :=
  classifyHoldingPeriod sale.holding.start sale.realized.date

/-- Signed gains and losses of one character, before capital loss netting. -/
def net (kind : GainCharacter) (sales : List (CapitalRealization Account)) : ℤ :=
  (sales.map fun sale => if sale.character = kind then sale.realized.gain else 0).sum

theorem net_sum (sales : List (CapitalRealization Account)) :
    net .shortTerm sales + net .longTerm sales = (sales.map (·.realized.gain)).sum := by
  induction sales with
  | nil => rfl
  | cons sale sales ih =>
    simp only [net, List.map_cons, List.sum_cons] at ih ⊢
    cases sale.character <;> simp <;> omega

/-- The dated record for one part of Schedule D. Keeping the original
account and date lets the same shelter and tax-year rules apply to both. -/
def record (kind : GainCharacter) (sales : List (CapitalRealization Account)) : List (Realized Account) :=
  (sales.filter (fun sale => sale.character == kind)).map (·.realized)

/-- Splitting a member's record before the annual return loses no taxable
gain and introduces none. The engine takes the short-term net as a signed
amount and reads the long-term record directly. -/
theorem taxed_record {year : TaxYear} {Person Wrapper Status Rates : Type}
    (us : TaxTreatment year Person Wrapper Status Rates) (wrapper : Account → Wrapper)
    (sales : List (CapitalRealization Account)) :
    us.taxed wrapper (record .shortTerm sales) + us.taxed wrapper (record .longTerm sales) =
      us.taxed wrapper (sales.map (·.realized)) := by
  induction sales with
  | nil => simp [record, TaxTreatment.taxed]
  | cons sale sales ih =>
    cases h : sale.character <;>
      simp [record, h, TaxTreatment.taxed] at ih ⊢ <;> omega

end CapitalRealization

/-! ## Official examples and calendar boundaries -/

/-- Publication 550 (2025), "Holding Period". -/
example : classifyHoldingPeriod (Date.mk 2024 1 31) (Date.mk 2025 1 29) = .shortTerm ∧
    classifyHoldingPeriod (Date.mk 2024 1 31) (Date.mk 2025 2 6) = .longTerm := by decide

example : holdingAnniversary (Date.mk 2096 2 29) = Date.mk 2097 2 28 ∧
    classifyHoldingPeriod (Date.mk 2099 3 1) (Date.mk 2100 3 1) = .shortTerm ∧
    classifyHoldingPeriod (Date.mk 2099 3 1) (Date.mk 2100 3 2) = .longTerm := by decide

/-- Treas. Reg. §1.1091-1(h), Example 3. The first replacement bought on
February 15 inherits the 504 days held through the February 1 sale. -/
example : heldDays (Date.mk 1954 9 15) (Date.mk 1956 2 1) (Date.mk 1956 2 15) (Date.mk 1956 2 15) = 504 ∧
    replacementHoldingStart (Date.mk 1954 9 15) (Date.mk 1956 2 1) (Date.mk 1956 2 15) =
      some (Date.mk 1954 9 29) := by
  exact ⟨by decide, (replacementHoldingStart_iff _ _ _ _).2 (by decide)⟩

end Merrillfront.Law.US

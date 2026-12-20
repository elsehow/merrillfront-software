module

public import Merrillfront.Simulator.Register.HoldingPeriod
public import Merrillfront.Law.US

/-!
# A partial US wash-sale replacement

IRC §§1091(d), 1223(3) and Treas. Reg. §1.1091-1(d), (h), Example 3 apply
the basis adjustment and holding period to the shares that replace the
loss. This opt-in settlement handles one admitted, non-denied match on
US books for one taxpayer, where a fresh lot's purchase is recorded and
only part of it replaces the loss. It splits that quantity through
`Books.split` and defers the matched loss into the new lot key. The
unmatched purchase stays eligible at its old slot. The register keeps
the matched split as fully used, and the caller can pass either slot's
holding evidence to `makeWithHolding` on a later sale.
[26 USC §1091](https://www.govinfo.gov/link/uscode/26/1091?link-type=html).
[26 USC §1223](https://www.govinfo.gov/link/uscode/26/1223?link-type=html).
[26 CFR §1.1091-1](https://www.ecfr.gov/current/title-26/section-1.1091-1).

The adjusted start of the sold shares comes from their supplied holding
evidence. The fresh replacement's unmatched shares retain their own
purchase holding date. Callers invoke this settlement explicitly. The
monthly step calls the existing settlement. Production's
`replacement_parts_with_custody` also handles several share intervals,
including multiple matches within the same acquisition.
-/

@[expose] public section

namespace Merrillfront.Books

open Law Law.US

variable {Account Security Wrapper : Type} [DecidableEq Account] [DecidableEq Security] [Fintype Account]

/-- Slots and US holding evidence for the two portions of the replacement. -/
structure SplitHolding (Account : Type) where
  account : Account
  remainingSlot : ℕ
  remainingPeriod : HoldingPeriod
  matchedSlot : ℕ
  matchedPeriod : HoldingPeriod

/-- Apply a single partial deferral to the lot it names. The split creates a
new lot key for the matched shares. -/
def applyPartialMatch (b : Books Unit Unit Account Security Wrapper)
    (a : Acquisition Unit Account Security) (m : Match (Holder Unit Account Security))
    (date : Date) (sold : HoldingPeriod) :
    Option (Books Unit Unit Account Security Wrapper × List (Op Unit Unit Account Security) × SplitHolding Account) :=
  ((b.holdings.lots a.account)[a.slot]?.join).bind fun held =>
    if m.denied = false ∧ a.used = 0 ∧ b.pools () (b.holdings.wrapper a.account) = false ∧
        m.account = ((), a.account, a.security) ∧ m.slot = a.slot ∧ held.acquired = a.acquired ∧
        held.security = a.security ∧ held.shares = a.shares ∧ 0 < m.shares ∧ m.shares < a.shares ∧
        sold.acquired ≤ date then
      let newSlot := (b.holdings.lots a.account).length
      (sold.replacement date a.acquired).bind fun period =>
        (b.split a.account a.slot m.shares).bind fun split =>
          (split.defer () () () (.lot a.account newSlot) m.amount).map fun (after, _) =>
            (after, [.split a.account a.slot m.shares, .defer () () () (.lot a.account newSlot) m.amount],
              ⟨a.account, a.slot, .purchased a.acquired, newSlot, period⟩)
    else none

/-- Retire only the matched shares of the original acquisition and register
their new slot at full used capacity. -/
def splitAcquisitions (a : Acquisition Unit Account Security) (m : Match (Holder Unit Account Security))
    (newSlot : ℕ) (acquisitions : List (Acquisition Unit Account Security)) : List (Acquisition Unit Account Security) :=
  acquisitions.set m.bought { a with shares := a.shares - m.shares, used := 0, used_le := Nat.zero_le _ } ++
    [{ a with slot := newSlot, shares := m.shares, used := m.shares, used_le := Nat.le_refl _ }]

theorem splitAcquisitions_last_used (b : Books Unit Unit Account Security Wrapper)
    (a : Acquisition Unit Account Security) (m : Match (Holder Unit Account Security))
    (newSlot : ℕ) (acquisitions : List (Acquisition Unit Account Security)) :
    ((splitAcquisitions a m newSlot acquisitions).getLast?.map (fun part => (b.candidate part).free)) = some 0 := by
  have fits := Nat.min_le_right (b.heldOf a.account newSlot a.security ()) m.shares
  simp [splitAcquisitions, candidate, Nat.sub_eq_zero_of_le fits]

/-- For one actual eligible partial match, split and defer the loss, keep
the matcher's updated loss, update the acquisition locations, and realize
the disallowance back on the sale's date. -/
def settlePartial (b : Books Unit Unit Account Security Wrapper)
    (r : Register Unit Unit Account Security Wrapper) (told : Unit → Matching (Holder Unit Account Security) Security)
    (now : Date) (soldHolding : ℕ → Option HoldingPeriod) :
    Option (Books Unit Unit Account Security Wrapper × Register Unit Unit Account Security Wrapper ×
      List (Op Unit Unit Account Security) × SplitHolding Account) :=
  let res := b.matched r told () now
  match res.1 with
  | [m] =>
    ((r.losses ())[m.sale]?).bind fun loss =>
      ((r.acquisitions ())[m.bought]?).bind fun a =>
        (soldHolding m.sale).bind fun sold =>
          (b.applyPartialMatch a m loss.date sold).map fun (after, ops, parts) =>
            (after, ⟨fun _ => splitAcquisitions a m parts.matchedSlot (r.acquisitions ()),
              fun _ => res.2.1, fun _ _ => r.realized () () ++ realizedBack (r.losses ()) [m] ()⟩, ops, parts)
  | _ => none

private theorem partial_defer_effect (b after : Books Unit Unit Account Security Wrapper)
    (key : Key Account Security) (amount : ℕ) (changes : Unit → Unit → Change)
    (deferred : b.defer () () () key amount = some (after, changes)) :
    after.holdings = b.holdings ∧ (changes () ()).gain = amount ∧
      (∀ k ≠ key, (after.records () ()).get k = (b.records () ()).get k) ∧
      ∃ old, (b.records () ()).get key = some old ∧
        (after.records () ()).get key = some { old with basis := old.basis + amount } := by
  unfold defer at deferred
  split at deferred
  · cases deferred
  · rename_i record accepted
    unfold Record.defer at accepted
    cases found : (b.records () ()).get key with
    | none => simp [found] at accepted
    | some lot =>
      simp only [found, Option.map_some, Option.some.injEq] at accepted
      subst record
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj deferred)
      refine ⟨rfl, by simp [only], ?_, lot, rfl, ?_⟩
      · intro k other
        simp [withRecord, Record.get_set, other]
      · simp [withRecord, Record.get_set]

/-- A successful physical split has the matched share count in the new slot
and keeps its actual purchase date. -/
theorem split_matchedBlock (b after : Books Unit Unit Account Security Wrapper)
    (account : Account) (slot shares : ℕ) (held : Block Unit Security)
    (found : (b.holdings.lots account)[slot]? = some (some held))
    (moved : b.split account slot shares = some after) :
    ∃ matched, (after.holdings.lots account)[(b.holdings.lots account).length]? = some (some matched) ∧
      matched.shares = shares ∧ matched.acquired = held.acquired := by
  unfold Books.split at moved
  split at moved
  · cases moved
  · rename_i closing taken separated
    obtain ⟨raw, took, rfl⟩ := Holdings.split_accepted _ _ _ _ _ _ separated
    obtain ⟨original, pos, foundOriginal, _, rfl, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    rw [found] at foundOriginal
    cases foundOriginal
    obtain rfl := Option.some.inj moved
    refine ⟨held.taken shares pos, ?_, held.shares_taken shares pos, rfl⟩
    simp only [Holdings.addBlock, Function.update_self]
    rw [List.getElem?_append_right (by simp)]
    simp

/-- The successful operation really splits the block, and adds the loss
only to the split-off key. The unmatched period stays at the purchase and
the adjusted period belongs to the new slot. -/
theorem applyPartialMatch_spec (b after : Books Unit Unit Account Security Wrapper)
    (a : Acquisition Unit Account Security) (m : Match (Holder Unit Account Security)) (date : Date) (sold : HoldingPeriod)
    (ops : List (Op Unit Unit Account Security)) (parts : SplitHolding Account)
    (applied : b.applyPartialMatch a m date sold = some (after, ops, parts)) :
    ∃ (split : Books Unit Unit Account Security Wrapper) (changes : Unit → Unit → Change)
      (matchedLot : Lot),
      b.split a.account a.slot m.shares = some split ∧
      b.run ops = some (after, changes) ∧ (changes () ()).gain = m.amount ∧
      after.holdings = split.holdings ∧ parts.account = a.account ∧
      parts.remainingSlot = a.slot ∧ parts.remainingPeriod = .purchased a.acquired ∧
      parts.matchedSlot = (b.holdings.lots a.account).length ∧
      sold.replacement date a.acquired = some parts.matchedPeriod ∧
      (after.records () ()).get (.lot a.account a.slot) = (split.records () ()).get (.lot a.account a.slot) ∧
      (split.records () ()).get (.lot a.account parts.matchedSlot) = some matchedLot ∧
      (after.records () ()).get (.lot a.account parts.matchedSlot) =
        some { matchedLot with basis := matchedLot.basis + m.amount } ∧
      ∃ block, (after.holdings.lots parts.account)[parts.matchedSlot]? = some (some block) ∧
        block.shares = m.shares ∧ block.acquired = a.acquired := by
  simp only [applyPartialMatch, Option.bind_eq_some_iff] at applied
  obtain ⟨held, found, applied⟩ := applied
  split at applied
  · rename_i valid
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at applied
    obtain ⟨period, tacked, split, moved, result, changes, deferred, sameAfter, rfl, rfl⟩ := applied
    subst result
    obtain ⟨holdings, gain, untouched, lot, before, adjusted⟩ :=
      partial_defer_effect split after _ _ changes deferred
    have slotFound := Option.join_eq_some_iff.mp found
    have slotLt := (List.getElem?_eq_some_iff.mp slotFound).1
    obtain ⟨block, foundBlock, shares, acq⟩ := split_matchedBlock b split a.account a.slot m.shares held slotFound moved
    obtain ⟨_, _, _, _, _, originalDate, _⟩ := valid
    refine ⟨split, 0 + (changes + 0), lot, moved, ?_, by simpa using gain, holdings, rfl, rfl, rfl, rfl,
      tacked, untouched _ (by simp; omega), before, adjusted, block, ?_, shares, acq.trans originalDate⟩
    simp [run, step, moved, deferred]
    rw [holdings]
    exact foundBlock
  · cases applied

/-- A successful settlement uses the matcher's selected loss and purchase,
updates the acquisition slots and loss usage, and posts the reversal. -/
theorem settlePartial_spec (b after : Books Unit Unit Account Security Wrapper)
    (r next : Register Unit Unit Account Security Wrapper)
    (told : Unit → Matching (Holder Unit Account Security) Security) (now : Date)
    (soldHolding : ℕ → Option HoldingPeriod) (ops : List (Op Unit Unit Account Security)) (parts : SplitHolding Account)
    (settled : b.settlePartial r told now soldHolding = some (after, next, ops, parts)) :
    ∃ m a loss sold,
      (b.matched r told () now).1 = [m] ∧ (r.losses ())[m.sale]? = some loss ∧
      (r.acquisitions ())[m.bought]? = some a ∧ soldHolding m.sale = some sold ∧
      b.applyPartialMatch a m loss.date sold = some (after, ops, parts) ∧
      next.acquisitions () = splitAcquisitions a m parts.matchedSlot (r.acquisitions ()) ∧
      next.losses () = (b.matched r told () now).2.1 ∧
      next.realized () () = r.realized () () ++ realizedBack (r.losses ()) [m] () := by
  dsimp only [settlePartial] at settled
  split at settled
  · rename_i m chosen
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at settled
    obtain ⟨loss, found, a, bought, sold, evidence, result, history, h, applied, same, rfl, rfl, rfl⟩ := settled
    subst result
    exact ⟨m, a, loss, sold, chosen, found, bought, evidence, applied, rfl, rfl, rfl⟩
  · cases settled

/-- The successful partial settlement runs the split and deferral on the
books, and posts their only gain as a reversal of the selected loss on its
original sale date. -/
theorem settlePartial_recorded (b after : Books Unit Unit Account Security Wrapper)
    (r next : Register Unit Unit Account Security Wrapper)
    (told : Unit → Matching (Holder Unit Account Security) Security) (now : Date)
    (soldHolding : ℕ → Option HoldingPeriod) (ops : List (Op Unit Unit Account Security)) (parts : SplitHolding Account)
    (settled : b.settlePartial r told now soldHolding = some (after, next, ops, parts)) :
    Recorded b after r next ops := by
  obtain ⟨m, a, loss, sold, _, found, _, _, applied, _, _, saved⟩ :=
    settlePartial_spec b after r next told now soldHolding ops parts settled
  obtain ⟨_, changes, _, _, ran, gain, _⟩ := applyPartialMatch_spec b after a m loss.date sold ops parts applied
  refine ⟨changes, ran, fun j member => ?_⟩
  cases j
  cases member
  exact ⟨realizedBack (r.losses ()) [m] (), saved, by simp [realizedBack, found, gain]⟩

/-! ## Invented US wash sale -/

namespace PartialReplacementExamples

/-- The books hold one taxable account. A loss sale of three shares is
followed by a purchase of ten substantially identical shares. -/
def settle : Option (Books Unit Unit Unit Unit Law.Wrapper × Register Unit Unit Unit Unit Law.Wrapper ×
    List (Op Unit Unit Unit Unit) × SplitHolding Unit) :=
  let b : Books Unit Unit Unit Unit Law.Wrapper :=
    .opening (fun _ => .ordinary) (fun _ => .inCommon (.sole ())) (fun _ => 200_00) (fun _ => US.pools)
  let bought := Date.mk 2026 1 1
  let sold := Date.mk 2026 2 1
  let replaced := Date.mk 2026 2 20
  (b.make .empty (fun _ => US.y2026) bought (.acquire () () 3 30_00 fun _ => 30_00)).bind fun (b, r, _) =>
  (b.make r (fun _ => US.y2026) sold (.sell () 0 3 15_00 (fun _ => 15_00))).bind fun (b, r, _) =>
  (b.make r (fun _ => US.y2026) replaced (.acquire () () 10 100_00 fun _ => 100_00)).bind fun (b, r, _) =>
    b.settlePartial r (fun _ => Matching.ofSpouses (fun _ _ => true) (fun _ => none)) replaced
      (fun sale => if sale = 0 then some (.purchased bought) else none)

/-- The seven unmatched shares keep $70.00 of basis and their February 20
start. The three matched shares carry $30.00 of original basis plus the
$15.00 loss, and retain the sold shares' duration. -/
example : (settle.map fun (b, _, _, parts) =>
    ((b.records () ()).get (.lot () parts.remainingSlot), (b.records () ()).get (.lot () parts.matchedSlot),
      parts.remainingPeriod.start, parts.matchedPeriod.start)) =
    some (some ⟨7, 70_00, by decide⟩, some ⟨3, 45_00, by decide⟩, Date.mk 2026 2 20, Date.mk 2026 1 20) := by
  decide

/-- The reversal is on the loss date. Only the seven remaining shares have
free replacement capacity. -/
example : (settle.map fun (b, r, _, _) =>
    (r.realized () (), (r.acquisitions ()).map (fun a => (b.candidate a).free))) =
    some ([⟨Date.mk 2026 2 1, (), -15_00⟩, ⟨Date.mk 2026 2 1, (), 15_00⟩], [0, 7, 0]) := by
  decide

/-- A later dated sale reads the holding evidence of the slot it sells. On
January 21, 2027 the matched shares are long-term and the remaining shares
are still short-term. -/
example : (settle.bind fun (b, r, _, parts) =>
    let sold := Date.mk 2027 1 21
    let law : Laws Unit Unit Law.Wrapper Status (fun _ => Rates) 2027 := fun _ => US.y2026.assume 2027 "invented year"
    (b.makeWithHolding r law sold (.sell () parts.remainingSlot 7 140_00 (fun _ => 140_00)) () ()
      (some parts.remainingPeriod)).bind fun ((b, r, _), ordinary) =>
      (b.makeWithHolding r law sold (.sell () parts.matchedSlot 3 60_00 (fun _ => 60_00)) () ()
        (some parts.matchedPeriod)).map fun (_, matched) =>
        (ordinary.map (·.character), matched.map (·.character))) = some ([.shortTerm], [.longTerm]) := by
  decide

end PartialReplacementExamples

end Merrillfront.Books

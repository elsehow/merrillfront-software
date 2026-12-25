module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The program

Four characters, each with one thing to say.

- A **household** is everything that has happened to it. What it owns follows from that.
- The **world** says what happens to it next.
- The **law** says what is due.
- Its **policy** says what it does.

The world, the law and the policy each look at the household, and at nothing else. -/

@[expose] public section

namespace Domain

/-! ## The household -/

/-- An account, by its number. -/
abbrev Account := ℕ

/-- A dollar, counted in cents, or anything else that has a price. A Canadian dollar is one of the others. -/
inductive Asset | dollar | other (id : ℕ) deriving DecidableEq

/-- What one of each asset costs, and what it fetches, which is no more. -/
structure Market where
  buy : Asset → ℚ
  sell : Asset → ℚ
  fair : ∀ x, sell x ≤ buy x

/-- So much of an asset comes into an account, or below zero, leaves it. -/
structure Change where
  account : Account
  asset : Asset
  amount : ℤ

/-- Something that happened: when, at what prices, what it was, and what changed hands.

A `Word` says what it was: a month's pay, a purchase, a death, the tax of a year. The law and the policy bring their own
words. The program asks only whether two are the same. -/
structure Event (Word : Type) where
  month : ℕ
  market : Market
  word : Word
  changes : List Change

/-- **A household**, this month. -/
structure Household (Word : Type) where
  history : List (Event Word)
  month : ℕ
  market : Market

variable {Word : Type} [DecidableEq Word]
set_option linter.unusedSectionVars false

namespace Household

/-- **What a household owns** is the sum of what has come and gone. -/
def owns (h : Household Word) (a : Account) (x : Asset) : ℤ :=
  ((h.history.flatMap (·.changes)).map fun c => if c.account = a ∧ c.asset = x then c.amount else 0).sum

/-- What it has paid under a word is the sum of what has gone under it. -/
def paid (h : Household Word) (word : Word) (x : Asset) : ℤ :=
  -(((h.history.filter (·.word = word)).flatMap (·.changes)).map fun c => if c.asset = x then c.amount else 0).sum

/-- Something happens now. -/
def add (h : Household Word) (word : Word) (changes : List Change) : Household Word :=
  { h with history := h.history ++ [⟨h.month, h.market, word, changes⟩] }

end Household

/-! ## The other three -/

/-- What a month brings: its prices, and what happens. -/
structure Month (Word : Type) where
  market : Market
  events : List (Word × List Change)

/-- So much, for something. -/
structure Bill (Word : Type) where
  word : Word
  asset : Asset
  amount : ℤ

/-- Give so much of one asset for so much of another, in the same account or a different one. -/
structure Trade (Word : Type) where
  word : Word
  payer : Account
  give : Asset
  given : ℕ
  into : Account
  take : Asset
  taken : ℕ

/-- What a household does: its trades; what it spends, first things first, and from which account; and anything else it
decides, such as to stop work. -/
structure Decision (Word : Type) where
  trades : List (Trade Word)
  payer : Account
  spends : List (Word × Asset × ℕ)
  notes : List Word

abbrev World (Word : Type) := Household Word → Month Word
/-- **What is due so far**, paid or not, one bill to a word. Below zero, it is due to the household. -/
abbrev Law (Word : Type) := Household Word → List (Bill Word)
abbrev Policy (Word : Type) := Household Word → Decision Word

/-! ## A month -/

namespace Household

/-- A trade happens if the household has what it gives, and takes no more than that is worth. -/
def trade (h : Household Word) (t : Trade Word) : Household Word :=
  if t.given ≤ h.owns t.payer t.give ∧ t.taken * h.market.buy t.take ≤ t.given * h.market.sell t.give then
    h.add t.word [⟨t.payer, t.give, -t.given⟩, ⟨t.into, t.take, t.taken⟩]
  else h

/-- A bill is paid as far as the money goes. -/
def pay (payer : Account) (h : Household Word) (bill : Bill Word) : Household Word :=
  h.add bill.word [⟨payer, bill.asset, -min bill.amount (max 0 (h.owns payer bill.asset))⟩]

/-- What is still owed is what is due, less what has been paid. -/
def owed (h : Household Word) (due : Bill Word) : Bill Word := { due with amount := due.amount - h.paid due.word due.asset }

/-- **The household acts.** It trades. Then it pays what it owes, and then what it chose to spend, in its order. -/
def act (law : Law Word) (h : Household Word) (d : Decision Word) : Household Word :=
  let traded := d.trades.foldl trade h
  let settled := (law traded).foldl (fun h due => h.pay d.payer (h.owed due)) traded
  let spent := d.spends.foldl (fun h s => h.pay d.payer ⟨s.1, s.2.1, s.2.2⟩) settled
  d.notes.foldl (·.add · []) spent

/-- **The next month arrives.** -/
def arrive (h : Household Word) (next : Month Word) : Household Word :=
  next.events.foldl (fun h e => h.add e.1 e.2) { h with month := h.month + 1, market := next.market }

end Household

/-- **To live a month**: the household acts, and the next month arrives. -/
def live (world : World Word) (law : Law Word) (policy : Policy Word) (h : Household Word) : Household Word :=
  let acted := h.act law (policy h)
  acted.arrive (world acted)

/-- **A life**: so many months lived, one after another. -/
def life (world : World Word) (law : Law Word) (policy : Policy Word) (start : Household Word) : ℕ → Household Word
  | 0 => start
  | months + 1 => live world law policy (life world law policy start months)

/-! # What is proved -/

namespace Household
variable (h : Household Word)

theorem owns_add (word changes a x) : (h.add word changes).owns a x =
    h.owns a x + (changes.map fun c => if c.account = a ∧ c.asset = x then c.amount else 0).sum := by simp [owns, add]

theorem owns_pay (payer) (b : Bill Word) (a x) : (h.pay payer b).owns a x =
    h.owns a x - if payer = a ∧ b.asset = x then min b.amount (max 0 (h.owns payer b.asset)) else 0 := by
  rw [pay, owns_add]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; split <;> omega

theorem paid_pay (payer) (b : Bill Word) (w x) : (h.pay payer b).paid w x =
    h.paid w x + if b.word = w ∧ b.asset = x then min b.amount (max 0 (h.owns payer b.asset)) else 0 := by
  unfold paid pay add
  by_cases e : b.word = w <;> by_cases f : b.asset = x <;> simp [List.filter_append, e, f]; ring

theorem foldl_keeps {β : Type} {P : Household Word → Prop} {f : Household Word → β → Household Word} (step : ∀ h b, P h → P (f h b)) :
    ∀ (l : List β) h, P h → P (l.foldl f h)
  | [], _, p => p
  | b :: l, h, p => foldl_keeps step l _ (step h b p)

theorem trade_now (t) : (h.trade t).month = h.month ∧ (h.trade t).market = h.market := by unfold trade; split <;> exact ⟨rfl, rfl⟩

/-- Whatever a trade, a payment and a note each keep, acting keeps. -/
theorem act_keeps {P : Household Word → Prop} (traded : ∀ h t, P h → P (h.trade t)) (paid : ∀ h payer b, P h → P (h.pay payer b))
    (noted : ∀ h w, P h → P (h.add w [])) (law : Law Word) (d) (p : P h) : P (h.act law d) :=
  foldl_keeps noted _ _ (foldl_keeps (fun h _ => paid h _ _) _ _ (foldl_keeps (fun h _ => paid h _ _) _ _ (foldl_keeps traded _ _ p)))

theorem month_act (law : Law Word) (d) : (h.act law d).month = h.month :=
  h.act_keeps (P := (·.month = h.month)) (fun k t p => (k.trade_now t).1.trans p) (fun _ _ _ p => p) (fun _ _ p => p) law d rfl

theorem month_arrive (next) : (h.arrive next).month = h.month + 1 := by
  unfold arrive
  exact foldl_keeps (P := (·.month = h.month + 1)) (f := fun (k : Household Word) (e : Word × List Change) => k.add e.1 e.2) (fun _ _ p => p) next.events { h with month := h.month + 1, market := next.market } rfl

end Household

theorem month_life (world : World Word) (law policy start) : ∀ t, (life world law policy start t).month = start.month + t
  | 0 => rfl
  | t + 1 => by simp only [life, live, Household.month_arrive, Household.month_act, month_life _ _ _ _ t]; omega

/-- **1. Nobody sees the future.** If two worlds are the same until a month, the household does the same until then. -/
theorem no_foresight (p q : World Word) (law policy start) (t : ℕ) (same : ∀ h, h.month < start.month + t → p h = q h) :
    life p law policy start t = life q law policy start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [life, live, ih fun h early => same h (by omega)]
    rw [same _ (by rw [Household.month_act, month_life]; omega)]

namespace Household
variable (h : Household Word)

/-- **2. It never spends what it does not have.** Borrowing will change this one. -/
theorem never_overdrawn (law : Law Word) (d) (had : ∀ a x, 0 ≤ h.owns a x) : ∀ a x, 0 ≤ (h.act law d).owns a x := by
  refine h.act_keeps (P := fun h => ∀ a x, 0 ≤ h.owns a x) (fun h t p a x => ?_) (fun h payer b p a x => ?_)
    (fun h w p a x => ?_) law d had <;> have := p a x
  · unfold trade; split
    · rw [owns_add]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      split <;> split <;> rename_i ok one two <;> (try obtain ⟨rfl, rfl⟩ := one) <;> omega
    · exact this
  · rw [owns_pay]; split
    · rename_i same; obtain ⟨rfl, rfl⟩ := same; omega
    · omega
  · rw [owns_add]; simpa using this

/-- **3. A tax is paid once, or stays owed.** Once the household has settled what is due, either nothing is owed under that word, or
the money has run out and the rest is still owed. -/
theorem paid_once (payer) (due : Bill Word) (had : 0 ≤ h.owns payer due.asset) :
    let after := h.pay payer (h.owed due)
    (after.owed due).amount = 0 ∨
      after.owns payer due.asset = 0 ∧ (after.owed due).amount = (h.owed due).amount - h.owns payer due.asset := by
  simp only [owed, paid_pay, owns_pay, and_self, ite_true]; omega

/-- What everything it owns would fetch. -/
def worth : ℚ := ((h.history.flatMap (·.changes)).map fun c => c.amount * h.market.sell c.asset).sum

/-- What some bills come to, in the same money. -/
def value (bills : List (Bill Word)) : ℚ := (bills.map fun b => b.amount * h.market.sell b.asset).sum

/-- What was paid of a bill: all of it, or less. -/
def _root_.Domain.Bill.Part (paid bill : Bill Word) : Prop :=
  paid.word = bill.word ∧ paid.asset = bill.asset ∧ (paid.amount = bill.amount ∨ 0 ≤ paid.amount ∧ paid.amount < bill.amount)

theorem worth_add (word changes) : (h.add word changes).worth =
    h.worth + (changes.map fun c => c.amount * h.market.sell c.asset).sum := by simp [worth, add]

theorem trades_worth (l : List (Trade Word)) : (l.foldl trade h).worth ≤ h.worth ∧ (l.foldl trade h).market = h.market := by
  refine foldl_keeps (P := fun k => k.worth ≤ h.worth ∧ k.market = h.market) (fun k t p => ⟨?_, (k.trade_now t).2.trans p.2⟩) l h ⟨le_rfl, rfl⟩
  refine le_trans ?_ p.1; unfold trade; split
  · rename_i ok
    have := mul_le_mul_of_nonneg_left (k.market.fair t.take) (Nat.cast_nonneg (α := ℚ) t.taken)
    rw [worth_add]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; linarith [ok.2]
  · exact le_rfl

theorem pay_worth (payer) (b : Bill Word) : ∃ p : Bill Word, p.Part b ∧ (h.pay payer b).worth = h.worth - p.amount * h.market.sell p.asset :=
  ⟨{ b with amount := min b.amount (max 0 (h.owns payer b.asset)) }, ⟨rfl, rfl, by simp only; omega⟩, by
    rw [pay, worth_add]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring⟩

theorem spend_worth (payer) (l : List (Bill Word)) : ∀ h : Household Word, ∃ paid, List.Forall₂ Bill.Part paid l ∧
    (l.foldl (pay payer) h).worth = h.worth - h.value paid := by
  induction l with
  | nil => exact fun h => ⟨[], .nil, by simp [value]⟩
  | cons b l ih =>
    intro h
    obtain ⟨p, part, one⟩ := h.pay_worth payer b
    obtain ⟨paid, parts, rest⟩ := ih (h.pay payer b)
    exact ⟨p :: paid, .cons part parts, by rw [List.foldl_cons, rest, one]; simp only [value, List.map_cons, List.sum_cons]; simp only [pay, add]; ring⟩

theorem settle_worth (payer) (l : List (Bill Word)) : ∀ h : Household Word, (l.map (·.word)).Nodup →
    ∃ paid, List.Forall₂ Bill.Part paid (l.map h.owed) ∧
      (l.foldl (fun h due => h.pay payer (h.owed due)) h).worth = h.worth - h.value paid ∧
      (l.foldl (fun h due => h.pay payer (h.owed due)) h).market = h.market := by
  induction l with
  | nil => exact fun h _ => ⟨[], .nil, by simp [value], rfl⟩
  | cons b l ih =>
    intro h once
    rw [List.map_cons, List.nodup_cons] at once
    obtain ⟨p, part, one⟩ := h.pay_worth payer (h.owed b)
    obtain ⟨paid, parts, rest, same⟩ := ih (h.pay payer (h.owed b)) once.2
    have others : l.map (h.pay payer (h.owed b)).owed = l.map h.owed := List.map_congr_left fun c mem => by
      have : b.word ≠ c.word := fun e => once.1 (e ▸ List.mem_map_of_mem mem)
      simp [owed, paid_pay, this]
    exact ⟨p :: paid, .cons part (others ▸ parts), by
      rw [List.foldl_cons, rest, one]; simp only [value, List.map_cons, List.sum_cons, pay, add]; ring, same⟩

/-- **4. Every dollar is accounted for.** Acting changes what a household is worth by what it pays of its taxes, what it pays of its
spending, and what its trades cost. Nothing else. -/
theorem accounted (law : Law Word) (d : Decision Word) (once : ((law (d.trades.foldl trade h)).map (·.word)).Nodup) :
    ∃ taxes spent cost, 0 ≤ cost ∧ (h.act law d).worth = h.worth - h.value taxes - h.value spent - cost ∧
      let traded := d.trades.foldl trade h
      List.Forall₂ Bill.Part taxes ((law traded).map traded.owed) ∧
      List.Forall₂ Bill.Part spent (d.spends.map fun s => ⟨s.1, s.2.1, s.2.2⟩) := by
  obtain ⟨less, m₁⟩ := h.trades_worth d.trades
  obtain ⟨taxes, t, w₂, m₂⟩ := settle_worth d.payer _ (d.trades.foldl trade h) once
  obtain ⟨spent, s, w₃⟩ := spend_worth d.payer (d.spends.map fun s => ⟨s.1, s.2.1, s.2.2⟩)
    ((law (d.trades.foldl trade h)).foldl (fun h due => h.pay d.payer (h.owed due)) (d.trades.foldl trade h))
  refine ⟨taxes, spent, h.worth - (d.trades.foldl trade h).worth, by linarith, ?_, t, s⟩
  have noted : ∀ k : Household Word, (d.notes.foldl (·.add · []) k).worth = k.worth := fun k =>
    foldl_keeps (P := fun j => j.worth = k.worth) (fun j w p => by rw [worth_add]; simpa using p) d.notes k rfl
  have v₂ : (d.trades.foldl trade h).value taxes = h.value taxes := by simp only [value, m₁]
  have v₃ : ((law (d.trades.foldl trade h)).foldl (fun h due => h.pay d.payer (h.owed due)) (d.trades.foldl trade h)).value spent = h.value spent := by
    simp only [value, m₂, m₁]
  rw [List.foldl_map] at w₃
  simp only [act]
  rw [noted, w₃, w₂, v₂, v₃]; ring

end Household
end Domain

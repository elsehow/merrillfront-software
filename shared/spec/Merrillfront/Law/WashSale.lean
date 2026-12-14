module

public import Merrillfront.Core.Time.Spec

/-!
# Matching a loss to the shares that replace it

The rules both countries share for a sale at a loss whose shares are replaced:
IRC §1091 with Treas. Reg. §1.1091-1 (a wash sale), and ITA s. 54
"superficial loss", s. 40(2)(g)(i) and s. 53(1)(f). What differs between the
countries is in each one's treatment (`Replacing`): the US's in
`Law/US/WashSale.lean`, Canada's in `Law/Canada/SuperficialLoss.lean`.

* `Replacing`: the days before and after a sale in which an acquisition
  replaces it, and whether the replacement must still be held when that period
  ends, so that the match is decided only then.
* `Loss`: a sale at a loss as the rules read it: its date, account, security,
  shares and loss, how many of its shares are matched so far, and the rules of
  the tax year it was sold in.
* `Candidate`: shares that could replace a loss: a lot, when and where it was
  acquired, what it is a lot of, and how many of its shares are free.
* `Match`: shares of one loss matched to shares of one acquisition, with the
  loss on them; it names the sale it came from.
* `matchLoss`, `matchAll`: the losses in the order of their sales, each
  matched to the acquisitions in the order they were made, each share at most
  once (Treas. Reg. §1.1091-1(b) to (e)).

Which securities are identical, and whose acquisitions count, are given as
data (`Matching`), each country its own: "substantially identical" (§1091(a))
and "identical" (s. 54(a)) are not worked out. Whose acquisitions are the
taxpayer's is said of taxpayers and their spouses, read from each person's
facts (s. 251.1; `Matching.ofSpouses`, `Household/Register.lean`).

What is proved, for every country's rules and all data:

1. **The period runs both ways** (`Replacing.replaces_iff`): shares replace a
   sale exactly when each date is within the period of the other, and, where
   the country needs the replacement held at the end, once the period has
   ended.
2. **A loss and an acquisition are each matched at most once, and a loss for
   no more than it lost** (`matchAll_spec`): each loss's matched shares grow
   by the shares matched to it and never pass the shares sold; the loss
   matched is the loss on those shares, rounded down to a cent with the
   rounding carried, so it never passes the loss; each acquisition gives no
   more shares than it has free.
3. **Each match is one the rules allow** (`matchAll_spec`): it names its sale
   and its acquisition, the acquisition may replace that sale, and the loss is
   denied exactly when the sale's country shelters the replacement's account.
4. **A loss is left unmatched only when nothing can replace it**
   (`matchAll_spec`): after matching, each loss is matched in full, or no
   acquisition that may replace it has a share free.

The fourth gives the others their meaning: matching nothing would keep the
first three.
-/

@[expose] public section

namespace Merrillfront

/-! ## A country's rule -/

/-- How a country matches a loss to the shares that replace it: the days
before and after a sale in which an acquisition replaces it, and whether the
replacement must still be held at the end of that period, so that a match is
decided only once it has ended. -/
structure Replacing where
  /-- The days before and after the sale. -/
  days : ℕ
  /-- Whether the replacement must still be held when the period ends. -/
  heldAtEnd : Bool
deriving DecidableEq, Repr

namespace Replacing

/-- The last day of the period around a sale on `sold`. -/
def periodEnd (r : Replacing) (sold : Date) : Date := sold.addDays r.days

/-- Whether shares acquired on `acquired` replace shares sold on `sold`, as
decided on `now`, before anything else is done that day: the acquisition is
within the period, and, where the country needs the replacement held at the
end of the period, the period has ended. -/
def replaces (r : Replacing) (sold acquired now : Date) : Bool :=
  decide (sold.within r.days acquired) && (!r.heldAtEnd || decide ((r.periodEnd sold).days < now.days))

/-- **The period runs both ways.** Shares acquired on `acquired` replace a
sale on `sold` exactly when the acquisition is within the period of the sale,
and the sale within the period of the acquisition, and, where the country
needs the replacement held at the end, the period has ended by `now`. So a
purchase is matched to a sale from either side of it, by the same test. -/
theorem replaces_iff (r : Replacing) (sold acquired now : Date) :
    r.replaces sold acquired now ↔
      sold.within r.days acquired ∧ acquired.within r.days sold ∧
        (r.heldAtEnd → (r.periodEnd sold).days < now.days) := by
  unfold replaces
  cases r.heldAtEnd <;> simp [Date.within_comm sold r.days acquired]

end Replacing

/-! ## Losses, candidates and matches -/

/-- A sale at a loss, as the rules read it. It carries the rules of the tax
year it was sold in (`replacing`, `shelters`), so it is decided under that
year's law however late its period ends. -/
structure Loss (Account Security Wrapper : Type) where
  /-- The sale's trade date. -/
  date : Date
  account : Account
  security : Security
  /-- The shares sold. -/
  shares : ℕ
  /-- The loss on them, in cents: the basis the sale reported less its
  proceeds. -/
  amount : ℕ
  /-- How many of the shares sold are matched so far; never more than were
  sold. -/
  matched : ℕ
  matched_le : matched ≤ shares
  /-- How the country of the sale's tax year matches it. -/
  replacing : Replacing
  /-- Which wrappers the country of the sale's tax year shelters. -/
  shelters : Wrapper → Bool

/-- Shares that could replace a loss: a lot, when and where it was acquired,
what it is a lot of, the wrapper of its account, and how many of its shares are
free: still held, and not yet matched to another loss. -/
structure Candidate (Account Security Wrapper : Type) where
  acquired : Date
  account : Account
  /-- Its slot in the account. -/
  slot : ℕ
  security : Security
  wrapper : Wrapper
  free : ℕ

/-- Shares of one loss matched to shares of one acquisition. It names the sale
it came from (`sale`, its place among the losses) and the acquisition
(`bought`, its place among the acquisitions, and its account and slot), the
shares matched, the loss on them (`amount`), and whether that loss is denied
outright rather than added to the replacement's basis. -/
structure Match (Account : Type) where
  sale : ℕ
  bought : ℕ
  account : Account
  slot : ℕ
  shares : ℕ
  amount : ℕ
  denied : Bool
deriving DecidableEq, Repr

namespace Match

variable {Account : Type}

/-- The shares of loss number `sale` that the matches take. -/
def sharesFor (ms : List (Match Account)) (sale : ℕ) : ℕ :=
  (ms.map fun m => if m.sale = sale then m.shares else 0).sum

/-- The loss of sale number `sale` that the matches take. -/
def amountFor (ms : List (Match Account)) (sale : ℕ) : ℕ :=
  (ms.map fun m => if m.sale = sale then m.amount else 0).sum

/-- The shares of acquisition number `bought` that the matches take. -/
def usedOf (ms : List (Match Account)) (bought : ℕ) : ℕ :=
  (ms.map fun m => if m.bought = bought then m.shares else 0).sum

/-- The loss the matches deny outright. -/
def deniedOf (ms : List (Match Account)) : ℕ :=
  (ms.map fun m => if m.denied then m.amount else 0).sum

/-- The loss the matches add to their replacements' basis. -/
def deferredOf (ms : List (Match Account)) : ℕ :=
  (ms.map fun m => if m.denied then 0 else m.amount).sum

@[simp] theorem sharesFor_nil (sale : ℕ) : sharesFor ([] : List (Match Account)) sale = 0 := rfl
@[simp] theorem amountFor_nil (sale : ℕ) : amountFor ([] : List (Match Account)) sale = 0 := rfl
@[simp] theorem usedOf_nil (bought : ℕ) : usedOf ([] : List (Match Account)) bought = 0 := rfl

@[simp] theorem sharesFor_append (ms ns : List (Match Account)) (sale : ℕ) :
    sharesFor (ms ++ ns) sale = sharesFor ms sale + sharesFor ns sale := by
  simp [sharesFor]

@[simp] theorem amountFor_append (ms ns : List (Match Account)) (sale : ℕ) :
    amountFor (ms ++ ns) sale = amountFor ms sale + amountFor ns sale := by
  simp [amountFor]

@[simp] theorem usedOf_append (ms ns : List (Match Account)) (bought : ℕ) :
    usedOf (ms ++ ns) bought = usedOf ms bought + usedOf ns bought := by
  simp [usedOf]

@[simp] theorem deniedOf_append (ms ns : List (Match Account)) :
    deniedOf (ms ++ ns) = deniedOf ms + deniedOf ns := by
  simp [deniedOf]

@[simp] theorem deferredOf_append (ms ns : List (Match Account)) :
    deferredOf (ms ++ ns) = deferredOf ms + deferredOf ns := by
  simp [deferredOf]

/-- Every matched loss is denied or deferred. -/
theorem amounts_eq (ms : List (Match Account)) : (ms.map (·.amount)).sum = deniedOf ms + deferredOf ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.map_cons, List.sum_cons, deniedOf, deferredOf] at *
    split <;> omega

/-- Matches none of which is of sale `sale` take none of its shares or loss. -/
theorem sharesFor_eq_zero (ms : List (Match Account)) (sale : ℕ) (none : ∀ m ∈ ms, m.sale ≠ sale) :
    sharesFor ms sale = 0 ∧ amountFor ms sale = 0 := by
  induction ms with
  | nil => simp
  | cons m rest ih =>
    have := ih fun m' mem => none m' (List.mem_cons_of_mem _ mem)
    simp_all [sharesFor, amountFor]

/-- Matches all of which are of sale `sale` take, of it, all their shares and
loss. -/
theorem sharesFor_of_all (ms : List (Match Account)) (sale : ℕ) (all : ∀ m ∈ ms, m.sale = sale) :
    sharesFor ms sale = (ms.map (·.shares)).sum ∧ amountFor ms sale = (ms.map (·.amount)).sum := by
  induction ms with
  | nil => simp
  | cons m rest ih =>
    have := ih fun m' mem => all m' (List.mem_cons_of_mem _ mem)
    simp_all [sharesFor, amountFor]

/-- Matches none of which is of acquisition `bought` take none of its shares. -/
theorem usedOf_eq_zero (ms : List (Match Account)) (bought : ℕ) (none : ∀ m ∈ ms, m.bought ≠ bought) :
    usedOf ms bought = 0 := by
  induction ms with
  | nil => simp
  | cons m rest ih =>
    have := ih fun m' mem => none m' (List.mem_cons_of_mem _ mem)
    simp_all [usedOf]

end Match

/-! ## Who acquires, and which securities are identical -/

/-- What the matching rules are told, not worked out, each country its own:
which securities it takes as identical to which (§1091(a), "substantially
identical"; s. 54(a), "identical"), and whose acquisitions are, for a loss in
one account, the taxpayer's or an affiliated person's (`acquiresFor`, from
`Matching.ofSpouses`). A security is always taken as identical to itself
(s. 54(a): "is, or is identical to"), so `identical` need only say which
others are. -/
structure Matching (Account Security : Type) where
  identical : Security → Security → Bool
  /-- `acquiresFor sold bought`: shares acquired in account `bought` count
  against a loss in account `sold`. -/
  acquiresFor : Account → Account → Bool

/-! ## The order of matching -/

namespace Loss

variable {Account Security Wrapper : Type}

/-- The loss with `n` more of its shares matched, never past the shares
sold. -/
def take (l : Loss Account Security Wrapper) (n : ℕ) : Loss Account Security Wrapper :=
  { l with matched := min (l.matched + n) l.shares, matched_le := Nat.min_le_right _ _ }

/-- The loss on the next `n` shares matched: the loss up to the end of them,
rounded down to a cent, less the loss up to their start, rounded down. So the
fraction of a cent one match loses is carried into the next, and all the
matches of a loss add up to its share of the loss, rounded down once. -/
def lossOn (l : Loss Account Security Wrapper) (n : ℕ) : ℕ :=
  l.amount * (l.matched + n) / l.shares - l.amount * l.matched / l.shares

@[simp] theorem take_date (l : Loss Account Security Wrapper) (n : ℕ) : (l.take n).date = l.date := rfl
@[simp] theorem take_shares (l : Loss Account Security Wrapper) (n : ℕ) : (l.take n).shares = l.shares := rfl
@[simp] theorem take_amount (l : Loss Account Security Wrapper) (n : ℕ) : (l.take n).amount = l.amount := rfl
@[simp] theorem take_shelters (l : Loss Account Security Wrapper) (n : ℕ) :
    (l.take n).shelters = l.shelters := rfl
@[simp] theorem take_matched (l : Loss Account Security Wrapper) (n : ℕ) :
    (l.take n).matched = min (l.matched + n) l.shares := rfl

theorem take_take (l : Loss Account Security Wrapper) (n k : ℕ) (fits : l.matched + n + k ≤ l.shares) :
    (l.take n).take k = l.take (n + k) := by
  simp only [take]
  congr 1
  simp only [Nat.min_eq_left (by omega : l.matched + n ≤ l.shares),
    Nat.min_eq_left (by omega : l.matched + (n + k) ≤ l.shares)]
  omega

theorem take_zero (l : Loss Account Security Wrapper) : l.take 0 = l := by
  simp only [take, Nat.add_zero, Nat.min_eq_left l.matched_le]

/-- The loss up to a point never falls as the point moves on. -/
theorem div_mono (amount shares : ℕ) {a b : ℕ} (le : a ≤ b) :
    amount * a / shares ≤ amount * b / shares :=
  Nat.div_le_div_right (Nat.mul_le_mul_left amount le)

/-- The losses on consecutive matches add up. -/
theorem lossOn_add (l : Loss Account Security Wrapper) (n k : ℕ) (fits : l.matched + n ≤ l.shares) :
    l.lossOn n + (l.take n).lossOn k
      = l.amount * (l.matched + n + k) / l.shares - l.amount * l.matched / l.shares := by
  simp only [lossOn, take_amount, take_shares, take_matched, Nat.min_eq_left fits]
  have := div_mono l.amount l.shares (Nat.le_add_right l.matched n)
  have := div_mono l.amount l.shares (Nat.le_add_right (l.matched + n) k)
  omega

/-- The loss up to the shares sold is the whole loss. -/
theorem div_le_amount (amount shares a : ℕ) (le : a ≤ shares) : amount * a / shares ≤ amount := by
  rcases Nat.eq_zero_or_pos shares with zero | pos
  · simp [zero]
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm shares]; exact Nat.mul_le_mul_left amount le)

section
variable [DecidableEq Security]

/-- Whether candidate `c` may replace this loss on
`now`: it is acquired within the loss's period, as its country decides
(§1091(a); s. 54(a), (b)), of the same or an identical security, by the
taxpayer or an affiliated person. Its free shares are counted separately.
The shares sold do not replace themselves: they are no longer held. The rest
of their own purchase may. -/
def replacedBy (l : Loss Account Security Wrapper) (told : Matching Account Security) (now : Date)
    (c : Candidate Account Security Wrapper) : Bool :=
  l.replacing.replaces l.date c.acquired now &&
    (decide (c.security = l.security) || told.identical l.security c.security) &&
    told.acquiresFor l.account c.account

@[simp] theorem replacedBy_free (l : Loss Account Security Wrapper) (told now)
    (c : Candidate Account Security Wrapper) (free : ℕ) :
    l.replacedBy told now { c with free := free } = l.replacedBy told now c := rfl

@[simp] theorem take_replacedBy (l : Loss Account Security Wrapper) (n : ℕ) (told now)
    (c : Candidate Account Security Wrapper) :
    (l.take n).replacedBy told now c = l.replacedBy told now c := rfl

end

end Loss

variable {Account Security Wrapper : Type} [DecidableEq Security]

/-- **Treas. Reg. §1.1091-1(c), (d), (e).** Match loss number `i` to the
candidates from acquisition number `j` on, in the order they were acquired,
earliest first: each candidate that may replace it gives as many of its free
shares as the loss still has unmatched. Gives the matches, the loss with its
new count of matched shares, and the candidates with what each has left free,
so a share that replaced this loss replaces no other. -/
def matchLoss (told : Matching Account Security) (now : Date) (i : ℕ) :
    Loss Account Security Wrapper → ℕ → List (Candidate Account Security Wrapper) →
      List (Match Account) × Loss Account Security Wrapper × List (Candidate Account Security Wrapper)
  | l, _, [] => ([], l, [])
  | l, j, c :: cs =>
    let n := if l.replacedBy told now c then min (l.shares - l.matched) c.free else 0
    let found : List (Match Account) :=
      if n = 0 then [] else [⟨i, j, c.account, c.slot, n, l.lossOn n, l.shelters c.wrapper⟩]
    let rest := matchLoss told now i (l.take n) (j + 1) cs
    (found ++ rest.1, rest.2.1, { c with free := c.free - n } :: rest.2.2)

/-- **Treas. Reg. §1.1091-1(b).** Match the losses in the order of their
sales, earliest first, from loss number `i` on, each to the candidates in the
order they were acquired, out of what earlier losses left free. Gives the
matches, the losses with their new counts of matched shares, and the
candidates with what each has left free. -/
def matchAll (told : Matching Account Security) (now : Date) :
    ℕ → List (Loss Account Security Wrapper) → List (Candidate Account Security Wrapper) →
      List (Match Account) × List (Loss Account Security Wrapper) × List (Candidate Account Security Wrapper)
  | _, [], cs => ([], [], cs)
  | i, l :: ls, cs =>
    let first := matchLoss told now i l 0 cs
    let rest := matchAll told now (i + 1) ls first.2.2
    (first.1 ++ rest.1, first.2.1 :: rest.2.1, rest.2.2)

/-! ## What matching one loss does -/

/-- What matching loss number `i` to the candidates from acquisition number
`j` on does. Its matches take `s` shares in all, which with those matched
before never pass the shares sold; the loss's count of matched shares grows by
exactly `s`; the matches' losses add up to the loss on those `s` shares. Each
candidate gives up exactly the shares matched to it, never more than it had
free. Each match names loss `i` and its own candidate, takes some shares,
from a candidate that may replace the loss, and is denied exactly when the
loss's country shelters the candidate's account. Last, the loss is matched in
full, or every candidate that may replace it has no share left free. -/
theorem matchLoss_spec (told : Matching Account Security) (now : Date) (i : ℕ)
    (cs : List (Candidate Account Security Wrapper)) :
    ∀ (l : Loss Account Security Wrapper) (j : ℕ),
      let r := matchLoss told now i l j cs
      let s := (r.1.map (·.shares)).sum
      l.matched + s ≤ l.shares ∧ r.2.1 = l.take s ∧
      (r.1.map (·.amount)).sum = l.amount * (l.matched + s) / l.shares - l.amount * l.matched / l.shares ∧
      r.2.2.length = cs.length ∧
      (∀ k (c : Candidate Account Security Wrapper), cs[k]? = some c →
        r.2.2[k]? = some { c with free := c.free - Match.usedOf r.1 (j + k) } ∧
          Match.usedOf r.1 (j + k) ≤ c.free) ∧
      (∀ m ∈ r.1, ∃ k c, cs[k]? = some c ∧ m.bought = j + k ∧ m.sale = i ∧ m.account = c.account ∧
        m.slot = c.slot ∧ m.denied = l.shelters c.wrapper ∧ 0 < m.shares ∧ m.shares ≤ c.free ∧
        l.replacedBy told now c) ∧
      (l.matched + s = l.shares ∨
        ∀ k (c : Candidate Account Security Wrapper), cs[k]? = some c → l.replacedBy told now c →
          Match.usedOf r.1 (j + k) = c.free) := by
  induction cs with
  | nil =>
    intro l j
    refine ⟨by simp [matchLoss, l.matched_le], by simp [matchLoss, Loss.take_zero], by simp [matchLoss], rfl,
      by simp, by simp [matchLoss], Or.inr (by simp)⟩
  | cons c cs ih =>
    intro l j
    -- What the first candidate gives, and what the rest give the loss that is left.
    have unfold : matchLoss told now i l j (c :: cs) =
        let n := if l.replacedBy told now c then min (l.shares - l.matched) c.free else 0
        let rest := matchLoss told now i (l.take n) (j + 1) cs
        ((if n = 0 then [] else [⟨i, j, c.account, c.slot, n, l.lossOn n, l.shelters c.wrapper⟩]) ++ rest.1,
          rest.2.1, { c with free := c.free - n } :: rest.2.2) := rfl
    rw [unfold]
    dsimp only
    have n_le : (if l.replacedBy told now c then min (l.shares - l.matched) c.free else 0)
        ≤ l.shares - l.matched ∧
        (if l.replacedBy told now c then min (l.shares - l.matched) c.free else 0) ≤ c.free := by
      split <;> omega
    have n_eq : l.replacedBy told now c →
        (if l.replacedBy told now c then min (l.shares - l.matched) c.free else 0)
          = min (l.shares - l.matched) c.free := fun yes => by simp [yes]
    have n_zero : l.replacedBy told now c = false →
        (if l.replacedBy told now c then min (l.shares - l.matched) c.free else 0) = 0 :=
      fun no => by simp [no]
    generalize (if l.replacedBy told now c then min (l.shares - l.matched) c.free else 0) = n
      at n_le n_eq n_zero ⊢
    have taken : (l.take n).matched = l.matched + n := by
      have := l.matched_le
      simp only [Loss.take_matched]; omega
    obtain ⟨fits, rest_loss, rest_amount, rest_length, rest_cands, rest_matches, rest_full⟩ :=
      ih (l.take n) (j + 1)
    generalize matchLoss told now i (l.take n) (j + 1) cs = rest at *
    obtain ⟨ms, l', cs'⟩ := rest
    dsimp only at *
    simp only [taken, Loss.take_shares, Loss.take_amount, Loss.take_shelters, Loss.take_replacedBy]
      at fits rest_amount rest_matches rest_full
    -- No later match is of the first candidate.
    have later : ∀ m ∈ ms, m.bought ≠ j := by
      intro m mem
      obtain ⟨k, c', -, bought, -⟩ := rest_matches m mem
      omega
    have used_first : Match.usedOf ms j = 0 := Match.usedOf_eq_zero ms j later
    have shift : ∀ k, j + (k + 1) = j + 1 + k := fun k => by omega
    -- The first candidate's match, if it gives any shares.
    have head : ∀ (found : List (Match Account)),
        found = (if n = 0 then [] else [⟨i, j, c.account, c.slot, n, l.lossOn n, l.shelters c.wrapper⟩]) →
        (found.map (·.shares)).sum = n ∧ (found.map (·.amount)).sum = l.lossOn n ∧
          (∀ x, Match.usedOf found x = if x = j then n else 0) ∧
          (∀ m ∈ found, m = ⟨i, j, c.account, c.slot, n, l.lossOn n, l.shelters c.wrapper⟩ ∧ 0 < n) := by
      intro found is_found
      subst is_found
      by_cases zero : n = 0
      · subst zero
        refine ⟨by simp, by simp [Loss.lossOn], fun x => by simp [Match.usedOf], by simp⟩
      · refine ⟨by simp [zero], by simp [zero], fun x => ?_, by simp [zero]; omega⟩
        by_cases at_j : x = j
        · subst at_j; simp [Match.usedOf, zero]
        · simp [Match.usedOf, zero, Ne.symm at_j, at_j]
    obtain ⟨head_shares, head_amount, head_used, head_match⟩ := head _ rfl
    generalize (if n = 0 then [] else
      [(⟨i, j, c.account, c.slot, n, l.lossOn n, l.shelters c.wrapper⟩ : Match Account)]) = found
      at head_shares head_amount head_used head_match ⊢
    simp only [List.map_append, List.sum_append, head_shares, head_amount, Match.usedOf_append,
      head_used]
    generalize (ms.map (·.shares)).sum = rest_shares at *
    have whole : l.matched + (n + rest_shares) = l.matched + n + rest_shares := by omega
    refine ⟨by omega, ?_, ?_, by simp [rest_length], ?_, ?_, ?_⟩
    · rw [rest_loss, Loss.take_take l n rest_shares fits]
    · have := l.lossOn_add n rest_shares (by omega)
      simp only [Loss.lossOn, taken, Loss.take_amount, Loss.take_shares] at this rest_amount
      rw [whole]
      have := Loss.div_mono l.amount l.shares (Nat.le_add_right l.matched n)
      have := Loss.div_mono l.amount l.shares (Nat.le_add_right (l.matched + n) rest_shares)
      simp only [Loss.lossOn]
      omega
    · intro k c' found_k
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found_k
        subst found_k
        simp [used_first]
        omega
      | succ k =>
        simp only [List.getElem?_cons_succ] at found_k
        obtain ⟨at_k, le⟩ := rest_cands k c' found_k
        simp only [List.getElem?_cons_succ, at_k, shift k]
        simp [show j + 1 + k ≠ j by omega, le]
    · intro m mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨rfl, some⟩ := head_match m mem
        refine ⟨0, c, rfl, rfl, rfl, rfl, rfl, rfl, some, n_le.2, ?_⟩
        by_contra not_eligible
        have := n_zero (by simpa using not_eligible)
        omega
      · obtain ⟨k, c', found_k, bought, rest⟩ := rest_matches m mem
        exact ⟨k + 1, c', by simpa using found_k, by rw [bought]; omega, rest⟩
    · by_cases done : l.matched + (n + rest_shares) = l.shares
      · exact Or.inl done
      · right
        intro k c' found_k eligible
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found_k
          subst found_k
          have := n_eq eligible
          simp only [Nat.add_zero, ite_true, used_first]
          omega
        | succ k =>
          simp only [List.getElem?_cons_succ] at found_k
          rcases rest_full with full | rest_full
          · exact absurd (by omega) done
          · have := rest_full k c' found_k eligible
            rw [shift k]
            simpa [show j + 1 + k ≠ j by omega] using this

/-! ## What matching every loss does -/

/-- **What matching does**, for every country's rules and all data. Matching
the losses from loss number `i` on, in the order of their sales, to the
candidates in the order they were acquired:

* Each loss's matched shares grow by exactly the shares matched to it, and
  never pass the shares sold. So each sold share is matched at most once.
* The loss matched to a sale is the loss on its newly matched shares: its
  share of the loss up to them, rounded down, less its share up to its shares
  matched before, rounded down. So all the matches of a sale, ever, add up to
  its share of the loss on its matched shares, which is never more than the
  loss.
* Each candidate gives up exactly the shares matched to it, never more than it
  had free. So each acquired share replaces at most one loss.
* Each match names its sale and its acquisition, takes some shares, from an
  acquisition that may replace that sale, and is denied exactly when the
  sale's country shelters the replacement's account.
* Each loss is matched in full, or no candidate that may replace it has a
  share left free. -/
theorem matchAll_spec (told : Matching Account Security) (now : Date)
    (ls : List (Loss Account Security Wrapper)) :
    ∀ (i : ℕ) (cs : List (Candidate Account Security Wrapper)),
      let r := matchAll told now i ls cs
      r.2.1.length = ls.length ∧
      (∀ k (l : Loss Account Security Wrapper), ls[k]? = some l →
        l.matched + Match.sharesFor r.1 (i + k) ≤ l.shares ∧
        r.2.1[k]? = some (l.take (Match.sharesFor r.1 (i + k))) ∧
        Match.amountFor r.1 (i + k)
          = l.amount * (l.matched + Match.sharesFor r.1 (i + k)) / l.shares
            - l.amount * l.matched / l.shares) ∧
      r.2.2.length = cs.length ∧
      (∀ j (c : Candidate Account Security Wrapper), cs[j]? = some c →
        r.2.2[j]? = some { c with free := c.free - Match.usedOf r.1 j } ∧
          Match.usedOf r.1 j ≤ c.free) ∧
      (∀ m ∈ r.1, ∃ (k : ℕ) (l : Loss Account Security Wrapper) (c : Candidate Account Security Wrapper),
        ls[k]? = some l ∧ m.sale = i + k ∧ cs[m.bought]? = some c ∧ m.account = c.account ∧
        m.slot = c.slot ∧ m.denied = l.shelters c.wrapper ∧ 0 < m.shares ∧ m.shares ≤ c.free ∧
        l.replacedBy told now c) ∧
      (∀ k (l : Loss Account Security Wrapper), ls[k]? = some l →
        l.matched + Match.sharesFor r.1 (i + k) = l.shares ∨
          ∀ j (c : Candidate Account Security Wrapper), cs[j]? = some c → l.replacedBy told now c →
            Match.usedOf r.1 j = c.free) := by
  induction ls with
  | nil =>
    intro i cs
    refine ⟨rfl, by simp, rfl, fun j c found => ?_, by simp [matchAll], by simp⟩
    simp [matchAll, found]
  | cons l ls ih =>
    intro i cs
    obtain ⟨fits, first_loss, first_amount, first_length, first_cands, first_matches, first_full⟩ :=
      matchLoss_spec told now i cs l 0
    obtain ⟨rest_length, rest_losses, rest_cands_length, rest_cands, rest_matches, rest_full⟩ :=
      ih (i + 1) (matchLoss told now i l 0 cs).2.2
    have unfold : matchAll told now i (l :: ls) cs =
        ((matchLoss told now i l 0 cs).1 ++ (matchAll told now (i + 1) ls (matchLoss told now i l 0 cs).2.2).1,
          (matchLoss told now i l 0 cs).2.1 :: (matchAll told now (i + 1) ls (matchLoss told now i l 0 cs).2.2).2.1,
          (matchAll told now (i + 1) ls (matchLoss told now i l 0 cs).2.2).2.2) := rfl
    rw [unfold]
    dsimp only at *
    generalize matchAll told now (i + 1) ls (matchLoss told now i l 0 cs).2.2 = rest at *
    generalize matchLoss told now i l 0 cs = first at *
    obtain ⟨ms, l', cs'⟩ := first
    obtain ⟨ns, ls', cs''⟩ := rest
    dsimp only at *
    simp only [Nat.zero_add] at first_cands first_matches first_full
    -- The first loss's matches are all of sale `i`; the rest's of later sales.
    have first_sale : ∀ m ∈ ms, m.sale = i := fun m mem => by
      obtain ⟨_, _, _, _, sale, _⟩ := first_matches m mem
      exact sale
    obtain ⟨first_shares_i, first_amount_i⟩ := Match.sharesFor_of_all ms i first_sale
    have first_other : ∀ x, x ≠ i → Match.sharesFor ms x = 0 ∧ Match.amountFor ms x = 0 :=
      fun x ne => Match.sharesFor_eq_zero ms x fun m mem => by rw [first_sale m mem]; exact Ne.symm ne
    have rest_i : Match.sharesFor ns i = 0 ∧ Match.amountFor ns i = 0 :=
      Match.sharesFor_eq_zero ns i fun m mem => by
        obtain ⟨k, _, _, _, sale, _⟩ := rest_matches m mem
        omega
    -- Each candidate after the first loss.
    have cand : ∀ j (c : Candidate Account Security Wrapper), cs[j]? = some c →
        cs'[j]? = some { c with free := c.free - Match.usedOf ms j } ∧ Match.usedOf ms j ≤ c.free ∧
        cs''[j]? = some { c with free := c.free - Match.usedOf ms j - Match.usedOf ns j } ∧
        Match.usedOf ns j ≤ c.free - Match.usedOf ms j := by
      intro j c found
      obtain ⟨after_first, le_first⟩ := first_cands j c found
      obtain ⟨after_rest, le_rest⟩ := rest_cands j _ after_first
      exact ⟨after_first, le_first, after_rest, le_rest⟩
    -- A candidate the rest matched is one the first left.
    have from_cs : ∀ j (c' : Candidate Account Security Wrapper), cs'[j]? = some c' →
        ∃ c : Candidate Account Security Wrapper, cs[j]? = some c ∧ c' = { c with free := c.free - Match.usedOf ms j } := by
      intro j c' found'
      have : j < cs.length := by
        obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp found'
        omega
      obtain ⟨c, found⟩ : ∃ c, cs[j]? = some c := ⟨cs[j], List.getElem?_eq_getElem this⟩
      obtain ⟨after_first, -⟩ := first_cands j c found
      exact ⟨c, found, by rw [after_first] at found'; exact (Option.some.inj found').symm⟩
    refine ⟨by simp [rest_length], fun k l₀ found => ?_, by rw [rest_cands_length, first_length],
      fun j c found => ?_, fun m mem => ?_, fun k l₀ found => ?_⟩
    · -- each loss
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst found
        simp only [Nat.add_zero, Match.sharesFor_append, Match.amountFor_append, first_shares_i,
          first_amount_i, rest_i, Nat.add_zero, List.getElem?_cons_zero, first_loss]
        exact ⟨fits, trivial, first_amount⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at found
        obtain ⟨le, at_k, amount⟩ := rest_losses k l₀ found
        have ne : i + 1 + k ≠ i := by omega
        simp only [show i + (k + 1) = i + 1 + k by omega, Match.sharesFor_append,
          Match.amountFor_append, (first_other _ ne).1, (first_other _ ne).2, Nat.zero_add,
          List.getElem?_cons_succ]
        exact ⟨le, at_k, amount⟩
    · -- each candidate
      obtain ⟨-, le_first, after_rest, le_rest⟩ := cand j c found
      simp only [Match.usedOf_append, after_rest, Option.some.injEq]
      exact ⟨by rw [Nat.sub_sub], by omega⟩
    · -- each match
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨k, c, found, bought, sale, rest⟩ := first_matches m mem
        exact ⟨0, l, c, rfl, by omega, by rw [bought]; exact found, rest⟩
      · obtain ⟨k, l₀, c', found, sale, found', account, slot, denied, some, le, eligible⟩ :=
          rest_matches m mem
        obtain ⟨c, found_c, rfl⟩ := from_cs m.bought c' found'
        refine ⟨k + 1, l₀, c, by simpa using found, by omega, found_c, account, slot, denied, some,
          by simp at le; omega, by simpa using eligible⟩
    · -- matched in full, or nothing left to replace it
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst found
        simp only [Nat.add_zero, Match.sharesFor_append, first_shares_i, rest_i, Nat.add_zero]
        rcases first_full with full | first_full
        · exact Or.inl full
        · refine Or.inr fun j c found eligible => ?_
          obtain ⟨-, -, -, le_rest⟩ := cand j c found
          have := first_full j c found eligible
          simp only [Match.usedOf_append]
          omega
      | succ k =>
        simp only [List.getElem?_cons_succ] at found
        have ne : i + 1 + k ≠ i := by omega
        simp only [show i + (k + 1) = i + 1 + k by omega, Match.sharesFor_append,
          (first_other _ ne).1, Nat.zero_add]
        rcases rest_full k l₀ found with full | rest_full
        · exact Or.inl full
        · refine Or.inr fun j c found_c eligible => ?_
          obtain ⟨after_first, le_first, -, -⟩ := cand j c found_c
          have := rest_full j _ after_first (by simpa using eligible)
          simp only [Match.usedOf_append]
          simp only at this
          omega

end Merrillfront

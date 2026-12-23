module

public import Merrillfront.Household.Register
public import Merrillfront.Law.Treatment
public import Merrillfront.Law.US.HoldingPeriod
public import Mathlib.Data.FinEnum

/-!
# Matching losses on the books, taxpayer by taxpayer

Each country's register (`Register`, `Household/Register.lean`) beside the
household's books: each taxpayer's part of every acquisition, each
taxpayer's sale at a loss, and each member's gains realized. A dated history
of trades (`Trade`), in date order, drives it. Before each trade, each
country settles on its date (`settle`): every loss is matched to what may
replace it (`matchAll`), and each match runs on the books, a loss denied or
deferred into the acquirer's cost and realized back by the seller
(`matchOp`). Then the trade is made on the books, in every country at once
(`make`), under the law of its tax year.

Each taxpayer's loss is their own: a sale out of a joint account gives each
owner their part of it, and each owner's loss is matched on its own. Whose
acquisitions count against it is said of taxpayers and their spouses
(`Matching.ofSpouses`), so
a spouse's purchase in any account replaces it, and a superficial loss goes
into the cost of whoever acquired the substituted property (s. 53(1)(f)).

What is proved, for every country's rules, all data and every history:

1. **Settling is never refused, and moves no cash and no shares**
   (`settle_spec`): the holdings stay as they were and every record holds the
   same shares under every key. Each match names a loss and an acquisition of
   the register, takes some of its free shares, may replace that loss, and is
   denied exactly when the loss's country shelters the replacement's account.
2. **A loss is left unmatched only when nothing can replace it**
   (`settle_full`).
3. **A trade is accepted exactly when the books accept it** (`make_isSome`):
   an acquisition when it has shares and the account has what it pays; a
   sale when its slot holds the shares.
4. **Each member's record is the gain the books report for them**
   (`Recorded`, `settle_recorded`, `make_recorded`, `runTrades_recorded`): a
   sale's gain on its date in its account, each owner their own; a matched
   loss realized back by its seller on its sale's date in its sale's account,
   whatever account the replacement is in and whatever day it is matched. So
   over any history each member's record grows by gains that add up to
   exactly what the books report them realizing.
5. **Every deferral is tied to the sale it came from**
   (`runTrades_accountedFor`, `Register.AccountedFor`): over any history some
   log of matches accounts for each country's register, so no deferral exceeds
   its sale's loss, each sold share is matched at most once and each acquired
   share replaces at most one loss (`Register.AccountedFor.bounded`).
-/

@[expose] public section

namespace Merrillfront.Books

variable {Jurisdiction Person Account Security Wrapper Status : Type} {Rates : Jurisdiction → Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] {year : TaxYear}

/-- The shares `member` holds of the block in slot `slot` of `account`, if it is
a block of `security`, and none otherwise. -/
def heldOf (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (security : Security) (member : Person) : ℕ :=
  ((b.holdings.lots account)[slot]?.join).elim 0 fun held =>
    if held.security = security then held.owners.weightOf member else 0

namespace Acquisition

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
/-- The acquisition with `n` more of its shares used, never past those
acquired. -/
def use (a : Acquisition Person Account Security) (n : ℕ) : Acquisition Person Account Security :=
  { a with used := min (a.used + n) a.shares, used_le := Nat.min_le_right _ _ }

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem use_used (a : Acquisition Person Account Security) (n : ℕ) (fits : a.used + n ≤ a.shares) :
    (a.use n).used = a.used + n := by
  simp [use, Nat.min_eq_left fits]

end Acquisition

/-- An acquisition as a candidate to replace a loss. Its free shares are those
the taxpayer still holds of its block, never more than they acquired, less
those that have replaced a loss: shares sold are taken to be the ones not yet
used. -/
def candidate (b : Books Jurisdiction Person Account Security Wrapper) (a : Acquisition Person Account Security) :
    Candidate (Holder Person Account Security) Security Wrapper :=
  ⟨a.acquired, (a.member, a.account, a.security), a.slot, a.security, b.holdings.wrapper a.account,
    min (b.heldOf a.account a.slot a.security a.member) a.shares - a.used⟩

/-- The taxpayer whose loss a match takes. -/
def seller (losses : List (Loss (Holder Person Account Security) Security Wrapper))
    (m : Match (Holder Person Account Security)) : Person :=
  (losses[m.sale]?).elim m.account.1 (·.account.1)

/-- What a match does to country `j`'s records: its loss is denied, or added to
the cost of the acquirer's shares under the block's key; either way the
seller realizes it back. -/
def matchOp (b : Books Jurisdiction Person Account Security Wrapper)
    (losses : List (Loss (Holder Person Account Security) Security Wrapper)) (j : Jurisdiction)
    (m : Match (Holder Person Account Security)) : Op Jurisdiction Person Account Security :=
  if m.denied then .deny j (seller losses m) m.amount
  else .defer j (seller losses m) m.account.1 (b.keyOf m.account.2.1 m.slot m.account.2.2 j) m.amount

/-- Each match's loss, realized back for `member` if the loss was theirs: on its
sale's date, in its sale's account, whatever account the replacement is in and
whatever day the match is made. -/
def realizedBack (losses : List (Loss (Holder Person Account Security) Security Wrapper))
    (ms : List (Match (Holder Person Account Security))) (member : Person) : List (Realized Account) :=
  ms.filterMap fun m => (losses[m.sale]?).bind fun l =>
    if l.account.1 = member then some ⟨l.date, l.account.2.1, m.amount⟩ else none

/-- The matches country `j` makes on `now`: its losses in the order of their
sales, each to its acquisitions in the order made (`matchAll`). -/
def matched (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (j : Jurisdiction) (now : Date) :=
  matchAll (told j) now 0 (r.losses j) ((r.acquisitions j).map b.candidate)

/-- **Country `j` settles on `now`**, before anything else is done that day:
it matches its losses (`matched`), runs what each match does on the books
(`matchOp`), uses each acquisition's matched shares, keeps each loss as
matched, and records each matched loss realized back. Gives the books, the
register and the operations run. -/
def settle (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (j : Jurisdiction) (now : Date) :
    Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security Wrapper ×
      List (Op Jurisdiction Person Account Security)) :=
  let res := b.matched r told j now
  (b.run (res.1.map (b.matchOp (r.losses j) j))).map fun (after, _) =>
    (after,
      { acquisitions := Function.update r.acquisitions j
          ((r.acquisitions j).mapIdx fun i a => a.use (Match.usedOf res.1 i))
        losses := Function.update r.losses j res.2.1
        realized := Function.update r.realized j fun member =>
          r.realized j member ++ realizedBack (r.losses j) res.1 member
        sold := r.sold },
      res.1.map (b.matchOp (r.losses j) j))

/-- Every country in `jurisdictions` settles on `now`, in turn. -/
def settleAll (told : Jurisdiction → Matching (Holder Person Account Security) Security) (now : Date) :
    List Jurisdiction → Books Jurisdiction Person Account Security Wrapper →
      Register Jurisdiction Person Account Security Wrapper →
      Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security Wrapper ×
        List (Op Jurisdiction Person Account Security))
  | [], b, r => some (b, r, [])
  | j :: rest, b, r => (b.settle r told j now).bind fun (b', r', ops) =>
      (settleAll told now rest b' r').map fun (b'', r'', more) => (b'', r'', ops ++ more)

/-- A trade, as a dated history holds it: `shares` of `security` acquired into
a new block of `account`, paying `paid` from its cash, at `cost j` in each
country `j`; or `shares` sold out of the block in slot `slot` of `account` for
`paid` into its cash, an amount `x` of which country `j` counts at
`proceeds j x`. -/
inductive Trade (Jurisdiction Account Security : Type) where
  | acquire (account : Account) (security : Security) (shares paid : ℕ) (cost : Jurisdiction → ℕ)
  | sell (account : Account) (slot shares paid : ℕ) (proceeds : Jurisdiction → ℕ → ℕ)

/-- Each owner's part of a block just acquired, as acquisitions, none of it
used. -/
def arrivals (account : Account) (slot : ℕ) (security : Security) (date : Date) (owners : Ownership Person) :
    List (Acquisition Person Account Security) :=
  owners.owners.map fun entry => ⟨account, slot, security, date, entry.1, entry.2, 0, Nat.zero_le _⟩

/-- Each owner's loss on a sale on `date` of `shares` out of `held`, in
`account`, under `law`, the law of the date's tax year: each owner who sold
some of their shares at a loss, in an account the country does not shelter,
with their part of the shares, their loss, nothing of it matched yet, and
the rules of that year. -/
def lossesOf {R : Type} (law : TaxTreatment year Person Wrapper Status R) (wrapper : Account → Wrapper) (date : Date) (account : Account)
    (held : Block Person Security) (shares : ℕ) (changes : Person → Change) :
    List (Loss (Holder Person Account Security) Security Wrapper) :=
  held.owners.members.filterMap fun member =>
    if 0 < held.owners.partOf shares member ∧ (changes member).gain < 0 ∧ law.shelters (wrapper account) = false then
      some ⟨date, (member, account, held.security), held.security, held.owners.partOf shares member,
        (-(changes member).gain).toNat, 0, Nat.zero_le _, law.replacing, law.shelters⟩
    else none

/-- What `changes` reports each member realizing in each country, recorded on
`date` in `account`: nothing for a member who realized nothing. -/
def gained (date : Date) (account : Account) (changes : Jurisdiction → Person → Change) (j : Jurisdiction)
    (member : Person) : List (Realized Account) :=
  if (changes j member).gain = 0 then [] else [⟨date, account, (changes j member).gain⟩]

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem sum_gained (date : Date) (account : Account) (changes : Jurisdiction → Person → Change) (j : Jurisdiction)
    (member : Person) : ((gained date account changes j member).map (·.gain)).sum = (changes j member).gain := by
  unfold gained; split <;> simp_all

/-- Whether shares of the block `held` sold on `date` were held long-term:
by the US holding period from the block's acquisition (§1222,
`Law.US.classifyHoldingPeriod`), the one definition. -/
def heldLong (held : Block Person Security) (date : Date) : Bool :=
  Law.US.classifyHoldingPeriod held.acquired date == .longTerm

/-- Each member's part of a sale out of `held` on `date` in
`account`, `long` saying whether it was held long-term: for each owner of the
block, the gain each country realized on their part (`changes`). -/
def soldOf (date : Date) (account : Account) (long : Bool) (held : Block Person Security)
    (changes : Jurisdiction → Person → Change) (member : Person) : List (Sold Jurisdiction Account) :=
  if 0 < held.owners.weightOf member then [⟨date, account, long, fun j => (changes j member).gain⟩] else []

/-- Make a trade on `date` under `law`, each country's law of that date's tax
year: on the books, in every country at once. An acquisition records each
owner's part; a sale records each owner's loss and each owner's gain, on its
date, in its account (`gained`). Gives the books, the register and the operation run. -/
def make (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (date : Date) :
    Trade Jurisdiction Account Security →
      Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security Wrapper ×
        List (Op Jurisdiction Person Account Security))
  | .acquire account security shares paid cost =>
    if pos : 0 < shares then
      let new := arrivals account (b.holdings.lots account).length security date
        ((b.holdings.holding account).ownership.apportion shares pos)
      (b.acquire account security date shares paid cost).map fun (after, _) =>
        (after, { r with acquisitions := fun j => r.acquisitions j ++ new }, [.acquire account security date shares paid cost])
    else none
  | .sell account slot shares paid proceeds =>
    ((b.holdings.lots account)[slot]?.join).bind fun held =>
      (b.sell account slot shares paid proceeds).map fun (after, changes) =>
        (after,
          { r with
            losses := fun j => r.losses j ++ lossesOf (law j) b.holdings.wrapper date account held shares (changes j)
            realized := fun j member => r.realized j member ++ gained date account changes j member
            sold := fun member => r.sold member ++
              soldOf date account (heldLong held date) held changes member },
          [.sell account slot shares paid proceeds])

/-! ## What settling does -/

omit [DecidableEq Jurisdiction] in
/-- A taxpayer who holds shares of a block of a security holds them under its
key in every country's record. -/
theorem heldOf_pos (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (security : Security) (member : Person) (pos : 0 < b.heldOf account slot security member) (j : Jurisdiction) :
    0 < (b.records j member).sharesAt (b.keyOf account slot security j) := by
  unfold heldOf at pos
  cases found : (b.holdings.lots account)[slot]? with
  | none => simp [found] at pos
  | some slot' =>
    cases slot' with
    | none => simp [found] at pos
    | some held =>
      simp only [found, Option.join_some, Option.elim_some] at pos
      split at pos
      · rename_i same
        have := b.block_le account slot held found j member
        rw [same] at this
        omega
      · omega

omit [DecidableEq Jurisdiction] in
/-- Each match country `j` makes on `now` names one of its losses and one of its
acquisitions, as the candidate it reads: the acquisition's taxpayer, account,
security and slot; it takes some of the shares that taxpayer still holds of
the block, free; it is denied exactly when the loss's country shelters the
replacement's account; and the acquisition may replace the loss. -/
theorem matched_spec (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (j : Jurisdiction) (now : Date) :
    ∀ m ∈ (b.matched r told j now).1, ∃ (l : Loss (Holder Person Account Security) Security Wrapper)
      (a : Acquisition Person Account Security), (r.losses j)[m.sale]? = some l ∧
      (r.acquisitions j)[m.bought]? = some a ∧ m.account = (a.member, a.account, a.security) ∧ m.slot = a.slot ∧
      m.denied = l.shelters (b.holdings.wrapper a.account) ∧ 0 < m.shares ∧ m.shares ≤ (b.candidate a).free ∧
      l.replacedBy (told j) now (b.candidate a) := by
  intro m mem
  have spec := matchAll_spec (told j) now (r.losses j) 0 ((r.acquisitions j).map b.candidate)
  obtain ⟨_, _, _, _, each, _⟩ := spec
  obtain ⟨k, l, c, found_l, sale, found_c, rest⟩ := each m mem
  simp only [List.getElem?_map, Option.map_eq_some_iff] at found_c
  obtain ⟨a, found_a, rfl⟩ := found_c
  exact ⟨l, a, by rw [sale, Nat.zero_add]; exact found_l, found_a, rest⟩

/-- **Settling is never refused, and moves no cash and no shares.** Country `j`
settling on `now` runs its matches' rules on the books, and they are accepted;
the holdings, the pools and every record's shares stay as they were. Each
acquisition's used shares grow by the shares its matches take, each loss is
kept as matched, and each loss a match takes is recorded realized back for
its taxpayer. -/
theorem settle_spec (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (j : Jurisdiction) (now : Date) :
    ∃ after changes, b.run ((b.matched r told j now).1.map (b.matchOp (r.losses j) j)) = some (after, changes) ∧
      b.settle r told j now = some (after,
        { acquisitions := Function.update r.acquisitions j
            ((r.acquisitions j).mapIdx fun i a => a.use (Match.usedOf (b.matched r told j now).1 i))
          losses := Function.update r.losses j (b.matched r told j now).2.1
          realized := Function.update r.realized j fun member =>
            r.realized j member ++ realizedBack (r.losses j) (b.matched r told j now).1 member
          sold := r.sold },
        (b.matched r told j now).1.map (b.matchOp (r.losses j) j)) ∧
      after.holdings = b.holdings ∧ after.pools = b.pools ∧
      ∀ j' member, (after.records j' member).sharesAt = (b.records j' member).sharesAt := by
  obtain ⟨after, changes, ran, holdings, pools, shares⟩ :=
    run_setsCost ((b.matched r told j now).1.map (b.matchOp (r.losses j) j)) b fun op found => by
      obtain ⟨m, mem, rfl⟩ := List.mem_map.mp found
      unfold matchOp
      split
      · trivial
      · obtain ⟨l, a, -, -, account, slot, -, some, le, -⟩ := matched_spec b r told j now m mem
        rw [account, slot]
        refine b.heldOf_pos a.account a.slot a.security a.member ?_ j
        simp only [candidate] at le
        omega
  refine ⟨after, changes, ran, ?_, holdings, pools, shares⟩
  simp [settle, ran]

/-- **A loss is left unmatched only when nothing can replace it.** After
country `j` settles on `now`, each of its losses is matched in full, or no
acquisition that may replace it has a share free. -/
theorem settle_full (b after : Books Jurisdiction Person Account Security Wrapper)
    (r r' : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (j : Jurisdiction) (now : Date)
    (ops : List (Op Jurisdiction Person Account Security)) (settled : b.settle r told j now = some (after, r', ops)) :
    ∀ (i : ℕ) (l : Loss (Holder Person Account Security) Security Wrapper), (r'.losses j)[i]? = some l →
      l.matched = l.shares ∨ ∀ (k : ℕ) (a : Acquisition Person Account Security), (r'.acquisitions j)[k]? = some a →
        l.replacedBy (told j) now (after.candidate a) → (after.candidate a).free = 0 := by
  obtain ⟨after', changes, -, is, holdings, -, -⟩ := settle_spec b r told j now
  rw [settled] at is
  simp only [Option.some.injEq, Prod.mk.injEq] at is
  obtain ⟨rfl, rfl, -⟩ := is
  have spec := matchAll_spec (told j) now (r.losses j) 0 ((r.acquisitions j).map b.candidate)
  obtain ⟨-, each, -, cands, -, full⟩ := spec
  generalize hm : (b.matched r told j now) = res at *
  have res_is : res = matchAll (told j) now 0 (r.losses j) ((r.acquisitions j).map b.candidate) := hm.symm
  subst res_is
  intro i l found
  simp only [Function.update_self] at found
  have length := (matchAll_spec (told j) now (r.losses j) 0 ((r.acquisitions j).map b.candidate)).1
  obtain ⟨l₀, found₀⟩ : ∃ l₀, (r.losses j)[i]? = some l₀ := by
    have := (List.getElem_of_getElem? found).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨fits, at_i, -⟩ := each i l₀ found₀
  simp only [Nat.zero_add] at fits at_i
  rw [at_i, Option.some.injEq] at found
  subst found
  rcases full i l₀ found₀ with whole | none_free
  · left
    simp only [Nat.zero_add] at whole
    simp only [Loss.take_matched, Loss.take_shares]
    omega
  · right
    intro k a found_a eligible
    simp only [Function.update_self, List.getElem?_mapIdx, Option.map_eq_some_iff] at found_a
    obtain ⟨a₀, found_a₀, rfl⟩ := found_a
    have same : ∀ n, after.candidate (a₀.use n) = { b.candidate a₀ with
        free := min (b.heldOf a₀.account a₀.slot a₀.security a₀.member) a₀.shares - (a₀.use n).used } := by
      intro n; simp only [candidate, heldOf, holdings]; rfl
    rw [same] at eligible ⊢
    simp only [Loss.replacedBy_free, Loss.take_replacedBy] at eligible
    obtain ⟨-, le⟩ := cands k (b.candidate a₀) (by simp [found_a₀])
    have none := none_free k (b.candidate a₀) (by simp [found_a₀]) eligible
    have := a₀.used_le
    simp only [candidate] at none le ⊢
    rw [Acquisition.use_used a₀ _ (by omega)]
    omega

/-! ## A trade is accepted exactly when the books accept it -/

omit [DecidableEq Jurisdiction] in
theorem make_isSome (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (date : Date) (t : Trade Jurisdiction Account Security) :
    (make b r law date t).isSome ↔
      match t with
      | .acquire account _ shares paid _ => 0 < shares ∧ paid ≤ b.holdings.cash account
      | .sell account slot shares _ _ => ∃ held, (b.holdings.lots account)[slot]? = some (some held) ∧
          0 < shares ∧ shares ≤ held.shares := by
  cases t with
  | acquire account security shares paid cost =>
    simp only [make]
    split
    · rename_i pos
      simp only [Option.isSome_map, acquire_isSome, pos, true_and]
    · simp_all
  | sell account slot shares paid proceeds =>
    simp only [make]
    rw [← b.sell_isSome account slot shares paid proceeds]
    cases found : (b.holdings.lots account)[slot]? with
    | none => simp [sell_isSome, found]
    | some slot' =>
      cases slot' with
      | none => simp [sell_isSome, found]
      | some held => simp [Option.isSome_map]

/-! ## Each member's record is the gain the books report for them -/

/-- **The record is what the books report.** Running `ops` from `b` leaves
`b'`, and for each country and member the gains `r'` adds to `r`'s record add
up to exactly what the history reports that member realizing there. -/
def Recorded (b b' : Books Jurisdiction Person Account Security Wrapper)
    (r r' : Register Jurisdiction Person Account Security Wrapper) (ops : List (Op Jurisdiction Person Account Security)) :
    Prop :=
  ∃ changes, b.run ops = some (b', changes) ∧ (∀ j member, ∃ added,
    r'.realized j member = r.realized j member ++ added ∧ (added.map (·.gain)).sum = (changes j member).gain) ∧
    ∀ member, ∃ added, r'.sold member = r.sold member ++ added

theorem Recorded.trans {b₁ b₂ b₃ : Books Jurisdiction Person Account Security Wrapper}
    {r₁ r₂ r₃ : Register Jurisdiction Person Account Security Wrapper} {ops₁ ops₂ : List (Op Jurisdiction Person Account Security)}
    (first : Recorded b₁ b₂ r₁ r₂ ops₁) (later : Recorded b₂ b₃ r₂ r₃ ops₂) : Recorded b₁ b₃ r₁ r₃ (ops₁ ++ ops₂) := by
  obtain ⟨c₁, ran₁, each₁, sold₁⟩ := first
  obtain ⟨c₂, ran₂, each₂, sold₂⟩ := later
  refine ⟨c₁ + c₂, by simp [run_append, ran₁, ran₂], fun j member => ?_, fun member => ?_⟩
  · obtain ⟨a₁, is₁, sum₁⟩ := each₁ j member
    obtain ⟨a₂, is₂, sum₂⟩ := each₂ j member
    exact ⟨a₁ ++ a₂, by rw [is₂, is₁, List.append_assoc], by simp [sum₁, sum₂]⟩
  · obtain ⟨a₁, is₁⟩ := sold₁ member
    obtain ⟨a₂, is₂⟩ := sold₂ member
    exact ⟨a₁ ++ a₂, by rw [is₂, is₁, List.append_assoc]⟩

/-- A history that realizes nothing leaves the record as it was. -/
theorem Recorded.of_run {b b' : Books Jurisdiction Person Account Security Wrapper}
    (r : Register Jurisdiction Person Account Security Wrapper) {ops : List (Op Jurisdiction Person Account Security)}
    {changes : Jurisdiction → Person → Change} (ran : b.run ops = some (b', changes))
    (nothing : ∀ j member, (changes j member).gain = 0) : Recorded b b' r r ops :=
  ⟨changes, ran, fun j member => ⟨[], by simp, by simp [nothing]⟩, fun _ => ⟨[], by simp⟩⟩

/-- Run `ops` on the books on `date`, recording each member's gains from each
operation in the account paired with it (`gained`). Refused if the books
refuse an operation. -/
def book (date : Date) :
    List (Op Jurisdiction Person Account Security × Account) → Books Jurisdiction Person Account Security Wrapper →
      Register Jurisdiction Person Account Security Wrapper →
      Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security Wrapper)
  | [], b, r => some (b, r)
  | (op, account) :: rest, b, r => (b.step op).bind fun (next, c) =>
      book date rest next { r with realized := fun j member => r.realized j member ++ gained date account c j member }

/-- **A booked history is recorded where and when it realizes.** Booked on
`date`, a history the books accept runs as they run it, each member's record
grows by exactly what it reports them realizing, and nothing else in the
register changes. -/
theorem book_spec (date : Date) :
    ∀ (ops : List (Op Jurisdiction Person Account Security × Account))
      (b b' : Books Jurisdiction Person Account Security Wrapper) (r : Register Jurisdiction Person Account Security Wrapper)
      (changes : Jurisdiction → Person → Change), b.run (ops.map (·.1)) = some (b', changes) →
      ∃ r', book date ops b r = some (b', r') ∧ Recorded b b' r r' (ops.map (·.1)) ∧
        r'.losses = r.losses ∧ r'.acquisitions = r.acquisitions
  | [], b, b', r, changes, ran => by
    simp only [List.map_nil, run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨r, rfl, Recorded.of_run r rfl fun _ _ => rfl, rfl, rfl⟩
  | (op, account) :: rest, b, b', r, changes, ran => by
    simp only [List.map_cons, run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
      Prod.exists] at ran
    obtain ⟨next, first, stepped, b'', later, ran, rfl, rfl⟩ := ran
    obtain ⟨r', booked, recorded, losses, acquisitions⟩ := book_spec date rest next b''
      { r with realized := fun j member => r.realized j member ++ gained date account first j member } later ran
    refine ⟨r', by simp [book, stepped, booked], ?_, losses, acquisitions⟩
    have one : Recorded b next r { r with realized := fun j member => r.realized j member ++ gained date account first j member }
        [op] := ⟨first + 0, by simp [run, stepped], fun j member => ⟨_, rfl, by simp [sum_gained]⟩,
          fun _ => ⟨[], by simp⟩⟩
    simpa using one.trans recorded

/-- **A booked history sells nothing**: it leaves every member's sales as they were. -/
theorem book_sold (date : Date) :
    ∀ (ops : List (Op Jurisdiction Person Account Security × Account))
      (b b' : Books Jurisdiction Person Account Security Wrapper)
      (r r' : Register Jurisdiction Person Account Security Wrapper),
      book date ops b r = some (b', r') → r'.sold = r.sold
  | [], b, b', r, r', booked => by
    simp only [book, Option.some.injEq, Prod.mk.injEq] at booked
    obtain ⟨-, rfl⟩ := booked
    rfl
  | (op, account) :: rest, b, b', r, r', booked => by
    simp only [book, Option.bind_eq_some_iff, Prod.exists] at booked
    obtain ⟨next, c, -, later⟩ := booked
    have := book_sold date rest next b' _ r' later
    exact this

/-- What running matches reports: each match's loss realized back by its
seller, in the matches' country, and nothing elsewhere. -/
theorem run_matchOps (b₀ : Books Jurisdiction Person Account Security Wrapper)
    (losses : List (Loss (Holder Person Account Security) Security Wrapper)) (j : Jurisdiction) :
    ∀ (ms : List (Match (Holder Person Account Security))) (b after : Books Jurisdiction Person Account Security Wrapper)
      (changes : Jurisdiction → Person → Change), b.run (ms.map (b₀.matchOp losses j)) = some (after, changes) →
      ∀ j' member, (changes j' member).gain
        = if j' = j then (ms.map fun m => if seller losses m = member then (m.amount : ℤ) else 0).sum else 0
  | [], b, after, changes, ran => by
    simp only [List.map_nil, run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨-, rfl⟩ := ran
    intro j' member; split <;> simp
  | m :: rest, b, after, changes, ran => by
    simp only [List.map_cons, run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
      Prod.exists] at ran
    obtain ⟨next, first, stepped, after', later, ran, rfl, rfl⟩ := ran
    have rest_gain := run_matchOps b₀ losses j rest next after' later ran
    have first_gain : ∀ j' member, (first j' member).gain
        = if j' = j ∧ seller losses m = member then (m.amount : ℤ) else 0 := by
      intro j' member
      unfold matchOp at stepped
      split at stepped
      · simp only [step, Option.some.injEq, Prod.mk.injEq] at stepped
        obtain ⟨-, rfl⟩ := stepped
        by_cases is : member = seller losses m
        · subst is; simp
        · simp [is, Ne.symm is]
      · simp only [step, defer] at stepped
        split at stepped
        · cases stepped
        · simp only [Option.some.injEq, Prod.mk.injEq] at stepped
          obtain ⟨-, rfl⟩ := stepped
          by_cases is : member = seller losses m
          · subst is; simp
          · simp [is, Ne.symm is]
    intro j' member
    simp only [Pi.add_apply, Change.gain_add, first_gain, rest_gain, List.map_cons, List.sum_cons]
    by_cases at_j : j' = j <;> simp [at_j]

omit [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
/-- Matches each of whose sales is a loss of `losses` are realized back by
their sellers: for each member, together, the loss of the matches whose
seller they are. -/
theorem sum_realizedBack (losses : List (Loss (Holder Person Account Security) Security Wrapper))
    (member : Person) :
    ∀ ms : List (Match (Holder Person Account Security)), (∀ m ∈ ms, ∃ l, losses[m.sale]? = some l) →
      ((realizedBack losses ms member).map (·.gain)).sum
        = (ms.map fun m => if seller losses m = member then (m.amount : ℤ) else 0).sum
  | [], _ => rfl
  | m :: rest, found => by
    obtain ⟨l, found_l⟩ := found m List.mem_cons_self
    have rest_sum := sum_realizedBack losses member rest fun m' mem => found m' (List.mem_cons_of_mem _ mem)
    have back : realizedBack losses (m :: rest) member
        = (if l.account.1 = member then [⟨l.date, l.account.2.1, m.amount⟩] else []) ++ realizedBack losses rest member := by
      by_cases own : l.account.1 = member <;> simp [realizedBack, found_l, own]
    have sold : seller losses m = l.account.1 := by simp [seller, found_l]
    rw [back, List.map_cons, List.sum_cons, sold, ← rest_sum]
    by_cases own : l.account.1 = member <;> simp [own]

/-- **A matched loss is realized back by its seller.** Settling records, for
each member, the losses of the matches whose seller they are, each on its
sale's date in its sale's account (`realizedBack`), which add up to what the
matches report them realizing. -/
theorem settle_recorded (b b' : Books Jurisdiction Person Account Security Wrapper)
    (r r' : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (j : Jurisdiction) (now : Date)
    (ops : List (Op Jurisdiction Person Account Security)) (settled : b.settle r told j now = some (b', r', ops)) :
    Recorded b b' r r' ops := by
  obtain ⟨after, changes, ran, is, -⟩ := settle_spec b r told j now
  rw [settled, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at is
  obtain ⟨rfl, rfl, rfl⟩ := is
  refine ⟨changes, ran, fun j' member => ?_, fun _ => ⟨[], by simp⟩⟩
  have gain := run_matchOps b (r.losses j) j (b.matched r told j now).1 b b' changes ran j' member
  by_cases at_j : j' = j
  · subst at_j
    refine ⟨realizedBack (r.losses j') (b.matched r told j' now).1 member, by simp, ?_⟩
    simp only [gain, ↓reduceIte]
    rw [sum_realizedBack]
    intro m mem
    obtain ⟨l, -, found, -⟩ := matched_spec b r told j' now m mem
    exact ⟨l, found⟩
  · exact ⟨[], by simp [at_j], by simp [gain, at_j]⟩

/-- **A trade's gains are recorded where and when they are realized.** An
acquisition realizes nothing and records nothing; a sale records each owner's
gain on its date, in its account, as the books report it. -/
theorem make_recorded (b b' : Books Jurisdiction Person Account Security Wrapper)
    (r r' : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (date : Date) (t : Trade Jurisdiction Account Security) (ops : List (Op Jurisdiction Person Account Security))
    (made : make b r law date t = some (b', r', ops)) : Recorded b b' r r' ops := by
  cases t with
  | acquire account security shares paid cost =>
    simp only [make] at made
    split at made
    · rename_i pos
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at made
      obtain ⟨after, changes, bought, rfl, rfl, rfl⟩ := made
      refine ⟨changes + 0, by simp [run, step, bought], fun j member => ⟨[], by simp, ?_⟩, fun _ => ⟨[], by simp⟩⟩
      simp only [acquire, pos, dite_true] at bought
      split at bought
      · cases bought
      · simp only [Option.some.injEq, Prod.mk.injEq] at bought
        obtain ⟨-, rfl⟩ := bought
        simp
    · cases made
  | sell account slot shares paid proceeds =>
    simp only [make, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at made
    obtain ⟨held, -, after, changes, sold, rfl, rfl, rfl⟩ := made
    exact ⟨changes + 0, by simp [run, step, sold], fun j member =>
      ⟨_, rfl, by simp [sum_gained]⟩, fun _ => ⟨_, rfl⟩⟩

/-! ## Every deferral is tied to the sale it came from -/

/-- **The matches account for country `j`'s register.** A log of matches
accounts for it when: each loss's matched shares are exactly the shares the
log matches to it, and the loss the log matches to it is its share of the
loss on them, rounded down; each acquisition's used shares are exactly the
shares the log matches to it; and each match in the log names a loss and an
acquisition of the register, and the acquisition's taxpayer, account,
security and slot, is denied exactly when the loss's country shelters that
account, and is within the period of its sale, read from either side. -/
def Register.AccountedFor (r : Register Jurisdiction Person Account Security Wrapper) (wrapper : Account → Wrapper)
    (j : Jurisdiction) (log : List (Match (Holder Person Account Security))) : Prop :=
  (∀ (i : ℕ) (l : Loss (Holder Person Account Security) Security Wrapper), (r.losses j)[i]? = some l →
    Match.sharesFor log i = l.matched ∧ Match.amountFor log i = l.amount * l.matched / l.shares) ∧
  (∀ (k : ℕ) (a : Acquisition Person Account Security), (r.acquisitions j)[k]? = some a → Match.usedOf log k = a.used) ∧
  (∀ m ∈ log, ∃ (l : Loss (Holder Person Account Security) Security Wrapper) (a : Acquisition Person Account Security), (r.losses j)[m.sale]? = some l ∧
    (r.acquisitions j)[m.bought]? = some a ∧ m.account = (a.member, a.account, a.security) ∧ m.slot = a.slot ∧
    m.denied = l.shelters (wrapper a.account) ∧ l.date.within l.replacing.days a.acquired ∧
    a.acquired.within l.replacing.days l.date)

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
/-- An empty register is accounted for by no matches. -/
theorem Register.accountedFor_empty (wrapper : Account → Wrapper) (j : Jurisdiction) :
    (Register.empty : Register Jurisdiction Person Account Security Wrapper).AccountedFor wrapper j [] :=
  ⟨by simp [Register.empty], by simp [Register.empty], by simp⟩

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
/-- **A deferral never exceeds the loss of the sale it came from**, and each
share is matched at most once. Of every loss the register holds, a log that
accounts for it matches no more shares than were sold, and no more loss than
the sale realized; of every acquisition, no more shares than were acquired. -/
theorem Register.AccountedFor.bounded {r : Register Jurisdiction Person Account Security Wrapper}
    {wrapper : Account → Wrapper} {j : Jurisdiction} {log : List (Match (Holder Person Account Security))}
    (accounted : r.AccountedFor wrapper j log) :
    (∀ (i : ℕ) (l : Loss (Holder Person Account Security) Security Wrapper), (r.losses j)[i]? = some l → Match.sharesFor log i ≤ l.shares ∧ Match.amountFor log i ≤ l.amount) ∧
    (∀ (k : ℕ) (a : Acquisition Person Account Security), (r.acquisitions j)[k]? = some a →
      Match.usedOf log k ≤ a.shares) := by
  obtain ⟨losses, acquisitions, -⟩ := accounted
  refine ⟨fun i l found => ?_, fun k a found => ?_⟩
  · obtain ⟨shares, amount⟩ := losses i l found
    exact ⟨shares ▸ l.matched_le, amount ▸ Loss.div_le_amount l.amount l.shares l.matched l.matched_le⟩
  · exact (acquisitions k a found) ▸ a.used_le

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
/-- A register whose losses and acquisitions in `j` are another's is accounted
for by the same log. -/
theorem Register.AccountedFor.congr {r r' : Register Jurisdiction Person Account Security Wrapper}
    {wrapper : Account → Wrapper} {j : Jurisdiction} {log : List (Match (Holder Person Account Security))}
    (losses : r'.losses j = r.losses j) (acquisitions : r'.acquisitions j = r.acquisitions j)
    (accounted : r.AccountedFor wrapper j log) : r'.AccountedFor wrapper j log := by
  simpa only [Register.AccountedFor, losses, acquisitions] using accounted

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
/-- Adding losses none of whose shares is matched yet, and acquisitions none of
whose shares is used, keeps a register accounted for. -/
theorem Register.AccountedFor.append {r : Register Jurisdiction Person Account Security Wrapper}
    {wrapper : Account → Wrapper} {j : Jurisdiction} {log : List (Match (Holder Person Account Security))}
    (accounted : r.AccountedFor wrapper j log) (losses : List (Loss (Holder Person Account Security) Security Wrapper))
    (acquisitions : List (Acquisition Person Account Security)) (fresh : ∀ l ∈ losses, l.matched = 0)
    (unused : ∀ a ∈ acquisitions, a.used = 0) (r' : Register Jurisdiction Person Account Security Wrapper)
    (losses' : r'.losses j = r.losses j ++ losses) (acquisitions' : r'.acquisitions j = r.acquisitions j ++ acquisitions) :
    r'.AccountedFor wrapper j log := by
  obtain ⟨each_loss, each_acquisition, each⟩ := accounted
  have sold : ∀ m ∈ log, m.sale < (r.losses j).length := fun m mem => by
    obtain ⟨_, _, found, _⟩ := each m mem
    exact (List.getElem_of_getElem? found).1
  have bought : ∀ m ∈ log, m.bought < (r.acquisitions j).length := fun m mem => by
    obtain ⟨_, _, _, found, _⟩ := each m mem
    exact (List.getElem_of_getElem? found).1
  refine ⟨fun i l found => ?_, fun k a found => ?_, fun m mem => ?_⟩
  · rw [losses', List.getElem?_append] at found
    split at found
    · exact each_loss i l found
    · rename_i past
      have none := Match.sharesFor_eq_zero log i fun m mem same => past (same ▸ sold m mem)
      rw [none.1, none.2, fresh l (List.mem_of_getElem? found)]
      simp
  · rw [acquisitions', List.getElem?_append] at found
    split at found
    · exact each_acquisition k a found
    · rename_i past
      rw [Match.usedOf_eq_zero log k fun m mem same => past (same ▸ bought m mem),
        unused a (List.mem_of_getElem? found)]
  · obtain ⟨l, a, found_l, found_a, rest⟩ := each m mem
    exact ⟨l, a, by rw [losses', List.getElem?_append_left (sold m mem)]; exact found_l,
      by rw [acquisitions', List.getElem?_append_left (bought m mem)]; exact found_a, rest⟩

/-- **Settling keeps country `j`'s register accounted for**, by the log with
its new matches added: each loss's matched shares, and the loss matched to it,
grow by exactly what the new matches take; each acquisition's used shares
grow by exactly the shares they take from it; and each new match is one the
rules allow. -/
theorem settle_accountedFor (b b' : Books Jurisdiction Person Account Security Wrapper)
    (r r' : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (j : Jurisdiction) (now : Date)
    (ops : List (Op Jurisdiction Person Account Security)) (settled : b.settle r told j now = some (b', r', ops))
    (log : List (Match (Holder Person Account Security))) (accounted : r.AccountedFor b.holdings.wrapper j log) :
    r'.AccountedFor b.holdings.wrapper j (log ++ (b.matched r told j now).1) := by
  obtain ⟨after, changes, -, is, -⟩ := settle_spec b r told j now
  rw [settled, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at is
  obtain ⟨rfl, rfl, rfl⟩ := is
  have new := matched_spec b r told j now
  obtain ⟨length, each_loss, -, each_candidate, -, -⟩ :=
    matchAll_spec (told j) now (r.losses j) 0 ((r.acquisitions j).map b.candidate)
  obtain ⟨losses, acquisitions, each⟩ := accounted
  unfold matched at new ⊢
  generalize matchAll (told j) now 0 (r.losses j) ((r.acquisitions j).map b.candidate) = res at *
  simp only [Nat.zero_add] at each_loss
  -- Each loss and acquisition of the register, as settling leaves it.
  have loss_after : ∀ i (l₀ : Loss (Holder Person Account Security) Security Wrapper), (r.losses j)[i]? = some l₀ →
      res.2.1[i]? = some (l₀.take (Match.sharesFor res.1 i)) :=
    fun i l₀ found => (each_loss i l₀ found).2.1
  have acquisition_after : ∀ k (a₀ : Acquisition Person Account Security), (r.acquisitions j)[k]? = some a₀ →
      ((r.acquisitions j).mapIdx fun i a => a.use (Match.usedOf res.1 i))[k]? = some (a₀.use (Match.usedOf res.1 k)) :=
    fun k a₀ found => by simp [List.getElem?_mapIdx, found]
  refine ⟨fun i l found => ?_, fun k a found => ?_, fun m mem => ?_⟩
  · simp only [Function.update_self] at found
    obtain ⟨l₀, found₀⟩ : ∃ l₀, (r.losses j)[i]? = some l₀ := by
      have := (List.getElem_of_getElem? found).1
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [loss_after i l₀ found₀, Option.some.injEq] at found
    subst found
    obtain ⟨fits, -, amount⟩ := each_loss i l₀ found₀
    obtain ⟨shares₀, amount₀⟩ := losses i l₀ found₀
    have := Loss.div_mono l₀.amount l₀.shares (Nat.le_add_right l₀.matched (Match.sharesFor res.1 i))
    simp only [Match.sharesFor_append, Match.amountFor_append, Loss.take_matched, Loss.take_amount,
      Loss.take_shares, Nat.min_eq_left fits]
    omega
  · simp only [Function.update_self, List.getElem?_mapIdx, Option.map_eq_some_iff] at found
    obtain ⟨a₀, found₀, rfl⟩ := found
    obtain ⟨-, le⟩ := each_candidate k (b.candidate a₀) (by simp [found₀])
    have := a₀.used_le
    simp only [candidate] at le
    rw [Match.usedOf_append, acquisitions k a₀ found₀, Acquisition.use_used a₀ _ (by omega)]
  · simp only [Function.update_self]
    rcases List.mem_append.mp mem with old | new_match
    · obtain ⟨l₀, a₀, found_l, found_a, rest⟩ := each m old
      exact ⟨_, _, loss_after _ _ found_l, acquisition_after _ _ found_a, rest⟩
    · obtain ⟨l₀, a₀, found_l, found_a, account, slot, denied, -, -, eligible⟩ := new m new_match
      obtain ⟨within, within', -⟩ := (Replacing.replaces_iff _ _ _ _).mp (by
        simp only [Loss.replacedBy, Bool.and_eq_true] at eligible
        exact eligible.1.1)
      exact ⟨_, _, loss_after _ _ found_l, acquisition_after _ _ found_a, account, slot, denied, within, within'⟩

variable [FinEnum Jurisdiction]

/-- A dated trade: every country settles on its date, then it is made. -/
def trade (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (date : Date)
    (t : Trade Jurisdiction Account Security) :
    Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security Wrapper ×
      List (Op Jurisdiction Person Account Security)) :=
  (settleAll told date (FinEnum.toList Jurisdiction) b r).bind fun (b', r', ops) =>
    (make b' r' law date t).map fun (b'', r'', more) => (b'', r'', ops ++ more)

/-- A dated history of trades in one tax year, in date order, under that year's
law: each trade in turn. Refused if any trade is. -/
def runTrades (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) :
    List (Date × Trade Jurisdiction Account Security) → Books Jurisdiction Person Account Security Wrapper →
      Register Jurisdiction Person Account Security Wrapper →
      Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security Wrapper ×
        List (Op Jurisdiction Person Account Security))
  | [], b, r => some (b, r, [])
  | (date, t) :: rest, b, r => (trade b r law told date t).bind fun (b', r', ops) =>
      (runTrades law told rest b' r').map fun (b'', r'', more) => (b'', r'', ops ++ more)


/-! ### Over a history of trades -/

omit [FinEnum Jurisdiction] in
/-- Settling in each country in turn leaves the holdings as they were, and
records what its matches report. -/
theorem settleAll_recorded (told : Jurisdiction → Matching (Holder Person Account Security) Security) (now : Date) :
    ∀ (js : List Jurisdiction) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (r r' : Register Jurisdiction Person Account Security Wrapper) (ops : List (Op Jurisdiction Person Account Security)),
      settleAll told now js b r = some (b', r', ops) → Recorded b b' r r' ops ∧ b'.holdings = b.holdings
  | [], b, b', r, r', ops, settled => by
    simp only [settleAll, Option.some.injEq, Prod.mk.injEq] at settled
    obtain ⟨rfl, rfl, rfl⟩ := settled
    exact ⟨⟨0, rfl, fun _ _ => ⟨[], by simp, by simp⟩, fun _ => ⟨[], by simp⟩⟩, rfl⟩
  | j :: rest, b, b', r, r', ops, settled => by
    simp only [settleAll, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at settled
    obtain ⟨b₁, r₁, ops₁, first, b₂, r₂, more, later, rfl, rfl, rfl⟩ := settled
    obtain ⟨recorded, holdings⟩ := settleAll_recorded told now rest b₁ b₂ r₁ r₂ more later
    obtain ⟨_, _, -, is, same, -⟩ := settle_spec b r told j now
    rw [first, Option.some.injEq, Prod.mk.injEq] at is
    exact ⟨(settle_recorded b b₁ r r₁ told j now ops₁ first).trans recorded, holdings.trans (is.1 ▸ same)⟩

/-- **The record is the books' realized gain**, trade by trade: settling in
every country, then the trade. -/
theorem trade_recorded (b b' : Books Jurisdiction Person Account Security Wrapper)
    (r r' : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (date : Date)
    (t : Trade Jurisdiction Account Security) (ops : List (Op Jurisdiction Person Account Security))
    (traded : trade b r law told date t = some (b', r', ops)) : Recorded b b' r r' ops := by
  simp only [trade, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at traded
  obtain ⟨b₁, r₁, ops₁, settled, b₂, r₂, more, made, rfl, rfl, rfl⟩ := traded
  exact (settleAll_recorded told date _ b b₁ r r₁ ops₁ settled).1.trans (make_recorded b₁ b₂ r₁ r₂ law date t more made)

/-- **The record is the books' realized gain**, over any dated history of
trades: for each country and member, the record grows by gains that add up to
exactly what the history the books ran reports that member realizing: every
sale's, and every matched loss realized back. So none is lost or counted
twice in giving each its account and its date (`make_recorded`,
`settle_recorded`). -/
theorem runTrades_recorded (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) :
    ∀ (trades : List (Date × Trade Jurisdiction Account Security)) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (r r' : Register Jurisdiction Person Account Security Wrapper) (ops : List (Op Jurisdiction Person Account Security)),
      runTrades law told trades b r = some (b', r', ops) → Recorded b b' r r' ops
  | [], b, b', r, r', ops, ran => by
    simp only [runTrades, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨0, rfl, fun _ _ => ⟨[], by simp, by simp⟩, fun _ => ⟨[], by simp⟩⟩
  | (date, t) :: rest, b, b', r, r', ops, ran => by
    simp only [runTrades, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at ran
    obtain ⟨b₁, r₁, ops₁, traded, b₂, r₂, more, later, rfl, rfl, rfl⟩ := ran
    exact (trade_recorded b b₁ r r₁ law told date t ops₁ traded).trans (runTrades_recorded law told rest b₁ b₂ r₁ r₂ more later)

omit [FinEnum Jurisdiction] in
/-- Settling in each country in turn keeps country `j`'s register accounted
for, by the log with the matches `j` makes added. -/
theorem settleAll_accountedFor (told : Jurisdiction → Matching (Holder Person Account Security) Security) (now : Date)
    (j : Jurisdiction) :
    ∀ (js : List Jurisdiction) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (r r' : Register Jurisdiction Person Account Security Wrapper) (ops : List (Op Jurisdiction Person Account Security))
      (log : List (Match (Holder Person Account Security))),
      settleAll told now js b r = some (b', r', ops) → r.AccountedFor b.holdings.wrapper j log →
        ∃ ms, r'.AccountedFor b.holdings.wrapper j (log ++ ms)
  | [], b, b', r, r', ops, log, settled, accounted => by
    simp only [settleAll, Option.some.injEq, Prod.mk.injEq] at settled
    obtain ⟨rfl, rfl, rfl⟩ := settled
    exact ⟨[], by simpa using accounted⟩
  | j' :: rest, b, b', r, r', ops, log, settled, accounted => by
    simp only [settleAll, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at settled
    obtain ⟨b₁, r₁, ops₁, first, b₂, r₂, more, later, rfl, rfl, rfl⟩ := settled
    have holdings := (settleAll_recorded told now [j'] b b₁ r r₁ ops₁ (by simp [settleAll, first])).2
    obtain ⟨ms, accounted₁⟩ : ∃ ms, r₁.AccountedFor b.holdings.wrapper j (log ++ ms) := by
      by_cases same : j' = j
      · subst same
        exact ⟨_, settle_accountedFor b b₁ r r₁ told j' now ops₁ first log accounted⟩
      · obtain ⟨_, _, -, is, -⟩ := settle_spec b r told j' now
        rw [first, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at is
        obtain ⟨-, rfl, -⟩ := is
        exact ⟨[], by simpa using accounted.congr (by simp [Ne.symm same]) (by simp [Ne.symm same])⟩
    obtain ⟨more, accounted₂⟩ := settleAll_accountedFor told now j rest b₁ b₂ r₁ r₂ _ (log ++ ms) later
      (by rw [holdings]; exact accounted₁)
    exact ⟨ms ++ more, by rw [holdings] at accounted₂; simpa using accounted₂⟩

omit [FinEnum Jurisdiction] [DecidableEq Jurisdiction] in
/-- Making a trade keeps every country's register accounted for: a new loss has
nothing matched, a new acquisition nothing used, and no match names either. -/
theorem make_accountedFor (b b' : Books Jurisdiction Person Account Security Wrapper)
    (r r' : Register Jurisdiction Person Account Security Wrapper) (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (date : Date) (t : Trade Jurisdiction Account Security) (ops : List (Op Jurisdiction Person Account Security))
    (made : make b r law date t = some (b', r', ops)) (wrapper : Account → Wrapper) (j : Jurisdiction)
    (log : List (Match (Holder Person Account Security))) (accounted : r.AccountedFor wrapper j log) :
    r'.AccountedFor wrapper j log := by
  cases t with
  | acquire account security shares paid cost =>
    simp only [make] at made
    split at made
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at made
      obtain ⟨_, _, -, -, rfl, -⟩ := made
      exact accounted.append [] _ (by simp)
        (by simp only [arrivals, List.mem_map]; rintro a ⟨_, -, rfl⟩; rfl) _ (by simp) rfl
    · cases made
  | sell account slot shares paid proceeds =>
    simp only [make, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at made
    obtain ⟨held, -, _, _, -, -, rfl, -⟩ := made
    exact accounted.append _ [] (by
        simp only [lossesOf, List.mem_filterMap]
        rintro l ⟨_, -, found⟩
        split at found <;> cases found
        rfl) (by simp) _ rfl (by simp)

/-- **Every deferral is tied to the sale it came from**, over any history. If a
log of matches accounts for country `j`'s register at the start, then some
log that extends it by the matches the history makes accounts for it at the
end (`Register.AccountedFor`): every match names its sale and its
acquisition, each loss's matched shares and matched loss are exactly what the
log takes, each acquisition's used shares too, and each match is within the
period of its sale and denied exactly when the sale's country shelters the
replacement. So, by `Register.AccountedFor.bounded`, no deferral ever exceeds
the loss of the sale it came from, and each share is matched at most once. -/
theorem runTrades_accountedFor (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (j : Jurisdiction) :
    ∀ (trades : List (Date × Trade Jurisdiction Account Security)) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (r r' : Register Jurisdiction Person Account Security Wrapper) (ops : List (Op Jurisdiction Person Account Security))
      (log : List (Match (Holder Person Account Security))),
      runTrades law told trades b r = some (b', r', ops) → r.AccountedFor b.holdings.wrapper j log →
        ∃ ms, r'.AccountedFor b.holdings.wrapper j (log ++ ms)
  | [], b, b', r, r', ops, log, ran, accounted => by
    simp only [runTrades, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨[], by simpa using accounted⟩
  | (date, t) :: rest, b, b', r, r', ops, log, ran, accounted => by
    simp only [runTrades, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at ran
    obtain ⟨_, _, ops₁, traded, b₂, r₂, more, later, rfl, rfl, rfl⟩ := ran
    simp only [trade, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at traded
    obtain ⟨b₀, r₀, ops₀, settled, b₁, r₁, made_ops, made, rfl, rfl, rfl⟩ := traded
    obtain ⟨ms, accounted₀⟩ := settleAll_accountedFor told date j _ b b₀ r r₀ ops₀ log settled accounted
    have holdings := (settleAll_recorded told date _ b b₀ r r₀ ops₀ settled).2
    obtain ⟨changes, ran₁, -⟩ := make_recorded b₀ b₁ r₀ r₁ law date t made_ops made
    have wrapper : b₁.holdings.wrapper = b.holdings.wrapper := by
      rw [wrapper_run b₀ b₁ made_ops changes ran₁, holdings]
    obtain ⟨more, accounted₂⟩ := runTrades_accountedFor law told j rest b₁ b₂ r₁ r₂ _ (log ++ ms) later
      (by rw [wrapper]; exact make_accountedFor b₀ b₁ r₀ r₁ law date t made_ops made _ j _ accounted₀)
    exact ⟨ms ++ more, by rw [wrapper] at accounted₂; simpa using accounted₂⟩


/-! ### What a history of trades runs -/

/-- What a trade runs on the books, on `date`. -/
def Trade.op (date : Date) : Trade Jurisdiction Account Security → Op Jurisdiction Person Account Security
  | .acquire account security shares paid cost => .acquire account security date shares paid cost
  | .sell account slot shares paid proceeds => .sell account slot shares paid proceeds

omit [FinEnum Jurisdiction] in
/-- Settling runs only denials and deferrals. -/
theorem settleAll_ops (told : Jurisdiction → Matching (Holder Person Account Security) Security) (now : Date) :
    ∀ (js : List Jurisdiction) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (r r' : Register Jurisdiction Person Account Security Wrapper) (ops : List (Op Jurisdiction Person Account Security)),
      settleAll told now js b r = some (b', r', ops) →
      ∀ op ∈ ops, (∃ j member amount, op = .deny j member amount) ∨
        ∃ j seller acquirer key amount, op = .defer j seller acquirer key amount
  | [], b, b', r, r', ops, settled => by
    simp only [settleAll, Option.some.injEq, Prod.mk.injEq] at settled
    obtain ⟨-, -, rfl⟩ := settled
    simp
  | j :: rest, b, b', r, r', ops, settled => by
    simp only [settleAll, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at settled
    obtain ⟨b₁, r₁, ops₁, first, b₂, r₂, more, later, rfl, rfl, rfl⟩ := settled
    intro op mem
    rcases List.mem_append.mp mem with here | there
    · obtain ⟨_, _, -, is, -⟩ := settle_spec b r told j now
      rw [first, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at is
      obtain ⟨-, -, rfl⟩ := is
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp here
      unfold matchOp
      split
      · exact .inl ⟨_, _, _, rfl⟩
      · exact .inr ⟨_, _, _, _, _, rfl⟩
    · exact settleAll_ops told now rest b₁ b₂ r₁ r₂ more later op there

omit [FinEnum Jurisdiction] in
/-- Settling is never refused. -/
theorem settleAll_isSome (told : Jurisdiction → Matching (Holder Person Account Security) Security) (now : Date) :
    ∀ (js : List Jurisdiction) (b : Books Jurisdiction Person Account Security Wrapper)
      (r : Register Jurisdiction Person Account Security Wrapper), (settleAll told now js b r).isSome
  | [], b, r => rfl
  | j :: rest, b, r => by
    obtain ⟨after, _, -, is, -⟩ := settle_spec b r told j now
    have := settleAll_isSome told now rest after
    simp only [settleAll, is, Option.bind_some, Option.isSome_map]
    exact this _

/-- **A history of trades runs only its trades and its matches**: each
operation is a denial or a deferral, or the operation of one of its trades on
its date. -/
theorem runTrades_ops (law : Laws Jurisdiction Person Wrapper Status Rates year)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) :
    ∀ (trades : List (Date × Trade Jurisdiction Account Security)) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (r r' : Register Jurisdiction Person Account Security Wrapper) (ops : List (Op Jurisdiction Person Account Security)),
      runTrades law told trades b r = some (b', r', ops) →
      ∀ op ∈ ops, (∃ j member amount, op = .deny j member amount) ∨
        (∃ j seller acquirer key amount, op = .defer j seller acquirer key amount) ∨
        ∃ t ∈ trades, op = Trade.op t.1 t.2
  | [], b, b', r, r', ops, ran => by
    simp only [runTrades, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨-, -, rfl⟩ := ran
    simp
  | (date, t) :: rest, b, b', r, r', ops, ran => by
    simp only [runTrades, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at ran
    obtain ⟨b₁, r₁, ops₁, traded, b₂, r₂, more, later, rfl, rfl, rfl⟩ := ran
    simp only [trade, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at traded
    obtain ⟨b₀, r₀, ops₀, settled, _, _, made_ops, made, rfl, rfl, rfl⟩ := traded
    intro op mem
    rcases List.mem_append.mp mem with mine | there
    · rcases List.mem_append.mp mine with settling | making
      · rcases settleAll_ops told date _ b b₀ r r₀ ops₀ settled op settling with deny | defer
        · exact .inl deny
        · exact .inr (.inl defer)
      · refine .inr (.inr ⟨(date, t), List.mem_cons_self, ?_⟩)
        cases t with
        | acquire account security shares paid cost =>
          simp only [make] at made
          split at made
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at made
            obtain ⟨_, _, -, -, -, rfl⟩ := made
            simpa [Trade.op] using making
          · cases made
        | sell account slot shares paid proceeds =>
          simp only [make, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at made
          obtain ⟨_, -, _, _, -, -, -, rfl⟩ := made
          simpa [Trade.op] using making
    · rcases runTrades_ops law told rest _ _ _ _ more later op there with deny | defer | ⟨t', mem', rfl⟩
      · exact .inl deny
      · exact .inr (.inl defer)
      · exact .inr (.inr ⟨t', List.mem_cons_of_mem _ mem', rfl⟩)

end Merrillfront.Books

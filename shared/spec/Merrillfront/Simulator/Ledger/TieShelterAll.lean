module

public import Merrillfront.Simulator.Ledger.TieShelter
public import Merrillfront.Simulator.Ledger.TieExecute

/-!
# Every sheltered sale and purchase of a basket runs

The sales and purchases that move a basket's money through the tax-sheltered accounts, a group at
a time: each group is a number of shares of one security in one account.

* Section 1: a list of sales paid as the specification pays them (`PaidList`), their proceeds
  (`proceeds_paidList`), and two such lists, of sales that share no account and security, put
  together (`PaidList.append`).
* Section 2: the sales of one group with their proceeds (`groupSells`), and that they are paid as the
  specification pays them.
* Section 3: the sales of all the groups (`shelterSales`) run, and are paid as the specification pays
  them (`shelter_sells`).
* Section 4: the purchases all run when each account holds the cash for its own (`shelter_buys`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieShelterAll

open Merrillfront Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Posts Merrillfront.Simulator.Ledger.Execute
  Merrillfront.Simulator.Ledger.TieShelter

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-! ## 1. Sales paid as the specification pays them -/

/-- **Sales paid as the basket pays them**, their blocks read in the household's books: each sale
is of a block of some security and is paid its part of the order of that security from its account,
the order being all the list sells of it. -/
def PaidList (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ)
    (charges : Fin N → Sec → ℕ) (l : List (Sell (Fin N) × ℕ)) : Prop :=
  ∀ pre x post, l = pre ++ x :: post → ∃ sec, h.sold x.1 = some sec ∧
    x.2 = specPart (price sec) (charges x.1.account sec) (h.soldOf x.1.account sec (l.map (·.1)))
      (h.soldOf x.1.account sec (pre.map (·.1))) x.1.shares

omit [DecidableEq J] in
/-- **Sales paid as the basket pays them are what it pays them**: the specification's proceeds of
the sales are the amounts they are paid. -/
theorem proceeds_paidList (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ)
    (charges : Fin N → Sec → ℕ) (l : List (Sell (Fin N) × ℕ))
    (paid : PaidList h price charges l) :
    h.proceeds price charges (l.map (·.1)) [] (l.map (·.1)) = l.map (·.2) := by
  suffices key : ∀ rest pre, l = pre ++ rest →
      h.proceeds price charges (l.map (·.1)) (pre.map (·.1)) (rest.map (·.1)) = rest.map (·.2) from
    key l [] rfl
  intro rest
  induction rest with
  | nil => intro pre _; rfl
  | cons p rest ih =>
    intro pre e
    obtain ⟨sec, hs, hp⟩ := paid pre p rest e
    have tail := ih (pre ++ [p]) (by simp [e])
    simp only [List.map_cons, Household.proceeds, List.map_append, List.map_nil] at tail ⊢
    rw [tail]
    congr 1
    rw [hp]
    simp only [Household.sale, hs, specPart]

omit [DecidableEq J] in
/-- Sales none of which is from `a` of `sec` sell none of it. -/
theorem soldOf_zero (h : Household J P (Fin N) Sec W Status Item Carry) (a : Fin N) (sec : Sec)
    (l : List (Sell (Fin N))) (none : ∀ y ∈ l, ¬(y.account = a ∧ h.sold y = some sec)) :
    h.soldOf a sec l = 0 := by
  unfold Household.soldOf
  rw [List.filter_eq_nil_iff.mpr (fun y m => by simpa using none y m)]
  rfl

omit [DecidableEq J] in
/-- Sales all of which are from `a` of `sec` sell what their shares add up to. -/
theorem soldOf_all (h : Household J P (Fin N) Sec W Status Item Carry) (a : Fin N) (sec : Sec)
    (l : List (Sell (Fin N))) (all : ∀ y ∈ l, y.account = a ∧ h.sold y = some sec) :
    h.soldOf a sec l = (l.map (·.shares)).sum := by
  unfold Household.soldOf
  rw [List.filter_eq_self.mpr (fun y m => by simpa using all y m)]

omit [DecidableEq J] in
/-- **Two lists of paid sales, none of one from an account and security the other sells from, are
paid as the basket pays them put together.** -/
theorem PaidList.append {h : Household J P (Fin N) Sec W Status Item Carry} {price : Sec → ℕ}
    {charges : Fin N → Sec → ℕ} {l1 l2 : List (Sell (Fin N) × ℕ)}
    (p1 : PaidList h price charges l1) (p2 : PaidList h price charges l2)
    (apart : ∀ x ∈ l1, ∀ y ∈ l2, x.1.account = y.1.account → h.sold x.1 = h.sold y.1 → False) :
    PaidList h price charges (l1 ++ l2) := by
  intro pre x post e
  have late : ∀ a', pre = l1 ++ a' → l2 = a' ++ x :: post → ∃ sec, h.sold x.1 = some sec ∧
      x.2 = specPart (price sec) (charges x.1.account sec)
        (h.soldOf x.1.account sec ((l1 ++ l2).map (·.1)))
        (h.soldOf x.1.account sec (pre.map (·.1))) x.1.shares := by
    intro a' hpre hl2
    obtain ⟨sec, hs, hx⟩ := p2 a' x post hl2
    have xm : x ∈ l2 := by rw [hl2]; simp
    refine ⟨sec, hs, ?_⟩
    have z1 : h.soldOf x.1.account sec (l1.map (·.1)) = 0 := by
      refine soldOf_zero h _ _ _ fun y m hy => ?_
      obtain ⟨y', ym, rfl⟩ := List.mem_map.mp m
      exact apart y' ym x xm hy.1 (hy.2.trans hs.symm)
    rw [hx, hpre]
    simp only [List.map_append, Household.soldOf_append, z1, Nat.zero_add]
  have early : ∀ c', l1 = pre ++ x :: c' → post = c' ++ l2 → ∃ sec, h.sold x.1 = some sec ∧
      x.2 = specPart (price sec) (charges x.1.account sec)
        (h.soldOf x.1.account sec ((l1 ++ l2).map (·.1)))
        (h.soldOf x.1.account sec (pre.map (·.1))) x.1.shares := by
    intro c' hl1 hpost
    obtain ⟨sec, hs, hx⟩ := p1 pre x c' hl1
    have xm : x ∈ l1 := by rw [hl1]; simp
    refine ⟨sec, hs, ?_⟩
    have z2 : h.soldOf x.1.account sec (l2.map (·.1)) = 0 := by
      refine soldOf_zero h _ _ _ fun y m hy => ?_
      obtain ⟨y', ym, rfl⟩ := List.mem_map.mp m
      exact apart x xm y' ym hy.1.symm (hs.trans hy.2.symm)
    rw [hx]
    simp only [List.map_append, Household.soldOf_append, z2, Nat.add_zero]
  rcases List.append_eq_append_iff.mp e with ⟨a', hpre, hl2⟩ | ⟨c', hl1, hpost⟩
  · exact late a' hpre hl2
  · cases c' with
    | nil =>
      exact late [] (by simpa using hl1.symm) (by simpa using hpost.symm)
    | cons y c'' =>
      simp only [List.cons_append, List.cons.injEq] at hpost
      obtain ⟨rfl, hpost⟩ := hpost
      exact early c'' hl1 hpost

/-! ## 2. The sales of one group -/

/-- **The pairs of one group with their proceeds**: the sale of each (slot, shares) pair out of the
account `a`, paid what the shares sold through it are worth at the quote `q` less what those sold
before it were; `before` is the shares sold by the pairs before. -/
def groupSells (a : Fin N) (q : ℕ) : ℕ → List (ℕ × ℕ) → List (Sell (Fin N) × ℕ)
  | _, [] => []
  | before, (slot, sh) :: rest =>
    (⟨a, slot, sh⟩, Share.value (before + sh) q - Share.value before q) :: groupSells a q (before + sh) rest

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- **The group's pairs with their proceeds, as operations, are the sales of the pairs.** -/
theorem groupSells_ops (a : Fin N) (q : ℕ) (ex : J → ℕ → ℕ) (before : ℕ) (ps : List (ℕ × ℕ)) :
    ((groupSells a q before ps).map (fun x => Books.Op.sell x.1.account x.1.slot x.1.shares x.2 ex) :
      List (Books.Op J P (Fin N) Sec)) = sellsFrom a q ex before ps := by
  induction ps generalizing before with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨slot, sh⟩ := p
    simp only [groupSells, sellsFrom, List.map_cons, ih]

/-- Each sale of a group is of one of its pairs, out of its account. -/
theorem groupSells_mem (a : Fin N) (q : ℕ) :
    ∀ (before : ℕ) (ps : List (ℕ × ℕ)) (x : Sell (Fin N) × ℕ),
      x ∈ groupSells a q before ps → ∃ p ∈ ps, x.1 = ⟨a, p.1, p.2⟩
  | _, [], x, m => by simp [groupSells] at m
  | before, (slot, sh) :: ps, x, m => by
    simp only [groupSells, List.mem_cons] at m
    rcases m with rfl | m
    · exact ⟨(slot, sh), List.mem_cons_self, rfl⟩
    · obtain ⟨p, pm, e⟩ := groupSells_mem a q (before + sh) ps x m
      exact ⟨p, List.mem_cons_of_mem _ pm, e⟩

/-- Each sale of a group is paid what the shares sold through it are worth at the quote less what
those sold before it were. -/
theorem groupSells_pay (a : Fin N) (q : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (before : ℕ) (pre : List (Sell (Fin N) × ℕ)) (x : Sell (Fin N) × ℕ)
      (post : List (Sell (Fin N) × ℕ)), groupSells a q before ps = pre ++ x :: post →
      x.2 = Share.value (before + (pre.map fun y => y.1.shares).sum + x.1.shares) q -
        Share.value (before + (pre.map fun y => y.1.shares).sum) q
  | [], before, pre, x, post, e => by simp [groupSells] at e
  | (slot, sh) :: ps, before, pre, x, post, e => by
    rcases pre with _ | ⟨y, pre⟩
    · simp only [groupSells, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, -⟩ := e
      simp
    · simp only [groupSells, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := groupSells_pay a q ps (before + sh) pre x post e
      simpa [Nat.add_assoc] using this

/-- A run of sales leaves each block of the security it held, or empty. -/
theorem sellsFrom_blockSec (a : Fin N) (q : ℕ) (ex : J → ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (before : ℕ) (b b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      b.run (sellsFrom a q ex before ps) = some (b', k) →
      ∀ a' s sec, blockSec b' a' s = some sec → blockSec b a' s = some sec
  | [], before, b, b', k, hr => by
    simp only [sellsFrom, Books.run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact fun _ _ _ h => h
  | p :: ps, before, b, b', k, hr => by
    simp only [sellsFrom, Books.run, Books.step, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hr
    obtain ⟨b1, k1, hs, b2, k2, hr, rfl, -⟩ := hr
    exact fun a' s sec h' =>
      TieExecute.sell_blockSec hs a' s sec (sellsFrom_blockSec a q ex ps _ b1 b2 k2 hr a' s sec h')

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
/-- The sales of a group's pairs, without their proceeds, are the pairs out of its account. -/
theorem groupSells_fst (a : Fin N) (q : ℕ) :
    ∀ (before : ℕ) (ps : List (ℕ × ℕ)),
      (groupSells a q before ps).map (·.1) = ps.map fun p => (⟨a, p.1, p.2⟩ : Sell (Fin N))
  | _, [] => rfl
  | before, (slot, sh) :: ps => by
    simp only [groupSells, List.map_cons, groupSells_fst a q (before + sh) ps]

omit [DecidableEq P] in
/-- A slot that holds no block of `sec'` is passed over by the sales of `sec'`. -/
theorem takeFrom_skip (sec' : Sec) (x : Option (Block P Sec)) (rest : List (Option (Block P Sec)))
    (start n : ℕ) (skip : ∀ blk, x = some blk → blk.security ≠ sec') :
    takeFrom (x :: rest) sec' start n = takeFrom rest sec' (start + 1) n := by
  cases x with
  | none => rfl
  | some blk => simp [takeFrom, skip blk rfl]

omit [DecidableEq P] in
/-- **Changing a slot that holds no block of `sec'` to another such leaves the sales of `sec'`.** -/
theorem takeFrom_set_skip (sec' : Sec) :
    ∀ (l : List (Option (Block P Sec))) (i start n : ℕ) (y : Option (Block P Sec)),
      (∀ blk, l[i]? = some (some blk) → blk.security ≠ sec') → (∀ blk, y = some blk → blk.security ≠ sec') →
      takeFrom (l.set i y) sec' start n = takeFrom l sec' start n
  | [], _, _, _, _, _, _ => rfl
  | x :: rest, 0, start, n, y, hx, hy => by
    rw [List.set_cons_zero, takeFrom_skip sec' y rest start n hy,
      takeFrom_skip sec' x rest start n (fun blk e => hx blk (by simp [e]))]
  | x :: rest, i + 1, start, n, y, hx, hy => by
    rw [List.set_cons_succ]
    have hrest := takeFrom_set_skip sec' rest i (start + 1) n y (fun blk e => hx blk (by simpa using e)) hy
    cases x with
    | none => simp only [takeFrom]; exact hrest
    | some blk =>
      simp only [takeFrom]
      split_ifs
      · rw [takeFrom_set_skip sec' rest i (start + 1) _ y (fun blk e => hx blk (by simpa using e)) hy]
      · exact hrest

/-- **Sales out of blocks of `sec` leave the sales of another security `sec'`**: the account's slots
are read for `sec'` as they were. -/
theorem sellsFrom_takeFrom (a : Fin N) (q : ℕ) (ex : J → ℕ → ℕ) (sec sec' : Sec) (ne : sec ≠ sec') :
    ∀ (ps : List (ℕ × ℕ)) (before : ℕ) (b b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      b.run (sellsFrom a q ex before ps) = some (b', k) →
      (∀ p ∈ ps, ∀ blk, (b.holdings.lots a)[p.1]? = some (some blk) → blk.security = sec) →
      ∀ start n, takeFrom (b'.holdings.lots a) sec' start n = takeFrom (b.holdings.lots a) sec' start n
  | [], before, b, b', k, hr, _ => by
    simp only [sellsFrom, Books.run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact fun _ _ => rfl
  | (slot, sh) :: ps, before, b, b', k, hr, hsec => by
    simp only [sellsFrom, Books.run, Books.step, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hr
    obtain ⟨b1, k1, hs, b2, k2, hr, rfl, -⟩ := hr
    obtain ⟨taking, taken, took, hh, -, -⟩ := sell_facts hs
    obtain ⟨held, -, found, -, -, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    have hheld : held.security = sec := hsec (slot, sh) List.mem_cons_self held found
    have lots1 : b1.holdings.lots a = (b.holdings.lots a).set slot (held.less sh) := by
      rw [hh]; simp [Holdings.deposit]
    have less_sec : ∀ blk, held.less sh = some blk → blk.security = sec := fun blk e => by
      rw [Holdings.security_less held sh e, hheld]
    have hsec1 : ∀ p ∈ ps, ∀ blk, (b1.holdings.lots a)[p.1]? = some (some blk) → blk.security = sec := by
      intro p mem blk e
      rw [lots1, List.getElem?_set] at e
      split_ifs at e with hp
      · simp only [Option.some.injEq] at e
        exact less_sec blk e
      · exact hsec p (List.mem_cons_of_mem _ mem) blk e
    intro start n
    rw [sellsFrom_takeFrom a q ex sec sec' ne ps _ b1 b2 k2 hr hsec1 start n, lots1]
    exact takeFrom_set_skip sec' _ slot start n _
      (fun blk e => by rw [hsec (slot, sh) List.mem_cons_self blk e]; exact ne)
      (fun blk e => by rw [less_sec blk e]; exact ne)

/-! ## 3. The sheltered sales -/

/-- **The sheltered sales of the groups**: for each group in turn, the shares it sells of its
security, taken out of its account's slots in slot order (`takeSells`), as read in the books `b`. -/
def shelterSales (b : Books J P (Fin N) Sec W) (sec : Fin N → Fin 2 → Sec) (n : Fin N → Fin 2 → ℕ)
    (gs : List (Fin N × Fin 2)) : List (Sell (Fin N)) :=
  gs.flatMap fun g => (takeSells (b.holdings.lots g.1) (sec g.1 g.2) (n g.1 g.2)).map fun p => ⟨g.1, p.1, p.2⟩

/-- **The sheltered sales run, and are paid as the specification pays them**, with what they leave. -/
theorem shelter_aux (sec : Fin N → Fin 2 → Sec) (q : Fin 2 → ℕ) (n : Fin N → Fin 2 → ℕ)
    (ex : J → ℕ → ℕ) (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ)
    (charges : Fin N → Sec → ℕ) :
    ∀ (gs : List (Fin N × Fin 2)) (b : Books J P (Fin N) Sec W),
      gs.Nodup → (∀ g ∈ gs, ∀ g' ∈ gs, g.1 = g'.1 → g.2 ≠ g'.2 → sec g.1 g.2 ≠ sec g'.1 g'.2) →
      (∀ g ∈ gs, n g.1 g.2 ≤ shareOf b g.1 (sec g.1 g.2)) →
      (∀ a slot s, Execute.blockSec b a slot = some s → Execute.blockSec h.books a slot = some s) →
      (∀ g ∈ gs, price (sec g.1 g.2) = q g.2) → (∀ g ∈ gs, charges g.1 (sec g.1 g.2) = 0) →
      ∃ (l : List (Sell (Fin N) × ℕ)) (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
        b.run (l.map fun x => Books.Op.sell x.1.account x.1.slot x.1.shares x.2 ex) = some (b', k) ∧
        PaidList h price charges l ∧
        (∀ x ∈ l, ∃ g ∈ gs, x.1.account = g.1 ∧ h.sold x.1 = some (sec g.1 g.2)) ∧
        (∀ a, b'.holdings.cash a = b.holdings.cash a +
          ((gs.filter (·.1 = a)).map fun g => Share.value (n g.1 g.2) (q g.2)).sum) ∧
        (∀ g ∈ gs, shareOf b' g.1 (sec g.1 g.2) + n g.1 g.2 = shareOf b g.1 (sec g.1 g.2)) ∧
        (∀ a, (∀ g ∈ gs, g.1 ≠ a) → b'.holdings.lots a = b.holdings.lots a) ∧
        b'.holdings.wrapper = b.holdings.wrapper ∧ b'.holdings.holding = b.holdings.holding ∧
        b'.pools = b.pools ∧
        (∀ c m k', (∀ g ∈ gs, ∀ slot, k' ≠ Key.of (b.pools c) b.holdings.wrapper g.1 slot (sec g.1 g.2)) →
          (b'.records c m).get k' = (b.records c m).get k') ∧
        (∀ a s', (∀ g ∈ gs, ¬(g.1 = a ∧ sec g.1 g.2 = s')) → shareOf b' a s' = shareOf b a s') ∧
        l.map (·.1) = shelterSales b sec n gs := by
  intro gs
  induction gs with
  | nil =>
    intro b _ _ _ _ _ _
    exact ⟨[], b, 0, by simp [Books.run], fun _ _ _ e => by simp at e,
      by simp, by simp, by simp, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl,
      fun _ _ _ => rfl, rfl⟩
  | cons g gs ih =>
    intro b hnd hdist hn hbs hq hc
    obtain ⟨hgn, hnd'⟩ := List.nodup_cons.mp hnd
    have hother : ∀ g' ∈ gs, g'.1 = g.1 → sec g'.1 g'.2 ≠ sec g.1 g.2 := by
      intro g' m e
      have ne : g'.2 ≠ g.2 := by
        intro e2
        have : g' = g := Prod.ext e e2
        exact hgn (this ▸ m)
      exact hdist g' (List.mem_cons_of_mem _ m) g List.mem_cons_self e ne
    obtain ⟨b1, k1, run1, cash1, sh1, oth1, lots1, wrap1, hold1, pools1, rec1⟩ :=
      sellsOps_run b g.1 (sec g.1 g.2) (q g.2) ex (n g.1 g.2) (hn g List.mem_cons_self)
    have hsame : ∀ a' s', (a' = g.1 → s' ≠ sec g.1 g.2) → shareOf b1 a' s' = shareOf b a' s' := by
      intro a' s' hc'
      by_cases ha : a' = g.1
      · subst ha
        exact oth1 s' (hc' rfl)
      · rw [shareOf_eq, shareOf_eq, lots1 a' ha]
    have mono1 : ∀ a' s' sc, Execute.blockSec b1 a' s' = some sc → Execute.blockSec b a' s' = some sc :=
      sellsFrom_blockSec _ _ _ _ _ _ _ _ run1
    obtain ⟨l2, b', k2, run2, paid2, mem2, cash2, shares2, lots2, wrap2, hold2, pools2, rec2, keep2, names2⟩ :=
      ih b1 hnd'
        (fun g' m g'' m' => hdist g' (List.mem_cons_of_mem _ m) g'' (List.mem_cons_of_mem _ m'))
        (fun g' m => by
          rw [hsame g'.1 (sec g'.1 g'.2) (fun e => hother g' m e)]
          exact hn g' (List.mem_cons_of_mem _ m))
        (fun a' s' sc hh => hbs a' s' sc (mono1 a' s' sc hh))
        (fun g' m => hq g' (List.mem_cons_of_mem _ m))
        (fun g' m => hc g' (List.mem_cons_of_mem _ m))
    have hl1 : (groupSells g.1 (q g.2) 0 (takeSells (b.holdings.lots g.1) (sec g.1 g.2) (n g.1 g.2))).map
        (fun x => Books.Op.sell x.1.account x.1.slot x.1.shares x.2 ex) =
        sellsOps g.1 (q g.2) ex (takeSells (b.holdings.lots g.1) (sec g.1 g.2) (n g.1 g.2)) :=
      groupSells_ops (P := P) (Sec := Sec) _ _ _ _ _
    have hmem1 : ∀ x ∈ groupSells g.1 (q g.2) 0
        (takeSells (b.holdings.lots g.1) (sec g.1 g.2) (n g.1 g.2)),
        x.1.account = g.1 ∧ h.sold x.1 = some (sec g.1 g.2) := by
      intro x m
      obtain ⟨p, pm, e⟩ := groupSells_mem _ _ _ _ x m
      obtain ⟨-, -, blk, found, hsec, -⟩ := takeFrom_mem _ _ _ _ p pm
      have hb : Execute.blockSec b g.1 p.1 = some (sec g.1 g.2) := by
        simp only [Nat.sub_zero] at found
        simp [Execute.blockSec, found, hsec]
      rw [e]
      exact ⟨rfl, hbs _ _ _ hb⟩
    have paid1 : PaidList h price charges (groupSells g.1 (q g.2) 0
        (takeSells (b.holdings.lots g.1) (sec g.1 g.2) (n g.1 g.2))) := by
      intro pre x post e
      have xm : x ∈ groupSells g.1 (q g.2) 0
          (takeSells (b.holdings.lots g.1) (sec g.1 g.2) (n g.1 g.2)) := by rw [e]; simp
      obtain ⟨hacc, hsold⟩ := hmem1 x xm
      refine ⟨sec g.1 g.2, hsold, ?_⟩
      have pay := groupSells_pay _ _ _ 0 pre x post e
      have allpre : ∀ y ∈ pre.map (·.1), y.account = g.1 ∧ h.sold y = some (sec g.1 g.2) := by
        intro y m
        obtain ⟨y', ym, rfl⟩ := List.mem_map.mp m
        exact hmem1 y' (by rw [e]; simp [ym])
      rw [hacc, soldOf_all h _ _ _ allpre, pay, hc g List.mem_cons_self, hq g List.mem_cons_self]
      simp [specPart, Household.borne, List.map_map, Function.comp_def]
    refine ⟨groupSells g.1 (q g.2) 0 (takeSells (b.holdings.lots g.1) (sec g.1 g.2) (n g.1 g.2)) ++ l2,
      b', k1 + k2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append, hl1]
      exact run_comp run1 run2
    · refine paid1.append paid2 ?_
      intro x xm y ym hacc hsold
      obtain ⟨hxa, hxs⟩ := hmem1 x xm
      obtain ⟨g', gm, hya, hys⟩ := mem2 y ym
      rw [hxs, hys] at hsold
      exact hother g' gm (by rw [← hya, ← hacc, hxa]) (Option.some.inj hsold).symm
    · intro x xm
      rcases List.mem_append.mp xm with m | m
      · exact ⟨g, List.mem_cons_self, hmem1 x m⟩
      · obtain ⟨g', gm, e⟩ := mem2 x m
        exact ⟨g', List.mem_cons_of_mem _ gm, e⟩
    · intro a'
      rw [cash2 a', cash1, List.filter_cons]
      by_cases ha : g.1 = a'
      · subst ha
        simp only [Function.update_self, decide_true, ite_true, List.map_cons, List.sum_cons]
        omega
      · simp [ha, Function.update_of_ne (Ne.symm ha)]
    · intro g' gm
      rcases List.mem_cons.mp gm with rfl | gm
      · have := keep2 g'.1 (sec g'.1 g'.2) (fun g'' m' hh => by
          exact hother g'' m' hh.1 hh.2)
        rw [this]
        exact sh1
      · rw [← hsame g'.1 (sec g'.1 g'.2) (fun e => hother g' gm e)]
        exact shares2 g' gm
    · intro a' hno
      rw [lots2 a' (fun g' m => hno g' (List.mem_cons_of_mem _ m)),
        lots1 a' (fun e => hno g List.mem_cons_self e.symm)]
    · rw [wrap2, wrap1]
    · rw [hold2, hold1]
    · rw [pools2, pools1]
    · intro c m k' hk
      rw [rec2 c m k' (fun g' gm slot => by
          rw [pools1, wrap1]; exact hk g' (List.mem_cons_of_mem _ gm) slot),
        rec1 c m k' (fun slot => hk g List.mem_cons_self slot)]
    · intro a' s' hno
      rw [keep2 a' s' (fun g' m => hno g' (List.mem_cons_of_mem _ m))]
      refine hsame a' s' fun ha hs => hno g List.mem_cons_self ⟨ha.symm, hs.symm⟩
    · rw [List.map_append, groupSells_fst, names2]
      simp only [shelterSales, List.flatMap_cons]
      congr 1
      refine List.flatMap_congr fun g' m => ?_
      by_cases e : g'.1 = g.1
      · have ne := hother g' m e
        have hblk : ∀ p ∈ takeSells (b.holdings.lots g.1) (sec g.1 g.2) (n g.1 g.2), ∀ blk,
            (b.holdings.lots g.1)[p.1]? = some (some blk) → blk.security = sec g.1 g.2 := by
          intro p pm blk found
          obtain ⟨-, -, blk', found', hsec', -⟩ := takeFrom_mem _ _ _ _ p pm
          simp only [Nat.sub_zero] at found'
          rw [found] at found'
          rw [Option.some.inj (Option.some.inj found'), hsec']
        have same := sellsFrom_takeFrom g.1 (q g.2) ex _ _ (Ne.symm ne) _ 0 b b1 k1 run1 hblk 0 (n g'.1 g'.2)
        simp only [takeSells, e] at same ⊢
        rw [same]
      · rw [lots1 g'.1 e]

/-- **The sheltered sales run, and are paid as the specification pays them.** Given groups of
shares, each a number of shares of one security in one account, no two the same, and no two in one
account of one security, each account holding the shares its groups sell, the sales are run in the
books `b` when the books' blocks are read, in the household's books, as they are in `b`; the
quotes are the groups', and the charges are nothing. The sales are paid as the specification pays
them, each is of a group's account and security, each account's cash grows by what its groups'
shares are worth, each group's security in its account falls by the shares sold, accounts with no
group keep their slots, registrations, holdings and pools are as they were, the records change
only under keys of the groups' securities, and the sales are the groups' (`shelterSales`). -/
theorem shelter_sells (sec : Fin N → Fin 2 → Sec) (q : Fin 2 → ℕ) (n : Fin N → Fin 2 → ℕ)
    (ex : J → ℕ → ℕ)
    (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (charges : Fin N → Sec → ℕ) :
    ∀ (gs : List (Fin N × Fin 2)) (b : Books J P (Fin N) Sec W),
      gs.Nodup → (∀ g ∈ gs, ∀ g' ∈ gs, g.1 = g'.1 → g.2 ≠ g'.2 → sec g.1 g.2 ≠ sec g'.1 g'.2) →
      (∀ g ∈ gs, n g.1 g.2 ≤ shareOf b g.1 (sec g.1 g.2)) →
      (∀ a slot s, Execute.blockSec b a slot = some s → Execute.blockSec h.books a slot = some s) →
      (∀ g ∈ gs, price (sec g.1 g.2) = q g.2) → (∀ g ∈ gs, charges g.1 (sec g.1 g.2) = 0) →
      ∃ (l : List (Sell (Fin N) × ℕ)) (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
        b.run (l.map fun x => Books.Op.sell x.1.account x.1.slot x.1.shares x.2 ex) = some (b', k) ∧
        PaidList h price charges l ∧
        (∀ x ∈ l, ∃ g ∈ gs, x.1.account = g.1 ∧ h.sold x.1 = some (sec g.1 g.2)) ∧
        (∀ a, b'.holdings.cash a = b.holdings.cash a +
          ((gs.filter (·.1 = a)).map fun g => Share.value (n g.1 g.2) (q g.2)).sum) ∧
        (∀ g ∈ gs, shareOf b' g.1 (sec g.1 g.2) + n g.1 g.2 = shareOf b g.1 (sec g.1 g.2)) ∧
        (∀ a, (∀ g ∈ gs, g.1 ≠ a) → b'.holdings.lots a = b.holdings.lots a) ∧
        b'.holdings.wrapper = b.holdings.wrapper ∧ b'.holdings.holding = b.holdings.holding ∧
        b'.pools = b.pools ∧
        (∀ c m k', (∀ g ∈ gs, ∀ slot, k' ≠ Key.of (b.pools c) b.holdings.wrapper g.1 slot (sec g.1 g.2)) →
          (b'.records c m).get k' = (b.records c m).get k') ∧
        l.map (·.1) = shelterSales b sec n gs := by
  intro gs b nd dist enough bs hq hc
  obtain ⟨l, b', k, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, -, r11⟩ :=
    shelter_aux sec q n ex h price charges gs b nd dist enough bs hq hc
  exact ⟨l, b', k, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩

/-! ## 4. The sheltered purchases -/

/-- **The sheltered purchases run** when each account holds the cash for its own: each account
pays what its purchases cost, its shares of each security rise by those bought, accounts with none
keep their slots, registrations, holdings and pools are as they were, and the records change only
under the keys of the new slots. -/
theorem shelter_buys (price : Sec → ℕ) (date : Date) (exch : J → ℕ → ℕ) :
    ∀ (bs : List (Buy (Fin N) Sec)) (b : Books J P (Fin N) Sec W),
      (∀ bu ∈ bs, 0 < bu.shares) →
      (∀ a, ((bs.filter (·.account = a)).map fun bu => Share.value bu.shares (price bu.security) + bu.charge).sum ≤
        b.holdings.cash a) →
      ∃ (b' : Books J P (Fin N) Sec W) (k : J → P → Change),
        b.run (bs.map fun bu => Books.Op.acquire bu.account bu.security date bu.shares
          (Share.value bu.shares (price bu.security) + bu.charge)
          (fun j => exch j (Share.value bu.shares (price bu.security) + bu.charge))) = some (b', k) ∧
        (∀ a, b'.holdings.cash a + ((bs.filter (·.account = a)).map fun bu =>
          Share.value bu.shares (price bu.security) + bu.charge).sum = b.holdings.cash a) ∧
        (∀ a s, shareOf b' a s = shareOf b a s +
          ((bs.filter fun bu => bu.account = a ∧ bu.security = s).map (·.shares)).sum) ∧
        (∀ a, (∀ bu ∈ bs, bu.account ≠ a) → b'.holdings.lots a = b.holdings.lots a) ∧
        b'.holdings.wrapper = b.holdings.wrapper ∧ b'.holdings.holding = b.holdings.holding ∧
        b'.pools = b.pools ∧
        (∀ c m k', (∀ bu ∈ bs, ∀ slot, k' ≠ Key.of (b.pools c) b.holdings.wrapper bu.account slot bu.security) →
          (b'.records c m).get k' = (b.records c m).get k') := by
  intro bs
  induction bs with
  | nil =>
    intro b _ _
    exact ⟨b, 0, by simp [Books.run], by simp, by simp, fun _ _ => rfl, rfl, rfl, rfl,
      fun _ _ _ _ => rfl⟩
  | cons bu bs ih =>
    intro b hpos hcash
    have pos := hpos bu List.mem_cons_self
    have hsum : ∀ a, (((bu :: bs).filter (·.account = a)).map fun bu =>
        Share.value bu.shares (price bu.security) + bu.charge).sum =
        (if bu.account = a then Share.value bu.shares (price bu.security) + bu.charge else 0) +
        ((bs.filter (·.account = a)).map fun bu =>
          Share.value bu.shares (price bu.security) + bu.charge).sum := by
      intro a
      by_cases e : bu.account = a <;> simp [e]
    have hsh : ∀ a s, (((bu :: bs).filter fun bu => bu.account = a ∧ bu.security = s).map (·.shares)).sum =
        (if bu.account = a ∧ bu.security = s then bu.shares else 0) +
        ((bs.filter fun bu => bu.account = a ∧ bu.security = s).map (·.shares)).sum := by
      intro a s
      by_cases e : bu.account = a ∧ bu.security = s <;> simp [e]
    have own := hcash bu.account
    rw [hsum] at own
    simp only [ite_true] at own
    obtain ⟨b1, k1, step1, cash1, sh1, oth1, lots1, wrap1, hold1, pools1, rec1⟩ :=
      acquire_runs b bu.account bu.security date bu.shares
        (Share.value bu.shares (price bu.security) + bu.charge)
        (fun j => exch j (Share.value bu.shares (price bu.security) + bu.charge)) pos (by omega)
    obtain ⟨b', k2, run2, cash2, shares2, lots2, wrap2, hold2, pools2, rec2⟩ :=
      ih b1 (fun bu' m => hpos bu' (List.mem_cons_of_mem _ m)) (by
        intro a
        have hc := hcash a
        rw [hsum] at hc
        rw [cash1]
        by_cases ha : bu.account = a
        · subst ha
          simp only [Function.update_self, ite_true] at hc ⊢
          omega
        · rw [Function.update_of_ne (Ne.symm ha)]
          simp only [ha, ite_false] at hc
          omega)
    refine ⟨b', k1 + k2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Books.run, step1, run2]
    · intro a
      rw [hsum]
      have c2 := cash2 a
      rw [cash1] at c2
      have hc := hcash a
      rw [hsum] at hc
      by_cases ha : bu.account = a
      · subst ha
        simp only [Function.update_self, ite_true] at c2 hc ⊢
        omega
      · rw [Function.update_of_ne (Ne.symm ha)] at c2
        simp only [ha, ite_false] at c2 hc ⊢
        omega
    · intro a s
      rw [shares2 a s, hsh]
      by_cases ha : bu.account = a
      · subst ha
        by_cases hs : bu.security = s
        · subst hs
          simp only [sh1, and_self, ite_true]
          omega
        · simp only [oth1 s (Ne.symm hs), hs, and_false, ite_false]
          omega
      · have : shareOf b1 a s = shareOf b a s := by
          rw [shareOf_eq, shareOf_eq, lots1 a (Ne.symm ha)]
        simp only [this, ha, false_and, ite_false]
        omega
    · intro a hno
      rw [lots2 a (fun bu' m => hno bu' (List.mem_cons_of_mem _ m)),
        lots1 a (fun e => hno bu List.mem_cons_self e.symm)]
    · rw [wrap2, wrap1]
    · rw [hold2, hold1]
    · rw [pools2, pools1]
    · intro c m k' hk
      rw [rec2 c m k' (fun bu' bm slot => by
          rw [pools1, wrap1]; exact hk bu' (List.mem_cons_of_mem _ bm) slot),
        rec1 c m k' (hk bu List.mem_cons_self _)]

end Merrillfront.Simulator.Ledger.TieShelterAll

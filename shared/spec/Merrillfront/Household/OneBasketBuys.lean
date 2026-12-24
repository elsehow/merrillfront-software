module

public import Merrillfront.Household.OneBasketBand
public import Merrillfront.Household.BrokerPurchases

/-!
# One basket: the purchases

What the household's rule buys once its sales are known (S19, S20): how spare
cash is split between the two funds (`Splits`), what each fund has to spend, and
how many shares that buys (`Purchased`): bonds first, each fund the most whole
shares its budget covers at the mark and the buying power covers with every
charge. Each has one answer, and the translated Rust gives it
(`split_spare_spec`, `purchases_spec`).

Not stated here: which funds may be bought, and what the buying power is.
`Household/OneBasketBuysExample.lean` works an invented household through it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open Merrillfront.BrokerCash.Native (outside_spec amount cost_spec price_spec clipped)
open books.broker_cash (Quote Charges Bought)

namespace Merrillfront.OneBasket

/-! ## Spare cash -/

/-- **How spare cash is split** (S19), in cents: to stock the least that brings the
household's stock to its target, or all of it when that is less; the rest to bonds. The
part of a fund that cannot be bought stays cash. -/
def Splits (household stock target spare : ℕ) (buysStock buysBonds : Prop)
    (toStock toBonds : ℕ) : Prop :=
  ∃ k, IsLeast {n | n = spare ∨ target * household ≤ 1000000 * (stock + n)} k ∧ k ≤ spare ∧
    (buysStock → toStock = k) ∧ (¬ buysStock → toStock = 0) ∧
    (buysBonds → toBonds = spare - k) ∧ (¬ buysBonds → toBonds = 0)

theorem splits_unique {household stock target spare : ℕ} {p q : Prop} {s b s' b' : ℕ}
    (h : Splits household stock target spare p q s b)
    (h' : Splits household stock target spare p q s' b') : s = s' ∧ b = b' := by
  obtain ⟨k, l, -, h1, h2, h3, h4⟩ := h
  obtain ⟨k', l', -, h1', h2', h3', h4'⟩ := h'
  obtain rfl := l.unique l'
  constructor
  · by_cases c : p
    · rw [h1 c, h1' c]
    · rw [h2 c, h2' c]
  · by_cases c : q
    · rw [h3 c, h3' c]
    · rw [h4 c, h4' c]

/-- **The split is that one**, for a target no more than the whole. It never fails. -/
theorem split_spare_spec (household stock : U64) (target : U32) (spare : U64)
    (buysStock buysBonds : Bool) (whole : target.val ≤ 1000000) :
    split_spare household stock target spare buysStock buysBonds ⦃ r =>
      Splits household.val stock.val target.val spare.val (buysStock = true) (buysBonds = true)
        r.1.val r.2.val ⦄ := by
  have m : books.basket.MILLION.val = 1000000 := by simp [books.basket.MILLION]
  have most := Nat.mul_le_mul_right household.val whole
  have lacking : (if stock < household then
        books.basket.outside household stock target books.basket.MILLION
      else ok 0#u64 : Result U64) ⦃ d =>
      IsLeast {n | target.val * household.val ≤ 1000000 * (stock.val + n)} d.val ⦄ := by
    split
    · rename_i lt
      have lt : stock.val < household.val := lt
      refine WP.spec_mono (outside_spec household stock target _ (by omega) (by omega)) ?_
      rintro d ⟨zero, low, -⟩
      rw [m] at zero
      by_cases short : 1000000 * stock.val < target.val * household.val
      · obtain ⟨l1, l2⟩ := low short
        refine ⟨l1, fun n hn => ?_⟩
        replace hn : target.val * household.val ≤ 1000000 * (stock.val + n) := hn
        omega
      · have z : d.val = 0 := zero.mpr ⟨by omega, by omega⟩
        rw [z]
        exact ⟨by show _ ≤ 1000000 * (stock.val + 0); omega, fun _ _ => Nat.zero_le _⟩
    · rename_i ge
      have ge : ¬ stock.val < household.val := ge
      simp only [WP.spec_ok]
      exact ⟨by show _ ≤ 1000000 * (stock.val + 0); omega, fun _ _ => Nat.zero_le _⟩
  unfold split_spare
  apply WP.spec_bind lacking
  rintro d ⟨reach, least⟩
  have first : (if spare < d then ok spare else ok d : Result U64) ⦃ k =>
      k.val = min spare.val d.val ⦄ := by
    split
    · rename_i l
      have : spare.val < d.val := l
      simp only [WP.spec_ok]; omega
    · rename_i l
      have : ¬ spare.val < d.val := l
      simp only [WP.spec_ok]; omega
  apply WP.spec_bind first
  intro k hk
  apply WP.spec_bind (U64.sub_spec (x := spare) (y := k) (by omega))
  rintro rest ⟨hr, -⟩
  have right : IsLeast {n | n = spare.val ∨ target.val * household.val ≤ 1000000 * (stock.val + n)}
      k.val := by
    constructor
    · by_cases c : spare.val ≤ d.val
      · exact Or.inl (by omega)
      · refine Or.inr ?_
        have : k.val = d.val := by omega
        rw [this]
        exact reach
    · rintro n (rfl | h)
      · omega
      · have := least h
        omega
  cases buysStock <;> cases buysBonds <;> simp only [Bool.false_eq_true, ite_true, ite_false,
    bind_ok, WP.spec_ok] <;>
    exact ⟨k.val, right, by omega, by simp, by simp, fun h => by first | omega | simp at h, by simp⟩

/-! ## What a purchase costs -/

/-- `x` in units of ten to minus `scale`, in units of ten to minus `places`: to the
nearest once, ties to even. -/
def inUnits (x scale places : ℕ) : ℕ :=
  if scale ≤ places then x * 10 ^ (places - scale) else nearest x (10 ^ (scale - places))

theorem scaled_eq {x scale places out : ℕ} (h : Rounding.Scaled x scale places false out) :
    out = inUnits x scale places := by
  unfold Rounding.Scaled at h
  unfold inUnits
  split <;> simp_all

/-- What `n` shares of a fund take of the buying power, in cents: the larger of their
worth at the mark and at the limit price, the commission and the spread allowance. -/
def costs (q : Quote) (c : Charges) (n : ℕ) : ℕ :=
  max (inUnits (n * q.mark.val) q.mark_scale.val 2) (n * q.limit.val) +
    inUnits (max c.minimum.val (c.per_share.val * n)) c.fee_scale.val 2 +
    inUnits (c.spread.val * n * q.mark.val) (c.spread_scale.val + q.mark_scale.val) 2

private theorem priced {q : Quote} {c : Charges} {n : U64} {row : books.broker_cash.Purchase}
    {s : U64} (h : books.broker_cash.price q c n = ok (some (row, s))) :
    amount row s = costs q c n.val := by
  have spec := price_spec q c n
  rw [h, WP.spec_ok] at spec
  obtain ⟨-, -, marked, limit, commission, spread, -⟩ := spec row s rfl
  rw [amount, scaled_eq marked, limit, scaled_eq commission, scaled_eq spread, costs]

/-- What a purchase of `n` shares costs: none cost nothing. -/
def bill (q : Quote) (c : Charges) (n : ℕ) : ℕ := if n = 0 then 0 else costs q c n

/-- **The most shares a fund's quote allows and the power covers**, and what they
cost. -/
private theorem size_most (power : U64) (q : Quote) (c : Charges) :
    books.broker_cash.size power q c ⦃ r => ∀ b, r = some b →
      IsGreatest {n | n ≤ q.most.val ∧ bill q c n ≤ power.val} b.shares.val ∧
      amount b.row b.spread = bill q c b.shares.val ⦄ := by
  unfold books.broker_cash.size
  split
  · simp
  rename_i nz
  have pos : 0 < q.limit.val := by
    rcases Nat.eq_zero_or_pos q.limit.val with z | p
    · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
    · exact p
  apply WP.spec_bind (U64.div_spec power (y := q.limit) (by omega))
  intro n hn
  have start : (if n > q.most then ok q.most else ok n : Result U64) ⦃ k =>
      k.val ≤ q.most.val ∧ ∀ v, k.val < v → v ≤ q.most.val → power.val < bill q c v ⦄ := by
    have past : ∀ v, n.val < v → power.val < bill q c v := by
      intro v hv
      rw [hn] at hv
      have := (Nat.div_lt_iff_lt_mul pos).mp hv
      have ge : v * q.limit.val ≤ costs q c v := by unfold costs; omega
      rw [bill, ite_eq_right (by omega)]
      omega
    split
    · simp only [WP.spec_ok]
      exact ⟨le_rfl, fun v h1 h2 => by omega⟩
    · rename_i l
      have : ¬ q.most.val < n.val := l
      simp only [WP.spec_ok]
      exact ⟨by omega, fun v h1 _ => past v h1⟩
  apply WP.spec_bind start
  rintro k ⟨le, dear⟩
  unfold books.broker_cash.size_loop
  apply loop.spec_decr_nat (measure := fun k : U64 => k.val)
    (inv := fun k : U64 => k.val ≤ q.most.val ∧
      ∀ v, k.val < v → v ≤ q.most.val → power.val < bill q c v)
  · rintro k ⟨le, dear⟩
    simp only [books.broker_cash.size_loop.body]
    split
    · rename_i p
      have p : 0 < k.val := by simpa using p
      obtain ⟨o, ho, -⟩ : ∃ o, books.broker_cash.price
          { security := q.security, mark := q.mark, mark_scale := q.mark_scale,
            limit := q.limit, most := q.most } c k = ok o ∧ True := by
        have := price_spec q c k
        cases e : books.broker_cash.price q c k with
        | ret o => exact ⟨o, rfl, trivial⟩
        | vis _ _ => rw [e] at this; simp at this
        | div => rw [e] at this; simp at this
      rw [ho]
      simp only [bind_ok]
      rcases o with _ | ⟨row, spread⟩
      · simp
      have cost_ : amount row spread = bill q c k.val := by
        rw [bill, ite_eq_right (by omega)]; exact priced ho
      simp only
      apply WP.spec_bind (cost_spec row spread)
      rintro (_ | total) ⟨ht, -⟩
      · simp
      have ht := ht total rfl
      simp only
      split
      · rename_i fits
        have fits : total.val ≤ power.val := fits
        simp only [WP.spec_ok]
        rintro b hb
        cases hb
        refine ⟨⟨⟨le, by show bill q c k.val ≤ power.val; omega⟩, fun v hv => ?_⟩, cost_⟩
        by_contra gt
        have := dear v (by simpa using gt) hv.1
        exact absurd hv.2 (by omega)
      · rename_i over
        have over : ¬ total.val ≤ power.val := over
        apply WP.spec_bind (U64.sub_spec (x := k) (y := 1#u64) (by scalar_tac))
        rintro k1 ⟨h1, -⟩
        replace h1 : k.val = k1.val + 1 := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, fun v h2 h3 => ?_⟩, by omega⟩
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h2) with e | l
        · have : v = k.val := by omega
          rw [this]; omega
        · exact dear v (by omega) h3
    · rename_i z
      have z : k.val = 0 := by
        have : ¬ 0 < k.val := by simpa using z
        omega
      simp only [WP.spec_ok]
      rintro b hb
      cases hb
      refine ⟨⟨⟨by simp, by simp [bill]⟩, fun v hv => ?_⟩, by simp [amount, bill]⟩
      by_contra gt
      have := dear v (by simp at gt; omega) hv.1
      exact absurd hv.2 (by omega)
  · exact ⟨le, dear⟩

/-! ## The two purchases -/

/-- A cent, in the unit of money of a worth: ten to minus 23 dollars. -/
abbrev cent : ℕ := 10 ^ 21

/-- What a share of a fund is worth at its mark. -/
def mark (q : Quote) : ℕ := inUnits q.mark.val q.mark_scale.val 23

/-- **What one fund buys** (S20): the most whole shares that `budget` covers at the
mark and `power` with every charge; nothing of a fund that cannot be bought. `paid` is
what they cost, and `over` what they leave of the budget: nothing, when the fund cannot
be bought, for its budget stays cash. -/
structure BuysMost (fund : Option Quote) (c : Charges) (budget power n paid over : ℕ) :
    Prop where
  barred : fund = none → n = 0 ∧ paid = 0 ∧ over = 0
  most : ∀ q, fund = some q →
    IsGreatest {k | k * mark q ≤ budget ∧ bill q c k ≤ power} n ∧
      paid = bill q c n ∧ over = budget - n * mark q

theorem buys_most_unique {fund : Option Quote} {c : Charges} {budget power n p v n' p' v' : ℕ}
    (h : BuysMost fund c budget power n p v) (h' : BuysMost fund c budget power n' p' v') :
    n = n' ∧ p = p' ∧ v = v' := by
  cases fund with
  | none =>
    obtain ⟨rfl, rfl, rfl⟩ := h.barred rfl
    obtain ⟨rfl, rfl, rfl⟩ := h'.barred rfl
    simp
  | some q =>
    obtain ⟨g, rfl, rfl⟩ := h.most q rfl
    obtain ⟨g', rfl, rfl⟩ := h'.most q rfl
    obtain rfl := g.unique g'
    simp

/-- Of the stock sold, what is for bonds: as much as the band asked. -/
def forBonds (s : Spend) : ℕ := min s.stock_sold.val (s.for_bonds.val * cent)

/-- **What a run buys** (S19, S20). Bonds first: with the stock sold for them and their
part of the spare cash, and leaving `set_aside` of the buying power. Then stock: with
everything else the review sold, its part of the spare cash, and what a whole share of
bonds left. `left` is the buying power after both. -/
def Purchased (s : Spend) (bonds stock : Option Quote) (c : Charges) (b k left : ℕ) : Prop :=
  ∃ paid over paid' over',
    BuysMost bonds c (forBonds s + s.cash_to_bonds.val * cent)
      (s.power.val - s.set_aside.val) b paid over ∧
    BuysMost stock c (s.stock_sold.val - forBonds s + s.bonds_sold.val + over +
      s.cash_to_stock.val * cent) (s.power.val - paid) k paid' over' ∧
    left + paid + paid' = s.power.val

/-- **There is one set of purchases.** -/
theorem purchased_unique {s : Spend} {bonds stock : Option Quote} {c : Charges}
    {b k l b' k' l' : ℕ} (h : Purchased s bonds stock c b k l)
    (h' : Purchased s bonds stock c b' k' l') : b = b' ∧ k = k' ∧ l = l' := by
  obtain ⟨p, v, p2, v2, h1, h2, h3⟩ := h
  obtain ⟨q, w, q2, w2, h1', h2', h3'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := buys_most_unique h1 h1'
  obtain ⟨rfl, rfl, rfl⟩ := buys_most_unique h2 h2'
  exact ⟨rfl, rfl, by omega⟩

/-- The shares of a purchase, none when there is none. -/
def sharesOf (b : Option Bought) : ℕ := (b.map (·.shares.val)).getD 0

private theorem buy_spec (fund : Option Quote) (budget : U128) (power : U64) (c : Charges) :
    buy fund budget power c ⦃ r => ∀ b over paid, r = some (b, over, paid) →
      BuysMost fund c budget.val power.val (sharesOf b) paid.val over.val ⦄ := by
  unfold buy
  cases fund with
  | none =>
    simp only [WP.spec_ok]
    rintro b over paid h
    cases h
    exact ⟨fun _ => by simp [sharesOf], by simp⟩
  | some q =>
    simp only
    apply WP.spec_bind (Rounding.units_spec q.mark q.mark_scale MONEY false)
    rintro (_ | each) he
    · simp
    have he : each.val = mark q := by
      have := scaled_eq (he each rfl)
      simpa [MONEY, mark] using this
    simp only
    split
    · simp
    rename_i nz
    have pos : 0 < each.val := by
      rcases Nat.eq_zero_or_pos each.val with z | p
      · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
      · exact p
    apply WP.spec_bind (U128.div_spec budget (y := each) (by omega))
    intro n hn
    simp only [lift, bind_ok]
    split
    · simp
    rename_i fits
    have fits : n.val ≤ U64.max := by
      have : ¬ (UScalar.cast .U128 core.num.U64.MAX).val < n.val := fits
      simp [core.num.U64.MAX, U64.rMax] at this
      simp [U64.max, U64.numBits]
      omega
    have cast_ := UScalar.cast_inBounds_spec .U64 n (by scalar_tac)
    rw [lift, WP.spec_ok] at cast_
    generalize UScalar.cast .U64 n = most at cast_
    apply WP.spec_bind (size_most power { q with most := most } c)
    rintro (_ | b) hb
    · simp
    obtain ⟨great, paid_⟩ := hb b rfl
    have same : ∀ v, bill { q with most := most } c v = bill q c v := fun v => rfl
    simp only [same] at great paid_
    replace great : IsGreatest {k | k * mark q ≤ budget.val ∧ bill q c k ≤ power.val}
        b.shares.val := by
      have : ∀ k, k ≤ most.val ↔ k * mark q ≤ budget.val := fun k => by
        rw [cast_, hn, he, Nat.le_div_iff_mul_le (by omega)]
      simpa only [this] using great
    simp only
    apply WP.spec_bind (cost_spec b.row b.spread)
    rintro (_ | paid) ⟨hp, -⟩
    · simp
    have hp := hp paid rfl
    have within := great.1.1
    apply WP.spec_bind (U128.mul_spec (x := UScalar.cast .U128 b.shares) (y := each) (by
      simp only [U64.cast_U128_val_eq, he]; scalar_tac))
    intro w hw
    simp only [U64.cast_U128_val_eq, he] at hw
    apply WP.spec_bind (U128.sub_spec (x := budget) (y := w) (by omega))
    rintro rest ⟨hr, -⟩
    simp only [WP.spec_ok]
    rintro b' over paid' h
    cases h
    refine ⟨by simp, ?_⟩
    rintro q' e
    cases e
    exact ⟨by simpa [sharesOf] using great, by simp [sharesOf, hp, paid_],
      by simp [sharesOf]; omega⟩

private theorem with_cents_spec (worth : U128) (cents : U64) :
    with_cents worth cents ⦃ r => ∀ w, r = some w →
      w.val = worth.val + cents.val * cent ⦄ := by
  unfold with_cents
  simp only [lift, bind_ok]
  cases e : U128.checked_mul (UScalar.cast .U128 cents) CENT with
  | none => simp
  | some more =>
    have hm := times128 e
    simp only [WP.spec_ok]
    intro w hw
    rw [plus128 hw, hm]
    simp [CENT, cent]

/-- **The purchases are those** (S19, S20), and there are no others. The function never
fails, and gives nothing only when a figure does not fit. -/
theorem purchases_spec (s : Spend) (bonds stock : Option Quote) (c : Charges) :
    purchases s bonds stock c ⦃ r => ∀ x, r = some x →
      Purchased s bonds stock c (sharesOf x.bonds) (sharesOf x.stock) x.left.val ∧
      ∀ b k l, Purchased s bonds stock c b k l →
        b = sharesOf x.bonds ∧ k = sharesOf x.stock ∧ l = x.left.val ⦄ := by
  have enough : purchases s bonds stock c ⦃ r => ∀ x, r = some x →
      Purchased s bonds stock c (sharesOf x.bonds) (sharesOf x.stock) x.left.val ⦄ := by
    unfold purchases
    apply WP.spec_bind (with_cents_spec 0#u128 s.for_bonds)
    rintro (_ | need) h1
    · simp
    have h1 := h1 need rfl
    simp only
    have least : (if s.stock_sold < need then ok s.stock_sold else ok need : Result U128) ⦃ m =>
        m.val = forBonds s ⦄ := by
      unfold forBonds
      simp at h1
      split
      · rename_i l
        have : s.stock_sold.val < need.val := l
        simp only [WP.spec_ok]; omega
      · rename_i l
        have : ¬ s.stock_sold.val < need.val := l
        simp only [WP.spec_ok]; omega
    apply WP.spec_bind least
    intro moved hm
    apply WP.spec_bind (with_cents_spec moved s.cash_to_bonds)
    rintro (_ | budget) h2
    · simp
    have h2 := h2 budget rfl
    simp only [lift, bind_ok]
    have aside : (core.num.U64.saturating_sub s.power s.set_aside).val =
        s.power.val - s.set_aside.val := clipped _ _
    apply WP.spec_bind (buy_spec bonds budget _ c)
    rintro (_ | ⟨b, over, paid⟩) h3
    · simp
    have h3 := h3 b over paid rfl
    rw [aside, h2, hm] at h3
    have le : moved.val ≤ s.stock_sold.val := by rw [hm]; exact Nat.min_le_left _ _
    simp only
    apply WP.spec_bind (U128.sub_spec (x := s.stock_sold) (y := moved) le)
    rintro (kept : U128) ⟨h4, -⟩
    cases e5 : kept.checked_add s.bonds_sold with
    | none => simp
    | some sold =>
    simp only
    cases e6 : sold.checked_add over with
    | none => simp
    | some sold1 =>
    simp only
    apply WP.spec_bind (with_cents_spec sold1 s.cash_to_stock)
    rintro (_ | budget') h7
    · simp
    have h7 := h7 budget' rfl
    simp only
    have s1 := U64.checked_sub_bv_spec s.power paid
    cases e8 : s.power.checked_sub paid with
    | none => simp
    | some left =>
    rw [e8] at s1
    have s1 : left.val = s.power.val - paid.val ∧ paid.val ≤ s.power.val := by scalar_tac
    simp only
    apply WP.spec_bind (buy_spec stock budget' left c)
    rintro (_ | ⟨k, over', paid'⟩) h9
    · simp
    have h9 := h9 k over' paid' rfl
    simp only
    have s2 := U64.checked_sub_bv_spec left paid'
    show (match left.checked_sub paid' with
      | none => ok none
      | some rest => ok (some ({ bonds := b, stock := k, left := rest } : Bills))) ⦃ r =>
        ∀ x, r = some x →
          Purchased s bonds stock c (sharesOf x.bonds) (sharesOf x.stock) x.left.val ⦄
    cases e10 : left.checked_sub paid' with
    | none => simp
    | some left' =>
    rw [e10] at s2
    have s2 : left'.val = left.val - paid'.val ∧ paid'.val ≤ left.val := by scalar_tac
    simp only [WP.spec_ok]
    rintro x hx
    cases hx
    refine ⟨paid.val, over.val, paid'.val, over'.val, h3, ?_, by simp only; omega⟩
    rw [s1.1, h7, plus128 e6, plus128 e5] at h9
    have : kept.val = s.stock_sold.val - forBonds s := by omega
    rwa [this] at h9
  refine WP.spec_mono enough fun r h x hx => ⟨h x hx, fun b k l other => ?_⟩
  exact purchased_unique other (h x hx)

end Merrillfront.OneBasket

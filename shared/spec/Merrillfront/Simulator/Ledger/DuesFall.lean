module

public import Merrillfront.Simulator.Ledger.Dues

/-!
# What falls due: the ledger's instalments, exactly

`Dues.lean` shows that the ledger's dues return; this file says what they are. Each country's
instalments toward a year (`ledger::instalments`) add up, over the instalments whose day is in the month,
what the shares of the base up to and including each make, or the household's estimate if that is
less, less what was credited, never below nothing (`instOwed`): the specification's `Paying.owing`, read
by the ledger's own figures.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.DuesFall

open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal

/-- A share of a base, exactly: its millionths, rounded down. -/
theorem share_of_val (share base : U64) (whole : share.val ≤ 1000000) :
    books.taxes.paying.share_of share base ⦃ r => r.val = share.val * base.val / 1000000 ⦄ := by
  unfold books.taxes.paying.share_of
  simp only [lift, bind_ok]
  have h1 := Year.up128 share
  have h2 := Year.up128 base
  have hs : share.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hb : base.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have : share.val * base.val ≤ U128.max := by
    have := Nat.mul_le_mul hs hb
    simp only [U128.max, U128.numBits, UScalarTy.numBits]
    omega
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  rw [hi3, hi2, h1, h2]
  have : share.val * base.val / 1000000 < 2 ^ 64 := by
    have : share.val * base.val ≤ 1000000 * base.val := Nat.mul_le_mul_right _ whole
    have : share.val * base.val / 1000000 ≤ base.val := by omega
    omega
  exact Nat.mod_eq_of_lt this

/-- **What a country's instalments demand in a month**, of the instalments `xs` in turn, from the
shares `shares` of the base the instalments before them made: at each instalment, its share of the base
is added, and if its day is in the month (`next`, `month`), what the shares make, or the estimate `cap`
if that is less, beyond what was `credited`, never below nothing. -/
def instOwed (base : ℕ) (next : Bool) (month : ℕ) (cap credited : ℕ) :
    List books.taxes.paying.Instalment → ℕ → ℕ
  | [], _ => 0
  | x :: rest, shares =>
    let s := shares + x.share.val * base / 1000000
    (if x.day.next = next ∧ x.day.month.val = month then min s cap - credited else 0) +
      instOwed base next month cap credited rest s

theorem instalments_loop_val (a : Array U64 2#usize) (a1 : Array books.taxes.paying.Instalment 4#usize)
    (country : Usize) (hc : country.val < 2) (next : Bool) (month : U32) (cap : U64) (credited : ℕ)
    (cr : I128) (hcr : cr.val = credited) (whole : ∀ x ∈ a1.val, x.share.val ≤ 1000000) (sn tn : ℕ)
    (shares total : I128) (i : Usize) (hi : i.val ≤ 4) (hs : shares.val = sn) (hsb : sn ≤ i.val * 2 ^ 64)
    (ht : total.val = tn) (htb : tn ≤ i.val * 2 ^ 67) :
    books.ledger.instalments_loop a a1 country next month cap cr shares total i ⦃ r =>
      r.val = tn + instOwed (a.val[country.val]!).val next month.val cap.val credited (a1.val.drop i.val) sn ∧
        r.val ≤ 2 ^ 69 ⦄ := by
  unfold books.ledger.instalments_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 4 - i.val)
    (inv := fun (s, t, j) => j.val ≤ 4 ∧ ∃ sj tj : ℕ, s.val = sj ∧ t.val = tj ∧ sj ≤ j.val * 2 ^ 64 ∧
      tj ≤ j.val * 2 ^ 67 ∧
        tj + instOwed (a.val[country.val]!).val next month.val cap.val credited (a1.val.drop j.val) sj =
        tn + instOwed (a.val[country.val]!).val next month.val cap.val credited (a1.val.drop i.val) sn)
  · rintro ⟨s, t, j⟩ ⟨hj, sj, tj, hs0, ht0, hs1, ht1, heq⟩
    simp only [books.ledger.instalments_loop.body]
    split
    · have hj' : j.val < 4 := by scalar_tac
      step as ⟨instalment, hinst⟩
      step as ⟨i1, hi1⟩
      have hw : instalment.share.val ≤ 1000000 := by rw [hinst]; exact whole _ (List.getElem_mem _)
      apply WP.spec_bind (share_of_val instalment.share i1 hw)
      intro i2 hi2
      have hi2b : i2.val ≤ 2 ^ 64 - 1 := by scalar_tac
      simp only [lift, bind_ok]
      have hi3 := Year.i128_of_u64 i2
      step as ⟨shares1, hsh⟩
      rw [hi3] at hsh
      obtain ⟨paid, hpaid, hpv⟩ := Dues.capped shares1 cap
      rw [hpaid, bind_ok]
      have hlen : j.val < a1.val.length := by simp; omega
      have hdrop : a1.val.drop j.val = a1.val[j.val] :: a1.val.drop (j.val + 1) :=
        List.drop_eq_getElem_cons hlen
      have hbase : i1.val = (a.val[country.val]!).val := by
        rw [hi1]; simp [getElem!_pos, hc]
      have hj1 : (j.val + 1) * 2 ^ 64 = j.val * 2 ^ 64 + 2 ^ 64 := by ring
      have hj2 : (j.val + 1) * 2 ^ 67 = j.val * 2 ^ 67 + 2 ^ 67 := by ring
      rw [hdrop, ← hinst] at heq
      simp only [instOwed] at heq
      have hi2' : i2.val = instalment.share.val * (a.val[country.val]!).val / 1000000 := by rw [hi2, hbase]
      rw [← hi2'] at heq
      have hsv : shares1.val = (sj + i2.val : ℕ) := by rw [hsh, hs0]; push_cast; ring
      have hmv : instalment.day.month.val = month.val ↔ instalment.day.month = month :=
        ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
      have hpv' : paid.val = (min (sj + i2.val) cap.val : ℕ) := by rw [hpv, hsv]; push_cast; rfl
      by_cases hn : instalment.day.next = next <;> by_cases hm : instalment.day.month = month <;>
        by_cases hg : paid > cr <;> simp only [hmv, hn, hm, hg, ite_true, ite_false, bind_ok, true_and,
          and_true, false_and] at heq ⊢
      · have hg' : cr.val < paid.val := hg
        step as ⟨i4, hi4⟩
        step as ⟨t2, ht2⟩
        step as ⟨k, hk⟩
        have hk' : k.val = j.val + 1 := by rw [hk]
        refine ⟨by omega, ⟨sj + i2.val, tj + (min (sj + i2.val) cap.val - credited), hsv, ?_, by omega, ?_, ?_⟩,
          by omega⟩
        · rw [ht2, hi4, ht0, hpv', hcr]; omega
        · rw [hk']; omega
        · rw [hk', ← heq]; ring
      · have hg' : ¬ cr.val < paid.val := hg
        step as ⟨k, hk⟩
        have hk' : k.val = j.val + 1 := by rw [hk]
        refine ⟨by omega, ⟨sj + i2.val, tj, hsv, ht0, by omega,
          le_trans ht1 (by rw [hk']; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩, by omega⟩
        rw [hk', ← heq]
        have : min (sj + i2.val) cap.val - credited = 0 := by omega
        rw [this]; ring
      all_goals
        step as ⟨k, hk⟩
        have hk' : k.val = j.val + 1 := by rw [hk]
        refine ⟨by omega, ⟨sj + i2.val, tj, hsv, ht0, by omega,
          le_trans ht1 (by rw [hk']; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩, by omega⟩
        rw [hk', ← heq]
        simp
    · have : j.val = 4 := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [this] at heq
      have : a1.val.drop 4 = [] := by simp
      rw [this, instOwed] at heq
      simp only
      rw [ht0]; constructor <;> omega
  · exact ⟨hi, sn, tn, hs, ht, hsb, htb, rfl⟩

/-- **A country's instalments toward a year, exactly**: what `instOwed` makes of its paying, credited
with what was demanded and, if the law counts it, what was `withheld`; what was demanded grows by it, at
most to the largest `u64`, and nothing else of the dues changes. -/
theorem instalments_val (dues : books.ledger.Dues) (law : books.taxes.paying.Paying) (country : Usize)
    (hc : country.val < 2) (next : Bool) (month : U32) (withheld cap : U64)
    (whole : ∀ x ∈ law.instalments.val, x.share.val ≤ 1000000) :
    books.ledger.instalments dues law country next month withheld cap ⦃ r =>
      ∃ t : ℕ, r.1.val = t ∧ t ≤ 2 ^ 69 ∧
        t = instOwed (dues.base.val[country.val]!).val next month.val cap.val
          ((dues.demanded.val[country.val]!).val + if law.counts_withheld then withheld.val else 0)
          law.instalments.val 0 ∧
        r.2 = { dues with demanded := r.2.demanded } ∧
        (r.2.demanded.val[country.val]!).val = min (2 ^ 64 - 1) ((dues.demanded.val[country.val]!).val + t) ∧
        ∀ k : ℕ, k ≠ country.val → r.2.demanded.val[k]! = dues.demanded.val[k]! ⦄ := by
  unfold books.ledger.instalments
  simp only [lift, bind_ok]
  step as ⟨d0, hd0⟩
  have e1 := Year.i128_of_u64 d0
  have e2 := Year.i128_of_u64 withheld
  have hb0 : d0.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hb1 : withheld.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hd0' : d0 = dues.demanded.val[country.val]! := by rw [hd0]; simp [getElem!_pos, hc]
  rcases hcw : law.counts_withheld
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    step as ⟨credited, hcr⟩
    apply WP.spec_bind (instalments_loop_val dues.base law.instalments country hc next month cap
      (d0.val + if law.counts_withheld then withheld.val else 0) credited
      (by rw [hcr, hcw]; simp [e1, e2]) whole 0 0 0#i128 0#i128 0#usize
      (by simp) (by simp) (by simp) (by simp) (by simp))
    rintro t ⟨ht, htb⟩
    step as ⟨i3, hi3⟩
    have e3 := Year.i128_of_u64 i3
    have hb3 : i3.val ≤ 2 ^ 64 - 1 := by scalar_tac
    step as ⟨demanded, hdm⟩
    have hN : t.val = (instOwed (dues.base.val[country.val]!).val next month.val cap.val
        ((dues.demanded.val[country.val]!).val + if law.counts_withheld then withheld.val else 0)
        law.instalments.val 0 : ℕ) := by rw [ht, ← hd0']; simp
    obtain ⟨N, hNdef⟩ : ∃ N, N = instOwed (dues.base.val[country.val]!).val next month.val cap.val
        ((dues.demanded.val[country.val]!).val + if law.counts_withheld then withheld.val else 0)
        law.instalments.val 0 := ⟨_, rfl⟩
    rw [← hNdef] at hN
    have hi3' : i3 = dues.demanded.val[country.val]! := by rw [hi3]; simp [getElem!_pos, hc]
    have hdv : demanded.val = (i3.val + N : ℕ) := by rw [hdm, e3, hN]; push_cast; ring
    have hlen : country.val < dues.demanded.val.length := by simp; omega
    by_cases hgt : demanded > UScalar.hcast .I128 core.num.U64.MAX
    · have hgt' : (2 ^ 64 - 1 : ℤ) < demanded.val := by
        have : (UScalar.hcast .I128 core.num.U64.MAX : I128).val < demanded.val := hgt
        simpa [core.num.U64.MAX, U64.rMax] using this
      simp only [hgt, ite_true, bind_ok]
      step as ⟨arr, harr⟩
      refine ⟨N, hN, by rw [hN] at htb; exact_mod_cast htb, by rw [hNdef, hcw]; simp, ?_, ?_⟩
      · rw [harr, ← hi3']
        simp [Array.set_val_eq, List.getElem?_set_self hlen, core.num.U64.MAX, U64.rMax]
        omega
      · intro k hk
        rw [harr]
        simp [Array.set_val_eq, List.getElem?_set_ne (Ne.symm hk)]
    · have hle : demanded.val ≤ 2 ^ 64 - 1 := by
        have : ¬ (UScalar.hcast .I128 core.num.U64.MAX : I128).val < demanded.val := hgt
        simp [core.num.U64.MAX, U64.rMax] at this
        omega
      simp only [hgt, ite_false, bind_ok]
      step as ⟨arr, harr⟩
      refine ⟨N, hN, by rw [hN] at htb; exact_mod_cast htb, by rw [hNdef, hcw]; simp, ?_, ?_⟩
      · rw [harr, ← hi3']
        simp [Array.set_val_eq, List.getElem?_set_self hlen, IScalar.hcast_val_eq]
        omega
      · intro k hk
        rw [harr]
        simp [Array.set_val_eq, List.getElem?_set_ne (Ne.symm hk)]

/-- The paying of the country `c` (`paying::of`): the US's for 0, Canada's otherwise. -/
def payingOf (c : ℕ) : books.taxes.paying.Paying :=
  if c = 0 then
    { instalments := Array.make 4#usize [⟨⟨false, 4#u32, 15#u32⟩, 250000#u64⟩, ⟨⟨false, 6#u32, 15#u32⟩, 250000#u64⟩,
        ⟨⟨false, 9#u32, 15#u32⟩, 250000#u64⟩, ⟨⟨true, 1#u32, 15#u32⟩, 250000#u64⟩],
      due := ⟨true, 4#u32, 15#u32⟩, counts_withheld := true }
  else
    { instalments := Array.make 4#usize [⟨⟨false, 3#u32, 15#u32⟩, 250000#u64⟩, ⟨⟨false, 6#u32, 15#u32⟩, 250000#u64⟩,
        ⟨⟨false, 9#u32, 15#u32⟩, 250000#u64⟩, ⟨⟨false, 12#u32, 15#u32⟩, 250000#u64⟩],
      due := ⟨true, 4#u32, 30#u32⟩, counts_withheld := false }

/-- The ledger's US paying is the specification's of the US's index. -/
theorem us_eq : books.taxes.paying.us = Result.ok (payingOf 0) := by
  unfold books.taxes.paying.us books.taxes.paying.quarter payingOf
  simp

/-- The ledger's Canadian paying is the specification's of Canada's index. -/
theorem canada_eq : books.taxes.paying.canada = Result.ok (payingOf 1) := by
  unfold books.taxes.paying.canada books.taxes.paying.quarter payingOf
  simp

theorem of_eq (c : Usize) : books.taxes.paying.of c = Result.ok (payingOf c.val) := by
  unfold books.taxes.paying.of books.taxes.paying.us books.taxes.paying.canada books.taxes.paying.quarter payingOf
  have hus : books.taxes.paying.US = 0#usize := by simp only [books.taxes.paying.US]
  by_cases h : c = books.taxes.paying.US
  · rw [h, hus]
    simp
  · have : c.val ≠ 0 := fun e => h (by rw [hus]; apply UScalar.eq_of_val_eq; rw [e]; rfl)
    simp [h, this]

theorem payingOf_whole (c : ℕ) : ∀ x ∈ (payingOf c).instalments.val, x.share.val ≤ 1000000 := by
  unfold payingOf; split <;> simp [Array.make]

/-- **What the year before's dues of country `c` say of the balance**: it falls due in the month when
the year is assessed and closed, its balance has not fallen due yet, and the month is the due day's or
after. -/
def balanceDue (d : books.ledger.Dues) (c : ℕ) (month : ℕ) : Bool :=
  d.assessed && !(d.settled.val[c]!) && decide ((payingOf c).due.month.val ≤ month) && d.closed.isSome

/-- **A closed year's estimate of country `c`'s tax** (`ledger::estimate_of`), from its close: what the
close left to pay, with what was withheld toward it if the law counts withholding, never below nothing
and at most the largest `u64`. -/
def closedCap (c : ℕ) (cl : books.ledger.Closing) : ℕ :=
  min (2 ^ 64 - 1) ((cl.left.val[c]!).val +
    if (payingOf c).counts_withheld then ((cl.withheld.val[c]!).val : ℤ) else 0).toNat

/-- The instalments toward the year before of country `c` in the month, as `fall_due` reckons them from
the owing `o`: capped at the close's estimate (`closedCap`), at the largest `u64` while the year is not
closed, and credited with what they demanded and, if the law counts it, what the close withheld. -/
def instBefore (o : books.ledger.Owing) (c month : ℕ) : ℕ :=
  instOwed (o.before.base.val[c]!).val true month (o.before.closed.elim (2 ^ 64 - 1) (closedCap c))
    ((o.before.demanded.val[c]!).val +
      if (payingOf c).counts_withheld then o.before.closed.elim 0 (fun cl => (cl.withheld.val[c]!).val) else 0)
    (payingOf c).instalments.val 0

/-- The instalments toward this year of country `c` in the month: capped at the household's estimate (`e`),
and credited with what they demanded and, if the law counts it, what was withheld so far (`w`). -/
def instThis (o : books.ledger.Owing) (e w : Array U64 2#usize) (c month : ℕ) : ℕ :=
  instOwed (o.this.base.val[c]!).val false month (e.val[c]!).val
    ((o.this.demanded.val[c]!).val + if (payingOf c).counts_withheld then (w.val[c]!).val else 0)
    (payingOf c).instalments.val 0

/-- **One country's dues in the month, exactly** (`fall_due`'s loop at country `c`, from the owing `o` to
`o'`, adding `delta` to the month's total): each year's instalments (`instBefore`, `instThis`) grow what
it demanded, at most to the largest `u64`; and the year before's balance, its close's `left` less what its
instalments demanded, if it falls due (`balanceDue`), which marks it settled. Nothing else of the owing
changes. -/
structure CountryStep (month : ℕ) (e w : Array U64 2#usize) (c : ℕ) (o o' : books.ledger.Owing) (delta : ℤ) :
    Prop where
  before_demanded : (o'.before.demanded.val[c]!).val =
    min (2 ^ 64 - 1) ((o.before.demanded.val[c]!).val + instBefore o c month)
  this_demanded : (o'.this.demanded.val[c]!).val =
    min (2 ^ 64 - 1) ((o.this.demanded.val[c]!).val + instThis o e w c month)
  before_other : ∀ k, k ≠ c → o'.before.demanded.val[k]! = o.before.demanded.val[k]!
  this_other : ∀ k, k ≠ c → o'.this.demanded.val[k]! = o.this.demanded.val[k]!
  before_rest : o'.before = { o.before with demanded := o'.before.demanded, settled := o'.before.settled }
  this_rest : o'.this = { o.this with demanded := o'.this.demanded }
  settled : o'.before.settled.val =
    if balanceDue o.before c month then o.before.settled.val.set c true else o.before.settled.val
  delta_eq : delta = instBefore o c month + instThis o e w c month + if balanceDue o.before c month then
    (o.before.closed.elim (0 : ℤ) (fun cl => (cl.left.val[c]!).val) - (o'.before.demanded.val[c]!).val) else 0

theorem body_val (month : U32) (e w : Array U64 2#usize) (o : books.ledger.Owing) (t : I128) (c : Usize)
    (hc : c.val < 2) (ht : Dues.Within t.val c.val) :
    books.ledger.fall_due_loop.body month e w o t c ⦃ r => ∃ o' t' c', r = .cont (o', t', c') ∧
      c'.val = c.val + 1 ∧ CountryStep month.val e w c.val o o' (t'.val - t.val) ∧ Dues.Within t'.val c'.val ⦄ := by
  simp only [books.ledger.fall_due_loop.body]
  have hlt : c < 2#usize := by scalar_tac
  simp only [hlt, ite_true, of_eq, bind_ok]
  rcases hcl : o.before.closed with _ | closing
  on_goal 1 =>
    simp only [bind_ok]
    step with instalments_val _ (payingOf c.val) c hc true month _ _ (payingOf_whole _) as
      ⟨i, d, ti, hti, htib, hti_eq, hdrest, hddem, hdoth⟩
    rw [← hcl] at hdrest
    have hB : ti = instBefore o c.val month.val := by
      rw [hti_eq]; unfold instBefore; rw [hcl]; simp [U64.rMax]
    clear hti_eq hcl
  on_goal 2 =>
    step as ⟨earlier, hearlier⟩
    step as ⟨lft, hlft⟩
    step with Dues.estimate_of_val as ⟨cap, hcap⟩
    step with instalments_val _ (payingOf c.val) c hc true month _ _ (payingOf_whole _) as
      ⟨i, d, ti, hti, htib, hti_eq, hdrest, hddem, hdoth⟩
    rw [← hcl] at hdrest
    have hB : ti = instBefore o c.val month.val := by
      rw [hti_eq, hcap, hearlier, hlft]; unfold instBefore closedCap; rw [hcl]; simp [getElem!_pos, hc]
    clear hti_eq hearlier hcl hcap hlft
  all_goals
    obtain ⟨htb0, htb1⟩ := ht
    step as ⟨t2, ht2⟩
    step as ⟨wc, hwc⟩
    step as ⟨ec, hec⟩
    apply WP.spec_bind (instalments_val o.this (payingOf c.val) c hc false month wc ec (payingOf_whole _))
    rintro ⟨i2, d1⟩ ⟨ti2, hti2, hti2b, hti2_eq, hd1rest, hd1dem, hd1oth⟩
    simp only at hti2 hd1rest hd1dem hd1oth ⊢
    have hT : ti2 = instThis o e w c.val month.val := by
      rw [hti2_eq, hwc, hec]; unfold instThis; simp [getElem!_pos, hc]
    clear hti2_eq
    step as ⟨t3, ht3⟩
    have hda : d.assessed = o.before.assessed := by rw [hdrest]
    have hds : d.settled = o.before.settled := by rw [hdrest]
    have hdc : d.closed = o.before.closed := by rw [hdrest]
    rw [hda, hds, hdc]
    have hlen : c.val < o.before.settled.val.length := by simp; omega
    have hw3 : t3.val = t.val + ti + ti2 := by rw [ht3, ht2, hti, hti2]
    by_cases ha : o.before.assessed = true
    · simp only [ha, ite_true]
      step as ⟨b, hb⟩
      have hb' : b = o.before.settled.val[c.val]! := by
        rw [hb]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      by_cases hs : b = true
      · simp only [hs, ite_true]
        have hbd : balanceDue o.before c.val month.val = false := by
          simp only [balanceDue, ← hb', hs, Bool.not_true, Bool.and_false, Bool.false_and]
        step as ⟨c1, hc1⟩
        refine ⟨_, _, _, rfl, hc1, ⟨?_, ?_, hdoth, hd1oth, ?_, ?_, ?_, ?_⟩, ?_⟩
        · dsimp only; rw [hddem, hB]
        · dsimp only; rw [hd1dem, hT]
        · dsimp only; conv_lhs => rw [hdrest]
          rw [hds]
        · exact hd1rest
        · dsimp only; simp [hbd, hds]
        · rw [hbd, hw3, hB, hT]; push_cast; ring
        · simp only [Dues.Within]
          have hc1' : c1.val = c.val + 1 := hc1
          have e71 : ((c.val + 1 : ℕ) : ℤ) * 2 ^ 71 = (c.val : ℤ) * 2 ^ 71 + 2 ^ 71 := by push_cast; ring
          have hb69 : (ti : ℤ) ≤ 2 ^ 69 := by exact_mod_cast htib
          have hb69' : (ti2 : ℤ) ≤ 2 ^ 69 := by exact_mod_cast hti2b
          rw [hc1', e71]
          have : (0 : ℤ) ≤ ti := by positivity
          have : (0 : ℤ) ≤ ti2 := by positivity
          constructor <;> omega
      · simp only [hs, Bool.false_eq_true, ite_false]
        by_cases hm : month ≥ (payingOf c.val).due.month
        · simp only [hm, ite_true]
          split
          next _ hcl2 =>
            have hbd : balanceDue o.before c.val month.val = false := by
              simp only [balanceDue, hcl2, Option.isSome_none, Bool.and_false]
            step as ⟨c1, hc1⟩
            refine ⟨_, _, _, rfl, hc1, ⟨?_, ?_, hdoth, hd1oth, ?_, ?_, ?_, ?_⟩, ?_⟩
            · dsimp only; rw [hddem, hB]
            · dsimp only; rw [hd1dem, hT]
            · dsimp only; conv_lhs => rw [hdrest]
              rw [hds]
            · exact hd1rest
            · dsimp only; simp [hbd, hds]
            · rw [hbd, hw3, hB, hT]; push_cast; ring
            · simp only [Dues.Within]
              have hc1' : c1.val = c.val + 1 := hc1
              have e71 : ((c.val + 1 : ℕ) : ℤ) * 2 ^ 71 = (c.val : ℤ) * 2 ^ 71 + 2 ^ 71 := by push_cast; ring
              have hb69 : (ti : ℤ) ≤ 2 ^ 69 := by exact_mod_cast htib
              have hb69' : (ti2 : ℤ) ≤ 2 ^ 69 := by exact_mod_cast hti2b
              rw [hc1', e71]
              have : (0 : ℤ) ≤ ti := by positivity
              have : (0 : ℤ) ≤ ti2 := by positivity
              constructor <;> omega
          next _ closing hcl2 =>
            have hm' : (payingOf c.val).due.month.val ≤ month.val := hm
            step as ⟨i3, hi3⟩
            have e4 := Year.i128_of_i64 i3
            simp only [lift, bind_ok]
            step as ⟨i5, hi5⟩
            have e6 := Year.i128_of_u64 i5
            step as ⟨i7, hi7⟩
            step as ⟨t4, ht4⟩
            step as ⟨arr, harr⟩
            step as ⟨c1, hc1⟩
            have hbf : b = false := by simpa using hs
            have hbd : balanceDue o.before c.val month.val = true := by
              simp only [balanceDue, ha, ← hb', hbf, hcl2, decide_eq_true hm', Bool.not_false, Bool.and_self,
                Option.isSome_some]
            have hi3' : i3 = closing.left.val[c.val]! := by rw [hi3]; simp [getElem!_pos, hc]
            have hi5' : i5 = d.demanded.val[c.val]! := by rw [hi5]; simp [getElem!_pos, hc]
            have hb3 : -2 ^ 63 ≤ i3.val ∧ i3.val < 2 ^ 63 := by
              have h1 := i3.hmin; have h2 := i3.hmax
              simp only [IScalarTy.numBits] at h1 h2; exact ⟨h1, h2⟩
            have hb5 : i5.val < 2 ^ 64 := by
              have h1 := i5.hmax; simpa [UScalarTy.numBits] using h1
            have hw4 : t4.val = t.val + ti + ti2 + (i3.val - i5.val) := by rw [ht4, hi7, e4, e6, hw3]
            refine ⟨_, _, _, rfl, hc1, ⟨?_, ?_, hdoth, hd1oth, ?_, ?_, ?_, ?_⟩, ?_⟩
            · dsimp only; rw [hddem, hB]
            · dsimp only; rw [hd1dem, hT]
            · dsimp only; conv_lhs => rw [hdrest]
              rw [ha]
            · exact hd1rest
            · dsimp only; rw [harr, hbd]; simp [Array.set_val_eq]
            · dsimp only
              rw [hbd, hw4, hB, hT, hcl2, hi3', hi5']
              simp only [ite_true, Option.elim]
              ring
            · simp only [Dues.Within]
              have hc1' : c1.val = c.val + 1 := hc1
              have e71 : ((c.val + 1 : ℕ) : ℤ) * 2 ^ 71 = (c.val : ℤ) * 2 ^ 71 + 2 ^ 71 := by push_cast; ring
              have hb69 : (ti : ℤ) ≤ 2 ^ 69 := by exact_mod_cast htib
              have hb69' : (ti2 : ℤ) ≤ 2 ^ 69 := by exact_mod_cast hti2b
              rw [hc1', e71, hw4]
              have : (0 : ℤ) ≤ ti := by positivity
              have : (0 : ℤ) ≤ ti2 := by positivity
              have : (0 : ℤ) ≤ i5.val := by positivity
              constructor <;> omega
        · simp only [hm, ite_false]
          have hm' : ¬ (payingOf c.val).due.month.val ≤ month.val := hm
          have hbd : balanceDue o.before c.val month.val = false := by
            simp only [balanceDue, decide_eq_false hm', Bool.and_false, Bool.false_and]
          step as ⟨c1, hc1⟩
          refine ⟨_, _, _, rfl, hc1, ⟨?_, ?_, hdoth, hd1oth, ?_, ?_, ?_, ?_⟩, ?_⟩
          · dsimp only; rw [hddem, hB]
          · dsimp only; rw [hd1dem, hT]
          · dsimp only; conv_lhs => rw [hdrest]
            rw [hds]
          · exact hd1rest
          · dsimp only; simp [hbd, hds]
          · rw [hbd, hw3, hB, hT]; push_cast; ring
          · simp only [Dues.Within]
            have hc1' : c1.val = c.val + 1 := hc1
            have e71 : ((c.val + 1 : ℕ) : ℤ) * 2 ^ 71 = (c.val : ℤ) * 2 ^ 71 + 2 ^ 71 := by push_cast; ring
            have hb69 : (ti : ℤ) ≤ 2 ^ 69 := by exact_mod_cast htib
            have hb69' : (ti2 : ℤ) ≤ 2 ^ 69 := by exact_mod_cast hti2b
            rw [hc1', e71]
            have : (0 : ℤ) ≤ ti := by positivity
            have : (0 : ℤ) ≤ ti2 := by positivity
            constructor <;> omega
    · simp only [ha, Bool.false_eq_true, ite_false]
      have hbd : balanceDue o.before c.val month.val = false := by
        simp only [Bool.not_eq_true] at ha
        simp only [balanceDue, ha, Bool.false_and]
      step as ⟨c1, hc1⟩
      refine ⟨_, _, _, rfl, hc1, ⟨?_, ?_, hdoth, hd1oth, ?_, ?_, ?_, ?_⟩, ?_⟩
      · dsimp only; rw [hddem, hB]
      · dsimp only; rw [hd1dem, hT]
      · dsimp only; conv_lhs => rw [hdrest]
        rw [hds]
      · exact hd1rest
      · dsimp only; simp [hbd, hds]
      · rw [hbd, hw3, hB, hT]; push_cast; ring
      · simp only [Dues.Within]
        have hc1' : c1.val = c.val + 1 := hc1
        have e71 : ((c.val + 1 : ℕ) : ℤ) * 2 ^ 71 = (c.val : ℤ) * 2 ^ 71 + 2 ^ 71 := by push_cast; ring
        have hb69 : (ti : ℤ) ≤ 2 ^ 69 := by exact_mod_cast htib
        have hb69' : (ti2 : ℤ) ≤ 2 ^ 69 := by exact_mod_cast hti2b
        rw [hc1', e71]
        have : (0 : ℤ) ≤ ti := by positivity
        have : (0 : ℤ) ≤ ti2 := by positivity
        constructor <;> omega

/-- **The month's dues, country by country**: from the owing `o`, the US's (`CountryStep` at 0) and then
Canada's (at 1), what each adds making the total. -/
theorem fall_due_loop_val (o : books.ledger.Owing) (month : U32) (e w : Array U64 2#usize) :
    books.ledger.fall_due_loop o month e w 0#i128 0#usize ⦃ r => ∃ o1 d0 d1,
      CountryStep month.val e w 0 o o1 d0 ∧ CountryStep month.val e w 1 o1 r.1 d1 ∧ r.2.val = d0 + d1 ∧
        Dues.Within r.2.val 2 ⦄ := by
  unfold books.ledger.fall_due_loop
  apply loop.spec_decr_nat (measure := fun (_, _, c) => 2 - c.val)
    (inv := fun (o', t, c) => (c.val = 0 ∧ o' = o ∧ t.val = 0) ∨
      (c.val = 1 ∧ CountryStep month.val e w 0 o o' t.val ∧ Dues.Within t.val 1) ∨
      (c.val = 2 ∧ ∃ o1 d0 d1, CountryStep month.val e w 0 o o1 d0 ∧ CountryStep month.val e w 1 o1 o' d1 ∧
        t.val = d0 + d1 ∧ Dues.Within t.val 2))
  · rintro ⟨o', t, c⟩ hinv
    rcases hinv with ⟨hc, rfl, ht⟩ | ⟨hc, hs0, hw1⟩ | ⟨hc, rest⟩
    · apply WP.spec_mono (body_val month e w o' t c (by omega) (by simp [Dues.Within, ht, hc]))
      rintro r ⟨o2, t2, c2, rfl, hc2, hstep, hw2⟩
      refine ⟨Or.inr (Or.inl ⟨by omega, ?_, by rw [hc2, hc] at hw2; exact hw2⟩), by simp only; omega⟩
      rw [ht] at hstep; simpa [hc] using hstep
    · apply WP.spec_mono (body_val month e w o' t c (by omega) (by rw [hc]; exact hw1))
      rintro r ⟨o2, t2, c2, rfl, hc2, hstep, hw2⟩
      refine ⟨Or.inr (Or.inr ⟨by omega, o', t.val, t2.val - t.val, hs0, by rw [hc] at hstep; exact hstep,
        by ring, by rw [hc2, hc] at hw2; exact hw2⟩), by simp only; omega⟩
    · simp only [books.ledger.fall_due_loop.body]
      have : ¬ c < 2#usize := by scalar_tac
      simp only [this, ite_false, WP.spec_ok]
      exact rest
  · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- The owing as `fall_due` turns it in January: this year's dues become the year before's. -/
def turnedL (o : books.ledger.Owing) (month : ℕ) : books.ledger.Owing :=
  if month = 1 then { before := o.this, this := books.ledger.EMPTY_DUES } else o

/-- **The owing as `fall_due` reads it before any country's dues**: turned in January (`turnedL`); in
February (`ASSESSED_IN`), the year before assessed if it was closed and not yet assessed, its close's
`next` becoming this year's bases. -/
def prepared (o : books.ledger.Owing) (month : ℕ) : books.ledger.Owing :=
  if month = 2 then
    if (turnedL o month).before.assessed then turnedL o month else
      match (turnedL o month).before.closed with
      | none => turnedL o month
      | some cl => { before := { (turnedL o month).before with assessed := true },
                     this := { (turnedL o month).this with base := cl.next } }
  else turnedL o month

/-- **The month's dues, exactly** (`fall_due`): with each country's withholding of the year fitting
`u64` (`w`, what `withheld_toward` gives), from the owing as `prepared` reads it, the US's dues and then
Canada's (`CountryStep`), and their total, if it fits `i64`, is what falls due. -/
theorem fall_due_val (owing : books.ledger.Owing) (annual : books.ledger.Annual) (month : U32)
    (e : Array U64 2#usize) (hw : (Closes.withheldV (Figures.rowsOf annual.withheld)).isSome) :
    books.ledger.fall_due owing annual month e ⦃ r => ∃ (w : Array U64 2#usize) (o1 : books.ledger.Owing) (d0 d1 : ℤ),
      Closes.withheldV (Figures.rowsOf annual.withheld) = some ((w.val[0]!).val, (w.val[1]!).val) ∧
      CountryStep month.val e w 0 (prepared owing month.val) o1 d0 ∧ CountryStep month.val e w 1 o1 r.2 d1 ∧
      Dues.Within (d0 + d1) 2 ∧
      (-2 ^ 63 ≤ d0 + d1 → d0 + d1 < 2 ^ 63 → ∃ v : I64, r.1 = .Ok v ∧ v.val = d0 + d1) ⦄ := by
  unfold books.ledger.fall_due
  generalize hw1 : (if month = 1#u32 then _ else _ : Result books.ledger.Owing) = first
  obtain ⟨owing1, rfl, h1⟩ : ∃ o, first = Result.ok o ∧ o = turnedL owing month.val := by
    rw [← hw1]; unfold turnedL
    by_cases h : month = 1#u32
    · simp [h]
    · have : month.val ≠ 1 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp [h, this]
  simp only [bind_ok]
  generalize hw2 : (if month = books.taxes.paying.ASSESSED_IN then _ else _ : Result books.ledger.Owing) = second
  obtain ⟨owing2, rfl, h2⟩ : ∃ o, second = Result.ok o ∧ o = prepared owing month.val := by
    rw [← hw2]; unfold prepared; rw [← h1]
    have ha : books.taxes.paying.ASSESSED_IN = 2#u32 := by simp only [books.taxes.paying.ASSESSED_IN]
    by_cases h : month = books.taxes.paying.ASSESSED_IN
    · have : month.val = 2 := by rw [h, ha]; rfl
      simp only [eq_true h, eq_true this, ite_true]
      by_cases hb : owing1.before.assessed = true
      · simp only [hb, ite_true, bind_ok]
        exact ⟨_, rfl, by rw [← hb]⟩
      · simp only [hb, Bool.false_eq_true, ite_false]
        rcases hcl : owing1.before.closed with _ | cl
        · simp only [bind_ok]
          refine ⟨_, rfl, ?_⟩
          simp only [Bool.not_eq_true] at hb
          rw [← hb, ← hcl]
        · simp only [bind_ok]
          exact ⟨_, rfl, by rw [← hcl]⟩
    · have : month.val ≠ 2 := fun e => h (by rw [ha]; exact UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp only [eq_false h, eq_false this, ite_false]
      exact ⟨_, rfl, rfl⟩
  simp only [bind_ok]
  apply WP.spec_bind (Closes.withheld_toward_spec annual)
  rintro (w | e) hg
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with fall_due_loop_val owing2 month e w as ⟨o3, t, o1, d0, d1, s0, s1, ht, hwt⟩
    have hgw : Closes.withheldV (Figures.rowsOf annual.withheld) = some ((w.val[0]!).val, (w.val[1]!).val) := by
      revert hg; generalize Closes.withheldV (Figures.rowsOf annual.withheld) = x
      cases x <;> simp [Year.Got]
      intro h; rw [h]
    unfold books.ledger.fits
    simp only [lift, bind_ok]
    rw [h2] at s0
    have hmax : (IScalar.cast .I128 core.num.I64.MAX).val = 2 ^ 63 - 1 := by
      rw [Year.i128_of_i64]; simp [core.num.I64.MAX, I64.rMax]
    have hmin : (IScalar.cast .I128 core.num.I64.MIN).val = -2 ^ 63 := by
      rw [Year.i128_of_i64]; simp [core.num.I64.MIN, I64.rMin]
    split
    · rename_i hgt
      have : (2 ^ 63 - 1 : ℤ) < t.val := by rw [← hmax]; exact hgt
      simp only [bind_ok]
      apply (WP.spec_ok _).mpr
      exact ⟨w, o1, d0, d1, hgw, s0, s1, by rw [← ht]; exact hwt, fun _ h => by omega⟩
    · rename_i hgt
      split
      · rename_i hlt
        have : t.val < -2 ^ 63 := by rw [← hmin]; exact hlt
        simp only [bind_ok]
        apply (WP.spec_ok _).mpr
        exact ⟨w, o1, d0, d1, hgw, s0, s1, by rw [← ht]; exact hwt, fun h _ => by omega⟩
      · rename_i hlt
        have h1' : ¬ (2 ^ 63 - 1 : ℤ) < t.val := by rw [← hmax]; exact hgt
        have h2' : ¬ t.val < -2 ^ 63 := by rw [← hmin]; exact hlt
        simp only [bind_ok]
        apply (WP.spec_ok _).mpr
        refine ⟨w, o1, d0, d1, hgw, s0, s1, by rw [← ht]; exact hwt, fun _ _ => ⟨_, rfl, ?_⟩⟩
        rw [← ht]
        exact Year.i64_of_i128 t ⟨by simp only [Ledger.lo]; omega, by simp only [Ledger.hi]; omega⟩
  · obtain ⟨-, hn⟩ := Year.got_err hg
    rw [hn] at hw
    simp at hw

end Merrillfront.Simulator.Ledger.DuesFall

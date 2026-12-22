module

public import Merrillfront.Simulator.Ledger.Execute
public import Merrillfront.Simulator.Ledger.LotsSale

/-!
# A listed sale's lots, priced as the specification prices a basket's sales

The listed sale pays each lot its part of its pool's order (`orderPaid`): what the pool's units sold
through it are worth less what those before it were, less the part of the order's charge it bears.
The specification pays each sale of a basket the same way (`Household.sale`), with its own words
for the same figures (`Execute.specPart`). Here:

* `orderPaid_eq_specPart`: the two agree, while the order's units and its worth fit.
* `Grouped`: a list whose every member is paid as a function of its group, the shares sold of its
  group before it, and its own shares. Keeping a set of whole groups (`Grouped.filter`) and
  putting two lists of different groups one after the other (`Grouped.append`) keep it, so the
  pieces a listed sale posts, shard by shard, are paid as the lots were in the order sold
  (`Grouped.regroup`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Lots

open Merrillfront Merrillfront.Simulator.Ledger Merrillfront.Monthly.Scheduled

/-! ## The ledger's part of an order is the specification's -/

/-- Rounding to the nearest whole of `d` never passes `t` from below `d * t`. -/
theorem nearest_le_of {x d t : ℕ} (pos : 0 < d) (le : x ≤ d * t) : nearest x d ≤ t := by
  have hq : x / d ≤ t := Nat.div_le_of_le_mul le
  have hmod := Nat.mod_lt x pos
  have hdiv := Nat.div_add_mod x d
  show (if 2 * (x % d) > d ∨ (2 * (x % d) = d ∧ (x / d) % 2 = 1) then x / d + 1 else x / d) ≤ t
  split
  · rename_i h
    rcases Nat.lt_or_ge (x / d) t with lt | ge
    · omega
    · exfalso
      have e : x / d = t := le_antisymm hq ge
      have : x % d = 0 := by
        have : d * (x / d) + x % d ≤ d * t := by omega
        rw [e] at this
        omega
      omega
  · exact hq

private theorem unit_sq : Share.unit * Share.unit = perCent := by
  simp [Share.unit, perCent]

private theorem worthV_eq {u q : ℕ} (h : u * q ≤ perCent * top) : worthV u q = some (Share.value u q) := by
  have pos : 0 < perCent := by simp [perCent]
  have le := nearest_le_of pos h
  simp [worthV, ratioV, Share.value, Share.cents, unit_sq, le, Nat.pos_iff_ne_zero.mp pos]

/-- **The ledger's part of an order is the specification's.** While the units sold through a lot
are no more than its order's, the order's units fit a `u64`, its worth at the quote fits a whole
number of cents and its charge fits a `u64`, what `take` units are paid after `before` of the order
(`orderPaid`) is what the specification pays them (`specPart`). -/
theorem orderPaid_eq_specPart {q c n before take : ℕ} (hle : before + take ≤ n) (hn : n ≤ U64.max)
    (hq : n * q ≤ perCent * top) (hc : c ≤ top) :
    orderPaid q c n before take = Execute.specPart q c n before take := by
  have pos : 0 < perCent := by simp [perCent]
  have ht : (before + take) * q ≤ perCent * top :=
    le_trans (Nat.mul_le_mul_right q hle) hq
  have hb : before * q ≤ perCent * top :=
    le_trans (Nat.mul_le_mul_right q (by omega : before ≤ n)) hq
  have big : perCent * top ≤ U128.max := by norm_num [perCent, top, U128.max, U128.numBits]
  have through : soldThrough before take = before + take := by
    unfold soldThrough; exact Nat.min_eq_left (by omega)
  have part : partPaid q before take = Share.value (before + take) q - Share.value before q := by
    have hlt := nearest_le_of pos ht
    have e : before * q + take * q = (before + take) * q := (Nat.add_mul _ _ _).symm
    simp only [partPaid, partWorthV, e, Share.value, Share.cents, unit_sq]
    split
    · rfl
    · rename_i h
      exact absurd ⟨le_trans ht big, le_trans (Nat.sub_le _ _) hlt⟩ h
  have charge : chargePartV q c n before take =
      Household.borne c n (before + take) q - Household.borne c n before q := by
    unfold chargePartV
    rw [worthV_eq hq, through, worthV_eq ht, worthV_eq hb]
    simp only [Household.borne]
    split
    · simp_all
    · rename_i ne
      have m : c * Share.value before q / Share.value n q ≤ c * Share.value (before + take) q / Share.value n q :=
        Nat.div_le_div_right (Nat.mul_le_mul_left c (Share.value_mono (by omega) q))
      have top' : c * Share.value (before + take) q / Share.value n q ≤ top := by
        have v : Share.value (before + take) q ≤ Share.value n q := Share.value_mono hle q
        have : c * Share.value (before + take) q / Share.value n q ≤ c :=
          Nat.div_le_of_le_mul (by rw [Nat.mul_comm (Share.value n q)]; exact Nat.mul_le_mul_left c v)
        omega
      split_ifs with h1 h2
      · exact absurd h1 (Nat.not_lt.mpr m)
      · rfl
      · exact absurd (le_trans (Nat.sub_le _ _) top') h2
  unfold orderPaid Execute.specPart
  rw [part, charge]

/-! ## Lists paid by group -/

/-- **A list paid by group**: every member `x` is paid `val x`, which is `F` of its group `key x`,
the shares (`sh`) the members before it sell of its group, and its own shares. -/
def Grouped {α : Type} (key sh val : α → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (l : List α) : Prop :=
  ∀ pre x post, l = pre ++ x :: post →
    val x = F (key x) (((pre.filter fun y => key y = key x).map sh).sum) (sh x)

variable {α : Type} {key sh val : α → ℕ} {F : ℕ → ℕ → ℕ → ℕ}

/-- **Keeping whole groups keeps a list paid by group.** -/
theorem Grouped.filter {l : List α} (g : Grouped key sh val F l) (c : α → Bool)
    (whole : ∀ x y, key x = key y → c x = c y) : Grouped key sh val F (l.filter c) := by
  intro pre' x post' e
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.filter_eq_append_iff.mp e
  obtain ⟨m1, m2, rfl, hm1, hx, -⟩ := List.filter_eq_cons_iff.mp h2
  have none : (m1.filter fun y => key y = key x) = [] := by
    refine List.filter_eq_nil_iff.mpr fun y hy hk => ?_
    have := whole y x (by simpa using hk)
    have := hm1 y hy
    simp_all
  have e1 : ((l1 ++ m1).filter fun y => key y = key x) = (l1.filter c).filter fun y => key y = key x := by
    rw [List.filter_append, none, List.append_nil, List.filter_filter]
    refine List.filter_congr fun y _ => ?_
    by_cases hk : key y = key x
    · simp [hk, whole y x hk, hx]
    · simp [hk]
  rw [g (l1 ++ m1) x m2 (by simp), ← h1, e1]

/-- **Two lists of different groups, one after the other, are paid by group.** -/
theorem Grouped.append {l1 l2 : List α} (g1 : Grouped key sh val F l1) (g2 : Grouped key sh val F l2)
    (apart : ∀ x ∈ l1, ∀ y ∈ l2, key x ≠ key y) : Grouped key sh val F (l1 ++ l2) := by
  intro pre x post e
  have none : ∀ (l : List α), (∀ y ∈ l, y ∈ l1) → x ∈ l2 → (l.filter fun y => key y = key x) = [] :=
    fun l sub mem => List.filter_eq_nil_iff.mpr fun y hy hk => apart y (sub y hy) x mem (by simpa using hk)
  rcases List.append_eq_append_iff.mp e with ⟨a', rfl, h2⟩ | ⟨c', h1, h2⟩
  · have mem : x ∈ l2 := by rw [h2]; simp
    rw [g2 a' x post h2, List.filter_append, none l1 (fun _ h => h) mem]
    rfl
  · rcases c' with _ | ⟨z, c''⟩
    · simp only [List.append_nil, List.nil_append] at h1 h2
      subst h1
      have mem : x ∈ l2 := by rw [← h2]; simp
      rw [g2 [] x post h2.symm, none l1 (fun _ h => h) mem]
      rfl
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact g1 pre x c'' h1

/-- **The shards' lists, one after another, are paid by group**, when a group lies in one shard:
the members of each shard `i` below `n`, in the order of the list, the shards in order. -/
theorem Grouped.regroup {l : List α} (g : Grouped key sh val F l) (shard : ℕ → ℕ) :
    ∀ n, Grouped key sh val F ((List.range n).flatMap fun i => l.filter fun x => shard (key x) = i)
  | 0 => by intro pre x post e; simp at e
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine (Grouped.regroup g shard n).append (g.filter _ fun x y e => by simp [e]) fun x hx y hy e => ?_
    simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq] at hx hy
    obtain ⟨i, hi, -, hxi⟩ := hx
    rw [e, hy.2] at hxi
    omega

/-- The shares a shard-by-shard list sells of a group are those the list sells of it, when the group
lies in one shard below `n`. -/
theorem regroup_sum (l : List α) (shard : ℕ → ℕ) (n : ℕ) (k : ℕ) (hk : shard k < n) :
    ((((List.range n).flatMap fun i => l.filter fun x => shard (key x) = i).filter
        fun y => key y = k).map sh).sum = ((l.filter fun y => key y = k).map sh).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append, List.map_append,
      List.sum_append]
    rcases Nat.lt_or_ge (shard k) n with lt | ge
    · rw [ih lt]
      have : ((l.filter fun x => shard (key x) = n).filter fun y => key y = k) = [] := by
        refine List.filter_eq_nil_iff.mpr fun y hy hk' => ?_
        simp only [List.mem_filter, decide_eq_true_eq] at hy hk'
        rw [hk'] at hy
        omega
      simp [this]
    · have e : shard k = n := by omega
      have zero : ((((List.range n).flatMap fun i => l.filter fun x => shard (key x) = i).filter
          fun y => key y = k).map sh).sum = 0 := by
        have : (((List.range n).flatMap fun i => l.filter fun x => shard (key x) = i).filter
            fun y => key y = k) = [] := by
          refine List.filter_eq_nil_iff.mpr fun y hy hk' => ?_
          simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq] at hy hk'
          obtain ⟨i, hi, -, hyi⟩ := hy
          rw [hk'] at hyi
          omega
        simp [this]
      rw [zero, Nat.zero_add, List.filter_filter]
      congr 2
      refine List.filter_congr fun y _ => ?_
      by_cases h : key y = k
      · simp [h, e]
      · simp [h]

/-! ## The pieces of a list paid by group -/

variable {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- **Pieces made one from each member of a list paid by group are priced as the specification
prices a basket's sales**, when each member's piece sells from a block of its group's security `S`,
of the member's shares, paid what the member is, distinct groups being distinct securities, and the
order of a group being all the shares the list sells of it. -/
theorem priced_of_grouped {l : List α} (pc : α → Month.Piece) (b : Books J P (Fin N) Sec W) (a : Fin N)
    (q : ℕ) (charge : Sec → ℕ) (InS : Sec → Prop) (S : ℕ → Sec) (T : ℕ → ℕ)
    (g : Grouped key sh val (fun k before take => Execute.specPart q (charge (S k)) (T k) before take) l)
    (inj : ∀ z ∈ l, ∀ y ∈ l, S (key z) = S (key y) → key z = key y)
    (blk : ∀ z ∈ l, Execute.blockSec b a (pc z).slot = some (S (key z)))
    (hsh : ∀ z, (pc z).shares = sh z) (hval : ∀ z, (pc z).proceeds = val z)
    (hin : ∀ z ∈ l, InS (S (key z)))
    (hT : ∀ z ∈ l, T (key z) = ((l.filter fun y => key y = key z).map sh).sum) :
    Execute.PiecesPriced b a q charge InS (l.map pc) := by
  have sums : ∀ (m : List α), (∀ y ∈ m, y ∈ l) → ∀ z ∈ l,
      Execute.secShares b a (S (key z)) (m.map pc) = ((m.filter fun y => key y = key z).map sh).sum := by
    intro m sub z hz
    induction m with
    | nil => rfl
    | cons y m ih =>
      have ih := ih fun w hw => sub w (by simp [hw])
      have hy := sub y (by simp)
      unfold Execute.secShares at ih ⊢
      by_cases e : key y = key z
      · have h1 : Execute.blockSec b a (pc y).slot = some (S (key z)) := by rw [blk y hy, e]
        simp [h1, e, hsh, ih]
      · have ne : S (key y) ≠ S (key z) := fun h => e (inj y hy z hz h)
        have h1 : Execute.blockSec b a (pc y).slot ≠ some (S (key z)) := by rw [blk y hy]; simpa using ne
        simp [h1, e, ih]
  intro pre p post e
  obtain ⟨A, B, rfl, hpre, hB⟩ := List.map_eq_append_iff.mp e
  obtain ⟨z, B', rfl, rfl, -⟩ := List.map_eq_cons_iff.mp hB
  have hz : z ∈ A ++ z :: B' := by simp
  refine ⟨S (key z), hin z hz, blk z hz, ?_⟩
  rw [hval, g A z B' rfl, ← hpre, sums A (fun y hy => by simp [hy]) z hz,
    sums (A ++ z :: B') (fun y hy => hy) z hz, hsh, ← hT z hz]

end Merrillfront.Simulator.Ledger.Lots

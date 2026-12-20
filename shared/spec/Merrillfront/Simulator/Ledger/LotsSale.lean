module

public import Merrillfront.Simulator.Ledger.Lots
public import Merrillfront.Simulator.Run.LiveLiquidation

/-! # The sale of the taxable lots

The sale takes lots from the end of the sorted list through the proved liquidation, with the
observer of `Effects` refreshing the cache and recording gains after each lot. Each lot is paid its
part of the sale's cash, and the parts add up to it. -/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-! ## What each lot of a sale is paid -/

/-- No units are worth nothing. -/
theorem lotsWorth_zero (quote : ℕ) : lotsWorth 0 quote = 0 := by
  have whole := nearest_mul 0 perCent perCent_pos
  simp only [Nat.zero_mul] at whole
  simp [lotsWorth, worthV, ratioV_ne (Nat.pos_iff_ne_zero.mp perCent_pos), whole]

/-- More units are paid no less, also where a worth does not fit. -/
theorem lotsWorth_mono (quote : ℕ) : Monotone fun units => lotsWorth units quote := by
  intro u u' le
  show lotsWorth u quote ≤ lotsWorth u' quote
  unfold lotsWorth
  cases h' : worthV u' quote with
  | none =>
    cases h : worthV u quote with
    | none => exact le_rfl
    | some w => exact (worthV_eq h).2
  | some w' =>
    obtain ⟨w, h⟩ := worth_defined_of_le le le_rfl h'
    rw [h]
    exact worth_mono le le_rfl h h'

theorem worth_of_spec (units quote : U64) :
    books.lots.worth_of units quote ⦃ c => c.val = lotsWorth units.val quote.val ⦄ := by
  unfold books.lots.worth_of
  step with Merrillfront.Simulator.Ledger.worth_spec units quote as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    simp [WP.spec_ok, lotsWorth, ← ho, top, U64.rMax]
  | some c =>
    simp only [Option.map_some] at ho
    simp [WP.spec_ok, lotsWorth, ← ho]

/-- What `take` units are paid after `before` units of the same sale at `quote`: what the units
sold through them are worth less what those sold before them were. A worth that does not fit is
the largest amount (`lotsWorth`) and a count that does not fit the largest count (`soldThrough`),
so the difference is never negative. -/
def partPaid (quote before take : ℕ) : ℕ :=
  lotsWorth (soldThrough before take) quote - lotsWorth before quote

/-- **A lot's proceeds are its part of the sale**, at an integer quote; the call never fails. -/
theorem cents_spec (quote before take : U64) :
    books.U64.Insts.BooksLotsProceeds.cents quote before take ⦃ c =>
      c.val = partPaid quote.val before.val take.val ⦄ := by
  unfold books.U64.Insts.BooksLotsProceeds.cents
  step with through_spec before take as ⟨through, counted⟩
  step with worth_of_spec through quote as ⟨later, laterEq⟩
  step with worth_of_spec before quote as ⟨earlier, earlierEq⟩
  have le : earlier.val ≤ later.val := by
    rw [laterEq, earlierEq, counted]
    exact lotsWorth_mono quote.val (Nat.le_min.mpr ⟨Nat.le_add_right _ _, by scalar_tac⟩)
  step with U64.sub_spec le as ⟨c, cEq, _⟩
  rw [cEq, laterEq, earlierEq, counted, partPaid]

/-- **The lots of a sale are together paid what the sale pays.** The proceeds of a liquidation's
sales at an integer quote (`saleParts`: each its part after the units sold before it, from none)
add up to the worth of all the units sold, rounded once: the cash `sell` gives. -/
theorem parts_paid (quote : ℕ) (sales : List (ℕ × ℕ)) (fits : (sales.map Prod.snd).sum ≤ U64.max) :
    (saleParts (partPaid quote) 0 sales).sum = lotsWorth (sales.map Prod.snd).sum quote := by
  have sum := saleParts_sum (fun units => lotsWorth units quote) (lotsWorth_mono quote) 0 sales (by omega)
  simp only [Nat.zero_add, lotsWorth_zero, Nat.sub_zero] at sum
  exact sum

/-! ## Books that stand for the same Rust books read alike -/

/-- Entries equal after `specEntry` find alike. -/
theorem held_find_agree (k : Key Acct ℕ) :
    ∀ (l l' : List (Key Acct ℕ × Lot)), l.map specEntry = l'.map specEntry →
      held (Record.find k l) = held (Record.find k l') := by
  intro l
  induction l with
  | nil => intro l' h; cases l' with | nil => rfl | cons _ _ => simp at h
  | cons e rest ih =>
    intro l' h
    cases l' with
    | nil => simp at h
    | cons e' rest' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨he, hr⟩ := h
      simp only [specEntry, Prod.mk.injEq] at he
      simp only [Record.find, he.1]
      split
      · simp [held, he.2.1, he.2.2]
      · exact ih rest' hr

theorem ownership_ext {o o' : Ownership ℕ} (h : o.owners = o'.owners) : o = o' := by
  cases o; cases o'; simp only at h; subst h; rfl

theorem slotRep_unique {rb : Option books.Block} {sb sb' : Option (Block ℕ ℕ)} (h : SlotRep rb sb)
    (h' : SlotRep rb sb') : sb = sb' := by
  cases rb <;> cases sb <;> cases sb' <;> simp only [SlotRep] at h h'
  · rfl
  · rename_i rb sb sb'
    obtain ⟨s1, d1, o1⟩ := h
    obtain ⟨s2, d2, o2⟩ := h'
    have sec : sb.security = sb'.security := s1.symm.trans s2
    have day : sb.acquired = sb'.acquired :=
      Date.days_injective ((d1.symm.trans d2))
    have own : sb.owners = sb'.owners := ownership_ext (o1.1.symm.trans o2.1)
    cases sb; cases sb'
    simp only at sec day own
    subst sec day own
    rfl

theorem forall2_unique : ∀ {xs : List (Option books.Block)} {l l' : List (Option (Block ℕ ℕ))},
    List.Forall₂ SlotRep xs l → List.Forall₂ SlotRep xs l' → l = l'
  | [], _, _, h, h' => by
    cases h; cases h'; rfl
  | _ :: _, _, _, h, h' => by
    cases h with
    | cons a1 r1 =>
      cases h' with
      | cons a2 r2 => rw [slotRep_unique a1 a2, forall2_unique r1 r2]

/-- Two specification books that both stand for the same Rust books hold the same blocks. -/
theorem lots_agree {raw : books.Books} {b b' : RustSpecBooks 2 W} (rep : Represents 2 raw b)
    (rep' : Represents 2 raw b') (a : Acct) : b.holdings.lots a = b'.holdings.lots a := by
  by_cases inside : a.val < raw.accounts.length
  · have fits : a.val < 2 ^ UScalarTy.Usize.numBits := by
      have := a.isLt
      scalar_tac
    let i := Usize.ofNatCore a.val fits
    have same : Acct.of i = a := Fin.ext (by simp [Acct.of, i])
    have bound : i.val < raw.accounts.length := by simpa [i] using inside
    rw [← same]
    have h1 := (account_at rep i bound).2.2.2.2
    have h2 := (account_at rep' i bound).2.2.2.2
    exact forall2_unique h1 h2
  · have outside : raw.accounts.val.length ≤ a.val := by
      simpa [alloc.vec.Vec.length] using Nat.le_of_not_gt inside
    exact ((rep.1 a outside).2).trans ((rep'.1 a outside).2).symm

/-- ... and read every pool entry alike. -/
theorem entry_agree {raw : books.Books} {b b' : RustSpecBooks 2 W} (rep : Represents 2 raw b)
    (rep' : Represents 2 raw b') (j : Fin 2) (o p : ℕ) :
    held ((b.records j o).get (.pool p)) = held ((b'.records j o).get (.pool p)) := by
  obtain ⟨len, rr⟩ := rep.2.2
  obtain ⟨len', rr'⟩ := rep'.2.2
  have hj : j.val < raw.records.val.length := by rw [len]; exact j.isLt
  obtain ⟨pv, found⟩ : ∃ pv, raw.records.val[j.val]? = some pv := ⟨_, List.getElem?_eq_getElem hj⟩
  have h1 := rr j pv found o
  have h2 := rr' j pv found o
  cases hp : pv.val[o]? with
  | none =>
    simp only [hp, Option.elim] at h1 h2
    simp [Record.get, h1, h2, Record.find, held]
  | some r0 =>
    simp only [hp, Option.elim] at h1 h2
    have l1 := h1.1
    have l2 := h2.1
    unfold ListRep at l1 l2
    have same := l1.symm.trans l2
    have g1 := poolsOf_get (b.records j o) (.pool p)
    have g2 := poolsOf_get (b'.records j o) (.pool p)
    simp only [isPool, ite_true] at g1 g2
    rw [← g1, ← g2]
    exact held_find_agree (.pool p) _ _ same

theorem sharesIn_of_held {l l' : Option Lot} (h : held l = held l') : sharesIn l = sharesIn l' := by
  cases l <;> cases l' <;> simp_all [held, sharesIn]

theorem basisIn_of_held {l l' : Option Lot} (h : held l = held l') : basisIn l = basisIn l' := by
  cases l <;> cases l' <;> simp_all [held, basisIn]

theorem poolEntry_agree {bs bs' : ℕ → RustSpecBooks 2 W} {shards : Slice books.Books}
    (reps : ∀ i raw, shards.val[i]? = some raw → Represents 2 raw (bs i) ∧ Represents 2 raw (bs' i))
    {p : ℕ} (routed : p / 8 < shards.length) (o : ℕ) :
    sharesIn (poolEntry bs p o) = sharesIn (poolEntry bs' p o) ∧
      basisIn (poolEntry bs p o) = basisIn (poolEntry bs' p o) := by
  obtain ⟨r1, r2⟩ := reps _ _ (List.getElem?_eq_getElem routed)
  have := entry_agree r1 r2 1 o p
  exact ⟨sharesIn_of_held this, basisIn_of_held this⟩

/-- A shard that stands for one set of specification books and satisfies `ShardOk` satisfies it
for any other books it stands for. -/
theorem shardOk_of_represents {raw : books.Books} {b b' : RustSpecBooks 2 W} (ok : ShardOk raw b)
    (rep' : Represents 2 raw b') : ShardOk raw b' := by
  have lots := lots_agree ok.represents rep'
  have acc : ∀ a : Acct, a.val < 3 → ∃ (i : Usize) (acc : books.Account), Acct.of i = a ∧
      raw.accounts.val[i.val]? = some acc := by
    intro a small
    have lt : a.val < raw.accounts.val.length := by
      have := ok.opened; simp only [alloc.vec.Vec.length] at this; omega
    have fits : a.val < 2 ^ UScalarTy.Usize.numBits := by
      have := a.isLt
      scalar_tac
    refine ⟨Usize.ofNatCore a.val fits, raw.accounts.val[a.val], Fin.ext (by simp [Acct.of]), ?_⟩
    simp
  refine ⟨rep', fun a => ?_, ok.opened, fun a small => ?_, fun a small => ?_, fun a small x hx => ?_,
    fun a small slot blk found x hx => ?_⟩
  · by_cases inside : a.val < raw.accounts.val.length
    · have fits : a.val < 2 ^ UScalarTy.Usize.numBits := by
        have := a.isLt
        scalar_tac
      let i := Usize.ofNatCore a.val fits
      have same : Acct.of i = a := Fin.ext (by simp [Acct.of, i])
      have bound : i.val < raw.accounts.length := by simpa [i] using inside
      rw [← same, ← (account_at rep' i bound).1, (account_at ok.represents i bound).1, ok.cash]
    · have outside : raw.accounts.val.length ≤ a.val := Nat.le_of_not_gt inside
      exact (rep'.1 a outside).1
  · obtain ⟨i, acc, same, found⟩ := acc a small
    have h1 := (ok.represents.2.1 i acc found).2.2.2.1 0
    have h2 := (rep'.2.1 i acc found).2.2.2.1 0
    rw [same] at h1 h2
    have := ok.lotKeyed a small
    rw [h1] at h2
    have h3 := Option.some.inj h2
    rw [← h3]; exact this
  · obtain ⟨i, acc, same, found⟩ := acc a small
    have h1 := (ok.represents.2.1 i acc found).2.2.2.1 1
    have h2 := (rep'.2.1 i acc found).2.2.2.1 1
    rw [same] at h1 h2
    rw [h1] at h2
    have h3 := Option.some.inj h2
    rw [← h3]; exact ok.pooled a small
  · obtain ⟨i, acc, same, found⟩ := acc a small
    have h1 := (ok.represents.2.1 i acc found).2.1
    have h2 := (rep'.2.1 i acc found).2.1
    rw [same] at h1 h2
    have e : (b'.holdings.holding a).ownership.owners = (b.holdings.holding a).ownership.owners :=
      h2.1.symm.trans h1.1
    rw [e] at hx
    exact ok.owned a small x hx
  · rw [← lots a] at found
    exact ok.blockOwned a small slot blk found x hx

/-- **The invariant does not depend on which books stand for the shards.** -/
theorem LotsInv.transfer {index : books.lots.Index} {shards : Slice books.Books}
    {bs bs' : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs)
    (rep : ∀ i raw, shards.val[i]? = some raw → Represents 2 raw (bs' i)) : LotsInv index shards bs' := by
  have reps : ∀ i raw, shards.val[i]? = some raw → Represents 2 raw (bs i) ∧ Represents 2 raw (bs' i) :=
    fun i raw h => ⟨(inv.shard i raw h).represents, rep i raw h⟩
  have lots : ∀ i raw, shards.val[i]? = some raw → ∀ a, (bs' i).holdings.lots a = (bs i).holdings.lots a :=
    fun i raw h a => lots_agree (reps i raw h).2 (reps i raw h).1 a
  have pe : ∀ p o, p < index.pools.val.length →
      sharesIn (poolEntry bs' p o) = sharesIn (poolEntry bs p o) ∧
        basisIn (poolEntry bs' p o) = basisIn (poolEntry bs p o) := fun p o hp =>
    ⟨(poolEntry_agree reps (inv.routed p hp) o).1.symm, (poolEntry_agree reps (inv.routed p hp) o).2.symm⟩
  refine ⟨fun i raw h => shardOk_of_represents (inv.shard i raw h) (rep i raw h), inv.routed, inv.purchase,
    ⟨fun p o hp ho => ?_, fun o ho => ?_, fun o ho => ?_⟩, inv.fits, ?_, ?_, inv.distinct, ?_, inv.sorted,
    inv.entered, ?_⟩
  · rw [(pe p o hp).1, (pe p o hp).2]; exact inv.cache.entries p o hp ho
  · rw [inv.cache.units o ho]
    exact Finset.sum_congr rfl fun p _ => by rw [(pe p o p.2).1]
  · rw [inv.cache.cost o ho]
    exact Finset.sum_congr rfl fun p _ => by rw [(pe p o p.2).2]
  · intro t ht
    exact inv.ticketShard t ht
  · intro t ht
    obtain ⟨blk, found, sec, lt⟩ := inv.live t ht
    obtain ⟨raw, atRaw⟩ : ∃ raw, shards.val[t.pool.val / 8]? = some raw :=
      ⟨_, List.getElem?_eq_getElem (inv.ticketShard t ht).1⟩
    exact ⟨blk, by rw [lots _ raw atRaw]; exact found, sec, lt⟩
  · intro i raw h a slot blk small found
    rw [lots i raw h] at found
    exact inv.complete i raw h a slot blk small found
  · intro i raw h
    have := inv.slots i raw h
    simpa [lots i raw h] using this

end Merrillfront.Simulator.Ledger.Lots

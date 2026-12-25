module

public import Merrillfront.Program.Proof.Add

/-! # The month is the page's

Whatever `trade`, `pay`, `owed`, `act`, `arrive` and `live` return is what the page says, for the household that the history says. They
may refuse. -/

@[expose] public section

namespace Domain.Tax.Proof
open Aeneas.Std Merrillfront.Law Merrillfront.Law.RustTaxes.Returned household

variable {f : Facts} {g : household.Facts} {r r' : household.Household} {h : Household} {law : Law Word}
  {K : household.Household → Household → Prop}

/-- `Is` leaves out what the household has kept of the law's own work: what came of a year that is over, and what this month's instalments
ask. The law's proof says what these are, `K`, and shows this of it. -/
structure Keeps (g : household.Facts) (f : Facts) (law : Law Word) (K : household.Household → Household → Prop) : Prop where
  told : Told g f
  add {r r' h w cs} : Is f r h → K r h → act.add r g w cs = .ok r' → K r' (h.add (word w) (changes cs))
  arrive {r r₁ r₂ r₃ r₄ h m} {m' : Market} : Is f r h → K r h → act.begin r g m = .ok r₁ → Is f r₁ { h with month := h.month + 1, market := m' } →
    act.close r₁ g = .ok r₂ → act.ask r₂ g 2#usize = .ok r₃ → act.ask r₃ g 1#usize = .ok r₄ → K r₄ { h with month := h.month + 1, market := m' }
  bills {r h bs} : Is f r h → K r h → household.law.bills r g = .ok bs → bs.val.map bill = law h

/-- The household is what its history comes to, with what the law keeps. -/
abbrev Holds (f : Facts) (K : household.Household → Household → Prop) (r : household.Household) (h : Household) : Prop := Is f r h ∧ K r h

theorem Keeps.both {w : household.Word} {cs : alloc.vec.Vec household.Change} (keeps : Keeps g f law K) (is : Holds f K r h) (run : act.add r g w cs = .ok r') :
    Holds f K r' (h.add (word w) (changes cs)) := ⟨add_is is.1 keeps.told run, keeps.add is.1 is.2 run⟩

/-! ## A trade and a payment -/

theorem priced {n p : ℕ} : (n : ℚ) * (p / (SCALE.val : ℚ)) = ((n * p : ℕ) : ℚ) / SCALE.val := by push_cast; ring

theorem trade_is {t : household.Trade} (keeps : Keeps g f law K) (is : Holds f K r h) (run : act.trade r g t = .ok r') :
    Holds f K r' (h.trade (trade t)) := by
  revert run; unfold act.trade; back
  rintro ⟨v, hv, i, hi, run⟩
  have owns := is.1.owns t.payer.val t.give.val
  rw [row hv, hi] at owns
  rcases run with ⟨short, rfl⟩ | ⟨enough, s, hs, m, hm, b, hb, n, hn, run⟩
  · rw [Household.trade, ite_eq_right]
    · exact is
    · rintro ⟨has, -⟩
      have : ((t.given.val : ℕ) : ℤ) ≤ i.val := has.trans owns.le
      omega
  have fair : (t.taken.val : ℚ) * h.market.buy (asset t.take.val) ≤ t.given.val * h.market.sell (asset t.give.val) ↔ n.val ≤ m.val := by
    have pos : (0 : ℚ) < SCALE.val := by unfold SCALE; norm_num
    rw [is.1.buy _ _ hb, is.1.sell _ _ hs, price_eq, price_eq, priced, priced, div_le_div_iff_of_pos_right pos, hn, hm]; exact_mod_cast Iff.rfl
  rcases run with ⟨dear, rfl⟩ | ⟨ok, a, ha, a', ha', cs, hcs, b, hb, cs', hcs', run⟩
  · rw [Household.trade, ite_eq_right]
    · exact is
    · rintro ⟨-, h⟩; have := fair.mp h; omega
  · have has : (t.given.val : ℤ) ≤ h.owns t.payer.val (asset t.give.val) := by rw [owns]; simp only [amount, Option.map_some, Option.getD_some]; omega
    rw [Household.trade, ite_eq_left ⟨has, fair.mpr (by omega)⟩]
    have := keeps.both is run
    simpa [changes, hcs', hcs, change, trade, ha, ha', hb, alloc.vec.Vec.with_capacity] using this

theorem pay_is {a : Usize} {b : household.Bill} {n : I128} (keeps : Keeps g f law K) (is : Holds f K r h) (run : act.pay r g a b = .ok (r', n)) :
    Holds f K r' (h.pay a.val (bill b)) ∧ n.val = min b.amount.val (max 0 (h.owns a.val (asset b.asset.val))) := by
  revert run; unfold act.pay; back
  rintro ⟨v, hv, i, hi, has, hhas, m, hm, z, hz, cs, hcs, r₁, run, rfl, same⟩
  have owns := is.1.owns a.val b.asset.val
  rw [row hv, hi] at owns
  have amount : m.val = min b.amount.val (max 0 (h.owns a.val (asset b.asset.val))) := by
    rw [owns]; simp only [Proof.amount, Option.map_some, Option.getD_some]
    omega
  refine ⟨?_, same ▸ amount⟩
  have := keeps.both is run
  simpa [changes, hcs, change, hz, amount, Household.pay, bill, alloc.vec.Vec.with_capacity] using this

theorem owed_is {b b' : household.Bill} (is : Is f r h) (told : Told g f) (run : act.owed r g b = .ok b') : bill b' = h.owed (bill b) := by
  revert run; unfold act.owed
  obtain ⟨w, x, n⟩ := b
  cases w <;> back' <;> try (intro run; simp at run; done)
  rename_i c year
  rintro ⟨u, hu, _, rfl, i, hi, _, rfl, y, hy, s, hs, m, hm, z, hz, rfl⟩
  rw [size] at hy
  have paid := (is.years i.val).paid (country c)
  rw [hy, show f.first + i.val = year.val by rw [told.first]; omega, ← country_is hs] at paid
  simp only [Option.getD_some, List.getElem!_eq_getElem?_getD, hm] at paid
  simp only [Household.owed, bill, word, unit_is told hu, paid, hz]

/-! ## A month -/

/-- What was paid of each thing a household chose to spend. -/
def spent (payer : ℕ) : Household → List (Word × Asset × ℕ) → List ℤ
  | _, [] => []
  | h, s :: l => min s.2.2 (max 0 (h.owns payer s.2.1)) :: spent payer (h.pay payer ⟨s.1, s.2.1, s.2.2⟩) l

/-- A household that has traded and paid what is due. -/
def settled (law : Law Word) (h : Household) (d : Decision Word) : Household :=
  (law (d.trades.foldl Household.trade h)).foldl (fun h due => h.pay d.payer (h.owed due)) (d.trades.foldl Household.trade h)

theorem settle_is {d : household.Decision}
    (keeps : Keeps g f law K) (is : Holds f K r h) (run : act.settle r g d = .ok r') :
    Holds f K r' (settled law h (decision d)) := by
  revert run; unfold act.settle; back
  rintro ⟨r₁, p, first, due, hdue, second⟩
  obtain ⟨is, rfl⟩ := list_loop d.trades.val (·.2.val) (fun s l y => ∀ h, Holds f K s.1 h → Holds f K y.1 ((l.map trade).foldl Household.trade h) ∧ y.2 = d.payer) (by
    rintro ⟨r, i⟩ o; unfold act.settle_loop0.body; back
    rintro (⟨h, t, ht, r₁, run, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨t, ht, hj, fun l y ih h is => ih _ (trade_is keeps is run)⟩
    · exact ⟨by simpa using h, fun h is => ⟨is, rfl⟩⟩) first h is
  have := list_loop due.val (·.2.val) (fun s l y => ∀ h, Holds f K s.1 h →
      Holds f K y ((l.map bill).foldl (fun h due => h.pay d.payer.val (h.owed due)) h)) (by
    rintro ⟨r, i⟩ o; unfold act.settle_loop1.body; back
    rintro (⟨h, b, hb, b', owe, r₁, n, run, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨b, hb, hj, fun l y ih h is => ih _ (by have := (pay_is keeps is run).1; rwa [owed_is is.1 keeps.told owe] at this)⟩
    · exact ⟨by simpa using h, fun h is => is⟩) second _ is
  rw [show due.val.drop _ = due.val from rfl, keeps.bills is.1 is.2 hdue] at this
  exact this

/-- **The household acts**, and is told what was paid of each thing it chose to spend. -/
theorem act_is {d : household.Decision} {ns : alloc.vec.Vec I128}
    (keeps : Keeps g f law K) (is : Holds f K r h) (run : act.act r g d = .ok (r', ns)) :
    Holds f K r' (h.act law (decision d)) ∧ ns.val.map (·.val) = spent d.payer.val (settled law h (decision d)) (decision d).spends := by
  revert run; unfold act.act; back
  rintro ⟨r₁, first, r₂, ns', second, r₃, third, rfl, rfl⟩
  have is := settle_is keeps is first
  obtain ⟨is, ns, paid, all⟩ := list_loop d.spends.val (·.2.2.val) (fun s l y => ∀ h, Holds f K s.1 h →
      let l := l.map fun ((w, x, n) : household.Word × Usize × U128) => (word w, asset x.val, n.val)
      Holds f K y.1 (l.foldl (fun h s => h.pay d.payer.val ⟨s.1, s.2.1, s.2.2⟩) h) ∧ ∃ ns : List I128, ns.map (·.val) = spent d.payer.val h l ∧ y.2.val = s.2.1.val ++ ns) (by
    rintro ⟨r, ns, i⟩ o; unfold act.act_loop0.body; back
    rintro (⟨h, w, x, n, hs, a, ha, r₁, m, run, ns', hns, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨w, x, n, hs, hj, fun l y ih h is => ?_⟩
      have one := pay_is keeps is run
      simp only [bill, ha] at one
      obtain ⟨is, ms, paid, all⟩ := ih _ one.1
      exact ⟨is, m :: ms, by simp only [List.map_cons, spent]; rw [paid, one.2], by rw [all, hns]; simp⟩
    · exact ⟨by simpa using h, fun h is => ⟨is, [], rfl, by simp⟩⟩) second _ is
  refine ⟨?_, ?_⟩
  · have := list_loop d.notes.val (·.2.val) (fun s l y => ∀ h, Holds f K s.1 h → Holds f K y ((l.map word).foldl (·.add · []) h)) (by
      rintro ⟨r, i⟩ o; unfold act.act_loop1.body; back
      rintro (⟨h, w, hw, r₁, run, j, hj, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨w, hw, hj, fun l y ih h is => ih _ (keeps.both is run)⟩
      · exact ⟨by simpa using h, fun h is => is⟩) third _ is
    exact this
  · refine .trans ?_ paid; rw [all]; simp [alloc.vec.Vec.with_capacity]

/-! ## The next month -/

theorem zeros {α : Type} {c : core.clone.Clone α} {x : α} {n : Usize} {v : alloc.vec.Vec α} (same : c.clone x = .ok x)
    (run : alloc.vec.from_elem_global c x n = .ok v) (i : ℕ) : v.val[i]? = none ∨ v.val[i]? = some x := by
  have := alloc.vec.from_elem_global_spec c x n same
  rw [run, WP.spec_ok] at this
  rw [this.1, List.getElem?_replicate]; split <;> simp

/-- Whoever keeps what the law reads of each year keeps the household. -/
theorem keep_years {ys : alloc.vec.Vec household.Year} (is : Is f r h) (same : ∀ i, YearIs f h (f.first + i) (yearAt r.years i) → YearIs f h (f.first + i) (yearAt ys i)) :
    Is f { r with years := ys } h := { is with years := fun i => same i (is.years i) }

/-- **A month begins**, with its own prices. -/
theorem begin_is {m : household.Market} {m' : Market} (buy : Prices m.buy m'.buy) (sell : Prices m.sell m'.sell) (is : Is f r h) (run : act.begin r g m = .ok r') :
    Is f r' { h with month := h.month + 1, market := m' } := by
  revert run; unfold act.begin act.blank; simp only [replace_eq]; back'
  rintro ⟨_, hb, ⟨⟩, rfl, _, hs, ⟨⟩, rfl, t, ht, z, hz, run⟩
  have none (p : ℕ) : amount z.val[p]? = 0 := by rcases zeros rfl hz p with h | h <;> rw [h] <;> rfl
  have is : Is f { r with month := t, market := m, bought := z, bought_last := r.bought } { h with month := h.month + 1, market := m' } := {
    is with
    month := by rw [ht, ← is.month]
    buy, sell
    past := fun e mem => (is.past e mem).trans (Nat.le_succ _)
    bought := fun x => by
      rw [none, List.filter_eq_nil_iff.mpr]
      · rfl
      · intro e mem; have := is.past e mem; simp; omega
    boughtLast := fun x => by rw [← is.bought]; simp
    years := fun i => { is.years i with }
    dollar := ⟨by simpa [DOLLAR] using hb, by simpa [DOLLAR] using hs⟩ }
  rcases run with ⟨_, -, ⟨-, _, -, ⟨-, _, ⟨v, hv, rfl⟩, ys, hys, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩⟩ <;> try exact is
  refine keep_years is fun i old => ?_
  unfold yearAt at *
  rw [hys, List.getElem?_append]
  split
  · exact old
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt ‹_›)] at old
    rcases k : i - r.years.val.length with _ | n
    · have none (p : ℕ) : amount v.val[p]? = 0 := by rcases zeros rfl hv p with h | h <;> rw [h] <;> rfl
      exact { old with
        held := fun c p => by rw [old.held]; cases c <;> simp [entry, slot, blank, Array.make, Array.repeat, none] <;> rfl
        premiums := fun p => by rw [old.premiums]; simp [none, blank]; rfl }
    · simpa using old

theorem close_is (is : Is f r h) (run : act.close r g = .ok r') : Is f r' h := by
  revert run; unfold act.close; back'
  rintro ⟨_, -, ⟨-, ⟨-, c, -, i, -, o, _, ⟨ho, rfl⟩, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩⟩ <;> try exact is
  exact keep_years is (one_year ho (P := fun i a b => YearIs f h (f.first + i) a → YearIs f h (f.first + i) b) (fun old => { old with }) fun _ _ => id)

theorem ask_is {n : Usize} (is : Is f r h) (run : act.ask r g n = .ok r') : Is f r' h := by
  revert run; unfold act.ask; back'
  rintro (⟨-, i, -, a, -, o, _, ⟨ho, rfl⟩, rfl⟩ | ⟨-, rfl⟩) <;> try exact is
  exact keep_years is (one_year ho (P := fun i a b => YearIs f h (f.first + i) a → YearIs f h (f.first + i) b) (fun old => { old with }) fun _ _ => id)

/-- What a month brings, as the page has it. -/
structure Brings (n : household.Arrival) (m : Month Word) : Prop where
  buy : Prices n.market.buy m.market.buy
  sell : Prices n.market.sell m.market.sell
  events : m.events = n.events.val.map fun (w, cs) => (word w, changes cs)

/-- **The next month arrives.** -/
theorem arrive_is {n : household.Arrival} {m : Month Word} (brings : Brings n m) (keeps : Keeps g f law K) (is : Holds f K r h) (run : act.arrive r g n = .ok r') :
    Holds f K r' (h.arrive m) := by
  revert run; unfold act.arrive; back
  rintro ⟨r₁, h₁, r₂, h₂, r₃, h₃, r₄, h₄, run⟩
  have next := begin_is brings.buy brings.sell is.1 h₁
  have := list_loop n.events.val (·.2.val) (fun s l y => ∀ h, Holds f K s.1 h →
      Holds f K y ((l.map fun ((w, cs) : household.Word × alloc.vec.Vec household.Change) => (word w, changes cs)).foldl (fun h e => h.add e.1 e.2) h)) (by
    rintro ⟨r, i⟩ o; unfold act.arrive_loop.body; back
    rintro (⟨h, w, cs, hw, r₁, run, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨w, cs, hw, hj, fun l y ih h is => ih _ (keeps.both is run)⟩
    · exact ⟨by simpa using h, fun h is => is⟩) run _ ⟨ask_is (ask_is (close_is next h₂) h₃) h₄, keeps.arrive is.1 is.2 h₁ next h₂ h₃ h₄⟩
  rw [Household.arrive, brings.events]; exact this

/-- **A household opens** with nothing in it. -/
theorem empty_is {month : U32} {market : household.Market} {owner : alloc.vec.Vec Usize} {people : Usize} {m : Market}
    (buy : Prices market.buy m.buy) (sell : Prices market.sell m.sell) (opener : ∀ a p, owner.val[a]? = some p → f.opener a = p.val)
    (run : act.empty month market owner people = .ok r) : Is f r ⟨[], month.val, m⟩ := by
  revert run; unfold act.empty; back
  rintro ⟨_, hb, ⟨⟩, rfl, _, hs, ⟨⟩, rfl, died, hd, z, hz, v, hv, v₂, h₂, v₃, h₃, rfl⟩
  have none (p : ℕ) : amount z.val[p]? = 0 := by rcases zeros rfl hz p with h | h <;> rw [h] <;> rfl
  have alive : ∀ (p : ℕ) m, died.val[p]? = some m → m = .none := by
    have := list_loop (List.replicate people.val ()) (·.val.length) (fun s _ y => (∀ m ∈ s.val, m = .none) → ∀ m ∈ y.val, m = .none) (by
      intro s o; unfold act.empty_loop.body; back
      rintro (⟨h, t, ht, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨(), by rw [List.getElem?_replicate, ite_eq_left (by simpa using h)], by simp [ht], fun l y ih old => ih fun m mem => by
          rw [ht] at mem; rcases List.mem_append.mp mem with mem | mem
          · exact old m mem
          · simpa using mem⟩
      · exact ⟨by simpa using h, id⟩) hd (by simp [alloc.vec.Vec.with_capacity])
    exact fun p m at_ => this m (List.mem_of_getElem? at_)
  exact {
    month := rfl
    buy, sell
    past := nofun
    events := rfl
    owns := fun a x => by
      rcases zeros (copied (fun _ => rfl) z) hv a with h | h <;> simp only [entry, h]
      · rfl
      · exact (congrArg Nat.cast (none x)).symm
    lots := rfl
    sold := nofun
    owner := opener
    died := fun p m h => by rw [alive p m h]; rfl
    pools := fun p x _ => by
      rcases zeros (copied (fun _ => rfl) v₂) h₃ p with h | h <;> simp only [entry, h]
      · rfl
      · rcases zeros rfl h₂ x with h | h <;> simp only [Option.bind_some, h] <;> rfl
    bought := fun x => by rw [none]; rfl
    boughtLast := fun x => by rw [none]; rfl
    years := fun i => by
      refine ⟨rfl, rfl, fun c p => ?_, fun p => rfl, fun c => ?_, .none⟩ <;> cases c <;> rfl
    dollar := ⟨by simpa [DOLLAR] using hb, by simpa [DOLLAR] using hs⟩
    shares := nofun
    there := fun a x => by simp }

/-- **To live a month.** The world and the policy are each given the household and nothing else. -/
theorem live_is {W P : Type} {w : act.World W} {p : act.Policy P} {world : W} {policy : P} {ns : alloc.vec.Vec I128} {world' : World Word} {policy' : Policy Word}
    (brings : ∀ {r h n}, Is f r h → K r h → w.next world r = .ok n → Brings n (world' h))
    (decides : ∀ {r h d}, Is f r h → K r h → p.decide policy r = .ok d → decision d = policy' h)
    (keeps : Keeps g f law K) (is : Holds f K r h) (run : act.live w p world g policy r = .ok (r', ns)) :
    Holds f K r' (live world' law policy' h) ∧
      ns.val.map (·.val) = spent (policy' h).payer (settled law h (policy' h)) (policy' h).spends := by
  revert run; unfold act.live; back
  rintro ⟨d, hd, r₁, _, acts, n, hn, r₂, arrives, rfl, rfl⟩
  have acts := act_is keeps is acts
  unfold Domain.live; rw [← decides is.1 is.2 hd]
  exact ⟨arrive_is (brings acts.1.1 acts.1.2 hn) keeps acts.1 arrives, acts.2⟩

end Domain.Tax.Proof

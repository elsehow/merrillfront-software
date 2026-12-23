module

public import Merrillfront.Simulator.Ledger.TieDied

/-!
# The gain a death deems realized, of the ledger against the specification

The ledger's death adds to the dead owner's Canadian tally the gain `lots::pass` returns for each sleeve:
each pool the dead owner holds a part of, valued once at the sleeve's quote, less the cost the pool
carried (`Lots.inheritingPass_gain`). The specification's death deems each of the dead owner's records
under a key sold whole, at the value of all its shares at once, and books the gain on the day of the
death in the account that holds them (`Household.die`, ITA s. 70(5)). Here the two are shown to be one
figure, pool by pool (`deemed_residual`):

* Section 1: what booking a history leaves in the register (`book_quiet`, `book_on`), and that a run
  of deemed sales realizes exactly what it adds to the records' cost (`run_deems`, `basis_sum`).
* Section 2: the specification's death, key by key (`rules_died`) and in the register (`die_book`).
* Section 3: the ledger's gain against it (`deemed_residual`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Merrillfront

/-! ## 1. Booking and deemed sales -/

section Book

variable {Jc Pn Ac Sc Wr : Type} [DecidableEq Jc] [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc] [Fintype Ac]

/-- **A history that realizes nothing leaves the record of realized gains as it was**, booked. -/
theorem book_quiet (date : Date) :
    ∀ (ops : List (Books.Op Jc Pn Ac Sc × Ac)) (b b' : Books Jc Pn Ac Sc Wr) (r r' : Books.Register Jc Pn Ac Sc Wr),
      Books.book date ops b r = some (b', r') →
      (∀ x ∈ ops, ∀ (b1 b2 : Books Jc Pn Ac Sc Wr) c, b1.step x.1 = some (b2, c) → ∀ j m, (c j m).gain = 0) →
      r'.realized = r.realized
  | [], b, b', r, r', h, _ => by
    simp only [Books.book, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]
  | (op, account) :: rest, b, b', r, r', h, quiet => by
    simp only [Books.book, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨next, c, st, booked⟩ := h
    rw [book_quiet date rest next b' _ r' booked fun x mem => quiet x (List.mem_cons_of_mem _ mem)]
    funext j m
    simp [Books.gained, quiet _ List.mem_cons_self b next c st j m]

/-- **A history booked in one account** grows each member's record of realized gains by entries dated
the day it is booked, in that account, that add up to what its run reports them realizing. -/
theorem book_on (date : Date) (acc : Ac) :
    ∀ (ops : List (Books.Op Jc Pn Ac Sc × Ac)) (b b' : Books Jc Pn Ac Sc Wr) (r r' : Books.Register Jc Pn Ac Sc Wr),
      Books.book date ops b r = some (b', r') → (∀ x ∈ ops, x.2 = acc) →
      ∃ ch, b.run (ops.map (·.1)) = some (b', ch) ∧ ∀ j m, ∃ added, r'.realized j m = r.realized j m ++ added ∧
        (∀ x ∈ added, x.date = date ∧ x.account = acc) ∧ (added.map (·.gain)).sum = (ch j m).gain
  | [], b, b', r, r', h, _ => by
    simp only [Books.book, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, rfl, fun j m => ⟨[], by simp, by simp, by simp⟩⟩
  | (op, account) :: rest, b, b', r, r', h, on => by
    simp only [Books.book, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨next, c, st, booked⟩ := h
    obtain ⟨ch, ran, each⟩ := book_on date acc rest next b' _ r' booked fun x mem => on x (List.mem_cons_of_mem _ mem)
    have ha : account = acc := on _ List.mem_cons_self
    refine ⟨c + ch, by simp [Books.run, st, ran], fun j m => ?_⟩
    obtain ⟨added, hr, dated, sum⟩ := each j m
    refine ⟨Books.gained date account c j m ++ added, by rw [hr, List.append_assoc], fun x mem => ?_, ?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · unfold Books.gained at mem
        split at mem
        · cases mem
        · rw [List.mem_singleton] at mem
          subst mem
          exact ⟨rfl, ha⟩
      · exact dated x mem
    · rw [List.map_append, List.sum_append, Books.sum_gained, sum]
      rfl

omit [DecidableEq Jc] [DecidableEq Pn] [Fintype Ac] in
/-- What entries dated `date` in `acc` add to a member's gains in `acc` in a tax year: all of them in
the date's year, none in another. -/
theorem gainsIn_dated (added : List (Realized Ac)) (date : Date) (acc : Ac)
    (dated : ∀ x ∈ added, x.date = date ∧ x.account = acc) (y : ℕ) :
    TieBasket.gainsIn added acc y = if date.taxYear.year = y then (added.map (·.gain)).sum else 0 := by
  unfold TieBasket.gainsIn
  split
  · rename_i hy
    rw [List.filter_eq_self.mpr fun x mem => by
      obtain ⟨hd, ha⟩ := dated x mem
      simp [hd, ha, hy]]
  · rename_i hy
    rw [List.filter_eq_nil_iff.mpr fun x mem => by
      obtain ⟨hd, -⟩ := dated x mem
      simp [hd, hy]]
    rfl

/-- **A run of deemed sales realizes what it adds to the records' cost**: each member's record costs
after the run what it cost before and the gain the run realizes for them; a member none of the sales
is of realizes nothing. -/
theorem run_deems : ∀ (ops : List (Books.Op Jc Pn Ac Sc)) (a b : Books Jc Pn Ac Sc Wr) (ch : Jc → Pn → Change),
    a.run ops = some (b, ch) → (∀ op ∈ ops, ∃ j m k n v, op = .deemSale j m k n v) → ∀ j m,
      ((b.records j m).basis : ℤ) = (a.records j m).basis + (ch j m).gain ∧
      ((∀ op ∈ ops, ∀ k n v, op ≠ .deemSale j m k n v) → (ch j m).gain = 0)
  | [], a, b, ch, h, _ => by
    simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro j m
    exact ⟨by simp, fun _ => rfl⟩
  | op :: rest, a, b, ch, h, each => by
    simp only [Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨b1, c1, st, b', c2, ran, rfl, rfl⟩ := h
    obtain ⟨j', m', k', n', v', rfl⟩ := each _ List.mem_cons_self
    simp only [Books.step, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at st
    obtain ⟨b1', cost, hreb, rfl, rfl⟩ := st
    obtain ⟨r, hr, -, -, hrec⟩ := Books.rebase_eq hreb
    have ih := run_deems rest _ _ c2 ran fun op mem => each op (List.mem_cons_of_mem _ mem)
    have hb := Record.basis_rebase _ _ _ _ _ _ hr
    intro j m
    obtain ⟨ih1, ih2⟩ := ih j m
    simp only [Pi.add_apply, Change.gain_add, Books.gain_only]
    refine ⟨?_, fun none => ?_⟩
    · rw [ih1, hrec]
      by_cases e : j = j' ∧ m = m'
      · obtain ⟨rfl, rfl⟩ := e
        simp only [Function.update_self, and_self, ↓reduceIte]
        omega
      · simp only [e, ↓reduceIte]
        have : Function.update a.records j' (Function.update (a.records j') m' r) j m = a.records j m := by
          by_cases hj : j = j'
          · subst hj
            have hm : m ≠ m' := fun hm => e ⟨rfl, hm⟩
            simp [Function.update_of_ne hm]
          · simp [Function.update_of_ne hj]
        rw [this]
        omega
    · have e : ¬(j = j' ∧ m = m') := by
        rintro ⟨rfl, rfl⟩
        exact none _ List.mem_cons_self k' n' v' rfl
      simp only [e, ↓reduceIte]
      rw [ih2 fun op mem => none op (List.mem_cons_of_mem _ mem), zero_add]

omit [DecidableEq Jc] [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc] [Fintype Ac] in
/-- **A record's cost is the cost under each key it holds**, added over any keys that include them. -/
theorem basis_sum {K : Type} [DecidableEq K] (T : Finset K) :
    ∀ (es : List (K × Lot)), (es.map (·.1)).Nodup → (∀ k ∈ es.map (·.1), k ∈ T) →
      (((es.map (·.2.basis)).sum : ℕ) : ℤ) = ∑ k ∈ T, (basisIn (Record.find k es) : ℤ)
  | [], _, _ => by simp [Record.find, basisIn]
  | (k0, l0) :: rest, nd, inT => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have ih := basis_sum T rest nd.2 fun k mem => inT k (List.mem_cons_of_mem _ mem)
    have split : ∀ k, (basisIn (Record.find k ((k0, l0) :: rest)) : ℤ) =
        (if k = k0 then (l0.basis : ℤ) else 0) + basisIn (Record.find k rest) := by
      intro k
      simp only [Record.find]
      by_cases e : k0 = k
      · subst e
        simp [Record.find_eq_none k0 rest nd.1, basisIn]
      · simp [e, Ne.symm e]
    rw [Finset.sum_congr rfl fun k _ => split k, Finset.sum_add_distrib, Finset.sum_ite_eq', ← ih]
    simp [inT k0 List.mem_cons_self]

end Book

/-! ## 2. The specification's death -/

section Die

variable {Jc Pn Ac Sc Wr Status Item Carry : Type} {Rates : Jc → Type} {year : TaxYear}
  [DecidableEq Jc] [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc] [Fintype Ac] [FinEnum Jc] [FinEnum Pn]
  [FinEnum Ac]

/-- **What a death books**: the blocks' passes and the step-ups realize nothing, and the deemed sales,
run on the books the first passes leave, are each country `canada`'s of the dead owner's records, when
no other country deems a sale, it counts a block as its owners hold it and the dead owner's blocks in
the accounts it does not shelter sit in the account `t`. So a member's gains in `t` in a tax year beyond
their sales there grow by what the deemed sales realize for them, in the year of the death. -/
theorem die_book (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (date : Date) (died : Pn)
    {h' : Household Jc Pn Ac Sc Wr Status Item Carry} {ops : List (Books.Op Jc Pn Ac Sc)}
    (hd : h.die law price exchange date died = some (h', ops)) (canada : Jc) (t : Ac)
    (sole : ∀ j, j ≠ canada → ∀ st sp, (law j).atDeath st sp ≠ .deemSale)
    (counts : ∀ holding owners surv, (law canada).counts holding owners died surv = owners)
    (home : ∀ (acc : Ac) (s : ℕ) (held : Block Pn Sc), (h.books.holdings.lots acc)[s]? = some (some held) →
      0 < held.owners.weightOf died → (law canada).shelters (h.books.holdings.wrapper acc) = false → acc = t) :
    ∃ (a b : Books Jc Pn Ac Sc Wr) (ch1 ch : Jc → Pn → Change),
      h.books.run ((h.firstPasses law (h.death died)).map (·.1)) = some (a, ch1) ∧
      a.run ((h.rules law (h.death died) price exchange a).map (·.1)) = some (b, ch) ∧
      (∀ op ∈ (h.rules law (h.death died) price exchange a).map (·.1),
        ∃ k n v, op = .deemSale canada died k n v ∧ ∃ (s : ℕ) (held : Block Pn Sc),
          (h.books.holdings.lots t)[s]? = some (some held) ∧ 0 < held.owners.weightOf died ∧
          (law canada).shelters (h.books.holdings.wrapper t) = false ∧ h.books.keyOf t s held.security canada = k) ∧
      ∀ j p y, TieBasket.residual h'.register j p t y =
        TieBasket.residual h.register j p t y + if date.taxYear.year = y then (ch j p).gain else 0 := by
  have dd : (h.death died).died = died := rfl
  obtain ⟨a', -, -, -, ch1, -, -, -, ran1, -, -, -, -, ⟨pa, wa, -, la⟩, -, -, -⟩ :=
    die_trace h law price exchange date died hd
  unfold Household.die Household.dieWith at hd
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at hd
  obtain ⟨a, r₁, b₁, b, r₂, b₂, c, r₃, b₃, e, r₄, b₄, f, -, -, e₅⟩ := hd
  obtain ⟨rfl, -⟩ := Prod.mk.inj e₅
  obtain ⟨ch1', ran1'⟩ := run_of_book date _ _ _ _ _ b₁
  have ea : a' = a := by
    rw [ran1] at ran1'
    exact (Prod.mk.inj (Option.some.inj ran1')).1
  subst ea
  -- each deemed sale is the country's, of the dead owner's record, booked in `t`
  have sale : ∀ x ∈ h.rules law (h.death died) price exchange a',
      (∃ k n v, x.1 = .deemSale canada died k n v ∧ ∃ (s : ℕ) (held : Block Pn Sc),
          (h.books.holdings.lots t)[s]? = some (some held) ∧ 0 < held.owners.weightOf died ∧
          (law canada).shelters (h.books.holdings.wrapper t) = false ∧ h.books.keyOf t s held.security canada = k) ∧
        x.2 = t := by
    intro x mem
    obtain ⟨j, member, key, ex, pos⟩ := mem_rules_pair mem
    obtain ⟨i, blk, fnd, hp⟩ := slotsSum_pos_exists' _ 0 _ pos
    simp only [Nat.zero_add, dd] at hp ex
    unfold TaxTreatment.reached at hp
    split at hp
    · rename_i cond
      have hj : j = canada := by
        by_contra ne
        exact sole j ne _ _ cond.2.1
      subst hj
      rw [counts, counted_own] at hp
      split at hp
      · rename_i hm
        subst hm
        rw [la] at fnd
        split at fnd
        · have pos : 0 < blk.owners.weightOf member := by simpa using hp
          have ht := home x.2 i blk fnd pos (by rw [← wa]; exact cond.1)
          refine ⟨⟨key, _, _, ex, i, blk, ht ▸ fnd, pos, ht ▸ (by rw [← wa]; exact cond.1), ?_⟩, ht⟩
          rw [← ht, ← cond.2.2]
          simp [Books.keyOf, pa, wa]
        · simp only [Option.map_eq_some_iff] at fnd
          obtain ⟨o1, -, held0, -, rfl⟩ := fnd
          rw [weight_passed held0 _ _ (died_out h _ x.2)] at hp
          simp at hp
      · simp at hp
    · simp at hp
  obtain ⟨ch, ran2, each⟩ := book_on date t _ _ _ _ _ b₂ fun x mem => (sale x mem).2
  -- the passes and the step-ups realize nothing
  have passQuiet : ∀ keep, ∀ x ∈ h.passesWhere (h.death died) keep, ∀ (b1 b2 : Books Jc Pn Ac Sc Wr) c,
      b1.step x.1 = some (b2, c) → ∀ j m, (c j m).gain = 0 := by
    intro keep x mem b1 b2 c st j m
    simp only [Household.passesWhere, List.mem_flatMap, List.mem_map] at mem
    obtain ⟨acc, -, slot, -, rfl⟩ := mem
    simp only [Books.step, Option.some.injEq] at st
    have e : c = _ := (congrArg Prod.snd st).symm
    rw [e]
    exact Books.pass_gain_zero_gen _ _ _ _ _ _ _
  have q1 := book_quiet date _ _ _ _ _ b₁ (passQuiet _)
  have q3 := book_quiet date _ _ _ _ _ b₃ (passQuiet _)
  have q4 := book_quiet date _ _ _ _ _ b₄ fun x mem b1 b2 c st j m => by
    obtain ⟨j', member, key, ex, -⟩ := mem_steps (List.mem_map_of_mem (f := (·.1)) mem)
    rw [ex] at st
    simp only [Books.step, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at st
    obtain ⟨-, -, -, -, rfl⟩ := st
    simp
  have s4 := (Books.book_sold _ _ _ _ _ _ b₄).trans ((Books.book_sold _ _ _ _ _ _ b₃).trans
    ((Books.book_sold _ _ _ _ _ _ b₂).trans (Books.book_sold _ _ _ _ _ _ b₁)))
  refine ⟨a', b, ch1, ch, ran1, ran2, fun op mem => ?_, fun j p y => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact (sale x hx).1
  obtain ⟨added, hr, dated, sum⟩ := each j p
  unfold TieBasket.residual
  show TieBasket.gainsIn (r₄.realized j p) t y - TieBasket.soldIn (r₄.sold p) j t y = _
  rw [q4, q3, hr, q1, s4, TieBasket.gainsIn_append, gainsIn_dated added date t dated y, sum]
  split <;> ring

end Die

/-! ## 3. The ledger's deemed gain -/

section Ledger

open Aeneas Aeneas.Std Merrillfront.Monthly

variable {J P Sec W Status Item Carry : Type} {Rates : J → Type} {N : ℕ} {S Z : Type}
  [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]

/-- **The gain the ledger's death adds to the dead owner's Canadian tally is what the specification's
death realizes for them in the taxable account beyond their sales, in the year of the death**, and the
death realizes nothing beyond the sales for anyone else there. Pool by pool the two value the dead owner's
shares once, at the sleeve's quote and the lots' rate, and take off the cost the pool carried (ITA
s. 70(5)(a): each property deemed disposed of at its fair market value). From the state `s4` the death
phase is called on, its lots read by the household `g` (`Rep`), the death's gain told as `TieDied.DeathGain` says,
and the law's facts at the death: no US deemed sale, Canada counting a block as its owners hold it, and
no third country. -/
theorem deemed_residual (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
    {s4 : Month.MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S} {year : TaxYear}
    {law : Laws J P W Status Rates year} {g x' : Household J P (Fin N) Sec W Status Item Carry}
    {o : Outside J P (Fin N) Sec W Status Rates Item} {da : Month.DeathArgs} {ev : books.ledger.Death}
    {e : LifeEvent P Status} {dead : Fin 2} {ops : List (Books.Op J P (Fin N) Sec)}
    (din : TieDied.DeathGain Rl pool s4 law g o da ev e dead)
    (rep : (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).Rep s4.lots g.books)
    (nodeem : ∀ st sp, (law Rl.us).atDeath st sp ≠ .deemSale)
    (counts : ∀ holding owners surv, (law Rl.canada).counts holding owners (Rl.person dead) surv = owners)
    (countries : ∀ j, j = Rl.us ∨ j = Rl.canada)
    {q0 q1 : U64} {g0 g1 : I64} {l1 l2 : Lots.Inheriting} (hq : da.quote.val = [q0, q1])
    (h0 : Lots.inheritingBI.pass s4.lots 0#usize ev.decedent ev.deemed q0 = Result.ok (g0, l1))
    (h1 : Lots.inheritingBI.pass l1 1#usize ev.decedent ev.deemed q1 = Result.ok (g1, l2))
    (hd : g.die law (o.quote e.date) (o.counted e.date) e.date (Rl.person dead) = some (x', ops))
    (j : J) (p : P) (y : ℕ) :
    TieBasket.residual x'.register j p Rl.taxable y = TieBasket.residual g.register j p Rl.taxable y +
      if j = Rl.canada ∧ p = Rl.person dead ∧ y = year.year then g0.val + g1.val else 0 := by
  -- the ledger's two passings
  obtain ⟨hdl, hrange⟩ := din.pre ev din.told
  obtain ⟨hp0, hp1⟩ := hrange q0 q1 hq
  obtain ⟨bs, slotOf, st, ag, -, -⟩ := rep
  have z : (0#usize).val < 2 := by simp
  have o1 : (1#usize).val < 2 := by simp
  have e0 : (⟨(0#usize).val, z⟩ : Fin 2) = 0 := Fin.ext (by simp)
  have e1 : (⟨(1#usize).val, o1⟩ : Fin 2) = 1 := Fin.ext (by simp)
  have ne10 : (⟨(1#usize).val, o1⟩ : Fin 2) ≠ ⟨(0#usize).val, z⟩ := by rw [e0, e1]; decide
  have h0' : Lots.inheritingPass s4.lots 0#usize ev.decedent ev.deemed q0 = Result.ok (g0, l1) := h0
  have h1' : Lots.inheritingPass l1 1#usize ev.decedent ev.deemed q1 = Result.ok (g1, l2) := h1
  have fits0 := hp0 bs st z
  obtain ⟨bm0, -, -, -, st1, -, -, -, other0, -, -, -, -⟩ :=
    Lots.inheritingPass_reads Rl s4.lots bs st slotOf g.books ag 0#usize ev.decedent z hdl ev.deemed q0 fits0 g0 l1 h0'
  obtain ⟨-, hfx1⟩ := inheritingPass_frame h0'
  have fits1 := hp1 g0 l1 h0 _ st1 o1
  have gain0 := Lots.inheritingPass_gain s4.lots bs st 0#usize ev.decedent z hdl ev.deemed q0 fits0 h0'
  have gain1 := Lots.inheritingPass_gain l1 _ st1 1#usize ev.decedent o1 hdl ev.deemed q1 fits1 h1'
  rw [other0 _ ne10, hfx1] at gain1
  rw [other0 _ ne10, Function.update_of_ne ne10, hfx1] at fits1
  rw [e0] at gain0 fits0
  rw [e1] at gain1 fits1
  have hdv := din.decedent
  rw [hdv] at gain0 gain1 fits0 fits1
  have fits : ∀ k, Lots.PassFits (s4.lots.sleeves k).index (s4.lots.sleeves k).shards.length (bs k)
      dead.val (quotes q0 q1 k) s4.lots.fx.val := by
    intro k
    rcases Lots.Reading.fin2_cases k with rfl | rfl
    · exact fits0
    · exact fits1
  have hquote : ∀ k : Fin 2, quoteAt da.quote k.val = quotes q0 q1 k := by
    intro k
    rcases Lots.Reading.fin2_cases k with rfl | rfl <;> simp [quotes, quoteAt, hq]
  -- the specification's death
  have sole : ∀ j, j ≠ Rl.canada → ∀ st sp, (law j).atDeath st sp ≠ .deemSale := fun j ne => by
    rcases countries j with rfl | rfl
    · exact nodeem
    · exact absurd rfl ne
  obtain ⟨a, b, ch1, ch, ran1, ran2, deems, hres⟩ := die_book g law (o.quote e.date) (o.counted e.date) e.date
    (Rl.person dead) hd Rl.canada Rl.taxable sole counts fun acc s held f pos sh => (din.home acc s held f pos sh).1
  obtain ⟨a', -, -, -, ch1', -, -, -, ran1', -, -, -, -, ⟨pa, wa, -, la⟩, -, -, -⟩ :=
    die_trace g law (o.quote e.date) (o.counted e.date) e.date (Rl.person dead) hd
  have ea : a' = a := by
    rw [ran1] at ran1'
    exact (Prod.mk.inj (Option.some.inj ran1')).1.symm
  subst ea
  have deems' : ∀ op ∈ (g.rules law (g.death (Rl.person dead)) (o.quote e.date) (o.counted e.date) a').map (·.1),
      ∃ j m k n v, op = Books.Op.deemSale j m k n v := fun op mem => by
    obtain ⟨k, n, v, ex, -⟩ := deems op mem
    exact ⟨_, _, k, n, v, ex⟩
  rw [hres, din.dated]
  congr 1
  by_cases hjp : j = Rl.canada ∧ p = Rl.person dead
  swap
  · have zero := (run_deems _ _ _ _ ran2 deems' j p).2 fun op mem k n v eq => by
      obtain ⟨k', n', v', ex, -⟩ := deems op mem
      rw [ex] at eq
      injection eq with hj hm
      exact hjp ⟨hj.symm, hm.symm⟩
    rw [zero, ite_self]
    exact (ite_eq_right_iff.mpr fun c => absurd ⟨c.1, c.2.1⟩ hjp).symm
  obtain ⟨rfl, rfl⟩ := hjp
  simp only [true_and, eq_comm (a := y)]
  congr 1
  -- the specification's gain, key by key
  set D := Rl.person dead
  set T : Finset (Key (Fin N) Sec) := ((a'.records Rl.canada D).entries.map (·.1) ++
    (b.records Rl.canada D).entries.map (·.1)).toFinset
  let diff : Key (Fin N) Sec → ℤ := fun k =>
    (basisIn ((b.records Rl.canada D).get k) : ℤ) - basisIn ((a'.records Rl.canada D).get k)
  have hgain : (ch Rl.canada D).gain = ∑ k ∈ T, diff k := by
    have r := (run_deems _ _ _ _ ran2 deems' Rl.canada D).1
    have bb := basis_sum T (b.records Rl.canada D).entries (b.records Rl.canada D).once
      fun k mem => by simp [T, mem]
    have ba := basis_sum T (a'.records Rl.canada D).entries (a'.records Rl.canada D).once
      fun k mem => by simp [T, mem]
    have e1 : ((b.records Rl.canada D).basis : ℤ) = ∑ k ∈ T, (basisIn ((b.records Rl.canada D).get k) : ℤ) := by
      unfold Record.basis; exact bb
    have e2 : ((a'.records Rl.canada D).basis : ℤ) = ∑ k ∈ T, (basisIn ((a'.records Rl.canada D).get k) : ℤ) := by
      unfold Record.basis; exact ba
    rw [Finset.sum_sub_distrib, ← e1, ← e2, r]
    ring
  -- the ledger's gain, pool by pool
  let f : (Σ _ : Fin 2, ℕ) → ℤ := fun x => if ev.deemed = true then
    Lots.deemDelta (s4.lots.sleeves x.1).index dead.val
      (Lots.deemValue (s4.lots.sleeves x.1).index dead.val (quotes q0 q1 x.1) s4.lots.fx.val) x.2 else 0
  have hledger : g0.val + g1.val = ∑ x ∈ Finset.univ.sigma fun k : Fin 2 =>
      Finset.range (s4.lots.sleeves k).index.pools.val.length, f x := by
    rw [Finset.sum_sigma, Fin.sum_univ_two, gain0, gain1]
    by_cases hds : ev.deemed = true <;> simp [f, hds, quotes]
  -- each pool is its key
  have term : ∀ (k : Fin 2) (q : ℕ), q < (s4.lots.sleeves k).index.pools.val.length →
      f ⟨k, q⟩ = diff (.pool (Rl.secOf k q)) := by
    intro k q hq'
    have inv := st k
    have hi := inv.routed q hq'
    have rd := rules_died g law (o.quote e.date) (o.counted e.date) D Rl.canada Rl.taxable (Rl.secOf k q)
      ran1 ran2 pa wa la (fun acc n held fnd under pos => pool_home ag hi dead acc n held fnd under pos) counts
    have ent := inv.cache.entries q dead.val hq' dead.isLt
    have old : ((bs k (q / 8)).records 1 dead.val).get (.pool q) =
        (g.books.records Rl.canada D).get (.pool (Rl.secOf k q)) := by
      have := ag.recs 1 k (q / 8) dead hi (.pool q) ⟨rfl, rfl⟩
      rwa [Rl.country_one] at this
    have hQ : Lots.cacheQ (s4.lots.sleeves k).index q dead.val =
        (g.books.records Rl.canada D).sharesAt (.pool (Rl.secOf k q)) := by
      rw [show Lots.cacheQ _ _ _ = _ from ent.1]
      unfold Lots.poolEntry
      rw [old]
      rfl
    have hC : Lots.cacheC (s4.lots.sleeves k).index q dead.val =
        basisIn ((g.books.records Rl.canada D).get (.pool (Rl.secOf k q))) := by
      rw [show Lots.cacheC _ _ _ = _ from ent.2]
      unfold Lots.poolEntry
      rw [old]
    by_cases c : ev.deemed = true ∧ 0 < (g.books.records Rl.canada D).sharesAt (.pool (Rl.secOf k q))
    · obtain ⟨sameA, hbD⟩ := rd.1 ⟨din.deemed_iff.mp c.1, c.2⟩
      have cpos : 0 < Lots.cacheQ (s4.lots.sleeves k).index q dead.val := hQ ▸ c.2
      obtain ⟨hV, -, -, -⟩ := Lots.PassFits.deem inv dead.isLt (fits k)
      have hv2 := deemed_some_eq din.fx_pos (hV q hq' cpos)
      simp only [f, diff, c.1, ↓reduceIte, Lots.deemDelta, cpos]
      rw [hbD, sameA D, hv2, din.ca_cents, din.price, hquote, hQ, hC]
    · have hb := rd.2 fun c' => c ⟨din.deemed_iff.mpr c'.1, c'.2⟩
      simp only [f, diff, hb, sub_self, Lots.deemDelta]
      split_ifs with h1 h2
      · exact absurd ⟨h1, hQ ▸ h2⟩ c
      · rfl
      · rfl
  have inT : ∀ k, (b.records Rl.canada D).get k ≠ (a'.records Rl.canada D).get k → k ∈ T := by
    intro k ne
    by_contra out
    simp only [T, List.mem_toFinset, List.mem_append, not_or] at out
    exact ne (by
      show Record.find k _ = Record.find k _
      rw [Record.find_eq_none k _ out.2, Record.find_eq_none k _ out.1])
  rw [hgain, hledger]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => Key.pool (Rl.secOf x.1 x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨k, q⟩ hx hne
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hx
    rw [term k q hx] at hne
    exact inT _ fun eq => hne (by simp only [diff, eq, sub_self])
  · rintro ⟨k, q⟩ - - ⟨k', q'⟩ - - eq
    obtain ⟨rfl, rfl⟩ := Rl.secOf_inj _ _ _ _ (Key.pool.inj eq)
    rfl
  · intro key hk hne
    obtain ⟨-, -, -, hg2⟩ := run_rebases _ a' b ch ran2
      (rules_rebase g law (g.death D) (o.quote e.date) (o.counted e.date) a')
    have named : ∃ op ∈ (g.rules law (g.death D) (o.quote e.date) (o.counted e.date) a').map (·.1),
        rebaseAt Rl.canada D key op ≠ none := by
      by_contra no
      exact hne (by simp only [diff, (hg2 Rl.canada D key).1 fun op mem => by
        by_contra ne
        exact no ⟨op, mem, ne⟩, sub_self])
    obtain ⟨op, mem, hr⟩ := named
    obtain ⟨k', n, v, rfl, s', held, fnd, pos, sh, hkey⟩ := deems op mem
    have ek : k' = key := by
      by_contra ne
      exact hr (by simp [rebaseAt, ne])
    subst ek
    obtain ⟨-, k, q, hq', hsec⟩ := din.home Rl.taxable s' held fnd pos sh
    have ekey : g.books.keyOf Rl.taxable s' held.security Rl.canada = .pool (Rl.secOf k q) := by
      simp [Books.keyOf, Key.of, ag.ca_pool, hsec]
    refine ⟨⟨k, q⟩, by simpa using hq', ?_, by rw [hkey] at ekey; exact ekey.symm⟩
    rw [term k q hq', ← ekey, hkey]
    exact hne
  · rintro ⟨k, q⟩ hx -
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hx
    exact term k q hx

end Ledger

end Merrillfront.Simulator.Ledger.Tie

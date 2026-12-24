module

public import Merrillfront.Law.Engine.Proof.Account

/-!
# The ledger's year, assessed in Rust, is the specification's

`taxes::account::assess` gives the year's tax for the owners who file
(`account_assess_spec`): nothing when nobody files; when the engine takes their
figures (`takes`: a rate of something over something, each short-term net
within its bound, and sale rows it takes within theirs), each country's tax on
the specification's returns, the US's less what it refunds of the year before
(`Engine.Assessed.netDue`), the bases of the next year's instalments, what the
gains, sales and carried losses add to the two (against the same year
assessed without them, `Input.withoutCapital`), and what each owner keeps
(`AccountYear.kept`): a filer who has not died, what they carry out, the
Canadian loss back in Canadian cents a half up; nothing for the rest.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.Engine

/-! ## The year without its gains -/

/-- **The input without its gains, sales and carried capital losses.** -/
abbrev Input.withoutCapital (e : Input) : Input :=
  { e with
    usGains := fun _ => []
    canadaGains := fun _ => []
    usShortGain := fun _ => 0
    usShortLoss := fun _ => 0
    sales := fun _ => []
    carried := fun p => { e.carried p with usLosses := ⟨0, 0⟩, canadaLosses := 0 } }

/-- What the household gives a year without its short-term net. -/
abbrev _root_.Merrillfront.Law.Given.withoutShort {Person Account : Type} (g : Given Person Account) : Given Person Account :=
  { g with usShort := fun _ _ => 0 }

/-- A household and law the input describes describe it without its gains. -/
theorem Input.Describes.withoutCapital {e : Input} {g : Given (Fin e.people) ℕ}
    {us : TaxTreatment e.year (Fin e.people) Wrapper Status US.Rates}
    {ca : TaxTreatment e.year (Fin e.people) Wrapper Status Canada.Rates} (h : e.Describes g us ca) :
    e.withoutCapital.Describes g.withoutShort us ca :=
  ⟨h.facts, h.born, h.wrapper, h.joint, h.jointBefore, h.claims, h.currencyLoss, h.currencyGain,
    fun _ => rfl, fun _ => rfl, h.usFigures, h.canadaRates, h.usShelters, h.canadaShelters, h.usView,
    h.canadaView⟩

theorem total_nil' {α : Type} (f : α → ℕ) : total [] f = 0 := rfl

/-- An input small enough is small enough without its gains. -/
theorem Input.Small.withoutCapital {e : Input} (h : e.Small) : e.withoutCapital.Small := by
  refine ⟨le_trans ?_ h.size, h.us, h.canada, h.investment, h.people, h.payments, fun _ => by
    show 0 < 2 ^ 31; norm_num, h.year, h.born, h.dates⟩
  unfold Input.size
  apply Nat.add_le_add_left
  apply total_le
  intro p _
  simp only [total_nil', Input.carrySize, US.Losses.total]
  have := (e.carried p).usLosses.short.zero_le
  omega

/-- **Each country's tax on the assessed year**: the US's returns' tax less
what they refund of the year before's, and Canada's returns' tax. -/
def Assessed.netDue {Person : Type} (a : Assessed Person) : ℤ × ℤ :=
  (((a.returns.us.map USReturn.due).sum : ℤ) - a.refund, (a.returns.canada.map CanadaReturn.due).sum)

namespace AccountYear

variable (y : AccountYear)

/-- Whether the owner in place `i` files. -/
def filesAt (i : ℕ) : Bool := (y.owners[i]?).any y.files

/-- The places of the owners who file, in household order. -/
def filing : List ℕ := (List.range y.owners.length).filter y.filesAt

/-- The place among the filers of the owner in place `i`. -/
def rank (i : ℕ) : ℕ := ((List.range i).filter y.filesAt).length

/-- Whether the owner in place `i` has not died. -/
def aliveAt (i : ℕ) : Bool := (y.owners[i]?).all (·.died.isNone)

/-- What the `p`th filer carries out of the assessed year `a`: the Canadian
net tax owing, the US capital losses, and Canada's net capital loss back in
Canadian cents, a half up. -/
def keptOf {n : ℕ} (a : Assessed (Fin n)) (p : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if h : p < n then
    ((a.carried ⟨p, h⟩).owing, (a.returns.carried ⟨p, h⟩).usLosses.short,
      (a.returns.carried ⟨p, h⟩).usLosses.long, halfUp y.per y.fx (a.returns.carried ⟨p, h⟩).canadaLosses)
  else (0, 0, 0, 0)

/-- **What each owner keeps of the assessed year**, in household order: a
filer who has not died, what they carry out; nothing for the rest. -/
def kept {n : ℕ} (a : Assessed (Fin n)) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range y.owners.length).map fun i =>
    if y.filesAt i && y.aliveAt i then y.keptOf a (y.rank i) else (0, 0, 0, 0)

/-- **The year's assessment in five figures**, from the year assessed `a` and
the same year without its gains `b`: each country's tax (`Assessed.netDue`),
what the gains add to the two, and the bases of the next year's instalments;
nothing when nobody files. -/
def assessment {n : ℕ} (a b : Assessed (Fin n)) : ℤ × ℤ × ℤ × ℕ × ℕ :=
  if y.filing = [] then (0, 0, 0, 0, 0)
  else (a.netDue.1, a.netDue.2, a.netDue.1 + a.netDue.2 - b.netDue.1 - b.netDue.2, a.usBase, a.canadaBase)

end AccountYear

end Merrillfront.Law.Engine

namespace Merrillfront.Law.RustTaxes

open Merrillfront.Law.Engine

/-! ## Small pieces -/

@[step]
theorem none_kept_spec (n : Usize) :
    taxes.account.none_kept n ⦃ v => v.val = List.replicate n.val ⟨0#u128, 0#u128, 0#u128, 0#u128⟩ ⦄ := by
  unfold taxes.account.none_kept taxes.account.none_kept_loop
  apply loop.spec_decr_nat (measure := fun (_, k) => n.val - k.val)
    (inv := fun (out, k) => k.val ≤ n.val ∧ out.val = List.replicate k.val ⟨0#u128, 0#u128, 0#u128, 0#u128⟩)
  · rintro ⟨out, k⟩ ⟨le, out_eq⟩
    simp only
    unfold taxes.account.none_kept_loop.body
    split
    · have room : out.val.length < Usize.max := by rw [out_eq]; simp; scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
      step as ⟨k1, k1_eq⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [out1_eq, out_eq, k1_eq, List.replicate_succ']
    · have : k.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [out_eq, this]
  · simp

@[step]
theorem alive_spec (o : taxes.account.Owner) : taxes.account.alive o ⦃ b => b = o.died.isNone ⦄ := by
  unfold taxes.account.alive
  cases o.died <;> simp

@[step]
theorem size_spec (g : I128) (fits : I128.min < g.val) : taxes.account.size g ⦃ r => r.val = g.val.natAbs ⦄ := by
  unfold taxes.account.size
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have : a.val + b.val ≤ U128.max := by rw [ha, hb]; scalar_tac
  step as ⟨c, hc⟩
  rw [hc, ha, hb]
  omega

/-! ## Whether the engine takes the figures -/

/-- A sale row the engine takes: a projection, with a loss rule of at most 100%. -/
def RowOk (s : taxes.returns.sales.Sale) : Prop :=
  s.paid_us = none ∧ s.loss_rule.highest_rate_ppm.val ≤ 1000000

/-- What a sale row comes to: its gains and losses in both books. -/
def rowSize (s : taxes.returns.sales.Sale) : ℕ := s.us.val.natAbs + s.canada.val.natAbs + s.long.val.natAbs

/-- What an owner's sale rows come to. -/
def rowsSize (o : taxes.account.Owner) : ℕ := (o.sales.val.map rowSize).sum

/-- **The year's sale rows are ones the engine takes** (class (a)): every row
a projection with a loss rule of at most 100%, and all of them, every gain and
loss of both books counted, at most `SALES_BOUND`. -/
def RowsFit (y : taxes.account.Year) : Prop :=
  (∀ o ∈ y.owners.val, ∀ s ∈ o.sales.val, RowOk s) ∧
    (y.owners.val.map rowsSize).sum ≤ taxes.account.SALES_BOUND.val

theorem sales_bound_val : taxes.account.SALES_BOUND.val = 1125899906842624 := by
  unfold taxes.account.SALES_BOUND; rfl
theorem short_bound_val : taxes.account.SHORT_BOUND.val = 112589990684262400 := by
  unfold taxes.account.SHORT_BOUND; rfl

theorem rows_total_spec (rows : alloc.vec.Vec taxes.returns.sales.Sale) (total : U128)
    (ok : ∀ s ∈ rows.val, RowOk s) (fits : total.val + (rows.val.map rowSize).sum ≤ taxes.account.SALES_BOUND.val) :
    taxes.account.rows_total rows total ⦃ r => ∃ t, r = some t ∧ t.val = total.val + (rows.val.map rowSize).sum ⦄ := by
  unfold taxes.account.rows_total taxes.account.rows_total_loop
  have hb := sales_bound_val
  apply loop.spec_decr_nat (measure := fun (_, j) => rows.length - j.val)
    (inv := fun (t, j) => j.val ≤ rows.length ∧ t.val = total.val + ((rows.val.take j.val).map rowSize).sum)
  · rintro ⟨t, j⟩ ⟨le, t_eq⟩
    simp only
    unfold taxes.account.rows_total_loop.body
    dsimp only
    split
    · have lt : j.val < rows.length := by scalar_tac
      have lt' : j.val < rows.val.length := lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨s, s_eq⟩
      have smem : s ∈ rows.val := by rw [s_eq]; exact List.getElem_mem _
      obtain ⟨paid, rate⟩ := ok s smem
      have take_succ : rows.val.take (j.val + 1) = rows.val.take j.val ++ [s] := by
        rw [List.take_succ_eq_append_getElem lt', ← s_eq]
      have upto : ((rows.val.take (j.val + 1)).map rowSize).sum ≤ (rows.val.map rowSize).sum := by
        have := List.take_append_drop (j.val + 1) rows.val
        conv => rhs; rw [← this]
        simp only [List.map_append, List.sum_append]; omega
      rw [take_succ] at upto
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, rowSize] at upto
      have hus : I128.min < s.us.val := by scalar_tac
      have hca : I128.min < s.canada.val := by scalar_tac
      have hlg : I128.min < s.long.val := by scalar_tac
      unfold taxes.account.projection
      rw [paid]
      simp only [bind_ok, show s.loss_rule.highest_rate_ppm ≤ 1000000#u32 from by scalar_tac, decide_true,
        ite_true]
      step with size_spec s.us hus as ⟨a, ha⟩
      step as ⟨t1, t1_eq⟩
      rw [ite_eq_right_iff.mpr (by intro h; exfalso; scalar_tac)]
      step with size_spec s.canada hca as ⟨b, hb'⟩
      step as ⟨t2, t2_eq⟩
      rw [ite_eq_right_iff.mpr (by intro h; exfalso; scalar_tac)]
      step with size_spec s.long hlg as ⟨c, hc⟩
      step as ⟨t3, t3_eq⟩
      rw [ite_eq_right_iff.mpr (by intro h; exfalso; scalar_tac)]
      step as ⟨j1, j1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [t3_eq, t2_eq, t1_eq, ha, hb', hc, t_eq, j1_eq, take_succ]
      simp [rowSize]
      omega
    · have all : j.val = rows.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨t, rfl, ?_⟩
      rw [t_eq, all, List.take_of_length_le (by simp [alloc.vec.Vec.length])]
  · simp

/-- The sale rows of the owner in place `j`, what they come to. -/
def rowsAt (y : taxes.account.Year) (j : ℕ) : ℕ := ((y.owners.val[j]?).map rowsSize).getD 0

theorem sum_range_getD {α : Type} (l : List α) (f : α → ℕ) :
    ((List.range l.length).map fun j => ((l[j]?).map f).getD 0).sum = (l.map f).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp at h1
  simp [h1]

theorem sum_filter_le (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h] <;> omega

theorem sum_take_le {α : Type} (l : List α) (f : α → ℕ) (i : ℕ) : ((l.take i).map f).sum ≤ (l.map f).sum := by
  have := List.take_append_drop i l
  conv => rhs; rw [← this]
  simp only [List.map_append, List.sum_append]; omega

theorem owner_place {y : taxes.account.Year} {f : alloc.vec.Vec Usize}
    (hidx : f.val.map (·.val) = (accountYear ct y).filing) (q : ℕ) (hq : q < f.val.length) :
    f.val[q].val ∈ (accountYear ct y).filing ∧ (accountYear ct y).filing[q]? = some f.val[q].val := by
  have h := congrArg (·[q]?) hidx
  simp only [List.getElem?_map, List.getElem?_eq_getElem hq, Option.map_some] at h
  exact ⟨List.mem_of_getElem? h.symm, h.symm⟩

theorem filing_lt {y : taxes.account.Year} {j : ℕ} (h : j ∈ (accountYear ct y).filing) : j < y.owners.val.length := by
  simp only [AccountYear.filing, List.mem_filter, List.mem_range] at h
  simpa [accountYear] using h.1

/-- **The engine takes the year's figures**: a rate of something over
something, each filer's short-term net within its bound, and sale rows it
takes within theirs. -/
@[step]
theorem takes_spec (y : taxes.account.Year) (f : alloc.vec.Vec Usize) (yf : YearFits ct y) (rf : RowsFit y)
    (below : ∀ i ∈ f.val, i.val < y.owners.length) (hidx : f.val.map (·.val) = (accountYear ct y).filing) :
    taxes.account.takes y f ⦃ b => b = true ⦄ := by
  unfold taxes.account.takes
  rw [ite_eq_right_iff.mpr (by intro h; exfalso; have := yf.fx.1; scalar_tac),
    ite_eq_right_iff.mpr (by intro h; exfalso; have := yf.per.1; scalar_tac)]
  unfold taxes.account.takes_loop
  have hb := sales_bound_val
  have flen : f.val.length = (accountYear ct y).filing.length := by simpa using congrArg List.length hidx
  have all : ((accountYear ct y).filing.map (rowsAt y)).sum ≤ taxes.account.SALES_BOUND.val := by
    have h1 := sum_filter_le (List.range (accountYear ct y).owners.length) (accountYear ct y).filesAt (rowsAt y)
    have h2 : ((List.range y.owners.val.length).map (rowsAt y)).sum = (y.owners.val.map rowsSize).sum :=
      sum_range_getD y.owners.val rowsSize
    have e : (accountYear ct y).owners.length = y.owners.val.length := by simp [accountYear]
    unfold AccountYear.filing
    rw [e] at h1 ⊢
    have := rf.2
    omega
  apply loop.spec_decr_nat (measure := fun (_, i) => f.length - i.val)
    (inv := fun (t, i) => i.val ≤ f.length ∧ t.val = (((accountYear ct y).filing.take i.val).map (rowsAt y)).sum)
  · rintro ⟨t, i⟩ ⟨le, t_eq⟩
    simp only
    unfold taxes.account.takes_loop.body
    dsimp only
    split
    · have lt : i.val < f.val.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨j, j_eq⟩
      have jlt : j.val < y.owners.val.length := by
        have := below j (by rw [j_eq]; exact List.getElem_mem _); simpa using this
      step with alloc.vec.Vec.index_usize_spec _ _ jlt as ⟨o, o_eq⟩
      have omem : o ∈ y.owners.val := by rw [o_eq]; exact List.getElem_mem _
      have fits := yf.owners o omem
      have us : o.us_short.val.natAbs ≤ big := fits.2.2.2.2.1
      step with size_spec o.us_short (min_lt_of_big us) as ⟨a, ha⟩
      rw [ite_eq_right_iff.mpr (by intro h; exfalso; have := short_bound_val; simp only [big] at us; scalar_tac)]
      obtain ⟨-, place⟩ := owner_place hidx i.val lt
      rw [← j_eq] at place
      have take_succ : (accountYear ct y).filing.take (i.val + 1) = (accountYear ct y).filing.take i.val ++ [j.val] := by
        rw [List.take_add_one, place]; rfl
      have row : rowsAt y j.val = rowsSize o := by simp [rowsAt, List.getElem?_eq_getElem jlt, o_eq]
      have up := sum_take_le (accountYear ct y).filing (rowsAt y) (i.val + 1)
      rw [take_succ] at up
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        row] at up
      step with rows_total_spec o.sales t (rf.1 o omem) (by rw [t_eq]; unfold rowsSize at up; omega)
        as ⟨r, t1, t1_eq, t1_val⟩
      rw [t1_eq]
      simp only
      step as ⟨i1, i1_eq⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [t1_val, t_eq, i1_eq, take_succ]
      simp [row, rowsSize]
    · simp
  · simp

/-! ## Each country's tax on the returns -/

/-- What a Canadian return owes, in Rust. -/
def caDue (c : taxes.returns.CanadaReturn) : ℕ := c.federal.val + c.provincial.val + c.recovery.val + c.contributions.val

theorem sum_take_succ {α : Type} (l : List α) (f : α → ℕ) (i : ℕ) (h : i < l.length) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f l[i] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]; simp

theorem net_due_canada {x : taxes.returns.Input} (l : List taxes.returns.CanadaReturn)
    (ok : ∀ c ∈ l, CaReturnOk x c) :
    ((l.filterMap (canadaReturnOf x.people.length)).map CanadaReturn.due).sum = (l.map caDue).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.filterMap_cons, canadaReturnOf_ok (ok c (by simp))]
    simp only [List.map_cons, List.sum_cons, CanadaReturn.due, caDue]
    rw [ih (fun c m => ok c (by simp [m]))]

/-- **Each country's tax on the returns**, in Rust: the US returns' tax less
what they refund of the year before's, and the Canadian returns' tax. -/
@[step]
theorem net_due_spec {x : taxes.returns.Input} (r : taxes.returns.Returns) (r_ok : ReturnsOk x r)
    (hn : x.people.length < 2 ^ 32) :
    taxes.account.net_due r ⦃ d =>
      d.1.val = (((returns x.people.length r).us.map USReturn.due).sum : ℤ) - (returns x.people.length r).refund ∧
      d.2.val = ((returns x.people.length r).canada.map CanadaReturn.due).sum ∧
      -(2 ^ 114 : ℤ) ≤ d.1.val ∧ d.1.val ≤ 2 ^ 114 ∧ 0 ≤ d.2.val ∧ d.2.val ≤ 2 ^ 126 ⦄ := by
  have hbig := us_big_eq
  have ul : r.us.val.length ≤ 2 ^ 32 := le_of_lt (lt_of_le_of_lt r_ok.usLen hn)
  have cl : r.canada.val.length ≤ 2 ^ 32 := le_of_lt (lt_of_le_of_lt r_ok.canadaLen hn)
  have per1 : ∀ u ∈ r.us.val, (u.carried.val.map backsOf).sum ≤ 2 * 2 ^ 80 := by
    intro u um
    have h2 := (r_ok.us u um).carriedLen
    simp only [alloc.vec.Vec.length] at h2
    exact sum_le_of_count u.carried.val backsOf _ 2 (r_ok.us u um).backs h2
  have fits1 : (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ≤ wide :=
    le_trans (sum_le_of_count r.us.val _ _ _ per1 ul) (by norm_num [wide])
  have refund_le : (r.us.val.map fun u => (u.carried.val.map backsOf).sum).sum ≤ 2 ^ 32 * (2 * 2 ^ 80) :=
    sum_le_of_count r.us.val _ _ _ per1 ul
  have ow : ∀ u ∈ r.us.val, (owed u.owed).total ≤ 64 * big := by
    intro u um
    obtain ⟨o1, o2, o3, o4⟩ := (r_ok.us u um).owed
    simp only [US.Owed.total, owed]; omega
  have owSum : (r.us.val.map fun u => (owed u.owed).total).sum ≤ 2 ^ 32 * (64 * big) :=
    sum_le_of_count r.us.val _ _ _ ow ul
  have ca : ∀ c ∈ r.canada.val, caDue c ≤ 2 ^ 94 := by
    intro c cm
    have h := r_ok.canada c cm
    have := h.parts; have := h.contributions
    simp only [caDue]; omega
  have caSum : (r.canada.val.map caDue).sum ≤ 2 ^ 32 * 2 ^ 94 := sum_le_of_count r.canada.val _ _ _ ca cl
  unfold taxes.account.net_due
  -- The US returns' tax.
  apply WP.spec_bind (Pₘ := fun o => o.1 = r.us ∧ o.2.1 = r.canada ∧ o.2.2.1 = r.carried ∧ o.2.2.2.1 = r.sources ∧
    o.2.2.2.2.val = (r.us.val.map fun u => (owed u.owed).total).sum)
  · unfold taxes.account.net_due_loop0
    apply loop.spec_decr_nat (measure := fun (_, i) => r.us.length - i.val)
      (inv := fun (acc, i) => i.val ≤ r.us.length ∧
        acc.val = ((r.us.val.take i.val).map fun u => (owed u.owed).total).sum)
    · rintro ⟨acc, i⟩ ⟨le, acc_eq⟩
      simp only
      unfold taxes.account.net_due_loop0.body
      dsimp only
      split
      · have lt : i.val < r.us.val.length := by scalar_tac
        step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨u, u_eq⟩
        have umem : u ∈ r.us.val := by rw [u_eq]; exact List.getElem_mem _
        obtain ⟨o1, o2, o3, o4⟩ := (r_ok.us u umem).owed
        step with owed_total_spec u.owed o1 o2 o3 o4 as ⟨t, t_eq⟩
        have next := sum_take_succ r.us.val (fun u => (owed u.owed).total) i.val lt
        have upto := sum_take_le r.us.val (fun u => (owed u.owed).total) (i.val + 1)
        rw [← u_eq] at next
        have : acc.val + t.val ≤ U128.max := by rw [acc_eq, t_eq]; scalar_tac
        step as ⟨acc1, acc1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [acc1_eq, i1_eq, next, acc_eq, t_eq]
      · have all : i.val = r.us.length := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨trivial, trivial, trivial, trivial, ?_⟩
        rw [acc_eq, all, List.take_of_length_le (by simp [alloc.vec.Vec.length])]
    · simp
  rintro ⟨v, v1, v2, v3, acc⟩ ⟨rfl, rfl, rfl, rfl, acc_eq⟩
  -- The Canadian returns' tax.
  apply WP.spec_bind (Pₘ := fun c => c.val = (r.canada.val.map caDue).sum)
  · unfold taxes.account.net_due_loop1
    apply loop.spec_decr_nat (measure := fun (_, j) => r.canada.length - j.val)
      (inv := fun (acc, j) => j.val ≤ r.canada.length ∧ acc.val = ((r.canada.val.take j.val).map caDue).sum)
    · rintro ⟨acc, j⟩ ⟨le, acc_eq⟩
      simp only
      unfold taxes.account.net_due_loop1.body
      dsimp only
      split
      · have lt : j.val < r.canada.val.length := by scalar_tac
        step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨c, c_eq⟩
        have cmem : c ∈ r.canada.val := by rw [c_eq]; exact List.getElem_mem _
        have hc := r_ok.canada c cmem
        have := hc.parts; have := hc.contributions
        have next := sum_take_succ r.canada.val caDue j.val lt
        have upto := sum_take_le r.canada.val caDue (j.val + 1)
        rw [← c_eq] at next
        simp only [caDue] at next upto caSum
        step as ⟨a1, a1_eq⟩
        step as ⟨a2, a2_eq⟩
        step as ⟨a3, a3_eq⟩
        have : acc.val + a3.val ≤ U128.max := by rw [acc_eq, a3_eq, a2_eq, a1_eq]; scalar_tac
        step as ⟨acc1, acc1_eq⟩
        step as ⟨j1, j1_eq⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [acc1_eq, j1_eq, next, acc_eq, a3_eq, a2_eq, a1_eq]
      · have all : j.val = r.canada.length := by scalar_tac
        simp only [WP.spec_ok]
        rw [acc_eq, all, List.take_of_length_le (by simp [alloc.vec.Vec.length])]
    · simp
  rintro canadian canadian_eq
  have hc : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < x.people.length :=
    fun u um m mm => ((r_ok.us u um).carried m mm).1
  step with UScalar.hcast_inBounds_spec .I128 acc (by rw [acc_eq]; scalar_tac) as ⟨i, i_eq⟩
  step with refund_wide_spec r (n := x.people.length) hc fits1 as ⟨rf, rf_eq⟩
  have rf_le : rf.val ≤ 2 ^ 32 * (2 * 2 ^ 80) := by
    rw [rf_eq, returns_refund_eq r hc]; exact refund_le
  step with UScalar.hcast_inBounds_spec .I128 rf (by scalar_tac) as ⟨i2, i2_eq⟩
  step as ⟨i3, i3_eq⟩
  step with UScalar.hcast_inBounds_spec .I128 canadian (by rw [canadian_eq]; scalar_tac) as ⟨i4, i4_eq⟩
  have owSum' : acc.val ≤ 2 ^ 94 := by rw [acc_eq]; simp only [big] at owSum; omega
  have caSum' : canadian.val ≤ 2 ^ 126 := by rw [canadian_eq]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · rw [i3_eq, i_eq, i2_eq]; omega
  · rw [i3_eq, i_eq, i2_eq]; omega
  · rw [i4_eq]; omega
  · rw [i4_eq]; omega
  · rw [i3_eq, i_eq, i2_eq, acc_eq, rf_eq]
    simp only [returns, List.map_map]
    rfl
  · rw [i4_eq, canadian_eq]
    simp only [returns]
    rw [net_due_canada r.canada.val r_ok.canada]

/-! ## The input without its gains -/

/-- A person without their gains and carried capital losses. -/
def clearPerson (q : taxes.returns.Person) : taxes.returns.Person :=
  { q with
    us_gains := (alloc.vec.Vec.new taxes.Realized)
    us_short_gain := 0#u64
    us_short_loss := 0#u64
    canada_gains := (alloc.vec.Vec.new taxes.Realized)
    carried := { q.carried with us_losses := { short := 0#u128, long := 0#u128 }, canada_losses := 0#u128 } }

/-- Whether a person has gains or carried capital losses. -/
def hasCapital (q : taxes.returns.Person) : Bool :=
  decide (0 < q.us_gains.length) || decide (0 < q.canada_gains.length) || q.us_short_gain != 0#u64 ||
    q.us_short_loss != 0#u64 || q.carried.us_losses.short != 0#u128 || q.carried.us_losses.long != 0#u128 ||
    q.carried.canada_losses != 0#u128

/-- The people without their gains and carried capital losses, in Rust. -/
def clearedPeople (x : taxes.returns.Input) : alloc.vec.Vec taxes.returns.Person :=
  alloc.vec.Vec.from (x.people.val.map clearPerson) (by simp)

/-- **The input without its gains, sales and carried capital losses**, in Rust. -/
def cleared (x : taxes.returns.Input) : taxes.returns.Input :=
  { x with
    people := clearedPeople x
    sales := (alloc.vec.Vec.new (alloc.vec.Vec taxes.returns.sales.Sale)) }

theorem len_pos {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v > 0#usize) = (0 < v.length) := by
  apply propext; constructor <;> intro h <;> scalar_tac

theorem map_set_step {α : Type} (l : List α) (f : α → α) (p : ℕ) (h : p < l.length) :
    ((l.take p).map f ++ l.drop p).set p (f l[p]) = (l.take (p + 1)).map f ++ l.drop (p + 1) := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.getElem_set]
  by_cases hj : j < p
  · rw [ite_eq_right_iff.mpr (fun h => by omega), List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  · by_cases hjp : j = p
    · subst hjp
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), List.getElem_append_left (by simp; omega)]
      simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hjp), List.getElem_append_right (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_drop, List.length_map, List.length_take]
      congr 1
      omega

theorem people_at {α : Type} (l : List α) (f : α → α) (p : ℕ) (h : p < l.length) :
    ((l.take p).map f ++ l.drop p)[p]'(by simp; omega) = l[p] := by
  rw [List.getElem_append_right (by simp)]
  simp only [List.getElem_drop, List.length_map, List.length_take]
  congr 1; omega

/-- **The input cleared**: without its gains, sales and carried capital
losses; and if it had none, it had no gains, sales or carried capital losses. -/
@[step]
theorem clear_capital_spec (x : taxes.returns.Input) :
    taxes.account.clear_capital x ⦃ r => r.2 = cleared x ∧
      (r.1 = false → (∀ q ∈ x.people.val, hasCapital q = false) ∧ ∀ v ∈ x.sales.val, v.val = []) ⦄ := by
  unfold taxes.account.clear_capital
  apply WP.spec_bind (Pₘ := fun o => o.1 = x.year ∧ o.2.1.val = x.people.val.map clearPerson ∧
    o.2.2.1 = x.wrappers ∧ o.2.2.2.1 = x.joint ∧ o.2.2.2.2.1 = x.joint_before ∧ o.2.2.2.2.2.1 = x.us_shelters ∧
    o.2.2.2.2.2.2.1 = x.canada_shelters ∧ o.2.2.2.2.2.2.2.1 = x.us_figures ∧
    o.2.2.2.2.2.2.2.2.1 = x.canada_rates ∧ o.2.2.2.2.2.2.2.2.2.1 = x.paid ∧ o.2.2.2.2.2.2.2.2.2.2.1 = x.sales ∧
    o.2.2.2.2.2.2.2.2.2.2.2 = x.people.val.any hasCapital)
  · unfold taxes.account.clear_capital_loop0
    apply loop.spec_decr_nat (measure := fun (_, _, p) => x.people.length - p.val)
      (inv := fun (x1, had, p) => p.val ≤ x.people.length ∧
        x1.people.val = (x.people.val.take p.val).map clearPerson ++ x.people.val.drop p.val ∧
        { x1 with people := x.people } = x ∧ had = (x.people.val.take p.val).any hasCapital)
    · rintro ⟨x1, had, p⟩ ⟨le, people_eq, rest, had_eq⟩
      simp only
      unfold taxes.account.clear_capital_loop0.body
      dsimp only
      have len1 : x1.people.length = x.people.length := by
        simp only [alloc.vec.Vec.length, people_eq, List.length_append, List.length_map, List.length_take,
          List.length_drop]; omega
      split
      · have lt : p.val < x1.people.length := by scalar_tac
        have lt' : p.val < x.people.val.length := by rw [len1] at lt; exact lt
        step with alloc.vec.Vec.index_mut_usize_spec _ _ lt as ⟨q, back, q_eq, back_eq⟩
        have qx : q = x.people.val[p.val] := by
          rw [q_eq]; simp only [people_eq]; exact people_at _ _ _ lt'
        apply WP.spec_bind (Pₘ := fun hc => hc = (had || hasCapital q, q.carried))
        · clear people_eq rest had_eq back_eq q_eq qx len1
          simp only [len_pos, hasCapital]
          repeat' split
          all_goals simp_all
        rintro ⟨had1, c⟩ hc
        simp only [Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        step as ⟨p1, p1_eq⟩
        refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · rw [back_eq, p1_eq]
          simp only [alloc.vec.Vec.set_val_eq, people_eq]
          have h := map_set_step x.people.val clearPerson p.val lt'
          rw [← qx] at h
          exact h
        · exact rest
        · rw [p1_eq, had_eq, qx, List.take_succ_eq_append_getElem lt', List.any_append]
          simp
      · have all : p.val = x.people.length := by scalar_tac
        simp only [WP.spec_ok]
        have take_all : x.people.val.take p.val = x.people.val :=
          List.take_of_length_le (by simp [alloc.vec.Vec.length, all])
        have drop_all : x.people.val.drop p.val = [] := List.drop_of_length_le (by simp [alloc.vec.Vec.length, all])
        rw [take_all, drop_all, List.append_nil] at people_eq
        rw [take_all] at had_eq
        rw [← rest]
        exact ⟨rfl, people_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, had_eq⟩
    · dsimp only
      exact ⟨by simp, by simp, rfl, by simp⟩
  rintro ⟨yr, ps, ws, j, jb, us, cs, uf, cr, pd, sl, had⟩ ⟨rfl, ps_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply WP.spec_bind (Pₘ := fun h => h = (x.people.val.any hasCapital || x.sales.val.any fun v => decide (0 < v.length)))
  · unfold taxes.account.clear_capital_loop1
    apply loop.spec_decr_nat (measure := fun (_, s) => x.sales.length - s.val)
      (inv := fun (had, s) => s.val ≤ x.sales.length ∧
        had = (x.people.val.any hasCapital || (x.sales.val.take s.val).any fun v => decide (0 < v.length)))
    · rintro ⟨had, s⟩ ⟨le, had_eq⟩
      simp only
      unfold taxes.account.clear_capital_loop1.body
      dsimp only
      split
      · have lt : s.val < x.sales.val.length := by scalar_tac
        step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨v, v_eq⟩
        apply WP.spec_bind (Pₘ := fun h => h = (had || decide (0 < v.length)))
        · simp only [len_pos]
          split <;> rename_i hh <;> simp [hh]
        rintro h1 rfl
        step as ⟨s1, s1_eq⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [s1_eq, had_eq, v_eq, List.take_succ_eq_append_getElem lt, List.any_append]
        simp [Bool.or_assoc]
      · have all : s.val = x.sales.length := by scalar_tac
        simp only [WP.spec_ok]
        rw [had_eq, List.take_of_length_le (by simp [alloc.vec.Vec.length, all])]
    · simp
  rintro had1 had1_eq
  simp only [WP.spec_ok]
  refine ⟨?_, fun h => ?_⟩
  · simp only at ps_eq
    simp only [cleared]
    congr 1
    exact alloc.vec.Vec.ext _ _ (by simp [clearedPeople, ps_eq])
  · rw [had1_eq] at h
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
    refine ⟨fun q hq => by simpa using h.1 q hq, fun v hv => ?_⟩
    have := h.2 v hv
    simp only [decide_eq_true_eq, not_lt, Nat.le_zero] at this
    exact List.eq_nil_of_length_eq_zero this

theorem cleared_people (x : taxes.returns.Input) : (cleared x).people.val = x.people.val.map clearPerson := by
  simp [cleared, clearedPeople]

theorem cleared_length (x : taxes.returns.Input) : (cleared x).people.length = x.people.length := by
  simp [alloc.vec.Vec.length, cleared_people]

/-- **The input cleared, read, is the input read without its gains.** -/
theorem input_cleared (x : taxes.returns.Input) : input (cleared x) = (input x).withoutCapital := by
  have h := cleared_length x
  apply input_ext (e' := (input x).withoutCapital) h
  all_goals first
    | rfl
    | (intro p
       simp only [input, Input.withoutCapital, cleared_people, List.getElem_map, facts_cast,
         legal_cast, claim_cast]
       rfl)
    | exact paid_cast h x.paid.val

/-- A person with no gains or carried capital losses is as cleared. -/
theorem clearPerson_none (q : taxes.returns.Person) (h : hasCapital q = false) : clearPerson q = q := by
  simp only [hasCapital, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Nat.le_zero,
    bne_eq_false_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, s1⟩, s2⟩, l1⟩, l2⟩, l3⟩ := h
  rcases q with ⟨facts, born, uv, cv, ug, sg, sl, ucg, ucl, cg, ⟨f, inv, mn, rr, sw, ow, ⟨ls, ll⟩, cal, gf⟩, w, clm⟩
  simp only at g1 g2 s1 s2 l1 l2 l3
  subst s1 s2 l1 l2 l3
  have e1 : ug = alloc.vec.Vec.new taxes.Realized :=
    alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.length] using g1)
  have e2 : cg = alloc.vec.Vec.new taxes.Realized :=
    alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.length] using g2)
  subst e1 e2
  rfl

/-- **An input with no gains, sales or carried capital losses, cleared, reads as it did.** -/
theorem input_cleared_none (x : taxes.returns.Input) (hp : ∀ q ∈ x.people.val, hasCapital q = false)
    (hs : ∀ v ∈ x.sales.val, v.val = []) : input (cleared x) = input x := by
  have people : clearedPeople x = x.people := by
    apply alloc.vec.Vec.ext
    simp only [clearedPeople, alloc.vec.Vec.from_val]
    conv => rhs; rw [← List.map_id x.people.val]
    exact List.map_congr_left fun q m => clearPerson_none q (hp q m)
  simp only [cleared, people]
  unfold input
  congr 1
  funext p
  cases e : x.sales.val[p.val]? with
  | none => simp
  | some v => simp [hs v (List.mem_of_getElem? e)]

/-- **The input cleared means something** if the input did. -/
theorem cleared_valid {x : taxes.returns.Input} (hv : InputValid x) : InputValid (cleared x) := by
  have len := cleared_length x
  have mem : ∀ q ∈ (cleared x).people.val, ∃ q0 ∈ x.people.val, q = clearPerson q0 := by
    intro q hq
    rw [cleared_people] at hq
    obtain ⟨q0, m, rfl⟩ := List.mem_map.mp hq
    exact ⟨q0, m, rfl⟩
  refine ⟨hv.figures, hv.canada, trivial, ?_, hv.dates, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; obtain ⟨q0, m, rfl⟩ := mem q hq; exact hv.born q0 m
  · intro y hy; rw [len]; exact hv.payers y hy
  · intro q hq; obtain ⟨q0, m, rfl⟩ := mem q hq; rw [len]; exact hv.spouses q0 m
  · intro q hq; obtain ⟨q0, m, rfl⟩ := mem q hq; intro r hr; simp [clearPerson] at hr
  · intro q hq; obtain ⟨q0, m, rfl⟩ := mem q hq; exact hv.carried q0 m
  · intro q hq; obtain ⟨q0, m, rfl⟩ := mem q hq; rw [len]; exact hv.claims q0 m

/-! ## The assessment and what it keeps -/

/-- What a settled year's returns are: those it was settled from. -/
theorem settle_year {x : taxes.returns.Input} (r : taxes.returns.Returns) (r_ok : ReturnsOk x r)
    {a : taxes.returns.Assessed} (h : taxes.returns.settle x r = .ok a) : a.year = r := by
  obtain ⟨o, ho, h1, h2, h3, h4, -⟩ := ok_of_spec (settle_loop_spec r r_ok)
  unfold taxes.returns.settle at h
  obtain ⟨o', ho', h⟩ := SalesShape.bind_success h
  rw [ho] at ho'
  obtain rfl := Result.ok_injective ho'
  obtain ⟨v, v1, v2, v3, c⟩ := o
  simp only at h1 h2 h3 h4 h
  subst h1 h2 h3 h4
  obtain ⟨_, -, h⟩ := SalesShape.bind_success h
  obtain ⟨_, -, h⟩ := SalesShape.bind_success h
  obtain ⟨_, -, h⟩ := SalesShape.bind_success h
  rw [← Result.ok_injective h]

/-- **The Rust's year, assessed**, run by run: the returns it assembles and
the year it settles from them, which `assess_spec` reads. -/
theorem assess_run {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
    {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
    {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
    (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca) :
    ∃ r a, taxes.returns.assemble x = .ok r ∧ taxes.returns.assess x = .ok a ∧ a.year = r ∧
      returns x.people.length r =
        Returns.of g us ca (input x).paid (input x).usGains (input x).canadaGains (input x).sales (input x).carried ∧
      assessed x.people.length a = (input x).assess g us ca ∧ OutputValid x.people.length a ∧ ReturnsOk x r := by
  obtain ⟨r, hr, r_eq, r_ok⟩ := ok_of_spec (assemble_spec hv hs hd)
  obtain ⟨a, ha, a_eq, a_ok⟩ := ok_of_spec (settle_spec r r_ok hs.people)
  refine ⟨r, a, hr, ?_, settle_year r r_ok ha, r_eq, by rw [a_eq, r_eq, ← hd.canadaRates]; rfl, a_ok, r_ok⟩
  unfold taxes.returns.assess
  rw [hr]
  simpa using ha

/-- **Each country's tax on the year an input reads as**, in Rust, for
whatever reading the household's law describes. -/
theorem net_due_run {x : taxes.returns.Input} {E : Input} (hE : input x = E) (hv : InputValid x)
    {g : Given (Fin E.people) ℕ} {us : TaxTreatment E.year (Fin E.people) Wrapper Status US.Rates}
    {ca : TaxTreatment E.year (Fin E.people) Wrapper Status Canada.Rates} (hs : E.Small) (hd : E.Describes g us ca) :
    ∃ r, taxes.returns.assemble x = .ok r ∧ ∃ d, taxes.account.net_due r = .ok d ∧
      d.1.val = (E.assess g us ca).netDue.1 ∧ d.2.val = (E.assess g us ca).netDue.2 ∧
      -(2 ^ 114 : ℤ) ≤ d.1.val ∧ d.1.val ≤ 2 ^ 114 ∧ 0 ≤ d.2.val ∧ d.2.val ≤ 2 ^ 126 := by
  subst hE
  obtain ⟨r, hr, r_eq, r_ok⟩ := ok_of_spec (assemble_spec hv hs hd)
  obtain ⟨d, hd', d1, d2, b⟩ := ok_of_spec (net_due_spec r r_ok hs.people)
  refine ⟨r, hr, d, hd', ?_, ?_, b⟩
  · rw [d1, r_eq]; rfl
  · rw [d2, r_eq]; rfl

/-- The places of the owners who file, in Rust. -/
theorem filing_index_spec (y : taxes.account.Year) :
    taxes.account.filing y ⦃ f => f.val.map (·.val) = (accountYear ct y).filing ⦄ := by
  unfold taxes.account.filing taxes.account.filing_loop
  apply loop.spec_decr_nat (measure := fun (_, k) => y.owners.length - k.val)
    (inv := fun (out, k) => k.val ≤ y.owners.length ∧
      out.val.map (·.val) = (List.range k.val).filter (accountYear ct y).filesAt)
  · rintro ⟨out, k⟩ ⟨le, out_eq⟩
    simp only
    unfold taxes.account.filing_loop.body
    dsimp only
    split
    · have lt : k.val < y.owners.length := by scalar_tac
      have lt' : k.val < y.owners.val.length := by simpa [alloc.vec.Vec.length] using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨o, o_eq⟩
      step as ⟨b, b_eq⟩
      have hf : (accountYear ct y).filesAt k.val = b := by
        rw [b_eq, AccountYear.filesAt, show (accountYear ct y).owners = y.owners.val.map owner from rfl,
          List.getElem?_map, List.getElem?_eq_getElem lt', ← o_eq, Option.map_some, Option.any_some]
        exact files_read y o
      split
      · rename_i hb
        have room : out.val.length < Usize.max := by
          have := congrArg List.length out_eq
          simp only [List.length_map] at this
          have := List.length_filter_le (accountYear ct y).filesAt (List.range k.val)
          simp only [List.length_range] at this
          have := y.owners.property; simp only [alloc.vec.Vec.length] at lt; omega
        step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
        step as ⟨k1, k1_eq⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hf' : (accountYear ct y).filesAt k.val = true := by rw [hf]; exact hb
        rw [out1_eq, k1_eq, List.range_succ, List.filter_append, List.map_append, out_eq]
        simp [hf']
      · rename_i hb
        have hf' : (accountYear ct y).filesAt k.val = false := by rw [hf]; simpa using hb
        step as ⟨k1, k1_eq⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [k1_eq, List.range_succ, List.filter_append, out_eq]
        simp [hf']
    · have all : y.owners.length ≤ k.val := by scalar_tac
      simp only [WP.spec_ok]
      have e : k.val = (accountYear ct y).owners.length := by
        simp [accountYear, alloc.vec.Vec.length] at all le ⊢; omega
      rw [out_eq, e]
      rfl
  · simp

theorem filter_range_rank (P : ℕ → Bool) : ∀ (len i : ℕ), i < len → P i = true →
    ((List.range len).filter P)[((List.range i).filter P).length]? = some i
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | len + 1, i, h, hp => by
    rw [List.range_succ, List.filter_append]
    by_cases e : i = len
    · subst e; simp [hp]
    · have := filter_range_rank P len i (by omega) hp
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]
      exact this

theorem rank_of_getElem (P : ℕ → Bool) (len p j : ℕ) (h : ((List.range len).filter P)[p]? = some j) :
    ((List.range j).filter P).length = p ∧ P j = true ∧ j < len := by
  have mem := List.mem_of_getElem? h
  simp only [List.mem_filter, List.mem_range] at mem
  have h2 := filter_range_rank P len j mem.1 mem.2
  have nd : ((List.range len).filter P).Nodup := List.nodup_range.filter P
  exact ⟨(nd.getElem?_inj (List.getElem?_eq_some_iff.mp h2).1).mp (h2.trans h.symm), mem.2, mem.1⟩

/-- What an owner keeps, read. -/
def keptRead (k : taxes.account.Kept) : ℕ × ℕ × ℕ × ℕ := (k.owing.val, k.short.val, k.long.val, k.canada.val)

/-- What each owner keeps after the first `p` filers. -/
def keptUpTo (ct : taxes.canada.Rates) (y : taxes.account.Year) {n : ℕ} (a : Assessed (Fin n)) (p : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range y.owners.length).map fun i =>
    if (accountYear ct y).filesAt i && (accountYear ct y).aliveAt i && decide ((accountYear ct y).rank i < p) then
      (accountYear ct y).keptOf a ((accountYear ct y).rank i) else (0, 0, 0, 0)

theorem carriedOut_at {n : ℕ} (cs : alloc.vec.Vec taxes.returns.Carry) (p : ℕ) (h : p < n) (hc : p < cs.val.length) :
    carriedOut n cs ⟨p, h⟩ = carry cs.val[p] := by
  simp [carriedOut, List.getD_eq_getElem?_getD, hc]

/-- **What each owner keeps of the assessed year**, in Rust: what the
filers who have not died carry out, the Canadian loss back a half up, and
nothing for the rest. -/
theorem keep_spec (y : taxes.account.Year) (f : alloc.vec.Vec Usize) (settled : taxes.returns.Assessed) {n : ℕ}
    (hidx : f.val.map (·.val) = (accountYear ct y).filing) (hn : f.val.length = n)
    (yc : settled.year.carried.length = n) (sc : settled.carried.length = n)
    (bound : ∀ c ∈ settled.year.carried.val, c.canada_losses.val ≤ 2 * big)
    (fx : 0 < y.fx.val ∧ y.fx.val ≤ 2 ^ 64) (per : 0 < y.per.val ∧ y.per.val ≤ 2 ^ 64) :
    taxes.account.keep y f settled ⦃ k => k.val.map keptRead = (accountYear ct y).kept (assessed n settled) ⦄ := by
  have flen : f.val.length = (accountYear ct y).filing.length := by simpa using congrArg List.length hidx
  have olen : (accountYear ct y).owners.length = y.owners.val.length := by simp [accountYear]
  unfold taxes.account.keep
  step as ⟨k0, k0_eq⟩
  unfold taxes.account.keep_loop
  apply loop.spec_decr_nat (measure := fun (_, p) => f.length - p.val)
    (inv := fun (kept, p) => p.val ≤ n ∧ kept.val.length = y.owners.val.length ∧
      kept.val.map keptRead = keptUpTo ct y (assessed n settled) p.val)
  · rintro ⟨kept, p⟩ ⟨le, klen, k_eq⟩
    simp only
    unfold taxes.account.keep_loop.body
    dsimp only
    split
    · split
      · split
        · have lt : p.val < f.val.length := by scalar_tac
          step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨i6, i6_eq⟩
          obtain ⟨imem, place⟩ := owner_place hidx p.val lt
          rw [← i6_eq] at imem place
          have ilt : i6.val < y.owners.val.length := filing_lt imem
          obtain ⟨rank_eq, files_eq, -⟩ := rank_of_getElem (accountYear ct y).filesAt _ _ _ place
          step with alloc.vec.Vec.index_usize_spec _ _ ilt as ⟨o1, o1_eq⟩
          step as ⟨b, b_eq⟩
          have alive_eq : (accountYear ct y).aliveAt i6.val = b := by
            rw [b_eq, AccountYear.aliveAt, show (accountYear ct y).owners = y.owners.val.map owner from rfl,
              List.getElem?_map, List.getElem?_eq_getElem ilt, ← o1_eq]
            simp [owner]
          have rank_eq' : (accountYear ct y).rank i6.val = p.val := rank_eq
          have pn : p.val < n := by omega
          have pyc : p.val < settled.year.carried.val.length := by simp only [alloc.vec.Vec.length] at yc; omega
          have psc : p.val < settled.carried.val.length := by simp only [alloc.vec.Vec.length] at sc; omega
          -- The rows other than the filer's are as they were.
          have others : ∀ i < y.owners.val.length, i ≠ i6.val →
              (keptUpTo ct y (assessed n settled) (p.val + 1))[i]? = (keptUpTo ct y (assessed n settled) p.val)[i]? := by
            intro i hi ne
            simp only [keptUpTo, List.getElem?_map, List.getElem?_range hi, Option.map_some]
            have same : ((accountYear ct y).filesAt i && (accountYear ct y).aliveAt i &&
                decide ((accountYear ct y).rank i < p.val + 1)) =
                ((accountYear ct y).filesAt i && (accountYear ct y).aliveAt i && decide ((accountYear ct y).rank i < p.val)) := by
              by_cases hf : (accountYear ct y).filesAt i = true
              · have hr : (accountYear ct y).rank i ≠ p.val := by
                  intro hr
                  have := filter_range_rank (accountYear ct y).filesAt (accountYear ct y).owners.length i
                    (by rw [olen]; exact hi) hf
                  unfold AccountYear.rank at hr
                  rw [hr] at this
                  unfold AccountYear.filing at place
                  rw [this] at place
                  exact ne (Option.some.inj place)
                have : decide ((accountYear ct y).rank i < p.val + 1) = decide ((accountYear ct y).rank i < p.val) := by
                  simp only [decide_eq_decide]; omega
                rw [this]
              · simp [hf]
            rw [same]
          have mine : (keptUpTo ct y (assessed n settled) (p.val + 1))[i6.val]? =
              some (if b then (accountYear ct y).keptOf (assessed n settled) p.val else (0, 0, 0, 0)) := by
            simp only [keptUpTo, List.getElem?_map, List.getElem?_range ilt, Option.map_some, files_eq, alive_eq,
              rank_eq']
            cases b <;> simp
          split
          · rename_i hb
            have cl := bound _ (List.getElem_mem pyc)
            have : 2 * (settled.year.carried.val[p.val]).canada_losses.val * y.per.val + y.fx.val ≤ U128.max := by
              have hm := Nat.mul_le_mul cl per.2
              have e : 2 * (settled.year.carried.val[p.val]).canada_losses.val * y.per.val =
                2 * ((settled.year.carried.val[p.val]).canada_losses.val * y.per.val) := Nat.mul_assoc _ _ _
              rw [e]
              have hfx := fx.2
              simp only [big] at hm; scalar_tac
            unfold taxes.account.kept_of
            step with alloc.vec.Vec.index_usize_spec _ _ pyc as ⟨c, c_eq⟩
            step with alloc.vec.Vec.index_usize_spec _ _ psc as ⟨c1, c1_eq⟩
            step with half_up_spec c.canada_losses y.per y.fx per.1 fx.1 (by rw [c_eq]; exact this) (by scalar_tac)
              as ⟨h, h_eq⟩
            have klt : i6.val < kept.length := by simp only [alloc.vec.Vec.length]; omega
            step with alloc.vec.Vec.index_mut_usize_spec _ _ klt as ⟨r1, _, back_eq⟩
            obtain ⟨_, back⟩ := r1
            simp only at back_eq ⊢
            step as ⟨p1, p1_eq⟩
            refine ⟨by omega, ?_, ?_, by scalar_tac⟩
            · rw [back_eq]; simp [klen]
            · rw [back_eq, p1_eq]
              apply List.ext_getElem?
              intro i
              by_cases hi : i < y.owners.val.length
              · by_cases e : i = i6.val
                · subst e
                  rw [mine, ite_eq_left hb]
                  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_map, List.getElem?_set_self klt,
                    Option.map_some]
                  simp only [keptRead, AccountYear.keptOf, dite_eq_left pn, Option.some.injEq]
                  simp only [assessed, returns, carriedOut_at _ _ pn pyc, carriedOut_at _ _ pn psc, carry, losses,
                    ← c_eq, ← c1_eq, h_eq, accountYear]
                · rw [others i hi e, ← k_eq]
                  simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm e)]
              · have h1 : (keptUpTo ct y (assessed n settled) (p.val + 1)).length = y.owners.val.length := by
                  simp [keptUpTo]
                rw [List.getElem?_eq_none (by simp [alloc.vec.Vec.set_val_eq, klen]; omega),
                  List.getElem?_eq_none (by omega)]
          · rename_i hb
            simp only [bind_ok]
            step as ⟨p1, p1_eq⟩
            refine ⟨by omega, klen, ?_, by scalar_tac⟩
            rw [p1_eq]
            apply List.ext_getElem?
            intro i
            by_cases hi : i < y.owners.val.length
            · by_cases e : i = i6.val
              · subst e
                rw [mine, ite_eq_right_of_eq_false _ _ (eq_false hb), k_eq]
                simp only [keptUpTo, List.getElem?_map, List.getElem?_range ilt, Option.map_some, alive_eq,
                  show b = false by simpa using hb, Bool.and_false, Bool.false_and]
                simp
              · rw [others i hi e, ← k_eq]
            · have h1 : (keptUpTo ct y (assessed n settled) (p.val + 1)).length = y.owners.val.length := by
                simp [keptUpTo]
              rw [List.getElem?_eq_none (by simp [klen]; omega), List.getElem?_eq_none (by omega)]
        · exfalso; simp only [alloc.vec.Vec.length] at sc; scalar_tac
      · exfalso; simp only [alloc.vec.Vec.length] at yc; scalar_tac
    · have all : p.val = n := by scalar_tac
      simp only [WP.spec_ok]
      rw [k_eq, all]
      unfold keptUpTo AccountYear.kept
      rw [olen]
      apply List.map_congr_left
      intro i hi
      by_cases hf : (accountYear ct y).filesAt i = true
      · have := filter_range_rank (accountYear ct y).filesAt (accountYear ct y).owners.length i
          (by rw [olen]; simpa [alloc.vec.Vec.length] using hi) hf
        have lt := (List.getElem?_eq_some_iff.mp this).1
        unfold AccountYear.filing at flen
        have : (accountYear ct y).rank i < n := by unfold AccountYear.rank; omega
        simp [this]
      · simp [hf]
  · dsimp only
    refine ⟨by simp, by simp [k0_eq], ?_⟩
    rw [k0_eq]
    simp [keptUpTo, keptRead, List.map_replicate]

/-- What an input reads as, when it has no gains, sales or carried capital
losses: the same without them. -/
theorem input_without_none {x : taxes.returns.Input} (hp : ∀ q ∈ x.people.val, hasCapital q = false)
    (hs : ∀ v ∈ x.sales.val, v.val = []) : input x = (input x).withoutCapital :=
  (input_cleared_none x hp hs).symm.trans (input_cleared x)

/-- **The year's tax for the owners who file**, in Rust, once the input is
the specification's. -/
theorem account_tax_spec (y : taxes.account.Year) (f : alloc.vec.Vec Usize) (us : taxes.us.Figures) (yf : YearFits ct y)
    (fok : figuresOk us) (cok : canadaRatesOk ct) (below : ∀ i ∈ f.val, i.val < y.owners.length)
    (hf : f.val.map (fun i => (y.owners.val.map owner)[i.val]?) = (accountYear ct y).filers.map some)
    (hidx : f.val.map (·.val) = (accountYear ct y).filing)
    {e : Input} (he : (accountYear ct y).toInput (figures us) = e) {g : Given (Fin e.people) ℕ}
    {ust : TaxTreatment e.year (Fin e.people) Wrapper Status US.Rates}
    {ca : TaxTreatment e.year (Fin e.people) Wrapper Status Canada.Rates}
    (hs : e.Small) (hd : e.Describes g ust ca) :
    taxes.account.tax y f us ct ⦃ A =>
      A.us.val = (e.assess g ust ca).netDue.1 ∧ A.canada.val = (e.assess g ust ca).netDue.2 ∧
      A.gains.val = (e.assess g ust ca).netDue.1 + (e.assess g ust ca).netDue.2 -
        (e.withoutCapital.assess g.withoutShort ust ca).netDue.1 -
        (e.withoutCapital.assess g.withoutShort ust ca).netDue.2 ∧
      A.us_base.val = (e.assess g ust ca).usBase ∧ A.canada_base.val = (e.assess g ust ca).canadaBase ∧
      A.kept.val.map keptRead = (accountYear ct y).kept (e.assess g ust ca) ⦄ := by
  have flen : f.val.length = (accountYear ct y).filers.length := by simpa using congrArg List.length hf
  unfold taxes.account.tax
  apply WP.spec_bind (input_spec y f us yf fok cok below hf)
  rintro x ⟨hv, hx⟩
  have xlen : x.people.length = f.val.length := by
    have := congrArg Input.people hx
    simp only [input, AccountYear.toInput] at this
    rw [flen]; exact this
  rw [← hx] at he
  subst he
  obtain ⟨r, a, hr, ha, ay, r_eq, a_eq, a_ok, r_ok⟩ := assess_run hv hs hd
  rw [ha]
  simp only [bind_ok]
  subst ay
  obtain ⟨due, hdue, d1, d2, db1, db2, db3, db4⟩ := ok_of_spec (net_due_spec a.year r_ok hs.people)
  rw [hdue]
  simp only [bind_ok]
  step with keep_spec y f a hidx xlen.symm a_ok.yearCarriedLen a_ok.carriedLen
    r_ok.canadaLosses yf.fx yf.per as ⟨kept, kept_eq⟩
  have due1 : due.1.val = ((input x).assess g ust ca).netDue.1 := by rw [d1, r_eq]; rfl
  have due2 : due.2.val = ((input x).assess g ust ca).netDue.2 := by rw [d2, r_eq]; rfl
  -- The year without its gains.
  obtain ⟨base, hbase, b1, b2, bb1, bb2, bb3, bb4⟩ : ∃ base : I128 × I128,
      taxes.account.without_capital x due = .ok (base, cleared x) ∧
      base.1.val = ((input x).withoutCapital.assess g.withoutShort ust ca).netDue.1 ∧
      base.2.val = ((input x).withoutCapital.assess g.withoutShort ust ca).netDue.2 ∧
      -(2 ^ 114 : ℤ) ≤ base.1.val ∧ base.1.val ≤ 2 ^ 114 ∧ 0 ≤ base.2.val ∧ base.2.val ≤ 2 ^ 126 := by
    obtain ⟨⟨had, x1⟩, hc, x1_eq, none⟩ := ok_of_spec (clear_capital_spec x)
    simp only at x1_eq none
    subst x1_eq
    unfold taxes.account.without_capital
    rw [hc]
    simp only [bind_ok]
    cases had with
    | true =>
      obtain ⟨r1, hr1, d, hd1, e1, e2, c⟩ := net_due_run (input_cleared x) (cleared_valid hv) hs.withoutCapital
        hd.withoutCapital
      refine ⟨d, ?_, e1, e2, c⟩
      show Std.bind (taxes.returns.assemble (cleared x))
        (fun r => Std.bind (taxes.account.net_due r) fun due1 => Result.ok (due1, cleared x)) = _
      rw [hr1]
      simp [hd1]
    | false =>
      obtain ⟨hp, hsl⟩ := none rfl
      obtain ⟨r1, hr1, d, hd1, e1, e2, c⟩ := net_due_run (input_without_none hp hsl) hv hs.withoutCapital
        hd.withoutCapital
      rw [hr] at hr1
      obtain rfl := Result.ok_injective hr1
      rw [hdue] at hd1
      obtain rfl := Result.ok_injective hd1
      exact ⟨due, by simp, e1, e2, c⟩
  rw [hbase]
  simp only [bind_ok]
  generalize (input x).withoutCapital.assess g.withoutShort ust ca = B0 at *
  generalize (input x).assess g ust ca = A0 at *
  obtain ⟨u1, u2⟩ := due
  obtain ⟨c1, c2⟩ := base
  simp only at *
  step as ⟨i2, i2_eq⟩
  step as ⟨i5, i5_eq⟩
  step as ⟨i6, i6_eq⟩
  refine ⟨due1, due2, ?_, ?_, ?_, ?_⟩
  · rw [i6_eq, i5_eq, i2_eq, due1, due2, b1, b2]
  · have := congrArg Assessed.usBase a_eq
    simpa [assessed] using this
  · have := congrArg Assessed.canadaBase a_eq
    simpa [assessed] using this
  · rw [kept_eq, a_eq]
    rfl

/-- What nobody's year keeps: nothing for each owner. -/
theorem kept_nobody (y : taxes.account.Year) {n : ℕ} (a : Assessed (Fin n)) (h : (accountYear ct y).filing = []) :
    (accountYear ct y).kept a = List.replicate y.owners.val.length (0, 0, 0, 0) := by
  unfold AccountYear.kept
  have olen : (accountYear ct y).owners.length = y.owners.val.length := by simp [accountYear]
  rw [olen, List.map_congr_left (g := fun _ => (0, 0, 0, 0)), List.map_const', List.length_range]
  intro i hi
  have : (accountYear ct y).filesAt i = false := by
    by_contra c
    have m : i ∈ (accountYear ct y).filing := by
      simp only [AccountYear.filing, List.mem_filter, List.mem_range, olen]
      exact ⟨by simpa using hi, by simpa using c⟩
    rw [h] at m; simp at m
  simp [this]

/-- **The ledger's year, assessed in Rust, is the specification's.** For any
reading of `AccountYear.toInput` the household's law describes if someone
files, and sale rows
within their bound (`RowsFit`): when nobody files, nothing; otherwise each
country's tax on the specification's returns (the US's less what it refunds of
the year before), what the gains, sales and carried capital losses add to the
two against the same year without them, the bases of the next year's
instalments; and in both cases what each owner keeps. -/
theorem account_assess_spec (y : taxes.account.Year) (us : taxes.us.Figures) (yf : YearFits ct y) (rf : RowsFit y)
    (fok : figuresOk us) (cok : canadaRatesOk ct)
    {e : Input} (he : (accountYear ct y).toInput (figures us) = e) {g : Given (Fin e.people) ℕ}
    {ust : TaxTreatment e.year (Fin e.people) Wrapper Status US.Rates}
    {ca : TaxTreatment e.year (Fin e.people) Wrapper Status Canada.Rates}
    (hs : e.Small) (hd : (accountYear ct y).filing ≠ [] → e.Describes g ust ca) :
    taxes.account.assess y us ct ⦃ o => ∃ A, o = some A ∧
      A.kept.val.map keptRead = (accountYear ct y).kept (e.assess g ust ca) ∧
      (A.us.val, A.canada.val, A.gains.val, (A.us_base.val : ℕ), (A.canada_base.val : ℕ)) =
        (accountYear ct y).assessment (e.assess g ust ca) (e.withoutCapital.assess g.withoutShort ust ca) ⦄ := by
  unfold taxes.account.assess
  apply WP.spec_bind (WP.spec_and (filing_spec y) (filing_index_spec y))
  rintro f ⟨⟨below, hf, -⟩, hidx⟩
  have empty : (f.len = 0#usize) ↔ (accountYear ct y).filing = [] := by
    rw [← hidx]
    constructor <;> intro h
    · have := congrArg UScalar.val h
      simp only [alloc.vec.Vec.len_val] at this
      simpa [alloc.vec.Vec.length] using this
    · apply UScalar.eq_of_val_eq
      simp only [alloc.vec.Vec.len_val]
      simpa [alloc.vec.Vec.length] using h
  by_cases h0 : f.len = 0#usize
  · simp only [h0, ite_true]
    have h0' := empty.mp h0
    step as ⟨v, v_eq⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [kept_nobody y _ h0', v_eq]
      simp [keptRead]
    · simp [AccountYear.assessment, h0']
  · simp only [h0, ite_false]
    have h0' : ¬(accountYear ct y).filing = [] := fun h => h0 (empty.mpr h)
    step with takes_spec y f yf rf below hidx as ⟨b, b_eq⟩
    simp only [b_eq, ↓reduceIte]
    apply WP.spec_bind (account_tax_spec y f us yf fok cok below hf hidx he hs (hd h0'))
    rintro A ⟨a1, a2, a3, a4, a5, a6⟩
    simp only [WP.spec_ok]
    exact ⟨A, rfl, a6, by simp only [AccountYear.assessment, h0', ite_false, a1, a2, a3, a4, a5]⟩

end Merrillfront.Law.RustTaxes

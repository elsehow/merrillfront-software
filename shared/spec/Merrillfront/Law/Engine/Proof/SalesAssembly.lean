module

public import Merrillfront.Law.Engine.Proof.SalesFirstPass

/-!
# The year's returns, assembled

Production assembles the year in one pass (`taxes.returns.assemble`): the
annual tables, the sales' preparation, the preferential cells and the
returns filed from them. Each step is the specification's
(`Returns.of`): the first pass's rows are its stages (`SalesFirstPass`),
each filing group's allocation can run on the baskets the groups before it
leave (`allocation_ready`), the baskets after the last group are
`Returns.Stage.weights` (`weights_read`), and the returns filed from them
are the specification's (`assemble_spec`). The assessment settles them
(`assess_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}

/-! ## The household's returns -/

theorem groups_facts :
    (∀ grp ∈ Stages.groups g us (paidS x) (usGainS x g us), grp.1.Nodup ∧ grp.1.length ≤ 2) ∧
      (Stages.groups g us (paidS x) (usGainS x g us)).Pairwise fun a b => ∀ p ∈ a.1, p ∉ b.1 := by
  unfold Stages.groups
  refine Returns.usGroups_disjoint g us _ ?_
  unfold Returns.filers
  rw [finEnum_toList]
  exact (List.nodup_finRange _).filter _

abbrev openingS (g : Given (Fin x.people.length) ℕ)
    (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates) :=
  Returns.Stage.opening g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried

abbrev sourcedS (g : Given (Fin x.people.length) ℕ)
    (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates) :=
  Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried

theorem opening_covers (P : Fin x.people.length) (s : Source) :
    (sourcedS g us ca P).gainAt s ≤ openingS g us ca P .passive s := by
  simp only [openingS, sourcedS, Returns.Stage.opening, ↓reduceIte]
  omega

theorem opening_le (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base y : taxes.returns.Year1} (tables : TablesRep x g us ca base) (same : FilingTablesUnchanged base y)
    (P : Fin x.people.length) (c : US.Category) (s : Source) :
    openingS g us ca P c s ≤ 10 * 2 ^ 50 := by
  have people := hs.people
  have peopleLe : x.people.length < 2 ^ 32 := people
  obtain ⟨p, index⟩ : ∃ p : Usize, p.val = P.val := ⟨Usize.ofNat P.val (by scalar_tac), by simp⟩
  have lt : p.val < x.people.length := by rw [index]; exact P.isLt
  obtain ⟨r, -, -, -, small, read⟩ := ok_of_spec (received_of_unchanged_spec (ctx := commonView x g ca) hv hs hd
    tables same p lt)
  have who : (⟨p.val, lt⟩ : Fin x.people.length) = P := Fin.ext index
  rw [who] at read
  have foreign := us_received_foreign_le us.rates.limits r small c s
  rw [read] at foreign
  obtain ⟨gains, -, -⟩ := sourced_small hs hd P
  have gainAt : (sourcedS g us ca P).gainAt s ≤ 2 ^ 51 := by
    have := gains
    simp only [StockSales.Sourced.gains] at this
    cases s <;> simp only [sourcedS, StockSales.Sourced.gainAt] <;> omega
  simp only [openingS, Returns.Stage.opening]
  change ((receiveInUS (g := g) (us := us) P).totals us.rates.limits).foreign c s - _ + _ ≤ _
  simp only [sourcedS] at gainAt
  generalize ((receiveInUS (g := g) (us := us) P).totals us.rates.limits).foreign c s = F at foreign ⊢
  split <;> split <;> omega

theorem basis_read (hd : (input x).Describes g us ca) {base y : taxes.returns.Year1}
    {basis : alloc.vec.Vec Weights} {rows : alloc.vec.Vec taxes.returns.sales.Sources}
    (first : FirstPassRows (g := g) (ca := ca) us base basis rows y) :
    basis.val.map baskets = List.ofFn (openingS g us ca) := by
  apply List.ext_getElem?
  intro j
  by_cases lt : j < x.people.length
  · obtain ⟨row, rowAt, basisAt⟩ := first.opening ⟨j, lt⟩ lt
    rw [first.sourced] at rowAt
    have rowEq : row = sourcedS g us ca ⟨j, lt⟩ := by simpa [List.getElem?_ofFn, lt] using rowAt.symm
    rw [basisAt, rowEq, opening_stage hd ⟨j, lt⟩]
    simp [lt]
  · have : basis.val.length = x.people.length := first.basisLength
    have : x.people.val.length = x.people.length := rfl
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- **Each return's allocation can run** on the baskets the returns before it
leave. -/
theorem allocation_ready (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base : taxes.returns.Year1} (tables : TablesRep x g us ca base)
    (basis : alloc.vec.Vec Weights) (rows : alloc.vec.Vec taxes.returns.sales.Sources) (y : taxes.returns.Year1)
    (first : FirstPassRows (g := g) (ca := ca) us base basis rows y)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing))
    (hGroups : groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us))
    (inRange : ∀ grp ∈ groups.val, ∀ m ∈ grp.1.val, m.val < x.people.length)
    (i : ℕ) (group : alloc.vec.Vec Usize × taxes.us.Filing) (at' : groups.val[i]? = some group)
    (current : alloc.vec.Vec Weights)
    (cur : current.val.map baskets = allocatedGroupPrefix rows groups (basis.val.map baskets) i) :
    SaleAllocationReady group.1 group.2 rows current := by
  have read : RowsRead rows (sourcedS g us ca) := first.sourced
  obtain ⟨each, apart⟩ := groups_facts (g := g) (us := us)
  obtain ⟨G, hG⟩ : ∃ G, G = Stages.groups g us (paidS x) (usGainS x g us) := ⟨_, rfl⟩
  rw [← hG] at hGroups each apart
  have iLt : i < groups.val.length := (List.getElem?_eq_some_iff.mp at').1
  have grpAt : G[i]? = some (groupAs x.people.length group) := by
    simp only [← hGroups, List.getElem?_map, at', Option.map_some]
  have grpMem : groupAs x.people.length group ∈ G := List.mem_of_getElem? grpAt
  have m : MembersRead group.1 (groupAs x.people.length group).1 :=
    ⟨filterMap_person_read _ (inRange group (List.mem_of_getElem? at'))⟩
  obtain ⟨grpNodup, two⟩ := each _ grpMem
  have nodup : group.1.val.Nodup := by
    have := grpNodup.map Fin.val_injective
    rw [m.same] at this
    exact this.of_map _
  rw [basis_read hd first, allocatedGroupPrefix_model read groups inRange, hGroups] at cur
  have iG : i < G.length := by
    have := congrArg List.length hGroups
    simp only [List.length_map] at this
    change i < groups.val.length at iLt
    omega
  let B := (G.take i).foldl (fun b grp => StockSales.allocate (List.finRange x.people.length) grp.1 grp.2
    (sourcedS g us ca) b) (openingS g us ca)
  obtain ⟨le, untouched⟩ := allocations_le (sourcedS g us ca) (G.take i) (openingS g us ca)
    (fun grp mem => (each grp (List.mem_of_mem_take mem)).1) (apart.sublist (List.take_sublist _ _))
    (fun grp _ p _ s => opening_covers p s)
  have openLe := opening_le hv hs hd tables first.same
  have included : ∀ p ∈ (groupAs x.people.length group).1, ∀ s,
      (sourcedS g us ca p).gainAt s ≤ B p .passive s := by
    intro p mem s
    have notBefore : ∀ grp ∈ G.take i, p ∉ grp.1 := by
      intro grp before inGrp
      obtain ⟨k, kLt, kAt⟩ := List.getElem_of_mem before
      simp only [List.getElem_take] at kAt
      simp only [List.length_take] at kLt
      have giEq : G[i] = groupAs x.people.length group := by
        have := grpAt
        rw [List.getElem?_eq_getElem iG] at this
        exact Option.some.inj this
      have := List.pairwise_iff_getElem.mp apart k i (by omega) iG (by omega)
      rw [kAt, giEq] at this
      exact this p inGrp mem
    simp only [B]
    rw [untouched p notBefore]
    exact opening_covers p s
  refine group_ready read m group.2 nodup two current B cur included (10 * 2 ^ 50) (2 ^ 51) (2 ^ 51 + 2 ^ 50)
    (fun p c s => (le p c s).trans (openLe p c s)) (fun p => (sourced_small hs hd p).1)
    (fun p => (sourced_small hs hd p).2.1) (by cases group.2 <;> simp [filing, US.lossLimit])
    (by simp only [big]; omega) (by simp only [big]; omega) ?_ (by simp only [big]; omega)
  have people : x.people.length < 2 ^ 32 := hs.people
  have bound : x.people.length * (10 * 2 ^ 50) + 2 * 2 ^ 51 ≤ 2 ^ 32 * (10 * 2 ^ 50) + 2 * 2 ^ 51 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ people.le) _
  exact bound.trans (by rw [U128.max_eq]; norm_num)

/-! ## The year's rows for filing -/

abbrev paidStage (g : Given (Fin x.people.length) ℕ)
    (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates) :=
  Returns.Stage.canadaPaid g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried

abbrev treatyStage (g : Given (Fin x.people.length) ℕ)
    (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates) :=
  Returns.Stage.treaty g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried

abbrev receiptStage (g : Given (Fin x.people.length) ℕ)
    (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates) :=
  Returns.Stage.received g us (paidS x) (usGainS x g us) (input x).carried

theorem paid_le {base : taxes.returns.Year1} (tables : TablesRep x g us ca base) (P : Fin x.people.length)
    (c : US.Category) (s : Source) : paidStage g us ca P c s ≤ 2 ^ 76 := by
  obtain ⟨_, _, _, _, _, _, _, cp, _, _, _, _, _, _, _, _, second⟩ := tables.row P
  have cell := second.canadaPaidLe c s
  rw [second.canadaPaid] at cell
  have before := second.before
  simp only [paidStage, Returns.Stage.canadaPaid]
  split
  · split
    · rename_i atUS
      have := annual_paid_cell (g := g) (us := us) (ca := ca) P c s (Or.inl atUS)
      simp only [atUS, ↓reduceIte] at this
      rw [← this]
      rw [atUS] at cell
      exact cell
    · exact (share_le _ _ _).trans (before.trans (by norm_num))
  · exact Nat.zero_le _

theorem treaty_read {base y : taxes.returns.Year1} (hd : (input x).Describes g us ca)
    (tables : TablesRep x g us ca base)
    (credits : y.treaty.val = saleCreditPrefix x base x.people.length) (P : Fin x.people.length) :
    ∃ row, y.treaty.val[P.val]? = some row ∧ row.wages.val = treatyStage g us ca P .wages ∧
      row.dividends.val = treatyStage g us ca P .dividends ∧ row.pensions.val = treatyStage g us ca P .pensions ∧
      treatyStage g us ca P .wages ≤ 4 * big ∧ treatyStage g us ca P .dividends ≤ 4 * big ∧
      treatyStage g us ca P .pensions ≤ 4 * big := by
  obtain ⟨_, _, _, _, _, _, treaty, _, _, _, _, _, _, treatyAt, _, _, second⟩ := tables.row P
  have read := saleCreditRows_at x base P treaty treatyAt
  dsimp only at read
  rw [← credits] at read
  have taxes : (x.people.val[P.val]'P.isLt).canada_view.taxes = Returns.Stage.taxes g ca P := by
    unfold Returns.Stage.taxes
    rw [caView_eq hd P]
    rfl
  have stage : ∀ k, k ≠ .gains → treatyStage g us ca P k =
      if Returns.Stage.taxes g ca P then Stages.At.treaty g us ca (Stages.Views.common (paidS x)) (usGainS x g us)
        (caGainS x g ca) (input x).carried P k else 0 := by
    intro k hk
    simp only [treatyStage, Returns.Stage.treaty, treaty_stage P k hk]
  rw [taxes] at read
  refine ⟨_, read, ?_⟩
  rw [stage .wages (by decide), stage .dividends (by decide), stage .pensions (by decide)]
  obtain ⟨w, d, p⟩ := second.treatyLe
  cases Returns.Stage.taxes g ca P
  · simp
  · simp only [↓reduceIte]
    exact ⟨second.wages, second.dividends, second.pensions, second.wages ▸ w, second.dividends ▸ d,
      second.pensions ▸ p⟩

theorem us_rows (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base y : taxes.returns.Year1} (tables : TablesRep x g us ca base)
    {basis : alloc.vec.Vec Weights} {rows : alloc.vec.Vec taxes.returns.sales.Sources}
    (first : FirstPassRows (g := g) (ca := ca) us base basis rows y) :
    USRows x y (receiptStage g us) (paidStage g us ca) (treatyStage g us ca) := by
  have paidLength : y.canada_paid.length = x.people.length :=
    first.lengths.canadaPaidLength.trans tables.canada_paid_len
  have treatyLength : y.treaty.length = x.people.length := first.lengths.treatyLength.trans tables.treaty_len
  refine ⟨fun p lt => ?_, paidLength, fun P => ?_, fun P c s => paid_le tables P c s, treatyLength, fun P => ?_,
    fun P => ?_⟩
  · apply WP.spec_mono (received_of_unchanged_spec (ctx := commonView x g ca) hv hs hd tables first.same p lt)
    rintro r ⟨valid, within, small, read⟩
    refine ⟨valid, within, small, ?_⟩
    rw [read]
    rfl
  · have inside : P.val < y.canada_paid.val.length := by change P.val < y.canada_paid.length; rw [paidLength]; exact P.isLt
    have := first.paid P
    rw [List.getElem?_eq_getElem inside, Option.map_some] at this
    exact Option.some.inj this
  · obtain ⟨row, rowAt, w, d, p, -⟩ := treaty_read hd tables first.credits P
    have inside : P.val < y.treaty.val.length := by change P.val < y.treaty.length; rw [treatyLength]; exact P.isLt
    rw [List.getElem?_eq_getElem inside] at rowAt
    obtain rfl := Option.some.inj rowAt
    exact ⟨w, d, p⟩
  · obtain ⟨_, _, _, _, _, w, d, p⟩ := treaty_read hd tables first.credits P
    exact ⟨w, d, p⟩


/-! ## The specification's returns -/

/-- The returns filed from the specification's stages are the specification's
(`Returns.of`). -/
theorem prepared_spec_eq :
    preparedAnnualReturnsFor (g := g) (ca := ca) (Stages.Views.common (paidS x)) (caGainS x g ca) us
      (Returns.Stage.received g us (paidS x) (usGainS x g us) (input x).carried)
      (Returns.Stage.canadaPaid g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried)
      (Returns.Stage.treaty g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried)
      (Returns.Stage.weights g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried,
        Returns.Stage.preferred g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried,
        Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried) =
    Returns.of g us ca (input x).paid (input x).usGains (input x).canadaGains (input x).sales (input x).carried := by
  have usEq : (Stages.groups g us (paidS x) (usGainS x g us)).map
      (Stages.At.usReturnPrepared g us (input x).carried
        (Returns.Stage.received g us (paidS x) (usGainS x g us) (input x).carried)
        (memberTotalsWith (Returns.Stage.received g us (paidS x) (usGainS x g us) (input x).carried) us.rates.limits
          (Returns.Stage.weights g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried,
            Returns.Stage.preferred g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried,
            Returns.Stage.sourced g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried))
        (Returns.Stage.canadaPaid g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried)
        (Returns.Stage.treaty g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried)) =
      Returns.Stage.usReturns g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried := by
    unfold Returns.Stage.usReturns
    apply List.map_congr_left
    intro grp _
    rfl
  show _ = Returns.assemble g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried
  unfold preparedAnnualReturnsFor Returns.assemble
  dsimp only
  rw [usEq]
  rfl

/-! ## The year's returns -/

theorem prepare_rows_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base : taxes.returns.Year1} (tables : TablesRep x g us ca base) :
    taxes.returns.sales.prepare x x.paid (alloc.vec.Vec.deref x.sales) base ⦃ r =>
      ∃ (basis : alloc.vec.Vec Weights) (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)),
        FirstPassRows (g := g) (ca := ca) us base basis r.1.2 r.2 ∧
        groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us) ∧
        (∀ grp ∈ groups.val, ∀ m ∈ grp.1.val, m.val < x.people.length) ∧
        r.1.1.val.map baskets = allocatedGroupPrefix r.1.2 groups (basis.val.map baskets) groups.length ⦄ :=
  prepare_after_member_rows_spec (ctx := commonView x g ca) hv hd tables (alloc.vec.Vec.deref x.sales)
    (fun basis rows y => FirstPassRows (g := g) (ca := ca) us base basis rows y) (first_pass_spec hv hs hd tables)
    (fun basis rows y first groups hGroups inRange i group at' current cur =>
      allocation_ready hv hs hd tables basis rows y first groups hGroups inRange i group at' current cur)

abbrev weightsStage (g : Given (Fin x.people.length) ℕ)
    (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates) :=
  Returns.Stage.weights g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried

abbrev preferredStage (g : Given (Fin x.people.length) ℕ)
    (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates) :=
  Returns.Stage.preferred g us ca (paidS x) (usGainS x g us) (caGainS x g ca) (input x).sales (input x).carried

theorem weights_read (hd : (input x).Describes g us ca) {base y : taxes.returns.Year1}
    {basis allocated : alloc.vec.Vec Weights} {rows : alloc.vec.Vec taxes.returns.sales.Sources}
    (first : FirstPassRows (g := g) (ca := ca) us base basis rows y)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing))
    (hGroups : groups.val.map (groupAs x.people.length) = Stages.groups g us (paidS x) (usGainS x g us))
    (inRange : ∀ grp ∈ groups.val, ∀ m ∈ grp.1.val, m.val < x.people.length)
    (after : allocated.val.map baskets = allocatedGroupPrefix rows groups (basis.val.map baskets) groups.length) :
    allocated.val.map baskets = List.ofFn (weightsStage g us ca) := by
  rw [after, basis_read hd first, allocatedGroupPrefix_model first.sourced groups inRange, hGroups]
  have whole : (Stages.groups g us (paidS x) (usGainS x g us)).take groups.length =
      Stages.groups g us (paidS x) (usGainS x g us) := by
    apply List.take_of_length_le
    rw [← hGroups, List.length_map]
  rw [whole]
  simp only [weightsStage, Returns.Stage.weights, finEnum_toList]
  rfl

theorem weights_le (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    {base y : taxes.returns.Year1} (tables : TablesRep x g us ca base)
    {basis : alloc.vec.Vec Weights} {rows : alloc.vec.Vec taxes.returns.sales.Sources}
    (first : FirstPassRows (g := g) (ca := ca) us base basis rows y) (P : Fin x.people.length) (c : US.Category)
    (s : Source) : weightsStage g us ca P c s ≤ memberBound := by
  obtain ⟨each, apart⟩ := groups_facts (g := g) (us := us)
  obtain ⟨le, -⟩ := allocations_le (sourcedS g us ca) (Stages.groups g us (paidS x) (usGainS x g us))
    (openingS g us ca) (fun grp mem => (each grp mem).1) apart (fun grp _ p _ s => opening_covers p s)
  have open' := opening_le hv hs hd tables first.same P c s
  have eq : weightsStage g us ca P c s = (Stages.groups g us (paidS x) (usGainS x g us)).foldl
      (fun b grp => StockSales.allocate (List.finRange x.people.length) grp.1 grp.2 (sourcedS g us ca) b)
      (openingS g us ca) P c s := by
    simp only [weightsStage, Returns.Stage.weights, finEnum_toList]
    rfl
  rw [eq]
  exact (le P c s).trans (open'.trans (by unfold memberBound; omega))

theorem preferred_le (rowsRead : USRows x y (receiptStage g us) (paidStage g us ca) (treatyStage g us ca))
    (hs : (input x).Small) (hd : (input x).Describes g us ca) (P : Fin x.people.length) (c : US.Category)
    (s : Source) : salesPreferred (receiptStage g us) (sourcedS g us ca) P c s ≤ memberBound := by
  have people : x.people.length < 2 ^ 32 := hs.people
  obtain ⟨p, index⟩ : ∃ p : Usize, p.val = P.val := ⟨Usize.ofNat P.val (by scalar_tac), by simp⟩
  have lt : p.val < x.people.length := by rw [index]; exact P.isLt
  obtain ⟨r, -, valid, -, small, read⟩ := ok_of_spec (rowsRead.received p lt)
  have who : (⟨p.val, lt⟩ : Fin x.people.length) = P := Fin.ext index
  rw [who] at read
  have qualified : (receiptStage g us P).qualified s ≤ 2 ^ 50 := by
    rw [← read, us_qualified_fun r valid]
    exact ((valid s).1).trans (us_amounts_le small.income.dividends s)
  obtain ⟨gains, -, longs⟩ := sourced_small hs hd P
  have gainAt : (sourcedS g us ca P).gainAt s ≤ 2 ^ 51 := by
    have := gains
    simp only [StockSales.Sourced.gains] at this
    cases s <;> simp only [sourcedS, StockSales.Sourced.gainAt] <;> omega
  have long := longs s
  simp only [sourcedS] at gainAt
  unfold salesPreferred memberBound
  split
  · simp only [sourcedS]
    omega
  · exact Nat.zero_le _

theorem check_spec {s : taxes.schedule.Schedule} (ok : scheduleOk s) : taxes.schedule.check s = .ok () := by
  suffices h : taxes.schedule.check_loop s 0#usize ⦃ t => t = s.top ⦄ by
    unfold taxes.schedule.check
    revert h; cases taxes.schedule.check_loop s 0#usize <;> simp [massert]
    rintro rfl; simpa using ok.2
  unfold taxes.schedule.check_loop
  apply loop.spec_decr_nat (measure := fun i : Usize => s.bands.length - i.val) (inv := fun _ => True)
  · intro i _
    unfold taxes.schedule.check_loop.body
    dsimp only
    split
    · step as ⟨b, hb⟩
      have := ok.1 b (by rw [hb]; exact List.getElem_mem _)
      simp only [massert, show b.rate ≤ 1000000#u128 by scalar_tac, ite_true, bind_ok]
      step; scalar_tac
    · simp
  · trivial

theorem check_figures_spec {y : taxes.us.Figures} (ok : figuresOk y) : taxes.us.check_figures y = .ok () := by
  have a := ok.1 .joint; have b := ok.1 .separate; have c := ok.1 .other
  simp only [perFiling, id] at a b c
  simp [taxes.us.check_figures, taxes.us.check_filings, check_spec, a, b, c, massert]; exact ok.2

theorem check_rates_spec {r : taxes.canada.Rates} (ok : canadaRatesOk r) : taxes.canada.check_rates r = .ok () := by
  obtain ⟨a, b, c⟩ := ok
  unfold partOk at a b
  simp [taxes.canada.check_rates, taxes.canada.check_part, check_spec, a, b, c, massert]
/-- **The Rust's returns, assembled, are the specification's** (`Returns.of`):
each disposition is sourced, each filing group's baskets allocated in turn,
and the returns filed from them. -/
theorem assemble_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca) :
    taxes.returns.assemble x ⦃ r => returns x.people.length r =
      Returns.of g us ca (input x).paid (input x).usGains (input x).canadaGains (input x).sales (input x).carried ∧
      ReturnsOk x r ⦄ := by
  unfold taxes.returns.assemble
  simp only [check_figures_spec hv.figures, check_rates_spec hv.canada, bind_ok]
  step with year1_spec hv hs hd as ⟨base, tables⟩
  step with prepare_rows_spec hv hs hd tables as ⟨allocated, rows, y, basis, groups, first, hGroups, inRange, after⟩
  have usRows := us_rows hv hs hd tables first
  step with preferred_cells_spec usRows rows (sourcedS g us ca) first.sourced (preferred_le usRows hs hd)
    as ⟨pref, prefLen, prefRead⟩
  have weightsRead := weights_read hd first groups hGroups inRange after
  have rep : WeightsRep x.people.length (allocated, pref, rows)
      (weightsStage g us ca, preferredStage g us ca, sourcedS g us ca) := by
    have allocLen : allocated.length = x.people.length := by
      have := congrArg List.length weightsRead
      simpa using this
    have rowsLen : rows.length = x.people.length := by simpa using congrArg List.length first.sourced
    refine ⟨allocLen, prefLen, rowsLen, fun P => ⟨?_, ?_⟩, fun P => ?_,
      fun P c s => ⟨weights_le hv hs hd tables first P c s, ?_⟩, fun P => ?_⟩
    · have inside : P.val < allocated.val.length := by change P.val < allocated.length; rw [allocLen]; exact P.isLt
      have := congrArg (·[P.val]?) weightsRead
      simpa [List.getElem?_eq_getElem inside, List.getElem?_ofFn, P.isLt] using this
    · have inside : P.val < pref.val.length := by change P.val < pref.length; rw [prefLen]; exact P.isLt
      have := prefRead P
      rw [List.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq] at this
      rw [this]
      rfl
    · have inside : P.val < rows.val.length := by change P.val < rows.length; rw [rowsLen]; exact P.isLt
      have := congrArg (·[P.val]?) first.sourced
      simpa [List.getElem?_eq_getElem inside, List.getElem?_ofFn, P.isLt] using this
    · have := preferred_le usRows hs hd P c s
      exact this
    · obtain ⟨gains, losses, -⟩ := sourced_small hs hd P
      simp only [StockSales.Sourced.gains] at gains
      unfold memberBound
      constructor <;> simp only [sourcedS] <;> omega
  step with assemble_from_prepared_spec (ctx := commonView x g ca) hv hs hd tables (paidRep_ofTables hs tables)
    first.same _ _ _ usRows _ _ rep as ⟨returns, result, ok⟩
  exact ⟨result.trans prepared_spec_eq, ok⟩

/-- **The Rust's year, assessed, is the specification's**
(`Engine.Input.assess`), and reads exactly (`OutputValid`). -/
theorem assess_spec (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca) :
    taxes.returns.assess x ⦃ a =>
      assessed x.people.length a = (input x).assess g us ca ∧ OutputValid x.people.length a ⦄ := by
  unfold taxes.returns.assess
  step with assemble_spec hv hs hd as ⟨r, r_eq, r_ok⟩
  step with settle_spec r r_ok hs.people as ⟨a, a_eq, a_ok⟩
  exact ⟨by rw [a_eq, r_eq, ← hd.canadaRates]; rfl, a_ok⟩

end Merrillfront.Law.RustTaxes

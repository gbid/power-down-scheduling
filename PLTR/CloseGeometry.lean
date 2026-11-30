import PLTR.RealignmentBase

namespace PLTR

private theorem leftValley_last_neighbor {I : Instance} {C : Finset (Slot I)}
    {a : Slot I} (nonempty : (leftValley C a).Nonempty) :
    ∃ p ∈ leftValley C a, p.val + 1 = a.val := by
  obtain ⟨t, ht⟩ := nonempty
  obtain ⟨hta, ⟨v, hv, hvt⟩, noC⟩ := mem_leftValley.mp ht
  have tBefore : t.val < a.val := hta
  let p : Slot I := ⟨a.val - 1, (Nat.sub_le ..).trans_lt a.isLt⟩
  have tp : t ≤ p := show t.val ≤ a.val - 1 by omega
  have pa : p < a := show a.val - 1 < a.val by omega
  exact ⟨p, mem_leftValley.mpr ⟨pa, ⟨v, hv, hvt.trans_le tp⟩,
    fun u hu hpu => noC u hu (tp.trans hpu)⟩, by dsimp [p]; omega⟩

private theorem rightValley_first_neighbor {I : Instance} {C : Finset (Slot I)}
    {z : Slot I} (nonempty : (rightValley C z).Nonempty) :
    ∃ p ∈ rightValley C z, z.val + 1 = p.val := by
  obtain ⟨t, ht⟩ := nonempty
  obtain ⟨hzt, ⟨v, hv, htv⟩, noC⟩ := mem_rightValley.mp ht
  have tAfter : z.val < t.val := hzt
  let p : Slot I := ⟨z.val + 1, (Nat.succ_le_of_lt tAfter).trans_lt t.isLt⟩
  have pt : p ≤ t := Nat.succ_le_of_lt tAfter
  have zp : z < p := show z.val < z.val + 1 by omega
  exact ⟨p, mem_rightValley.mpr ⟨zp, ⟨v, hv, pt.trans_lt htv⟩,
    fun u hu hup => noC u hu (hup.trans pt)⟩, rfl⟩

theorem IsSection.leftValley_subset_region {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)}
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {c : ℕ} (positive : 0 < c) (atMost : c ≤ I.processors)
    {l r a z : Slot I} (sec : IsSection (C c) a z)
    (parent : IsValleyRegion (criticalLevel C) l r c) (inside : a ∈ Finset.Icc l r) :
    leftValley (C c) a ⊆ Finset.Icc l r := by
  by_cases nonempty : (leftValley (C c) a).Nonempty
  · obtain ⟨p, hp, adjacent⟩ := leftValley_last_neighbor nonempty
    obtain ⟨x, y, d, smaller, eq, gap⟩ := sec.leftValley_region critical positive atMost nonempty
    rw [eq] at hp ⊢
    have hpInside : p ∈ Finset.Icc l r := by
      by_contra outside
      exact (not_lt_of_ge ((gap.below p hp).trans smaller.le))
        (parent.outside_neighbor inside outside (Or.inl adjacent))
    exact parent.contains_interval (fun t ht => (gap.below t ht).trans smaller.le)
      ⟨p, Finset.mem_inter.mpr ⟨hp, hpInside⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    exact Finset.empty_subset _

theorem IsSection.rightValley_subset_region {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)}
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {c : ℕ} (positive : 0 < c) (atMost : c ≤ I.processors)
    {l r a z : Slot I} (sec : IsSection (C c) a z)
    (parent : IsValleyRegion (criticalLevel C) l r c) (inside : z ∈ Finset.Icc l r) :
    rightValley (C c) z ⊆ Finset.Icc l r := by
  by_cases nonempty : (rightValley (C c) z).Nonempty
  · obtain ⟨p, hp, adjacent⟩ := rightValley_first_neighbor nonempty
    obtain ⟨x, y, d, smaller, eq, gap⟩ := sec.rightValley_region critical positive atMost nonempty
    rw [eq] at hp ⊢
    have hpInside : p ∈ Finset.Icc l r := by
      by_contra outside
      exact (not_lt_of_ge ((gap.below p hp).trans smaller.le))
        (parent.outside_neighbor inside outside (Or.inr adjacent))
    exact parent.contains_interval (fun t ht => (gap.below t ht).trans smaller.le)
      ⟨p, Finset.mem_inter.mpr ⟨hp, hpInside⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    exact Finset.empty_subset _

/-- A strictly larger interval containing a gap includes an immediate outside
neighbor of the gap. -/
private theorem adjacent_of_interval_ssubset {I : Instance} {l r a z : Slot I}
    (order : l ≤ r) (strict : Finset.Icc l r ⊂ Finset.Icc a z) :
    ∃ u ∈ Finset.Icc a z, u.val + 1 = l.val ∨ r.val + 1 = u.val := by
  obtain ⟨al, _⟩ := Finset.mem_Icc.mp
    (strict.subset (Finset.mem_Icc.mpr ⟨le_rfl, order⟩ : l ∈ Finset.Icc l r))
  obtain ⟨_, rz⟩ := Finset.mem_Icc.mp
    (strict.subset (Finset.mem_Icc.mpr ⟨order, le_rfl⟩ : r ∈ Finset.Icc l r))
  rcases al.lt_or_eq with alt | heq
  · have ltVal : a.val < l.val := alt
    let u : Slot I := ⟨l.val - 1, (Nat.sub_le ..).trans_lt l.isLt⟩
    have au : a ≤ u := show a.val ≤ l.val - 1 by omega
    have ul : u ≤ l := Nat.sub_le ..
    exact ⟨u, Finset.mem_Icc.mpr ⟨au, ul.trans (order.trans rz)⟩,
      Or.inl (by dsimp [u]; omega)⟩
  · subst a
    have rlt : r < z := lt_of_le_of_ne rz (by intro eq; subst z; exact strict.ne rfl)
    have ltVal : r.val < z.val := rlt
    let u : Slot I := ⟨r.val + 1, (Nat.succ_le_of_lt ltVal).trans_lt z.isLt⟩
    have ru : r ≤ u := show r.val ≤ r.val + 1 by omega
    have uz : u ≤ z := Nat.succ_le_of_lt ltVal
    exact ⟨u, Finset.mem_Icc.mpr ⟨order.trans ru, uz⟩, Or.inr rfl⟩

/-- An internal gap has no intermediate valley region between it and its parent.
The proof also applies to gaps reaching a boundary of their parent. -/
theorem IsValleyRegion.parent_subset_of_gap {I : Instance} {load : Slot I → ℕ}
    {l r a z x y : Slot I} {d c : ℕ}
    (parent : IsValleyRegion load a z d) (outer : IsValleyRegion load x y c)
    (ordered : l ≤ r) (inParent : Finset.Icc l r ⊆ Finset.Icc a z)
    (strict : Finset.Icc l r ⊂ Finset.Icc x y)
    (before : ∀ u : Slot I, u.val + 1 = l.val → d ≤ load u)
    (after : ∀ u : Slot I, r.val + 1 = u.val → d ≤ load u) :
    Finset.Icc a z ⊆ Finset.Icc x y := by
  obtain ⟨u, hu, next⟩ := adjacent_of_interval_ssubset ordered strict
  have higher := (next.elim (before u) (after u)).trans (outer.below u hu)
  have leftIn : l ∈ Finset.Icc l r := Finset.mem_Icc.mpr ⟨le_rfl, ordered⟩
  exact outer.contains_interval (fun t ht => (parent.below t ht).trans higher)
    ⟨l, Finset.mem_inter.mpr ⟨inParent leftIn, strict.subset leftIn⟩⟩

theorem leftValley_boundary_mem {I : Instance} {C : Finset (Slot I)}
    {a l r : Slot I} (ha : a ∈ C) (order : l ≤ r)
    (eq : leftValley C a = Finset.Icc l r) (u : Slot I)
    (adjacent : u.val + 1 = l.val ∨ r.val + 1 = u.val) : u ∈ C := by
  have hl : l ∈ leftValley C a := eq ▸ Finset.mem_Icc.mpr ⟨le_rfl, order⟩
  have hr : r ∈ leftValley C a := eq ▸ Finset.mem_Icc.mpr ⟨order, le_rfl⟩
  obtain ⟨hla, ⟨v, hv, hvl⟩, noC⟩ := mem_leftValley.mp hl
  rcases adjacent with prev | next
  · by_contra missing
    have vu : v < u := by
      have hval : v.val < l.val := hvl
      apply lt_of_le_of_ne (show v.val ≤ u.val by omega)
      exact fun he => missing (Fin.ext he ▸ hv)
    have ul : u < l := show u.val < l.val by omega
    have hu : u ∈ leftValley C a := mem_leftValley.mpr ⟨ul.trans hla, ⟨v, hv, vu⟩, by
      intro x hx ux
      have hux : u < x := lt_of_le_of_ne ux (fun he => missing (he.symm ▸ hx))
      have hval : u.val < x.val := hux
      exact noC x hx (show l.val ≤ x.val by omega)⟩
    rw [eq] at hu
    exact (not_le_of_gt ul) (Finset.mem_Icc.mp hu).1
  · by_contra missing
    have hval : r.val < a.val := (mem_leftValley.mp hr).1
    have ru : r < u := show r.val < u.val by omega
    have ua : u < a := by
      apply lt_of_le_of_ne (show u.val ≤ a.val by omega)
      exact fun he => missing (Fin.ext he.symm ▸ ha)
    have lu := order.trans ru.le
    have hu : u ∈ leftValley C a := mem_leftValley.mpr
      ⟨ua, ⟨v, hv, hvl.trans_le lu⟩, fun x hx ux => noC x hx (lu.trans ux)⟩
    rw [eq] at hu
    exact (not_le_of_gt ru) (Finset.mem_Icc.mp hu).2

theorem rightValley_boundary_mem {I : Instance} {C : Finset (Slot I)}
    {z l r : Slot I} (hz : z ∈ C) (order : l ≤ r)
    (eq : rightValley C z = Finset.Icc l r) (u : Slot I)
    (adjacent : u.val + 1 = l.val ∨ r.val + 1 = u.val) : u ∈ C := by
  have hl : l ∈ rightValley C z := eq ▸ Finset.mem_Icc.mpr ⟨le_rfl, order⟩
  have hr : r ∈ rightValley C z := eq ▸ Finset.mem_Icc.mpr ⟨order, le_rfl⟩
  obtain ⟨hzr, ⟨v, hv, hrv⟩, noC⟩ := mem_rightValley.mp hr
  rcases adjacent with prev | next
  · by_contra missing
    have hval : z.val < l.val := (mem_rightValley.mp hl).1
    have ul : u < l := show u.val < l.val by omega
    have zu : z < u := by
      apply lt_of_le_of_ne (show z.val ≤ u.val by omega)
      exact fun he => missing (Fin.ext he ▸ hz)
    have ur := ul.le.trans order
    have hu : u ∈ rightValley C z := mem_rightValley.mpr
      ⟨zu, ⟨v, hv, ur.trans_lt hrv⟩, fun x hx xu => noC x hx (xu.trans ur)⟩
    rw [eq] at hu
    exact (not_le_of_gt ul) (Finset.mem_Icc.mp hu).1
  · by_contra missing
    have uv : u < v := by
      have hval : r.val < v.val := hrv
      apply lt_of_le_of_ne (show u.val ≤ v.val by omega)
      exact fun he => missing (Fin.ext he.symm ▸ hv)
    have ru : r < u := show r.val < u.val by omega
    have hu : u ∈ rightValley C z := mem_rightValley.mpr ⟨hzr.trans ru, ⟨v, hv, uv⟩, by
      intro x hx xu
      have hxu : x < u := lt_of_le_of_ne xu (fun he => missing (he ▸ hx))
      have hval : x.val < u.val := hxu
      exact noC x hx (show x.val ≤ r.val by omega)⟩
    rw [eq] at hu
    exact (not_le_of_gt ru) (Finset.mem_Icc.mp hu).2

/-- Every strict ancestor of either eligible close gap contains the parent region. -/
theorem IsSection.parent_subset_of_adjacent_gap {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)}
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {d c : ℕ} (positive : 0 < d) (atMost : d ≤ I.processors)
    {l r a z x y u v : Slot I} (sec : IsSection (C d) a z)
    (parent : IsValleyRegion (criticalLevel C) l r d)
    (outer : IsValleyRegion (criticalLevel C) x y c)
    (ha : a ∈ Finset.Icc l r) (hz : z ∈ Finset.Icc l r)
    (gapOrder : u ≤ v) (strict : Finset.Icc u v ⊂ Finset.Icc x y)
    (which : leftValley (C d) a = Finset.Icc u v ∨ rightValley (C d) z = Finset.Icc u v) :
    Finset.Icc l r ⊆ Finset.Icc x y := by
  have inParent : Finset.Icc u v ⊆ Finset.Icc l r := by
    rcases which with hl | hr
    · rw [← hl]
      exact sec.leftValley_subset_region critical positive atMost parent ha
    · rw [← hr]
      exact sec.rightValley_subset_region critical positive atMost parent hz
  have neighbor (t : Slot I) (ht : t.val + 1 = u.val ∨ v.val + 1 = t.val) :
      d ≤ criticalLevel C t := by
    apply le_criticalLevel positive atMost
    rcases which with hl | hr
    · exact leftValley_boundary_mem sec.first_mem gapOrder hl t ht
    · exact rightValley_boundary_mem sec.last_mem gapOrder hr t ht
  exact parent.parent_subset_of_gap outer gapOrder inParent strict
    (fun t ht => neighbor t (Or.inl ht)) (fun t ht => neighbor t (Or.inr ht))

/-- A closing row's full run in the triggering parent is also a qualifying
run in each strict ancestor of the gap, provided the row has not been covered there. -/
theorem criticalProcessor_ge_of_parent_run {I : Instance} {w : Occupancy I}
    {V D : Finset (Slot I)} {row : Processor I} {remaining : ℕ} {covered : Processor I → Prop}
    (parentInside : D ⊆ V) (run : hasFullRunIn w D row)
    (unfinished : row.val + 1 ≤ remaining) (notCovered : ¬ covered row) :
    row.val + 1 ≤ criticalProcessor w V remaining covered := by
  obtain ⟨a, z, full, inside⟩ := run
  exact le_criticalProcessor unfinished notCovered ⟨a, z, full, inside.trans parentInside⟩

end PLTR

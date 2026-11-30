import PLTR.Augmentation
import PLTR.Section
import Mathlib.Order.Interval.Finset.Fin

namespace PLTR

/-- A maximal interval of slots at or below a level, attaining that level. -/
structure IsValleyRegion {I : Instance} (load : Slot I → ℕ) (l r : Slot I) (c : ℕ) : Prop where
  ordered : l ≤ r
  below : ∀ t ∈ Finset.Icc l r, load t ≤ c
  attained : ∃ t ∈ Finset.Icc l r, load t = c
  before : ∀ u : Slot I, u.val + 1 = l.val → c < load u
  after : ∀ u : Slot I, r.val + 1 = u.val → c < load u

/-- Any intersecting interval at or below the same level lies in the valley. -/
theorem IsValleyRegion.contains_interval {I : Instance} {load : Slot I → ℕ}
    {l r a z : Slot I} {c : ℕ} (h : IsValleyRegion load l r c)
    (below : ∀ t ∈ Finset.Icc a z, load t ≤ c)
    (overlap : (Finset.Icc a z ∩ Finset.Icc l r).Nonempty) :
    Finset.Icc a z ⊆ Finset.Icc l r := by
  obtain ⟨t, ht⟩ := overlap
  obtain ⟨hat, htz⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp ht).1
  obtain ⟨hlt, htr⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp ht).2
  have left : l ≤ a := by
    by_contra! alt
    have hval : a.val < l.val := alt
    let p : Slot I := ⟨l.val - 1, (Nat.sub_le ..).trans_lt l.isLt⟩
    have prev : p.val + 1 = l.val := by dsimp [p]; omega
    have ap : a ≤ p := show a.val ≤ l.val - 1 by omega
    have pl : p ≤ l := Nat.sub_le ..
    exact (not_lt_of_ge (below p (Finset.mem_Icc.mpr ⟨ap, pl.trans (hlt.trans htz)⟩)))
      (h.before p prev)
  have right : z ≤ r := by
    by_contra! rlt
    have hval : r.val < z.val := rlt
    let p : Slot I := ⟨r.val + 1, (Nat.succ_le_of_lt hval).trans_lt z.isLt⟩
    have rp : r ≤ p := show r.val ≤ r.val + 1 by omega
    have pz : p ≤ z := Nat.succ_le_of_lt hval
    exact (not_lt_of_ge (below p (Finset.mem_Icc.mpr ⟨(hat.trans htr).trans rp, pz⟩)))
      (h.after p rfl)
  intro u hu
  obtain ⟨au, uz⟩ := Finset.mem_Icc.mp hu
  exact Finset.mem_Icc.mpr ⟨left.trans au, uz.trans right⟩

theorem IsValleyRegion.disjoint_or_nested {I : Instance} {load : Slot I → ℕ}
    {l r a z : Slot I} {c d : ℕ}
    (h : IsValleyRegion load l r c) (h' : IsValleyRegion load a z d) :
    Disjoint (Finset.Icc l r) (Finset.Icc a z) ∨
      Finset.Icc l r ⊆ Finset.Icc a z ∨ Finset.Icc a z ⊆ Finset.Icc l r := by
  by_cases dj : Disjoint (Finset.Icc l r) (Finset.Icc a z)
  · exact Or.inl dj
  · have overlap := Finset.not_disjoint_iff_nonempty_inter.mp dj
    rcases le_total c d with order | order
    · exact Or.inr (Or.inl (h'.contains_interval (fun t ht => (h.below t ht).trans order) overlap))
    · exact Or.inr (Or.inr (h.contains_interval (fun t ht => (h'.below t ht).trans order)
        (by simpa only [Finset.inter_comm] using overlap)))

theorem IsValleyRegion.no_abut {I : Instance} {load : Slot I → ℕ}
    {l r a z : Slot I} {c d : ℕ}
    (h : IsValleyRegion load l r c) (h' : IsValleyRegion load a z d) :
    r.val + 1 ≠ a.val := by
  intro abut
  have cd := (h.after a abut).trans_le (h'.below a (Finset.mem_Icc.mpr ⟨le_rfl, h'.ordered⟩))
  have dc := (h'.before r abut).trans_le (h.below r (Finset.mem_Icc.mpr ⟨h.ordered, le_rfl⟩))
  exact (lt_irrefl c) (cd.trans dc)

theorem IsValleyRegion.outside_neighbor {I : Instance} {load : Slot I → ℕ}
    {l r t u : Slot I} {c : ℕ} (h : IsValleyRegion load l r c)
    (inside : t ∈ Finset.Icc l r) (outside : u ∉ Finset.Icc l r)
    (adjacent : u.val + 1 = t.val ∨ t.val + 1 = u.val) : c < load u := by
  obtain ⟨left, right⟩ := Finset.mem_Icc.mp inside
  have ltOrGt : u < l ∨ r < u := by
    by_cases hl : l ≤ u
    · exact Or.inr (lt_of_not_ge fun hr => outside (Finset.mem_Icc.mpr ⟨hl, hr⟩))
    · exact Or.inl (lt_of_not_ge hl)
  have leftVal : l.val ≤ t.val := left
  have rightVal : t.val ≤ r.val := right
  rcases ltOrGt with hl | hr
  · have hlVal : u.val < l.val := hl
    exact h.before u (by omega)
  · have hrVal : r.val < u.val := hr
    exact h.after u (by omega)

theorem mem_critical_iff_le_level {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)}
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {k : ℕ} (positive : 0 < k) (atMost : k ≤ I.processors) (t : Slot I) :
    t ∈ C k ↔ k ≤ criticalLevel C t := by
  constructor
  · exact le_criticalLevel positive atMost
  · intro leLevel
    obtain ⟨topBound, memTop⟩ := criticalLevel_spec (positive.trans_le leLevel)
    rcases leLevel.lt_or_eq with lt | eq
    · exact (critical k positive atMost).1.1 _ lt topBound memTop
    · rwa [eq]

private theorem leftValley_interval {I : Instance} {C : Finset (Slot I)} {a : Slot I}
    (ha : a ∈ C) (hg : (leftValley C a).Nonempty) :
    ∃ l r : Slot I, l ≤ r ∧ leftValley C a = Finset.Icc l r ∧
      (∀ u : Slot I, u.val + 1 = l.val → u ∈ C) ∧
      (∀ u : Slot I, r.val + 1 = u.val → u ∈ C) := by
  classical
  let G := leftValley C a
  let l := G.min' hg
  let r := G.max' hg
  have hl : l ∈ G := G.min'_mem hg
  have hr : r ∈ G := G.max'_mem hg
  obtain ⟨hla, ⟨v, hv, hvl⟩, noC⟩ := mem_leftValley.mp hl
  have hra := (mem_leftValley.mp hr).1
  refine ⟨l, r, G.le_max' l hl, ?_, ?_, ?_⟩
  · ext t
    constructor
    · intro ht
      exact Finset.mem_Icc.mpr ⟨G.min'_le _ ht, G.le_max' _ ht⟩
    · intro ht
      obtain ⟨hlt, htr⟩ := Finset.mem_Icc.mp ht
      exact mem_leftValley.mpr ⟨htr.trans_lt hra, ⟨v, hv, hvl.trans_le hlt⟩,
        fun u hu htu => noC u hu (hlt.trans htu)⟩
  · intro u adjacent
    by_contra missing
    have hul : u < l := show u.val < l.val by omega
    have hvu : v < u := by
      have hvlt : v.val < l.val := hvl
      apply lt_of_le_of_ne (show v.val ≤ u.val by omega)
      exact fun eq => missing (Fin.ext eq ▸ hv)
    have hu : u ∈ G := mem_leftValley.mpr ⟨hul.trans hla, ⟨v, hv, hvu⟩, by
      intro x hx hux
      have ult : u < x := lt_of_le_of_ne hux (fun eq => missing (eq.symm ▸ hx))
      have hval : u.val < x.val := ult
      exact noC x hx (show l.val ≤ x.val by omega)⟩
    exact (not_lt_of_ge (G.min'_le u hu)) hul
  · intro u adjacent
    by_contra missing
    have hru : r < u := show r.val < u.val by omega
    have hval : r.val < a.val := hra
    have hua : u < a := by
      apply lt_of_le_of_ne (show u.val ≤ a.val by omega)
      exact fun eq => missing (Fin.ext eq.symm ▸ ha)
    have hu : u ∈ G := mem_leftValley.mpr ⟨hua, ⟨v, hv, hvl.trans_le
      ((G.le_max' l hl).trans hru.le)⟩, fun x hx hux =>
        noC x hx ((G.le_max' l hl).trans (hru.le.trans hux))⟩
    exact (not_lt_of_ge (G.le_max' u hu)) hru

private theorem rightValley_interval {I : Instance} {C : Finset (Slot I)} {z : Slot I}
    (hz : z ∈ C) (hg : (rightValley C z).Nonempty) :
    ∃ l r : Slot I, l ≤ r ∧ rightValley C z = Finset.Icc l r ∧
      (∀ u : Slot I, u.val + 1 = l.val → u ∈ C) ∧
      (∀ u : Slot I, r.val + 1 = u.val → u ∈ C) := by
  classical
  let G := rightValley C z
  let l := G.min' hg
  let r := G.max' hg
  have hl : l ∈ G := G.min'_mem hg
  have hr : r ∈ G := G.max'_mem hg
  obtain ⟨hzr, ⟨v, hv, hrv⟩, noC⟩ := mem_rightValley.mp hr
  have hzl := (mem_rightValley.mp hl).1
  refine ⟨l, r, G.le_max' l hl, ?_, ?_, ?_⟩
  · ext t
    constructor
    · intro ht
      exact Finset.mem_Icc.mpr ⟨G.min'_le _ ht, G.le_max' _ ht⟩
    · intro ht
      obtain ⟨hlt, htr⟩ := Finset.mem_Icc.mp ht
      exact mem_rightValley.mpr ⟨hzl.trans_le hlt, ⟨v, hv, htr.trans_lt hrv⟩,
        fun u hu hut => noC u hu (hut.trans htr)⟩
  · intro u adjacent
    by_contra missing
    have hul : u < l := show u.val < l.val by omega
    have hval : z.val < l.val := hzl
    have hzu : z < u := by
      apply lt_of_le_of_ne (show z.val ≤ u.val by omega)
      exact fun eq => missing (Fin.ext eq ▸ hz)
    have hu : u ∈ G := mem_rightValley.mpr ⟨hzu, ⟨v, hv,
      (hul.trans_le (G.le_max' l hl)).trans hrv⟩, fun x hx hxu =>
        noC x hx ((hxu.trans hul.le).trans (G.le_max' l hl))⟩
    exact (not_lt_of_ge (G.min'_le u hu)) hul
  · intro u adjacent
    by_contra missing
    have hru : r < u := show r.val < u.val by omega
    have huv : u < v := by
      have hvlt : r.val < v.val := hrv
      apply lt_of_le_of_ne (show u.val ≤ v.val by omega)
      exact fun eq => missing (Fin.ext eq.symm ▸ hv)
    have hu : u ∈ G := mem_rightValley.mpr ⟨hzr.trans hru, ⟨v, hv, huv⟩, by
      intro x hx hxu
      have xlt : x < u := lt_of_le_of_ne hxu (fun eq => missing (eq ▸ hx))
      have hval : x.val < u.val := xlt
      exact noC x hx (show x.val ≤ r.val by omega)⟩
    exact (not_lt_of_ge (G.le_max' u hu)) hru

private theorem region_of_gap {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)}
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {k : ℕ} (positive : 0 < k) (atMost : k ≤ I.processors)
    {l r : Slot I} (order : l ≤ r) (outside : ∀ t ∈ Finset.Icc l r, t ∉ C k)
    (before : ∀ u : Slot I, u.val + 1 = l.val → u ∈ C k)
    (after : ∀ u : Slot I, r.val + 1 = u.val → u ∈ C k) :
    ∃ c < k, IsValleyRegion (criticalLevel C) l r c := by
  let V := Finset.Icc l r
  let c := V.sup (criticalLevel C)
  have ltLevel (t : Slot I) (ht : t ∈ V) : criticalLevel C t < k :=
    lt_of_not_ge fun leLevel => outside t ht
      ((mem_critical_iff_le_level critical positive atMost t).mpr leLevel)
  have supremum_lt : c < k := by
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < k from positive)).mpr
    exact ltLevel
  have nonempty : V.Nonempty := ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, order⟩⟩
  obtain ⟨v, hv, eqC⟩ := V.sup_mem_of_nonempty (f := criticalLevel C) nonempty
  exact ⟨c, supremum_lt, order, fun _ ht => Finset.le_sup ht,
    ⟨v, Finset.mem_coe.mp hv, eqC⟩,
    fun u prev => supremum_lt.trans_le (le_criticalLevel positive atMost (before u prev)),
    fun u next => supremum_lt.trans_le (le_criticalLevel positive atMost (after u next))⟩

theorem IsSection.leftValley_region {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)}
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {k : ℕ} (positive : 0 < k) (atMost : k ≤ I.processors)
    {a z : Slot I} (hSection : IsSection (C k) a z) (nonempty : (leftValley (C k) a).Nonempty) :
    ∃ (l r : Slot I) (c : ℕ), c < k ∧ leftValley (C k) a = Finset.Icc l r ∧
      IsValleyRegion (criticalLevel C) l r c := by
  obtain ⟨l, r, order, interval, before, after⟩ := leftValley_interval hSection.first_mem nonempty
  have outside (t) (ht : t ∈ Finset.Icc l r) : t ∉ C k := by
    rw [← interval] at ht
    obtain ⟨hta, _, noC⟩ := mem_leftValley.mp ht
    exact fun htC => (not_le_of_gt hta) (noC t htC le_rfl)
  obtain ⟨c, less, region⟩ := region_of_gap critical positive atMost order outside before after
  exact ⟨l, r, c, less, interval, region⟩

theorem IsSection.rightValley_region {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)}
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {k : ℕ} (positive : 0 < k) (atMost : k ≤ I.processors)
    {a z : Slot I} (hSection : IsSection (C k) a z) (nonempty : (rightValley (C k) z).Nonempty) :
    ∃ (l r : Slot I) (c : ℕ), c < k ∧ rightValley (C k) z = Finset.Icc l r ∧
      IsValleyRegion (criticalLevel C) l r c := by
  obtain ⟨l, r, order, interval, before, after⟩ := rightValley_interval hSection.last_mem nonempty
  have outside (t) (ht : t ∈ Finset.Icc l r) : t ∉ C k := by
    rw [← interval] at ht
    obtain ⟨hzt, _, noC⟩ := mem_rightValley.mp ht
    exact fun htC => (not_le_of_gt hzt) (noC t htC le_rfl)
  obtain ⟨c, less, region⟩ := region_of_gap critical positive atMost order outside before after
  exact ⟨l, r, c, less, interval, region⟩

end PLTR

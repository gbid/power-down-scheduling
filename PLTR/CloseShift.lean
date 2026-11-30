import PLTR.Close

namespace PLTR

/-- The processors up to and including `k` are occupied in prefix order
in the given slot. -/
def StairThrough {I : Instance} (a : Finset (Processor I)) (k : Processor I) : Prop :=
  ∀ p q : Processor I, p ≤ q → q ≤ k → q ∈ a → p ∈ a

/-- Closing on a row shifts the occupancy of each row below it down by
one position within the valley, provided the old occupancy was a prefix
through the target row. -/
theorem mem_closeAt_iff_mem_successor {I : Instance} {a : Finset (Processor I)}
    {k p q : Processor I} (hq : p.val + 1 = q.val) (hqk : q ≤ k)
    (hstair : StairThrough a k) :
    p ∈ closeAt a k ↔ q ∈ a := by
  have hpq : p < q := by
    change p.val < q.val
    omega
  have hpk := hpq.trans_le hqk
  by_cases hk : k ∈ a
  · rw [closeAt_of_mem hk]
    exact iff_of_true (hstair p k hpk.le le_rfl hk) (hstair q k hqk le_rfl hk)
  · by_cases h : (occupiedBelow a k).Nonempty
    · let m := (occupiedBelow a k).max' h
      have hm := Finset.mem_filter.mp (Finset.max'_mem (occupiedBelow a k) h)
      have hmk : m < k := hm.2
      rw [closeAt, ite_eq_right hk, dite_eq_left h]
      simp only [Finset.mem_insert, ne_of_lt hpk, false_or, Finset.mem_erase]
      change (p ≠ m ∧ p ∈ a) ↔ q ∈ a
      constructor
      · rintro ⟨hpne, hp⟩
        have hpm : p ≤ m :=
          Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hp, hpk⟩)
        have hlt := lt_of_le_of_ne hpm hpne
        have hqm : q ≤ m := by
          change p.val < m.val at hlt
          change q.val ≤ m.val
          omega
        exact hstair q m hqm hmk.le hm.1
      · intro hqa
        have hqne : q ≠ k := by
          intro he
          exact hk (by simpa only [he] using hqa)
        have hqb : q ∈ occupiedBelow a k :=
          Finset.mem_filter.mpr ⟨hqa, lt_of_le_of_ne hqk hqne⟩
        have hqm : q ≤ m := Finset.le_max' (occupiedBelow a k) q hqb
        exact ⟨ne_of_lt (hpq.trans_le hqm), hstair p q hpq.le hqk hqa⟩
    · have hnot (r : Processor I) (hr : r < k) : r ∉ a :=
        fun hmem => h ⟨r, (Finset.mem_filter (s := a) (p := fun p => p < k)).mpr
          ⟨hmem, hr⟩⟩
      have hnotq : q ∉ a := by
        rcases lt_or_eq_of_le hqk with hlt | rfl
        · exact hnot q hlt
        · exact hk
      simp [closeAt, hk, h, ne_of_lt hpk, hnot p hpk, hnotq]

theorem mem_closeValley_iff_mem_successor {I : Instance} {w : Occupancy I}
    {k p q : Processor I} {W : Finset (Slot I)} {t : Slot I}
    (ht : t ∈ W) (hq : p.val + 1 = q.val) (hqk : q ≤ k)
    (hstair : StairThrough (w t) k) :
    p ∈ closeValley w k W t ↔ q ∈ w t := by
  simpa [closeValley, ht] using mem_closeAt_iff_mem_successor hq hqk hstair

/-- A preexisting occupied successor keeps the lower row occupied after
closing, including at a boundary slot outside the valley. -/
theorem mem_closeValley_of_mem_successor {I : Instance} {w : Occupancy I}
    {k p q : Processor I} {W : Finset (Slot I)} {t : Slot I}
    (hq : p.val + 1 = q.val) (hqk : q ≤ k)
    (hstair : StairThrough (w t) k) (hmem : q ∈ w t) :
    p ∈ closeValley w k W t := by
  by_cases ht : t ∈ W
  · exact (mem_closeValley_iff_mem_successor ht hq hqk hstair).mpr hmem
  · rw [closeValley_of_notMem w k ht]
    apply hstair p q _ hqk hmem
    change p.val ≤ q.val
    omega

/-- A nonempty maximal contiguous busy run on one row. Adjacent slots
outside the time horizon require no condition. -/
structure FullRun {I : Instance} (w : Occupancy I) (row : Processor I)
    (a z : Slot I) : Prop where
  ordered : a ≤ z
  busy : ∀ t : Slot I, a ≤ t → t ≤ z → row ∈ w t
  left_idle : ∀ t : Slot I, t.val + 1 = a.val → row ∉ w t
  right_idle : ∀ t : Slot I, z.val + 1 = t.val → row ∉ w t

/-- A maximal run on a row below the closing row lifts to a maximal run
on its successor before closing. The valley covers the entire run, while
prefix order is needed on the run and at its two immediate neighbors. -/
theorem FullRun.before_covering_close {I : Instance} {w : Occupancy I}
    {k p q : Processor I} {V W : Finset (Slot I)} {a z : Slot I}
    (hrun : FullRun (closeValley w k W) p a z) (hq : p.val + 1 = q.val)
    (hqk : q ≤ k) (hVW : V ⊆ W) (hinside : ∀ t : Slot I, a ≤ t → t ≤ z → t ∈ V)
    (hprefix : ∀ t : Slot I,
      t ∈ V ∨ t.val + 1 = a.val ∨ z.val + 1 = t.val → StairThrough (w t) k) :
    FullRun w q a z := by
  refine ⟨hrun.ordered, ?_, ?_, ?_⟩
  · intro t ha hz
    exact (mem_closeValley_iff_mem_successor (hVW (hinside t ha hz)) hq hqk
      (hprefix t (Or.inl (hinside t ha hz)))).mp (hrun.busy t ha hz)
  · intro t ht hp
    exact hrun.left_idle t ht
      (mem_closeValley_of_mem_successor hq hqk (hprefix t (Or.inr (Or.inl ht))) hp)
  · intro t ht hp
    exact hrun.right_idle t ht
      (mem_closeValley_of_mem_successor hq hqk (hprefix t (Or.inr (Or.inr ht))) hp)

end PLTR

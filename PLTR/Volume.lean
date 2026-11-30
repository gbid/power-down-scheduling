import PLTR.ScheduleToFlow

open scoped BigOperators

namespace PLTR

/-- The slots in which a job may execute. -/
def window (I : Instance) (j : Job I) : Finset (Slot I) :=
  Finset.univ.filter fun t => I.release j ≤ t ∧ t ≤ I.deadline j

@[simp] theorem mem_window {I : Instance} {j : Job I} {t : Slot I} :
    t ∈ window I j ↔ I.eligible j t := by
  simp [window, Instance.eligible]

/-- The minimum volume of a job that must execute in a set of slots. -/
def forced (I : Instance) (j : Job I) (Q : Finset (Slot I)) : ℕ :=
  I.volume j - (window I j \ Q).card

/-- The maximum volume of a job that can execute in a set of slots. -/
def possible (I : Instance) (j : Job I) (Q : Finset (Slot I)) : ℕ :=
  min (I.volume j) (window I j ∩ Q).card

/-- The scheduled volume of a job in a set of slots. -/
def volumeIn (I : Instance) (s : Schedule I) (j : Job I) (Q : Finset (Slot I)) : ℕ :=
  ∑ t ∈ Q, assigned I s j t

private theorem volumeIn_inter_window {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) (j : Job I) (Q : Finset (Slot I)) :
    (∑ t ∈ window I j ∩ Q, assigned I s j t) = volumeIn I s j Q := by
  apply Finset.sum_subset Finset.inter_subset_right
  intro t inQ outside
  apply Finset.card_filter_eq_zero_iff.mpr
  intro k _ assignment
  exact outside (Finset.mem_inter.mpr ⟨mem_window.mpr (h.inWindow t k j assignment), inQ⟩)

private theorem volumeIn_le_card {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) (j : Job I) (Q : Finset (Slot I)) :
    volumeIn I s j Q ≤ (window I j ∩ Q).card := by
  rw [← volumeIn_inter_window h j Q, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun t _ => h.noParallelJob j t

theorem Feasible.forced_le_volumeIn {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) (j : Job I) (Q : Finset (Slot I)) :
    forced I j Q ≤ volumeIn I s j Q := by
  classical
  have split : volumeIn I s j Q + volumeIn I s j Qᶜ = I.volume j :=
    (Finset.sum_add_sum_compl Q (assigned I s j)).trans (h.meetsVolume j)
  have inter_compl : window I j ∩ Qᶜ = window I j \ Q := by
    ext t
    simp
  have outside := volumeIn_le_card h j Qᶜ
  rw [inter_compl] at outside
  apply Nat.sub_le_of_le_add
  rw [← split]
  exact Nat.add_le_add_left outside _

theorem Feasible.volumeIn_le_possible {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) (j : Job I) (Q : Finset (Slot I)) :
    volumeIn I s j Q ≤ possible I j Q := by
  apply le_min _ (volumeIn_le_card h j Q)
  rw [← h.meetsVolume j]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ Q)

theorem sum_volumeIn_eq_sum_busy (I : Instance) (s : Schedule I) (Q : Finset (Slot I)) :
    (∑ j, volumeIn I s j Q) = ∑ t ∈ Q, busy I s t := by
  unfold volumeIn
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => sum_assigned_eq_busy I s t

/-- The two volume inequalities are necessary for a feasible schedule. -/
theorem Feasible.cut_conditions {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) (Q : Finset (Slot I)) :
    (∑ j, forced I j Q) ≤ (∑ t ∈ Q, b.upper t) ∧
      (∑ t ∈ Q, b.lower t) ≤ ∑ j, possible I j Q := by
  constructor
  · calc
      (∑ j, forced I j Q) ≤ ∑ j, volumeIn I s j Q :=
        Finset.sum_le_sum fun j _ => h.forced_le_volumeIn j Q
      _ = ∑ t ∈ Q, busy I s t := sum_volumeIn_eq_sum_busy I s Q
      _ ≤ ∑ t ∈ Q, b.upper t := Finset.sum_le_sum fun t _ => (h.withinBounds t).2
  · calc
      (∑ t ∈ Q, b.lower t) ≤ ∑ t ∈ Q, busy I s t :=
        Finset.sum_le_sum fun t _ => (h.withinBounds t).1
      _ = ∑ j, volumeIn I s j Q := (sum_volumeIn_eq_sum_busy I s Q).symm
      _ ≤ ∑ j, possible I j Q := Finset.sum_le_sum fun j _ => h.volumeIn_le_possible j Q

end PLTR

import PLTR.Flow
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators

namespace PLTR

theorem sum_assigned_eq_busy (I : Instance) (s : Schedule I) (t : Slot I) :
    (∑ j, assigned I s j t) = busy I s t := by
  classical
  simp only [assigned, busy, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  cases s t k <;> simp

theorem Feasible.exists_fullFlow {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) :
    (∑ t, b.lower t) ≤ I.totalVolume ∧ ∃ f : Flow I b, f.value = I.totalVolume := by
  classical
  have totalBusy : (∑ t, busy I s t) = I.totalVolume := by
    simp only [← sum_assigned_eq_busy I s, Instance.totalVolume]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => h.meetsVolume j
  have lowerTotal : (∑ t, b.lower t) ≤ I.totalVolume := by
    rw [← totalBusy]
    exact Finset.sum_le_sum fun t _ => (h.withinBounds t).1
  have splitBusy (t : Slot I) :
      b.lower t + (busy I s t - b.lower t) = busy I s t :=
    Nat.add_sub_of_le (h.withinBounds t).1
  have totalSplit :
      (∑ t, b.lower t) + (∑ t, (busy I s t - b.lower t)) = I.totalVolume := by
    rw [← Finset.sum_add_distrib, ← totalBusy]
    exact Finset.sum_congr rfl fun t _ => splitBusy t
  refine ⟨lowerTotal, ?_⟩
  let f : Flow I b :=
    { sourceJob := I.volume
      jobSlot := assigned I s
      slotSink := b.lower
      slotAux := fun t => busy I s t - b.lower t
      auxSink := ∑ t, (busy I s t - b.lower t)
      sourceCap := fun _ => le_rfl
      unitCap := h.noParallelJob
      windowCap := by
        intro j t outside
        apply Finset.card_filter_eq_zero_iff.mpr
        intro k _ assignedJob
        exact outside (h.inWindow t k j assignedJob)
      directCap := fun _ => le_rfl
      extraCap := fun t => Nat.sub_le_sub_right (h.withinBounds t).2 _
      auxCap := by rw [← totalSplit, Nat.add_sub_cancel_left]
      jobBalance := fun j => (h.meetsVolume j).symm
      slotBalance := fun t => (sum_assigned_eq_busy I s t).trans (splitBusy t).symm
      auxBalance := rfl }
  exact ⟨f, rfl⟩

end PLTR

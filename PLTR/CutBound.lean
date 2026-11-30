import PLTR.Volume

open scoped BigOperators

namespace PLTR

/-- The capacity leaving a cut with job set `J`, slot set `Q`, and given auxiliary membership. -/
def cutCost (I : Instance) (b : Bounds I) (J : Finset (Job I)) (Q : Finset (Slot I))
    (auxInside : Bool) : ℕ :=
  (∑ j, if j ∈ J then (window I j \ Q).card else I.volume j) +
    (∑ t ∈ Q, b.lower t) +
    (if auxInside then I.totalVolume - ∑ t, b.lower t
      else ∑ t ∈ Q, (b.upper t - b.lower t))

theorem cutCost_false_bound (I : Instance) (b : Bounds I) (J : Finset (Job I))
    (Q : Finset (Slot I)) :
    I.totalVolume + (∑ t ∈ Q, b.upper t) ≤ cutCost I b J Q false + ∑ j, forced I j Q := by
  have jobBound :
      I.totalVolume ≤
        (∑ j, if j ∈ J then (window I j \ Q).card else I.volume j) + ∑ j, forced I j Q := by
    rw [Instance.totalVolume, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases inside : j ∈ J
    · simp only [ite_eq_left inside, forced]
      omega
    · simp [inside]
  have slotSplit :
      (∑ t ∈ Q, b.lower t) + (∑ t ∈ Q, (b.upper t - b.lower t)) =
        ∑ t ∈ Q, b.upper t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => Nat.add_sub_of_le (b.ordered t)
  simp only [cutCost, Bool.false_eq_true, ite_false]
  omega

theorem cutCost_true_bound (I : Instance) (b : Bounds I) (J : Finset (Job I))
    (Q : Finset (Slot I)) (guard : (∑ t, b.lower t) ≤ I.totalVolume) :
    I.totalVolume + (∑ j, possible I j Qᶜ) ≤
      cutCost I b J Q true + ∑ t ∈ Qᶜ, b.lower t := by
  have inter_compl (j : Job I) : window I j ∩ Qᶜ = window I j \ Q := by
    ext t
    simp
  have jobBound :
      (∑ j, possible I j Qᶜ) ≤ ∑ j, if j ∈ J then (window I j \ Q).card else I.volume j := by
    apply Finset.sum_le_sum
    intro j _
    rw [possible, inter_compl]
    by_cases inside : j ∈ J
    · rw [ite_eq_left inside]
      exact min_le_right _ _
    · rw [ite_eq_right inside]
      exact min_le_left _ _
  have slotSplit : (∑ t ∈ Q, b.lower t) + (∑ t ∈ Qᶜ, b.lower t) = ∑ t, b.lower t :=
    Finset.sum_add_sum_compl Q b.lower
  simp only [cutCost, ite_true]
  omega

theorem cutCost_ge_totalVolume (I : Instance) (b : Bounds I) (J : Finset (Job I))
    (Q : Finset (Slot I)) (auxInside : Bool) (guard : (∑ t, b.lower t) ≤ I.totalVolume)
    (conditions : ∀ S : Finset (Slot I),
      (∑ j, forced I j S) ≤ (∑ t ∈ S, b.upper t) ∧
        (∑ t ∈ S, b.lower t) ≤ ∑ j, possible I j S) :
    I.totalVolume ≤ cutCost I b J Q auxInside := by
  cases auxInside
  · have bound := cutCost_false_bound I b J Q
    have condition := (conditions Q).1
    omega
  · have bound := cutCost_true_bound I b J Q guard
    have condition := (conditions Qᶜ).2
    omega

end PLTR

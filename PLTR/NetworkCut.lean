import PLTR.Network
import PLTR.CutBound
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace PLTR.FigureOne

variable {I : Instance} {b : Bounds I}

def jobsIn (X : Finset (Vertex I)) : Finset (Job I) := Finset.univ.filter (fun j => job j ∈ X)
def slotsIn (X : Finset (Vertex I)) : Finset (Slot I) := Finset.univ.filter (fun t => slot t ∈ X)

private theorem job_edges (X : Finset (Vertex I)) (j : Job I) :
    (∑ t : Slot I, if job j ∈ X ∧ slot t ∉ X then
      (if I.release j ≤ t ∧ t ≤ I.deadline j then (1 : ℤ) else 0) else 0) =
      if job j ∈ X then ((window I j \ slotsIn X).card : ℤ) else 0 := by
  classical
  by_cases hj : job j ∈ X
  · rw [ite_eq_left hj]
    have sets : window I j \ slotsIn X =
        Finset.univ.filter (fun t : Slot I => slot t ∉ X ∧ (I.release j ≤ t ∧ t ≤ I.deadline j)) := by
      ext t
      simp [window, slotsIn, and_comm]
    rw [sets, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun t _ => by
      by_cases hm : slot t ∈ X <;> simp [hj, hm]
  · simp [hj]

theorem cut_eq_sum {X : Finset (Vertex I)}
    (hX : PlanarFlow.Network.IsCut {src} {sink} X) :
    (network I b).cutCap X =
      (∑ j, if job j ∈ X then ((window I j \ slotsIn X).card : ℤ) else I.volume j) +
      (∑ t ∈ slotsIn X, (b.lower t : ℤ)) +
      (if aux ∈ X then ((I.totalVolume - ∑ t, b.lower t : ℕ) : ℤ)
        else ∑ t ∈ slotsIn X, ((b.upper t - b.lower t : ℕ) : ℤ)) := by
  classical
  have hs : src ∈ X := hX.1 (Finset.mem_singleton_self _)
  have ht : sink ∉ X := fun hm => Finset.disjoint_left.mp hX.2 hm (Finset.mem_singleton_self _)
  rw [PlanarFlow.Network.cutCap, Finset.sum_filter]
  simp only [Arc,
    Fintype.sum_sum_type, Fintype.sum_prod_type, network, Sum.elim_inl, Sum.elim_inr,
    hs, ht, not_false_eq_true, true_and, and_true]
  have jobpart :
      (∑ j : Job I, if job j ∉ X then (I.volume j : ℤ) else 0) +
      (∑ j : Job I, ∑ t : Slot I, if job j ∈ X ∧ slot t ∉ X then
        (if I.release j ≤ t ∧ t ≤ I.deadline j then (1 : ℤ) else 0) else 0) =
      ∑ j, if job j ∈ X then ((window I j \ slotsIn X).card : ℤ) else I.volume j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [job_edges]
    by_cases hj : job j ∈ X <;> simp [hj]
  rw [← jobpart]
  by_cases ha : aux (I := I) ∈ X <;>
    simp [ha, slotsIn, Finset.sum_filter, add_assoc] <;> rfl

/-- Capacity of an arbitrary source-sink cut, expressed using its two sets of jobs and slots. -/
theorem cut_capacity {X : Finset (Vertex I)}
    (hX : PlanarFlow.Network.IsCut {src} {sink} X) :
    (network I b).cutCap X = (cutCost I b (jobsIn X) (slotsIn X) (decide (aux ∈ X)) : ℤ) := by
  rw [cut_eq_sum hX]
  by_cases ha : aux (I := I) ∈ X <;> simp [ha, cutCost, jobsIn, Nat.cast_ite]

/-- Every edge has nonnegative capacity, as required by integral max-flow/min-cut. -/
theorem cap_nonneg (e : Arc I) : 0 ≤ (network I b).cap e := by
  rcases e with j | ⟨j,t⟩ | t | t | u <;> simp [network, apply_ite]

end PLTR.FigureOne

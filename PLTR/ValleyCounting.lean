import PLTR.Volume
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators

namespace PLTR

/-- If the exceptional jobs are fewer than the density deficit, every slot is
at the lower floor and every exceptional job executes throughout the set. -/
theorem Feasible.valley_counting {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) (A : Finset (Slot I)) (X : Finset (Job I))
    {k δ : ℕ} (hk : 0 < k)
    (floor : ∀ t ∈ A, k - 1 ≤ busy I s t)
    (density : (∑ j, forced I j A) + δ * A.card ≤ k * A.card)
    (nonexceptional : ∀ j ∉ X, volumeIn I s j A ≤ forced I j A) :
    δ ≤ X.card ∨ ((∀ t ∈ A, busy I s t = k - 1) ∧
      ∀ j ∈ X, volumeIn I s j A = A.card) := by
  by_cases many : δ ≤ X.card
  · exact Or.inl many
  right
  let cap (j : Job I) := if j ∈ X then A.card else forced I j A
  have vol_le (j : Job I) : volumeIn I s j A ≤ cap j := by
    by_cases hj : j ∈ X
    · simp only [cap, hj, ite_true, volumeIn]
      simpa using Finset.sum_le_sum (s := A) (fun t _ => h.noParallelJob j t)
    · simpa [cap, hj] using nonexceptional j hj
  have cap_le (j : Job I) : cap j ≤ forced I j A + (if j ∈ X then A.card else 0) := by
    by_cases hj : j ∈ X <;> simp [cap, hj]
  have indicator :
      (∑ j, if j ∈ X then A.card else 0) = X.card * A.card := by
    rw [← Finset.sum_filter]
    simp
  have sum_cap_le : (∑ j, cap j) ≤ (∑ j, forced I j A) + X.card * A.card := by
    calc
      (∑ j, cap j) ≤ ∑ j, (forced I j A + if j ∈ X then A.card else 0) :=
        Finset.sum_le_sum fun j _ => cap_le j
      _ = _ := by rw [Finset.sum_add_distrib, indicator]
  have floor_sum : (∑ t ∈ A, (k - 1)) = (k - 1) * A.card := by
    simp [Nat.mul_comm]
  have shortage : (∑ j, forced I j A) + X.card * A.card ≤ (k - 1) * A.card := by
    have increment := Nat.mul_le_mul_right A.card (show X.card + 1 ≤ δ by omega)
    rw [Nat.add_mul, Nat.one_mul] at increment
    rw [← show k - 1 + 1 = k by omega, Nat.add_mul, Nat.one_mul] at density
    omega
  have lower : (k - 1) * A.card ≤ ∑ t ∈ A, busy I s t :=
    floor_sum ▸ Finset.sum_le_sum floor
  have upper : (∑ t ∈ A, busy I s t) ≤ ∑ j, cap j := by
    rw [← sum_volumeIn_eq_sum_busy]
    exact Finset.sum_le_sum fun j _ => vol_le j
  have saturatedSlots : (∑ t ∈ A, (k - 1)) = ∑ t ∈ A, busy I s t := by
    rw [floor_sum]
    omega
  have saturatedJobs : (∑ j, volumeIn I s j A) = ∑ j, cap j := by
    rw [sum_volumeIn_eq_sum_busy]
    omega
  constructor
  · intro t ht
    exact ((Finset.sum_eq_sum_iff_of_le floor).mp saturatedSlots t ht).symm
  · intro j hj
    have pointwise := (Finset.sum_eq_sum_iff_of_le (fun j _ => vol_le j)).mp
      saturatedJobs j (Finset.mem_univ j)
    simpa [cap, hj] using pointwise

end PLTR

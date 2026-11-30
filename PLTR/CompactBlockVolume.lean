import PLTR.CompactBlock
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

namespace PLTR

private theorem sum_indicator_cell_interval {N start count : ℕ} (fits : start + count ≤ N) :
    (∑ i : Fin N, if start ≤ i.val ∧ i.val < start + count then (1 : ℕ) else 0) = count := by
  let times := Finset.Ico start (start + count)
  let allowed (i : ℕ) (hi : i ∈ times) : i < N :=
    (Finset.mem_Ico.mp hi).2.trans_le fits
  have he : (Finset.univ.filter fun i : Fin N => start ≤ i.val ∧ i.val < start + count) =
      times.attachFin allowed := by
    ext i
    simp [times]
  rw [Finset.sum_boole]
  change (Finset.univ.filter fun i : Fin N => start ≤ i.val ∧ i.val < start + count).card = count
  rw [he, Finset.card_attachFin]
  simp [times]

/-- Count the cells belonging to each job in the processor-major concatenation. -/
theorem sum_indicator_linearBlockAssignment {J : Type*} [DecidableEq J]
    (pieces : List (J × ℕ)) (j : J) {N start : ℕ}
    (fits : start + (pieces.map Prod.snd).sum ≤ N) :
    (∑ i : Fin N, @ite ℕ (LinearBlockAssignment j i.val start pieces)
      (Classical.propDecidable _) 1 0) =
      (pieces.map fun p => if p.1 = j then p.2 else 0).sum := by
  classical
  induction pieces generalizing start with
  | nil => simp [LinearBlockAssignment]
  | cons p tail ih =>
    obtain ⟨k, n⟩ := p
    simp only [List.map_cons, List.sum_cons] at fits
    have htail := ih (start := start + n) (by omega)
    have split (i : Fin N) :
        (if LinearBlockAssignment j i.val start ((k,n) :: tail) then 1 else 0) =
          (if j = k ∧ start ≤ i.val ∧ i.val < start + n then 1 else 0) +
          (if LinearBlockAssignment j i.val (start + n) tail then 1 else 0) := by
      by_cases h : LinearBlockAssignment j i.val (start + n) tail
      · have hnot : ¬ (j = k ∧ start ≤ i.val ∧ i.val < start + n) := by
          intro hhead
          exact (not_lt_of_ge h.in_range.1) hhead.2.2
        simp [LinearBlockAssignment, h, hnot]
      · simp [LinearBlockAssignment, h]
    simp only [split, Finset.sum_add_distrib, htail, List.map_cons, List.sum_cons]
    by_cases he : j = k
    · simp only [he, true_and, ite_true]
      rw [sum_indicator_cell_interval (by omega)]
    · simp [he, Ne.symm he]

end PLTR

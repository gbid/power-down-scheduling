import Lean.Elab.Tactic.Omega
import PLTR.OnlineSlotHalo
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PLTR.Online.WindowSplit

/-- Slack assigned to the left piece. The right piece receives the remainder. -/
def leftSlack (a b s : ℕ) : ℕ := min a (max (s / 2) (s - b))

/-- The two demands are exact. On every marked set, their combined forced work
is covered by the original job on a set hitting twice as many window slots,
up to the whole window. The marks in the two pieces number x and y. -/
theorem split_force {a b p s x y : ℕ}
    (window : p + s = a + b) (hx : x ≤ a) (hy : y ≤ b) :
    let l := leftSlack a b s
    let r := s - l
    (a - l) + (b - r) = p ∧
      (x - l) + (y - r) ≤ min (a + b) (2 * (x + y)) - s := by
  dsimp [leftSlack]
  omega

open Finset

def hits (Q : Finset ℕ) (r d : ℕ) := (Q ∩ Ico r d).card

private theorem hits_split (Q : Finset ℕ) {r c d : ℕ} (rc : r ≤ c) (cd : c ≤ d) :
    hits Q r c + hits Q c d = hits Q r d := by
  have dis : Disjoint (Q ∩ Ico r c) (Q ∩ Ico c d) := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    exact (mem_Ico.mp (mem_inter.mp ht).2).2.not_ge (mem_Ico.mp (mem_inter.mp ht').2).1
  have partition : (Q ∩ Ico r c) ∪ (Q ∩ Ico c d) = Q ∩ Ico r d := by
    ext t
    by_cases ht : t ∈ Q
    · simp [ht]
      omega
    · simp [ht]
  unfold hits
  rw [← card_union_of_disjoint dis, partition]

private theorem hits_le (Q : Finset ℕ) (r d : ℕ) : hits Q r d ≤ d - r := by
  simpa [hits] using card_le_card (inter_subset_right (s₁ := Q) (s₂ := Ico r d))

/-- The sum of the forces of all fragments on every cut is at most three
times the original processor bound. The cuts in different jobs may differ. -/
theorem split_cut_bound {ι : Type*} (jobs : Finset ι) (r c d p : ι → ℕ) (H m : ℕ)
    (bounds : ∀ j ∈ jobs, r j ≤ c j ∧ c j ≤ d j ∧ d j ≤ H ∧ p j ≤ d j - r j)
    (feasible : ∀ E ⊆ range H, ∑ j ∈ jobs, (hits E (r j) (d j) - (d j-r j-p j)) ≤ m * E.card)
    (Q : Finset ℕ) (hQ : Q ⊆ range H) :
    (∑ j ∈ jobs, let s := d j - r j - p j
                 let l := leftSlack (c j - r j) (d j - c j) s
                 (hits Q (r j) (c j) - l) + (hits Q (c j) (d j) - (s-l))) ≤
      (3*m) * Q.card := by
  obtain ⟨E, _, eH, size, cover⟩ := SlotHalo.exists_slot_halo H Q hQ
  refine (sum_le_sum (g := fun j => hits E (r j) (d j) - (d j - r j - p j)) ?_).trans ?_
  · intro j hj
    obtain ⟨rc, cd, dh, pd⟩ := bounds j hj
    have cap := (split_force (s := d j-r j-p j) (p := p j) (by omega)
      (hits_le Q (r j) (c j)) (hits_le Q (c j) (d j))).2
    rw [hits_split Q rc cd] at cap
    have len : c j - r j + (d j - c j) = d j - r j := by omega
    rw [len] at cap
    exact cap.trans (Nat.sub_le_sub_right (cover (r j) (d j) dh) _)
  · calc
      _ ≤ m * E.card := feasible E eH
      _ ≤ m * (3 * Q.card) := Nat.mul_le_mul_left m size
      _ = (3*m) * Q.card := by ac_rfl

end PLTR.Online.WindowSplit

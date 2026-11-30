import PLTR.Feasibility
import PLTR.NetworkCut
import PLTR.NetworkFlow

open scoped BigOperators

namespace PLTR

/-- ArXiv Lemma 8. Every slot set has nonpositive deficiency and nonpositive excess. -/
theorem feasible_iff_cut_conditions (I : Instance) (b : Bounds I) :
    (∃ s, Feasible I b s) ↔ ∀ Q : Finset (Slot I),
      (∑ j, forced I j Q) ≤ (∑ t ∈ Q, b.upper t) ∧
      (∑ t ∈ Q, b.lower t) ≤ ∑ j, possible I j Q := by
  constructor
  · rintro ⟨s, h⟩
    exact h.cut_conditions
  · intro conditions
    have guard : (∑ t, b.lower t) ≤ I.totalVolume :=
      (conditions Finset.univ).2.trans (Finset.sum_le_sum fun _ _ => min_le_left _ _)
    obtain ⟨f, X, hf, hX, duality⟩ := (FigureOne.network I b).max_flow_min_cut
      (S := {FigureOne.src}) (T := {FigureOne.sink})
      (by simp [FigureOne.src, FigureOne.sink]) FigureOne.cap_nonneg
    obtain ⟨g, hval⟩ := FigureOne.network_to_flow hf
    rw [FigureOne.cut_capacity hX] at duality
    have cutBound := cutCost_ge_totalVolume I b (FigureOne.jobsIn X)
      (FigureOne.slotsIn X) (decide (FigureOne.aux ∈ X)) guard conditions
    have eqCost : g.value = _ := Int.ofNat_inj.mp (hval.trans duality)
    exact (lemmaThree I b).mpr ⟨guard, g, le_antisymm g.value_le_totalVolume (eqCost ▸ cutBound)⟩

end PLTR

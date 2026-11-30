import PLTR.Volume

open scoped BigOperators

namespace PLTR

/-- A set of slots is volume-tight if each scheduled unit is forced into it. -/
def VolumeTight (I : Instance) (s : Schedule I) (Q : Finset (Slot I)) : Prop :=
  (∑ j, forced I j Q) = ∑ t ∈ Q, busy I s t

/-- The forced volume of a job is supermodular in the set of slots. -/
theorem forced_supermodular (I : Instance) (j : Job I) (A B : Finset (Slot I)) :
    forced I j A + forced I j B ≤ forced I j (A ∪ B) + forced I j (A ∩ B) := by
  let E := window I j
  have unionOutside : (E \ A) ∪ (E \ B) = E \ (A ∩ B) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have interOutside : (E \ A) ∩ (E \ B) = E \ (A ∪ B) := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have split := Finset.card_union_add_card_inter (E \ A) (E \ B)
  rw [unionOutside, interOutside] at split
  have left : (E \ (A ∪ B)).card ≤ (E \ A).card := by
    apply Finset.card_le_card
    rw [← interOutside]
    exact Finset.inter_subset_left
  have right : (E \ (A ∪ B)).card ≤ (E \ B).card := by
    apply Finset.card_le_card
    rw [← interOutside]
    exact Finset.inter_subset_right
  change I.volume j - (E \ A).card + (I.volume j - (E \ B).card) ≤
    I.volume j - (E \ (A ∪ B)).card + (I.volume j - (E \ (A ∩ B)).card)
  omega

theorem Feasible.volumeTight_union {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) {A B : Finset (Slot I)}
    (hA : VolumeTight I s A) (hB : VolumeTight I s B) :
    VolumeTight I s (A ∪ B) := by
  have bound (Q : Finset (Slot I)) : (∑ j, forced I j Q) ≤ ∑ t ∈ Q, busy I s t := by
    rw [← sum_volumeIn_eq_sum_busy]
    exact Finset.sum_le_sum fun j _ => h.forced_le_volumeIn j Q
  have supermodular := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => forced_supermodular I j A B)
  simp only [Finset.sum_add_distrib] at supermodular
  have modular := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := busy I s)
  have unionBound := bound (A ∪ B)
  have interBound := bound (A ∩ B)
  unfold VolumeTight at hA hB ⊢
  omega

/-- The union of any finite family of volume-tight sets is volume-tight. -/
theorem Feasible.volumeTight_biUnion {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) {ι : Type*} (F : Finset ι) (Q : ι → Finset (Slot I))
    (tight : ∀ i ∈ F, VolumeTight I s (Q i)) : VolumeTight I s (F.biUnion Q) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have emptyBound : (∑ j, forced I j ∅) ≤ 0 := by
      simpa [volumeIn] using Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => h.forced_le_volumeIn j ∅)
    simpa [VolumeTight] using Nat.eq_zero_of_le_zero emptyBound
  | insert i F _ ih =>
    rw [Finset.biUnion_insert]
    exact h.volumeTight_union (tight i (Finset.mem_insert_self i F))
      (ih fun k hk => tight k (Finset.mem_insert_of_mem hk))

end PLTR

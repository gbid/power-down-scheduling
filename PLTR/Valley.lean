import PLTR.CriticalDensity
import PLTR.Section
import PLTR.ValleyCounting
import PLTR.Crossing

open scoped BigOperators

namespace PLTR

/-- Jobs executed throughout a valley. The empty set represents an absent valley
and contributes zero jobs, as specified after the statement of Lemma 15. -/
def valleyJobs (I : Instance) (s : Schedule I) (V : Finset (Slot I)) : Finset (Job I) :=
  Finset.univ.filter fun j => V.Nonempty ∧ ∀ t ∈ V, assigned I s j t = 1

/-- ArXiv Lemma 15 for a positive integer deficit. -/
theorem Feasible.section_valleys {I : Instance} {s : Schedule I} {b : Bounds I}
    (hs : Feasible I b s) {C : ℕ → Finset (Slot I)}
    (critical : ∀ l, 0 < l → l ≤ I.processors → IsCritical I s C l)
    {k δ : ℕ} (hk : 0 < k) (hm : k ≤ I.processors)
    (used : ∃ t : Slot I, Engaged (busy I s) k t) (hd : 0 < δ)
    {a z : Slot I} (sec : IsSection (C k) a z)
    (sparse : density I (sectionSlots (C k) a z) ≤ (k : ℚ) - δ) :
    ((leftValley (C k) a).Nonempty ∨ (rightValley (C k) z).Nonempty) ∧
      δ ≤ (valleyJobs I s (leftValley (C k) a)).card +
          (valleyJobs I s (rightValley (C k) z)).card := by
  classical
  let A := sectionSlots (C k) a z
  let X := crossingJobs I s (C k) A
  have sub : A ⊆ C k := Finset.filter_subset _ _
  have nonempty : A.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨sec.first_mem, le_rfl, sec.ordered⟩⟩
  have hc := (critical k hk hm).1
  have ha : (0 : ℚ) < (A.card : ℚ) := by exact_mod_cast nonempty.card_pos
  change ((∑ j, forced I j A : ℕ) : ℚ) / A.card ≤ (k : ℚ) - δ at sparse
  have hdensity : (∑ j, forced I j A) + δ * A.card ≤ k * A.card := by
    have h := (div_le_iff₀ ha).mp sparse
    rw [sub_mul] at h
    exact_mod_cast (le_sub_iff_add_le.mp h)
  have enough : δ ≤ X.card := by
    rcases hs.valley_counting A X hk (fun u hu => hc.2.2.2 u (sub hu)) hdensity
      (fun _ hj => hs.volumeIn_le_forced_of_not_crossing sub hc.2.2.1 hj) with h | ⟨floor,full⟩
    · exact h
    · exact (IsCritical.remainder_not_tight hk critical hm used sub nonempty floor
        (hs.volumeTight_sdiff_of_crossing_full hc.2.2.1 full)).elim
  have subset : X ⊆ valleyJobs I s (leftValley (C k) a) ∪ valleyJobs I s (rightValley (C k) z) := by
    intro j hj
    have hx := mem_crossingJobs.mp hj
    have covers (V : Finset (Slot I)) (hv : V.Nonempty) (hsub : V ⊆ window I j \ C k) :
        j ∈ valleyJobs I s V := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hv, ?_⟩
      intro t ht
      obtain ⟨hw, outside⟩ := Finset.mem_sdiff.mp (hsub ht)
      exact hs.assigned_eq_one_outside_of_crossing hc.2.2.1 hj (mem_window.mp hw) outside
    rcases sec.eligible_crosses_valley j hx.2.1 hx.2.2 with vl | vr
    · exact Finset.mem_union_left _ (covers _ vl.1 vl.2)
    · exact Finset.mem_union_right _ (covers _ vr.1 vr.2)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (hd.trans_le enough)
  have hx := mem_crossingJobs.mp hj
  refine ⟨(sec.eligible_crosses_valley j hx.2.1 hx.2.2).imp And.left And.left,
    enough.trans ((Finset.card_le_card subset).trans (Finset.card_union_le _ _))⟩

end PLTR

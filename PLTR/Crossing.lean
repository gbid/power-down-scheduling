import PLTR.ValleyVolume

open scoped BigOperators

namespace PLTR

/-- Jobs with positive scheduled volume in `C` whose windows meet both
`A` and the complement of `A` within `C`. -/
def crossingJobs (I : Instance) (s : Schedule I) (C A : Finset (Slot I)) : Finset (Job I) :=
  Finset.univ.filter fun j => 0 < volumeIn I s j C ∧
    (window I j ∩ A).Nonempty ∧ (window I j ∩ (C \ A)).Nonempty

@[simp] theorem mem_crossingJobs {I : Instance} {s : Schedule I} {C A : Finset (Slot I)}
    {j : Job I} : j ∈ crossingJobs I s C A ↔ 0 < volumeIn I s j C ∧
      (window I j ∩ A).Nonempty ∧ (window I j ∩ (C \ A)).Nonempty := by
  simp [crossingJobs]

theorem Feasible.volumeIn_le_forced_of_not_crossing {I : Instance} {b : Bounds I}
    {s : Schedule I} (hs : Feasible I b s) {C A : Finset (Slot I)} (hAC : A ⊆ C)
    (hC : VolumeTight I s C) {j : Job I} (hj : j ∉ crossingJobs I s C A) :
    volumeIn I s j A ≤ forced I j A := by
  by_contra! hexcess
  obtain ⟨⟨t, htA, ht⟩, ⟨u, huA, hu⟩, -⟩ :=
    hs.window_meets_both_of_excess hAC hC hexcess
  have hmono : volumeIn I s j A ≤ volumeIn I s j C := Finset.sum_le_sum_of_subset hAC
  exact hj (mem_crossingJobs.mpr ⟨by omega,
    ⟨t, Finset.mem_inter.mpr ⟨mem_window.mpr ht, htA⟩⟩,
    ⟨u, Finset.mem_inter.mpr ⟨mem_window.mpr hu, huA⟩⟩⟩)

theorem Feasible.assigned_eq_one_outside_of_crossing {I : Instance} {b : Bounds I}
    {s : Schedule I} (hs : Feasible I b s) {C A : Finset (Slot I)}
    (hC : VolumeTight I s C) {j : Job I} (hj : j ∈ crossingJobs I s C A)
    {t : Slot I} (he : I.eligible j t) (ht : t ∉ C) :
    assigned I s j t = 1 :=
  hs.assigned_eq_one_outside_tight hC (mem_crossingJobs.mp hj).1 he ht

private theorem Feasible.assigned_eq_one_of_volumeIn_eq_card {I : Instance} {b : Bounds I}
    {s : Schedule I} (hs : Feasible I b s) {A : Finset (Slot I)} {j : Job I}
    (hfull : volumeIn I s j A = A.card) {t : Slot I} (ht : t ∈ A) :
    assigned I s j t = 1 := by
  have hsum : (∑ u ∈ A, assigned I s j u) = ∑ u ∈ A, (1 : ℕ) := by
    rw [← Finset.card_eq_sum_ones]
    exact hfull
  have hrest : (∑ u ∈ A.erase t, assigned I s j u) ≤ ∑ u ∈ A.erase t, (1 : ℕ) :=
    Finset.sum_le_sum fun u _ => hs.noParallelJob j u
  rw [← Finset.sum_erase_add A _ ht, ← Finset.sum_erase_add A _ ht] at hsum
  have hle := hs.noParallelJob j t
  omega

private theorem Feasible.forced_eq_volumeIn_of_outside_full {I : Instance} {b : Bounds I}
    {s : Schedule I} (hs : Feasible I b s) {Q : Finset (Slot I)} {j : Job I}
    (hfull : ∀ t, I.eligible j t → t ∉ Q → assigned I s j t = 1) :
    forced I j Q = volumeIn I s j Q := by
  classical
  have hsum : (∑ t ∈ window I j \ Q, assigned I s j t) = volumeIn I s j Qᶜ := by
    apply Finset.sum_subset
    · intro t ht
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp ht).2
    · intro t ht hnot
      apply Finset.card_filter_eq_zero_iff.mpr
      intro k _ hk
      exact hnot (Finset.mem_sdiff.mpr
        ⟨mem_window.mpr (hs.inWindow t k j hk), Finset.mem_compl.mp ht⟩)
  have hout : volumeIn I s j Qᶜ = (window I j \ Q).card := by
    rw [← hsum, Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro t ht
    exact hfull t (mem_window.mp (Finset.mem_sdiff.mp ht).1) (Finset.mem_sdiff.mp ht).2
  have htotal : volumeIn I s j Q + volumeIn I s j Qᶜ = I.volume j :=
    (Finset.sum_add_sum_compl Q (assigned I s j)).trans (hs.meetsVolume j)
  simp only [forced]
  omega

/-- Removing a subset of a tight set leaves a tight set if all crossing
jobs run throughout the removed subset. -/
theorem Feasible.volumeTight_sdiff_of_crossing_full {I : Instance} {b : Bounds I}
    {s : Schedule I} (hs : Feasible I b s) {C A : Finset (Slot I)}
    (hC : VolumeTight I s C)
    (hfull : ∀ j ∈ crossingJobs I s C A, volumeIn I s j A = A.card) :
    VolumeTight I s (C \ A) := by
  unfold VolumeTight
  rw [← sum_volumeIn_eq_sum_busy]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hpos : 0 < volumeIn I s j (C \ A)
  · have hle : volumeIn I s j (C \ A) ≤ volumeIn I s j C :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have hwindow : (window I j ∩ (C \ A)).Nonempty := by
      have hbound := hs.volumeIn_le_possible j (C \ A)
      exact Finset.card_pos.mp (hpos.trans_le (hbound.trans (Nat.min_le_right _ _)))
    apply hs.forced_eq_volumeIn_of_outside_full
    intro t ht hnot
    by_cases htC : t ∈ C
    · have htA : t ∈ A := by
        by_contra hn
        exact hnot (Finset.mem_sdiff.mpr ⟨htC, hn⟩)
      have hcross : j ∈ crossingJobs I s C A :=
        mem_crossingJobs.mpr ⟨hpos.trans_le hle,
          ⟨t, Finset.mem_inter.mpr ⟨mem_window.mpr ht, htA⟩⟩, hwindow⟩
      exact hs.assigned_eq_one_of_volumeIn_eq_card (hfull j hcross) htA
    · exact hs.assigned_eq_one_outside_tight hC (hpos.trans_le hle) ht htC
  · have hle := hs.forced_le_volumeIn j (C \ A)
    omega

end PLTR

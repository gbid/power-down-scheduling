import PLTR.CriticalUnion

open scoped BigOperators

namespace PLTR

private theorem eq_at_of_sum_eq {α : Type*} [DecidableEq α] {Q : Finset α}
    {f g : α → ℕ} (hle : ∀ a ∈ Q, f a ≤ g a)
    (hsum : (∑ a ∈ Q, f a) = ∑ a ∈ Q, g a) {t : α} (ht : t ∈ Q) : f t = g t := by
  have hrest : (∑ a ∈ Q.erase t, f a) ≤ ∑ a ∈ Q.erase t, g a :=
    Finset.sum_le_sum fun a ha => hle a (Finset.mem_of_mem_erase ha)
  rw [← Finset.sum_erase_add Q f ht, ← Finset.sum_erase_add Q g ht] at hsum
  have hhere := hle t ht
  omega

/-- Tightness holds job by job because every job meets its forced volume. -/
theorem Feasible.forced_eq_volumeIn_of_tight {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) {C : Finset (Slot I)} (hC : VolumeTight I s C) (j : Job I) :
    forced I j C = volumeIn I s j C := by
  unfold VolumeTight at hC
  rw [← sum_volumeIn_eq_sum_busy] at hC
  exact eq_at_of_sum_eq (fun a _ => hs.forced_le_volumeIn a C) hC (Finset.mem_univ j)

/-- A job with positive volume in a tight set executes at every eligible
slot outside the set. Its remaining work equals the number of such slots. -/
theorem Feasible.assigned_eq_one_outside_tight {I : Instance} {b : Bounds I}
    {s : Schedule I} (hs : Feasible I b s) {C : Finset (Slot I)}
    (hC : VolumeTight I s C) {j : Job I} (hpos : 0 < volumeIn I s j C)
    {t : Slot I} (he : I.eligible j t) (hout : t ∉ C) :
    assigned I s j t = 1 := by
  classical
  have hforced := hs.forced_eq_volumeIn_of_tight hC j
  change I.volume j - (window I j \ C).card = volumeIn I s j C at hforced
  have htotal : volumeIn I s j C + volumeIn I s j Cᶜ = I.volume j :=
    (Finset.sum_add_sum_compl C (assigned I s j)).trans (hs.meetsVolume j)
  have houtside : (∑ u ∈ window I j \ C, assigned I s j u) = volumeIn I s j Cᶜ := by
    apply Finset.sum_subset
    · intro u hu
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hu).2
    · intro u hu hnot
      apply Finset.card_filter_eq_zero_iff.mpr
      intro k _ hk
      exact hnot (Finset.mem_sdiff.mpr
        ⟨mem_window.mpr (hs.inWindow u k j hk), Finset.mem_compl.mp hu⟩)
  have hsum : (∑ u ∈ window I j \ C, assigned I s j u) =
      ∑ u ∈ window I j \ C, (1 : ℕ) := by
    rw [houtside, ← Finset.card_eq_sum_ones]
    omega
  exact eq_at_of_sum_eq (fun u _ => hs.noParallelJob j u) hsum
    (Finset.mem_sdiff.mpr ⟨mem_window.mpr he, hout⟩)

/-- If a job exceeds its forced volume in a subset of a tight set, its
window meets both the subset and the rest of the tight set. The job also
executes at every eligible slot outside the tight set. -/
theorem Feasible.window_meets_both_of_excess {I : Instance} {b : Bounds I}
    {s : Schedule I} (hs : Feasible I b s) {A C : Finset (Slot I)}
    (hAC : A ⊆ C) (hC : VolumeTight I s C) {j : Job I}
    (hexcess : forced I j A < volumeIn I s j A) :
    (∃ t ∈ A, I.eligible j t) ∧
    (∃ t ∈ C \ A, I.eligible j t) ∧
    (∀ t, I.eligible j t → t ∉ C → assigned I s j t = 1) := by
  have hposA : 0 < volumeIn I s j A := lt_of_le_of_lt (Nat.zero_le _) hexcess
  have hmono : volumeIn I s j A ≤ volumeIn I s j C := Finset.sum_le_sum_of_subset hAC
  refine ⟨?_, ?_, fun t he hn =>
    hs.assigned_eq_one_outside_tight hC (lt_of_lt_of_le hposA hmono) he hn⟩
  · have hcard : 0 < (window I j ∩ A).card := by
      have hbound := hs.volumeIn_le_possible j A
      exact lt_of_lt_of_le hposA (hbound.trans (Nat.min_le_right _ _))
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard
    exact ⟨t, (Finset.mem_inter.mp ht).2, mem_window.mp (Finset.mem_inter.mp ht).1⟩
  · by_contra hnone
    have heq : window I j \ A = window I j \ C := by
      ext t
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hw, hA⟩
        exact ⟨hw, fun hCmem => hnone
          ⟨t, Finset.mem_sdiff.mpr ⟨hCmem, hA⟩, mem_window.mp hw⟩⟩
      · exact fun h => ⟨h.1, fun ha => h.2 (hAC ha)⟩
    have hf : forced I j A = forced I j C := by simp [forced, heq]
    rw [hf, hs.forced_eq_volumeIn_of_tight hC j] at hexcess
    exact (not_lt_of_ge hmono) hexcess

end PLTR

import PLTR.OnlineSlackRounding

open scoped BigOperators

namespace PLTR.OnlineSlack

private def radius {I : Instance} (t : Slot I) (R : ℕ) : Finset (Slot I) :=
  Finset.univ.filter fun u => t.val ≤ u.val + R ∧ u.val ≤ t.val + R

private theorem radius_card {I : Instance} (t : Slot I) (R : ℕ) :
    (radius t R).card ≤ 2 * R + 1 := by
  have h : (radius t R).card ≤ (Finset.Icc (t.val - R) (t.val + R)).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro u hu
      have h' := (Finset.mem_filter.mp hu).2
      exact Finset.mem_Icc.mpr ⟨by omega, h'.2⟩
    · intro _ _ _ _ he
      exact Fin.ext he
  rw [Nat.card_Icc] at h
  omega

private theorem forced_eq_overlap_sub_laxity {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) (j : Job I) (Q : Finset (Slot I)) :
    forced I j Q = (window I j ∩ Q).card - laxity I j := by
  have hcard := Finset.card_sdiff_add_card_inter (window I j) Q
  have hvol := feasible_volume_le_window hs j
  unfold forced laxity
  omega

/-- The flow-cut inequality bounds the number of jobs each requiring a
common minimum amount of work in one set of slots. -/
theorem jobCount_mul_le_capacity {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) (jobs : Finset (Job I)) (Q : Finset (Slot I)) (p : ℕ)
    (demand : ∀ j ∈ jobs, p ≤ forced I j Q) :
    jobs.card * p ≤ Q.card * I.processors := by
  calc
    jobs.card * p = ∑ _ ∈ jobs, p := by simp
    _ ≤ ∑ j ∈ jobs, forced I j Q := Finset.sum_le_sum demand
    _ ≤ ∑ j : Job I, forced I j Q := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ t ∈ Q, b.upper t := (hs.cut_conditions Q).1
    _ ≤ ∑ _ ∈ Q, I.processors := Finset.sum_le_sum fun t _ => b.withinProcessors t
    _ = Q.card * I.processors := by simp

/-- At most one machine per zero-laxity job covering a slot is needed by
the immediate execution rule. The overlap cannot exceed the original
capacity. -/
theorem zeroSlack_overlap_le {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) (t : Slot I) (jobs : Finset (Job I))
    (hjobs : ∀ j ∈ jobs, t ∈ window I j ∧ laxity I j = 0) :
    jobs.card ≤ I.processors := by
  have h := jobCount_mul_le_capacity hs jobs {t} 1 (by
    intro j hj
    obtain ⟨ht, hz⟩ := hjobs j hj
    rw [forced_eq_overlap_sub_laxity hs, hz]
    have he : window I j ∩ {t} = {t} :=
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr ht)
    simp [he])
  simpa using h

private theorem long_window_radius_card_ge {I : Instance} (j : Job I) (t : Slot I) (R : ℕ)
    (ht : t ∈ window I j) (hlong : 2 * R ≤ (window I j).card) :
    R ≤ (window I j ∩ radius t R).card := by
  rw [window_eq_span] at ht hlong ⊢
  have hcard : (span (I.release j, I.deadline j)).card =
      (I.deadline j).val + 1 - (I.release j).val := Fin.card_Icc _ _
  obtain ⟨hrt, htd⟩ := Finset.mem_Icc.mp ht
  have hr : (I.release j).val ≤ t.val := hrt
  have hd : t.val ≤ (I.deadline j).val := htd
  have either : R ≤ t.val + 1 - (I.release j).val ∨ R ≤ (I.deadline j).val + 1 - t.val := by
    omega
  by_cases hR : R = 0
  · omega
  rcases either with left | right
  · let u : Slot I := ⟨t.val + 1 - R, by have htl := t.isLt; omega⟩
    have hlen : R ≤ (Finset.Icc u t).card := by
      rw [Fin.card_Icc]
      change R ≤ t.val + 1 - (t.val + 1 - R)
      omega
    apply hlen.trans (Finset.card_le_card _)
    intro x hx
    obtain ⟨hux, hxt⟩ := Finset.mem_Icc.mp hx
    have hux' : t.val + 1 - R ≤ x.val := hux
    have hxt' : x.val ≤ t.val := hxt
    exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr
      ⟨show (I.release j).val ≤ x.val by omega, hxt.trans htd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩
  · have hmax : t.val + R - 1 ≤ (I.deadline j).val := by omega
    let u : Slot I := ⟨t.val + R - 1, hmax.trans_lt (I.deadline j).isLt⟩
    have hlen : R ≤ (Finset.Icc t u).card := by
      rw [Fin.card_Icc]
      change R ≤ t.val + R - 1 + 1 - t.val
      omega
    apply hlen.trans (Finset.card_le_card _)
    intro x hx
    obtain ⟨htx, hxu⟩ := Finset.mem_Icc.mp hx
    have htx' : t.val ≤ x.val := htx
    have hxu' : x.val ≤ t.val + R - 1 := hxu
    exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨hrt.trans htx, hxu.trans hmax⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩

/-- Small-slack long jobs covering a common slot each force at least
`K` units of work within radius `2K`, so their overlap is at most `5m`. -/
theorem longSmallSlack_overlap_le {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) (t : Slot I) (jobs : Finset (Job I)) {K : ℕ} (hK : 0 < K)
    (hjobs : ∀ j ∈ jobs, t ∈ window I j ∧ 4 * K ≤ (window I j).card ∧ laxity I j < K) :
    jobs.card ≤ 5 * I.processors := by
  have h := jobCount_mul_le_capacity hs jobs (radius t (2 * K)) K (by
    intro j hj
    obtain ⟨hw, hlong, hslack⟩ := hjobs j hj
    have hl := long_window_radius_card_ge j t (2 * K) hw (by omega)
    rw [forced_eq_overlap_sub_laxity hs]
    omega)
  have hr : (radius t (2 * K)).card ≤ 5 * K :=
    (radius_card t (2 * K)).trans (by omega)
  have hbound : jobs.card * K ≤ (5 * I.processors) * K := calc
    _ ≤ (radius t (2 * K)).card * I.processors := h
    _ ≤ (5 * K) * I.processors := Nat.mul_le_mul_right _ hr
    _ = _ := by simp [Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hbound hK

private theorem short_window_subset_radius {I : Instance} (j : Job I) (t : Slot I) (R : ℕ)
    (ht : t ∈ window I j) (hshort : (window I j).card < R) :
    window I j ⊆ radius t R := by
  rw [window_eq_span] at ht hshort ⊢
  have hcard : (span (I.release j, I.deadline j)).card =
      (I.deadline j).val + 1 - (I.release j).val := Fin.card_Icc _ _
  obtain ⟨hrt, htd⟩ := Finset.mem_Icc.mp ht
  have hr : (I.release j).val ≤ t.val := hrt
  have hd : t.val ≤ (I.deadline j).val := htd
  intro u hu
  obtain ⟨hru, hud⟩ := Finset.mem_Icc.mp hu
  have hru' : (I.release j).val ≤ u.val := hru
  have hud' : u.val ≤ (I.deadline j).val := hud
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩

/-- Small-slack short jobs covering a common slot have all their work
within radius `4K`. Positive integer slack and the tightness threshold
force each such job to have at least `M / 2` units of work. -/
theorem shortSmallSlack_overlap_mul_le {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) (t : Slot I) (jobs : Finset (Job I)) {K M : ℕ} (hM : 2 ≤ M)
    (hjobs : ∀ j ∈ jobs, t ∈ window I j ∧ (window I j).card < 4 * K ∧
      0 < laxity I j ∧ M * laxity I j ≤ (window I j).card) :
    jobs.card * (M / 2) ≤ (8 * K + 1) * I.processors := by
  have h := jobCount_mul_le_capacity hs jobs (radius t (4 * K)) (M / 2) (by
    intro j hj
    obtain ⟨hw, hshort, hpos, htight⟩ := hjobs j hj
    have hall := short_window_subset_radius j t (4 * K) hw hshort
    have hd : window I j \ radius t (4 * K) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hall
    rw [forced, hd, Finset.card_empty, Nat.sub_zero]
    have hsl := Nat.mul_le_mul_right (laxity I j) hM
    have hlen := (show M ≤ M * laxity I j by simpa using Nat.mul_le_mul_left M hpos).trans htight
    have hv := feasible_volume_le_window hs j
    unfold laxity at *
    omega)
  exact h.trans (Nat.mul_le_mul_right _ ((radius_card t (4 * K)).trans (by omega)))

end PLTR.OnlineSlack

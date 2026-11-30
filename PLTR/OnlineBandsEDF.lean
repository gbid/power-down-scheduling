import PLTR.OnlineBandsWork
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PLTR.Online

private abbrev edfRun (J : Input) (m : ℕ) := prioritySchedule Task.deadline (64 * m) J
private def cutoff (J : Input) (D : ℕ) : Input := J.filter fun j => j.deadline ≤ D

private theorem edf_saturated_cutoff {J : Input} {D m t : ℕ} {j : Task}
    (member : j ∈ cutoff J D) (released : j.release ≤ t) (due : t < j.deadline)
    (positive : 0 < remainingAt (edfRun J m) j t) (omitted : j ∉ edfRun J m t) :
    ((edfRun J m t) ∩ cutoff J D).card = 64 * m := by
  obtain ⟨inJ, deadline⟩ := Finset.mem_filter.mp member
  have unfinished : priorityDone Task.deadline (64 * m) J t j < j.demand := by
    unfold remainingAt at positive
    rw [priority_completedBy] at positive
    omega
  have full := prioritySchedule_delays inJ released due unfinished omitted
  have sub : edfRun J m t ⊆ cutoff J D := by
    intro i selected
    exact Finset.mem_filter.mpr ⟨(prioritySchedule_pending selected).1,
      (full.2 i selected).trans deadline⟩
  rw [Finset.inter_eq_left.mpr sub, full.1]

private theorem edf_completed_before {J : Input} {m t : ℕ} {j : Task}
    (before : t ≤ j.release) : completedBy (edfRun J m) j t = 0 := by
  unfold completedBy
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u mem
  obtain ⟨ut, selected⟩ := Finset.mem_filter.mp mem
  exact (not_lt_of_ge (prioritySchedule_pending selected).2.1)
    ((Finset.mem_range.mp ut).trans_le before)

private theorem edf_remaining_mono (J : Input) (m : ℕ) (j : Task) {s t : ℕ} (leTime : s ≤ t) :
    remainingAt (edfRun J m) j t ≤ remainingAt (edfRun J m) j s :=
  Nat.sub_le_sub_left (completedBy_mono _ _ leTime) _

private theorem edf_cap_after_interval {J : Input} {H D m a t : ℕ} {opt : Assignment}
    (served : Serves J H opt) (fits : Fits H m opt) (limit : D ≤ H)
    (within : t ≤ D) (ordered : a ≤ t)
    (earlier : remainingWork (edfRun J m) (cutoff J D) a ≤
      remainingWork opt (cutoff J D) a + 7 * m * (D - a))
    (processed : 8 * m * (t - a) ≤ intervalWork (edfRun J m) (cutoff J D) a t) :
    remainingWork (edfRun J m) (cutoff J D) t ≤
      remainingWork opt (cutoff J D) t + 7 * m * (D - t) := by
  have compared := intervalWork_le (cutoff J D) (a := a) (t := t)
    (fun u hu => fits u ((Finset.mem_Ico.mp hu).2.trans_le (within.trans limit)))
  have e := remainingWork_add_intervalWork (s := edfRun J m) (jobs := cutoff J D) ordered
    (fun j _ => (priority_completedBy _ _ _ _ _).le.trans (priorityDone_le_demand _ _ _ _ _))
  have o := remainingWork_add_intervalWork (s := opt) (jobs := cutoff J D) ordered
    (fun j member => served.completedBy_le_demand (Finset.mem_filter.mp member).1 (within.trans limit))
  have slack : 7 * m * (D - a) = 7 * m * (D - t) + 7 * m * (t - a) := by
    rw [← Nat.mul_add, show D - t + (t - a) = D - a by omega]
  have speed : 8 * m * (t - a) = 7 * m * (t - a) + m * (t - a) := by ring
  rw [slack] at earlier
  rw [speed] at processed
  omega

private theorem edf_interval_saturated {J : Input} {D m a t : ℕ} {j : Task}
    (member : j ∈ cutoff J D) (released : j.release ≤ a) (before : t ≤ j.deadline)
    (unfinished : 0 < remainingAt (edfRun J m) j t) :
    64 * m * ((Finset.Ico a t).filter fun u => j ∉ edfRun J m u).card ≤
      intervalWork (edfRun J m) (cutoff J D) a t := by
  let skips := (Finset.Ico a t).filter fun u => j ∉ edfRun J m u
  calc
    64 * m * skips.card = ∑ _ ∈ skips, (64 * m) := by simp [Nat.mul_comm]
    _ = ∑ u ∈ skips, ((edfRun J m u) ∩ cutoff J D).card := by
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨position, idle⟩ := Finset.mem_filter.mp hu
      obtain ⟨low, high⟩ := Finset.mem_Ico.mp position
      exact (edf_saturated_cutoff member (released.trans low) (high.trans_le before)
        (unfinished.trans_le (edf_remaining_mono J m j high.le)) idle).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem edf_skip_count {J : Input} {m t : ℕ} {j : Task} (released : j.release ≤ t) :
    ((Finset.Ico j.release t).filter fun u => j ∉ edfRun J m u).card +
      completedBy (edfRun J m) j t = t - j.release := by
  have partition := Finset.card_filter_add_card_filter_not (s := Finset.Ico j.release t)
    (fun u => j ∈ edfRun J m u)
  have work := completedBy_add_in (s := edfRun J m) (j := j) released
  rw [edf_completed_before le_rfl, Nat.zero_add] at work
  rw [work, Nat.card_Ico, Nat.add_comm] at partition
  exact partition

private theorem edf_cutoff_workload {J : Input} {H D m t : ℕ} {opt : Assignment}
    (served : Serves J H opt) (fits : Fits H m opt) (limit : D ≤ H)
    (loose : ∀ j ∈ J, 8 * j.demand ≤ 7 * (j.deadline - j.release))
    (time : t ≤ D)
    (safe : ∀ u ≤ t, ∀ j ∈ J, remainingAt (edfRun J m) j u ≤ j.deadline - u) :
    remainingWork (edfRun J m) (cutoff J D) t ≤
      remainingWork opt (cutoff J D) t + 7 * m * (D - t) := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero =>
      have eq : remainingWork (edfRun J m) (cutoff J D) 0 =
          remainingWork opt (cutoff J D) 0 := by simp [remainingWork, remainingAt, completedBy]
      rw [eq]
      exact Nat.le_add_right _ _
    | succ u =>
      let K := cutoff J D
      let run := edfRun J m
      let live := K.filter fun j => j.release ≤ u ∧ u < j.deadline ∧ 0 < remainingAt run j u
      have uD : u ≤ D := (Nat.le_succ u).trans time
      have safeU (j : Task) (member : j ∈ K) : remainingAt run j u ≤ j.deadline - u :=
        safe u (Nat.le_succ u) j (Finset.mem_filter.mp member).1
      have inductionAt (r : ℕ) (hr : r < u + 1) :
          remainingWork run K r ≤ remainingWork opt K r + 7 * m * (D - r) :=
        ih r hr (hr.le.trans time) (fun v hv => safe v (hv.trans hr.le))
      by_cases busy : 8 * m ≤ ((run u) ∩ K).card
      · apply edf_cap_after_interval served fits limit time (Nat.le_succ u) (inductionAt u (Nat.lt_succ_self u))
        simpa [intervalWork, Nat.Ico_succ_singleton, run, K] using busy
      have liveChosen : live ⊆ run u ∩ K := by
        intro j hj
        obtain ⟨member, release, due, remaining⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_inter.mpr ⟨?_, member⟩
        by_contra idle
        have full := edf_saturated_cutoff member release due remaining idle
        have order : 8 * m ≤ 64 * m := Nat.mul_le_mul_right m (by decide)
        exact busy (full.symm ▸ order)
      have workload : remainingWork run K (u + 1) ≤
          remainingWork opt K (u + 1) + ∑ j ∈ live, remainingAt run j (u + 1) := by
        unfold remainingWork
        dsimp [live]
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j member
        by_cases pending : j.release ≤ u ∧ u < j.deadline ∧ 0 < remainingAt run j u
        · rw [ite_eq_left pending]
          exact Nat.le_add_left _ _
        · rw [ite_eq_right pending, Nat.add_zero]
          by_cases unreleased : u < j.release
          · have optZero := completedBy_eq_zero_before (j := j) served (time.trans limit) (Nat.succ_le_of_lt unreleased)
            simp [remainingAt, optZero]
          · have oldZero : remainingAt run j u = 0 := by
              by_contra! nonzero
              have remaining := safeU j member
              exact pending ⟨Nat.le_of_not_gt unreleased, by omega, by omega⟩
            have nextZero := (edf_remaining_mono J m j (Nat.le_succ u)).trans oldZero.le
            exact nextZero.trans (Nat.zero_le _)
      have liveCard : live.card ≤ ((run u) ∩ K).card := Finset.card_le_card liveChosen
      have regularBound (j : Task) (member : j ∈ live) :
          remainingAt run j (u + 1) ≤ D - (u + 1) := by
        have inK := (Finset.mem_filter.mp member).1
        exact (safe (u + 1) le_rfl j (Finset.mem_filter.mp inK).1).trans
          (Nat.sub_le_sub_right (Finset.mem_filter.mp inK).2 _)
      by_cases small : live.card ≤ 7 * m
      · have activeBound : (∑ j ∈ live, remainingAt run j (u + 1)) ≤ 7 * m * (D - (u + 1)) := by
          calc
            _ ≤ ∑ _ ∈ live, (D - (u + 1)) := Finset.sum_le_sum regularBound
            _ = live.card * (D - (u + 1)) := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ small
        exact workload.trans (Nat.add_le_add_left activeBound _)
      by_cases light : ∀ j ∈ live, 8 * remainingAt run j u ≤ 7 * (j.deadline - u)
      · have individual : ∀ j ∈ live, 8 * remainingAt run j (u + 1) ≤ 7 * (D - (u + 1)) := by
          intro j member
          have inK := (Finset.mem_filter.mp member).1
          have jd := (Finset.mem_filter.mp inK).2
          have lightJ := light j member
          have selected := (Finset.mem_inter.mp (liveChosen member)).1
          have old : 0 < remainingAt run j u := (Finset.mem_filter.mp member).2.2.2
          have next := completedBy_succ run j u
          rw [ite_eq_left selected] at next
          unfold remainingAt at old lightJ ⊢
          rw [next]
          omega
        have bound : 8 * (∑ j ∈ live, remainingAt run j (u + 1)) ≤
            8 * (7 * m * (D - (u + 1))) := by
          rw [Finset.mul_sum]
          calc
            _ ≤ ∑ _ ∈ live, 7 * (D - (u + 1)) := Finset.sum_le_sum individual
            _ = live.card * (7 * (D - (u + 1))) := by simp
            _ ≤ (8 * m) * (7 * (D - (u + 1))) := Nat.mul_le_mul_right _ (liveCard.trans (by omega))
            _ = _ := by ring
        exact workload.trans (Nat.add_le_add_left (Nat.le_of_mul_le_mul_left bound (by decide)) _)
      push Not at light
      obtain ⟨j, member, heavy⟩ := light
      obtain ⟨inK, release, due, old⟩ := Finset.mem_filter.mp member
      have initial := loose j (Finset.mem_filter.mp inK).1
      have bound := edf_skip_count (J := J) (m := m) (j := j) (release.trans (Nat.le_succ u))
      have selected := (Finset.mem_inter.mp (liveChosen member)).1
      have next := completedBy_succ run j u
      rw [ite_eq_left selected] at next
      have omitted : (u + 1 - j.release) ≤
          8 * ((Finset.Ico j.release (u + 1)).filter fun v => j ∉ run v).card := by
        change ((Finset.Ico j.release (u + 1)).filter fun v => j ∉ run v).card +
          completedBy run j (u + 1) = u + 1 - j.release at bound
        rw [next] at bound
        unfold remainingAt at heavy
        omega
      have processed : 8 * m * (u + 1 - j.release) ≤ intervalWork run K j.release (u + 1) := by
        -- At the final slot the job is pending and selected, so every omitted
        -- slot is strictly before it and the job was still pending there.
        let skips := (Finset.Ico j.release (u + 1)).filter fun v => j ∉ run v
        have saturated : 64 * m * skips.card ≤ intervalWork run K j.release (u + 1) := by
          calc
            _ = ∑ _ ∈ skips, (64 * m) := by simp [Nat.mul_comm]
            _ = ∑ v ∈ skips, (run v ∩ K).card := by
              apply Finset.sum_congr rfl
              intro v hv
              obtain ⟨position, idle⟩ := Finset.mem_filter.mp hv
              obtain ⟨lower, upper⟩ := Finset.mem_Ico.mp position
              have vu : v ≤ u := by omega
              exact (edf_saturated_cutoff inK lower (vu.trans_lt due)
                (old.trans_le (edf_remaining_mono J m j vu)) idle).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        apply le_trans _ saturated
        calc
          _ ≤ (8 * m) * (8 * skips.card) := Nat.mul_le_mul_left _ omitted
          _ = _ := by ring
      exact edf_cap_after_interval served fits limit time (by omega)
        (inductionAt j.release (release.trans_lt (Nat.lt_succ_self u))) processed

/-- A slotted earliest-deadline-first dispatch serves jobs with at least
one eighth relative slack on (64m) processors, if (m) suffice offline. -/
theorem edf_serves_loose {J : Input} {H m : ℕ} {opt : Assignment}
    (valid : Valid J) (ends : EndsBy J H)
    (served : Serves J H opt) (fits : Fits H m opt) (positive : 0 < m)
    (loose : ∀ j ∈ J, 8 * j.demand ≤ 7 * (j.deadline - j.release)) :
    Serves J H (execute (edf (64 * m)) J) := by
  classical
  have scheduleEq : execute (edf (64 * m)) J = edfRun J m :=
    funext (execute_priorityPolicy Task.deadline (64 * m) J)
  rw [scheduleEq]
  by_contra unserved
  have atBoundary : ∃ t ≤ H, ∃ j ∈ J, j.deadline - t < remainingAt (edfRun J m) j t := by
    refine ⟨H, le_rfl, ?_⟩
    by_contra! complete
    apply unserved
    constructor
    · intro u _ j member
      have h := prioritySchedule_pending member
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro j member
      change completedBy (edfRun J m) j H = j.demand
      have remaining := complete j member
      have over := ends j member
      have capacity : completedBy (edfRun J m) j H ≤ j.demand :=
        (priority_completedBy _ _ _ _ _).le.trans (priorityDone_le_demand _ _ _ _ _)
      unfold remainingAt at remaining
      omega
  let losesTime (t : ℕ) := ∃ j ∈ J, j.deadline - t < remainingAt (edfRun J m) j t
  have existsUnsafe : ∃ t, losesTime t := by
    obtain ⟨t, _, h⟩ := atBoundary
    exact ⟨t, h⟩
  let t := Nat.find existsUnsafe
  obtain ⟨j, member, danger⟩ := (show losesTime t from Nat.find_spec existsUnsafe)
  have releaseLt : j.release < t := by
    by_contra! earlier
    have original := (valid j member).2
    unfold remainingAt at danger
    omega
  have beforeDeadline : t ≤ j.deadline := by
    by_contra! after
    apply Nat.find_min existsUnsafe after
    have remaining := edf_remaining_mono J m j after.le
    refine ⟨j, member, ?_⟩
    omega
  have inCutoff : j ∈ cutoff J j.deadline := Finset.mem_filter.mpr ⟨member, le_rfl⟩
  have safe (u : ℕ) (hu : u ≤ j.release) (i : Task) (hi : i ∈ J) :
      remainingAt (edfRun J m) i u ≤ i.deadline - u := by
    by_contra! early
    exact (Nat.find_min existsUnsafe (hu.trans_lt releaseLt)) ⟨i, hi, early⟩
  have workload := edf_cutoff_workload (D := j.deadline)
    served fits (ends j member) loose (releaseLt.le.trans beforeDeadline) safe
  let K := cutoff J j.deadline
  have sub : K ⊆ J := Finset.filter_subset _ _
  have opts := (served.restrict K sub).remainingWork_le_capacity
    (fun u hu => (Finset.card_le_card Finset.inter_subset_left).trans (fits u hu))
    (fun i hi => (Finset.mem_filter.mp hi).2) (ends j member) (releaseLt.le.trans beforeDeadline)
  have normalEq : remainingWork (fun u => opt u ∩ K) K j.release = remainingWork opt K j.release := by
    unfold remainingWork
    apply Finset.sum_congr rfl
    intro i hi
    simp [remainingAt, completedBy, hi]
  rw [normalEq] at opts
  have upper : remainingWork (edfRun J m) K j.release ≤ 8 * m * (j.deadline - j.release) := by
    have coeff : 8 * m * (j.deadline - j.release) =
        m * (j.deadline - j.release) + 7 * m * (j.deadline - j.release) := by ring
    rw [coeff]
    exact workload.trans (Nat.add_le_add_right opts _)
  let skips := (Finset.Ico j.release t).filter fun u => j ∉ edfRun J m u
  have strict : j.deadline - j.release < 8 * skips.card := by
    have count := edf_skip_count (J := J) (m := m) (j := j) releaseLt.le
    change skips.card + completedBy (edfRun J m) j t = t - j.release at count
    have half := loose j member
    unfold remainingAt at danger
    omega
  have charged := edf_interval_saturated inCutoff le_rfl beforeDeadline
    ((Nat.zero_le _).trans_lt danger)
  have lower : 8 * m * (j.deadline - j.release) <
      64 * m * skips.card := by
    calc
      _ < (8 * m) * (8 * skips.card) :=
        Nat.mul_lt_mul_of_pos_left strict (Nat.mul_pos (by decide) positive)
      _ = _ := by ring
  have performed := remainingWork_add_intervalWork (s := edfRun J m) (jobs := K) releaseLt.le
    (fun i _ => (priority_completedBy _ _ _ _ _).le.trans (priorityDone_le_demand _ _ _ _ _))
  exact (not_lt_of_ge upper) (lower.trans_le (charged.trans
    (performed ▸ Nat.le_add_left _ _)))

end PLTR.Online

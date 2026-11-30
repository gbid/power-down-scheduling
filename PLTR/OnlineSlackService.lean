import PLTR.OnlineSlackBridge

namespace PLTR.Online

open OnlineSlack

private theorem mem_namedCMSAssignments {K : ℕ} {J : Input} {t : ℕ} {j : Task} :
    j ∈ namedCMSAssignments K J t ↔ ∃ a ∈ namedCMSActions K J t,
      a.job = j ∧ a.works = true ∧
        virtualCMSWork K j - (namedCMSState K J t j).remaining < j.demand := by
  simp only [namedCMSAssignments, List.mem_toFinset, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, hw, hd⟩, rfl⟩
    exact ⟨a, ha, rfl, hw, hd⟩
  · rintro ⟨a, ha, rfl, hw, hd⟩
    exact ⟨a, ⟨ha, hw, hd⟩, rfl⟩

private theorem remaining_anti (K : ℕ) (J : Input) (j : Task) :
    Antitone fun t => (namedCMSState K J t j).remaining :=
  antitone_nat_of_succ_le fun t => namedCMSState_succ_remaining_le K J t j

private theorem namedCMS_remains_zero {K : ℕ} {J : Input} {j : Task}
    {t u : ℕ} (ht : t ≤ u) (zero : (namedCMSState K J t j).remaining = 0) :
    (namedCMSState K J u j).remaining = 0 :=
  Nat.eq_zero_of_le_zero ((remaining_anti K J j ht).trans (Nat.le_of_eq zero))

private theorem remaining_deadline {K : ℕ} {J : Input} {H : ℕ} {j : Task}
    (valid : Valid J) (ends : EndsBy J H) (hj : j ∈ J)
    (successful : ∀ t ≤ H, namedCMSResult J t (namedCMSState K J t) ≠ none) :
    (namedCMSState K J j.deadline j).remaining = 0 := by
  let state (t : ℕ) := namedCMSState K J (j.release + t) j
  have hwindow : j.release + taskWindowLength j = j.deadline := by
    unfold taskWindowLength
    have := (valid j hj).2
    omega
  have done : (state (taskWindowLength j)).remaining = 0 := by
    apply cmsJob_complete_of_ticks
    · change (namedCMSState K J j.release j).total = _
      rw [namedCMSState_before_release le_rfl]
      apply CMSJobState.total_initial
      exact Nat.sub_le _ _
    · intro u hu hlive
      have hdeadline : j.release + u < j.deadline := by omega
      have hh : j.release + u ≤ H := hdeadline.le.trans (ends j hj)
      cases hs : namedCMSResult J (j.release + u) (namedCMSState K J (j.release + u)) with
      | none => exact False.elim (successful _ hh hs)
      | some actions =>
        have hjobs := (cmsDispatch_spec _ _ _ hs).1
        have hjlive := namedCMSRoster_mem.mpr ⟨hj, Nat.le_add_right _ _, hdeadline, hlive⟩
        rw [← hjobs] at hjlive
        obtain ⟨a, ha, hjob⟩ := List.mem_map.mp hjlive
        have hmem : a ∈ namedCMSActions K J (j.release + u) := namedCMSActions_of_some hs ▸ ha
        refine ⟨a.bucket, a.works, ?_, ?_⟩
        · simpa only [state, hjob] using namedCMSActions_works_iff hmem
        · simpa only [state, hjob, Nat.add_assoc] using namedCMSState_tick_of_mem hmem
    · intro u _ hz
      exact namedCMS_remains_zero (Nat.le_succ _) hz
  simpa only [state, hwindow] using done

private def realDone (K : ℕ) (J : Input) (t : ℕ) (j : Task) : ℕ :=
  min j.demand (virtualCMSWork K j - (namedCMSState K J t j).remaining)

private theorem realDone_succ (K : ℕ) (J : Input) (t : ℕ) (j : Task) :
    realDone K J (t + 1) j = realDone K J t j +
      (if j ∈ namedCMSAssignments K J t then 1 else 0) := by
  have hle : (namedCMSState K J t j).remaining ≤ virtualCMSWork K j :=
    remaining_anti K J j (Nat.zero_le t)
  by_cases he : ∃ a ∈ namedCMSActions K J t, a.job = j
  · obtain ⟨a, ha, rfl⟩ := he
    have hm : a.job ∈ namedCMSAssignments K J t ↔ a.works = true ∧
        virtualCMSWork K a.job - (namedCMSState K J t a.job).remaining < a.job.demand := by
      rw [mem_namedCMSAssignments]
      constructor
      · rintro ⟨b, hb, hj, hw, hd⟩
        have eq := List.inj_on_of_nodup_map (namedCMSActions_nodup_jobs K J t) hb ha hj
        exact ⟨eq ▸ hw, hd⟩
      · rintro ⟨hw, hd⟩
        exact ⟨a, ha, rfl, hw, hd⟩
    have hpos := (namedCMSRoster_mem.mp (namedCMSActions_dispatch_mem ha)).2.2.2
    unfold realDone
    rw [namedCMSState_tick_of_mem ha]
    simp only [hm]
    cases hw : a.works
    · simp [CMSJobState.tick]
    · simp only [true_and, CMSJobState.tick, ite_true]
      split <;> omega
  · have hn : j ∉ namedCMSAssignments K J t := by
      rintro h
      obtain ⟨a, ha, hj, _⟩ := mem_namedCMSAssignments.mp h
      exact he ⟨a, ha, hj⟩
    unfold realDone
    rw [namedCMSState_unchanged_without_action (fun a ha h => he ⟨a, ha, h⟩)]
    simp [hn]

private theorem realDone_eq (K : ℕ) (J : Input) (t : ℕ) (j : Task) :
    ((Finset.range t).filter fun u => j ∈ namedCMSAssignments K J u).card = realDone K J t j := by
  induction t with
  | zero => simp [realDone, namedCMSState, namedCMSInitial, CMSJobState.initial, virtualCMSWork]
  | succ t ih =>
    rw [realDone_succ, ← ih, Finset.range_add_one]
    by_cases h : j ∈ namedCMSAssignments K J t <;>
      simp [h, Finset.filter_insert, Finset.card_insert_of_notMem]

theorem namedCMSPolicy_serves {K : ℕ} {J : Input} {H : ℕ}
    (valid : Valid J) (ends : EndsBy J H)
    (successful : ∀ t ≤ H, namedCMSResult J t (namedCMSState K J t) ≠ none) :
    Serves J H (execute (namedCMSPolicy K) J) := by
  constructor
  · intro t _ j hj
    rw [execute_namedCMSPolicy] at hj
    obtain ⟨a, ha, rfl, _⟩ := mem_namedCMSAssignments.mp hj
    obtain ⟨hm, hr, hd, _⟩ := namedCMSRoster_mem.mp (namedCMSActions_dispatch_mem ha)
    exact ⟨hm, hr, hd⟩
  · intro j hj
    simp only [execute_namedCMSPolicy, realDone_eq, realDone,
      namedCMS_remains_zero (ends j hj) (remaining_deadline valid ends hj successful), Nat.sub_zero]
    apply min_eq_left
    have h := roundedLaxity_le K (taskLaxity j)
    have hv := (valid j hj).2
    unfold taskLaxity at h
    unfold virtualCMSWork taskLaxity
    omega

theorem namedCMSPolicy_fits (K : ℕ) (J : Input) (H : ℕ) :
    Fits H (K - 1) (execute (namedCMSPolicy K) J) := by
  intro t _
  rw [execute_namedCMSPolicy]
  cases hs : namedCMSResult J t (namedCMSState K J t) with
  | none => simp [namedCMSAssignments, namedCMSActions, hs]
  | some actions =>
    let work := actions.filter CMSAction.works
    have eq := cmsDispatch_working_ranks _ _ _ hs
    have hwork : work.length ≤ K - 1 := by
      by_contra hh
      have hpos : 0 < work.length := by omega
      have hr : work.length - 1 ∈ List.range' 0 work.length := List.mem_range'_1.mpr ⟨by omega, by omega⟩
      change work.map (fun a => a.bucket.val) = _ at eq
      rw [← eq] at hr
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hr
      obtain ⟨ham, haw⟩ := List.mem_filter.mp ha
      have hb := ((cmsDispatch_spec _ _ _ hs).2 a ham).2.2 haw
      omega
    apply le_trans (List.toFinset_card_le _)
    simp only [List.length_map, namedCMSActions_of_some hs]
    let gate (a : CMSAction Task K) := decide
      (virtualCMSWork K a.job - (namedCMSState K J t a.job).remaining < a.job.demand)
    change (actions.filter (fun a => a.works && gate a)).length ≤ K - 1
    have he : actions.filter (fun a => a.works && gate a) = work.filter gate := by
      simp only [work, List.filter_filter]
      congr 1
      funext a
      exact Bool.and_comm _ _
    rw [he]
    exact (List.length_filter_le _ _).trans hwork

/-- Integral-slot CMS serves the very-tight jobs with slack at least the
rounding quantum, given the machine upper bound. -/
theorem namedCMSPolicy_serves_tight {J : Input} {H m : ℕ} (hm : 0 < m)
    (valid : Valid J) (ends : EndsBy J H) {s : Assignment} (serves : Serves J H s) (fits : Fits H m s)
    (tight : ∀ j ∈ J, (12 * m) * taskLaxity j ≤ taskWindowLength j)
    (large : ∀ j ∈ J, 128 * (12 * m) ≤ taskLaxity j) :
    Serves J H (execute (namedCMSPolicy (128 * (12 * m))) J) ∧
      Fits H (128 * (12 * m) - 1) (execute (namedCMSPolicy (128 * (12 * m))) J) :=
  ⟨namedCMSPolicy_serves valid ends (namedCMS_ne_none hm valid ends serves fits tight large),
    namedCMSPolicy_fits _ _ _⟩

end PLTR.Online

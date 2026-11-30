import PLTR.OnlineEncoding
import PLTR.OnlineSlackExecution
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort

namespace PLTR.Online

open OnlineSlack

/-- Input-independent tie-breaking by the full task key. -/
abbrev CMSPriority := ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))

def cmsPriority (j : Task) : CMSPriority :=
  toLex (j.release, toLex (j.name, toLex (j.deadline, j.demand)))

theorem cmsPriority_injective : Function.Injective cmsPriority := by
  intro a b he
  obtain ⟨hrelease, ht⟩ := Prod.mk.inj (toLex.injective he)
  obtain ⟨hname, ht'⟩ := Prod.mk.inj (toLex.injective ht)
  obtain ⟨hdeadline, hdemand⟩ := Prod.mk.inj (toLex.injective ht')
  cases a
  cases b
  simp_all

theorem release_le_of_cmsPriority_le {j x : Task} (h : cmsPriority j ≤ cmsPriority x) :
    j.release ≤ x.release :=
  (Prod.Lex.toLex_le_toLex'.mp h).1

@[instance_reducible] private def reverseCMSOrder : LinearOrder Task :=
  LinearOrder.lift' (fun j => (show CMSPriorityᵒᵈ from cmsPriority j)) cmsPriority_injective

def taskLaxity (j : Task) : ℕ := j.deadline - j.release - j.demand

def virtualCMSWork (K : ℕ) (j : Task) : ℕ :=
  j.deadline - j.release - roundedLaxity K (taskLaxity j)

def namedCMSInitial (K : ℕ) (j : Task) : CMSJobState K :=
  CMSJobState.initial K (j.deadline - j.release) (taskLaxity j)

def namedCMSRoster {K : ℕ} (J : Input) (t : ℕ) (state : Task → CMSJobState K) : List Task :=
  letI := reverseCMSOrder
  ((visible J t).filter fun j => t < j.deadline ∧ 0 < (state j).remaining).sort

theorem namedCMSRoster_mem {K : ℕ} {J : Input} {t : ℕ} {state : Task → CMSJobState K}
    {j : Task} : j ∈ namedCMSRoster J t state ↔
      j ∈ J ∧ j.release ≤ t ∧ t < j.deadline ∧ 0 < (state j).remaining := by
  let := reverseCMSOrder
  rw [← List.mem_toFinset, namedCMSRoster, Finset.sort_toFinset]
  simp [visible, and_assoc]

theorem namedCMSRoster_ordered {K : ℕ} (J : Input) (t : ℕ) (state : Task → CMSJobState K) :
    (namedCMSRoster J t state).Pairwise (fun a b => cmsPriority b < cmsPriority a) := by
  let := reverseCMSOrder
  exact (Finset.sortedLT_sort _).pairwise

/-- Applying a recorded action to a job's own state. Missing jobs are
unchanged, including unreleased and completed jobs. -/
def namedCMSTick {K : ℕ} (state : Task → CMSJobState K)
    (actions : List (CMSAction Task K)) (j : Task) : CMSJobState K :=
  match actions.find? (fun a => a.job == j) with
  | none => state j
  | some a => (state j).tick a.bucket a.works

def namedCMSResult {K : ℕ} (J : Input) (t : ℕ) (state : Task → CMSJobState K) :
    Option (List (CMSAction Task K)) :=
  cmsDispatch state (namedCMSRoster J t state) 0

/-- Replay on named tasks. The roster only inspects jobs visible in its
own slot, so replay on a released prefix gives the same past dispatch. -/
def namedCMSState (K : ℕ) (J : Input) : ℕ → Task → CMSJobState K
  | 0 => namedCMSInitial K
  | t + 1 =>
    let prior := namedCMSState K J t
    namedCMSTick prior ((namedCMSResult J t prior).getD [])

def namedCMSActions (K : ℕ) (J : Input) (t : ℕ) : List (CMSAction Task K) :=
  (namedCMSResult J t (namedCMSState K J t)).getD []

/-- A working virtual job contributes real service only until its
original demand has been met. Its virtual execution continues separately. -/
def namedCMSAssignments (K : ℕ) (J : Input) (t : ℕ) : Input :=
  let work := (namedCMSActions K J t).filter fun (a : CMSAction Task K) => a.works &&
    decide (virtualCMSWork K a.job - (namedCMSState K J t a.job).remaining < a.job.demand)
  (work.map CMSAction.job).toFinset

/-- Online CMS sees stable task names, never the offline enumeration or
the eventual time horizon. -/
def namedCMSPolicy (K : ℕ) : Policy Input :=
  fun t seen => namedCMSAssignments K seen t

private theorem namedCMSState_congr_visible (K : ℕ) (J J' : Input)
    (t : ℕ) (same : ∀ u < t, visible J u = visible J' u) :
    namedCMSState K J t = namedCMSState K J' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [namedCMSState, namedCMSState, ih (fun u hu => same u (by omega))]
    simp only [namedCMSResult, namedCMSRoster, same t (by omega)]

/-- Replaying against the whole input is equivalent to online execution. -/
theorem execute_namedCMSPolicy (K : ℕ) (J : Input) (t : ℕ) :
    execute (namedCMSPolicy K) J t = namedCMSAssignments K J t := by
  have same (u : ℕ) (hu : u ≤ t) : visible (visible J t) u = visible J u := by
    ext j
    simp only [visible, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hj, _⟩, hr⟩
      exact ⟨hj, hr⟩
    · rintro ⟨hj, hr⟩
      exact ⟨⟨hj, hr.trans hu⟩, hr⟩
  simp only [execute, namedCMSPolicy, namedCMSAssignments, namedCMSActions]
  rw [namedCMSState_congr_visible K (visible J t) J t (fun u hu => same u hu.le)]
  simp only [namedCMSResult, namedCMSRoster, same t le_rfl]


private theorem namedCMSRoster_nodup {K : ℕ} (J : Input) (t : ℕ)
    (state : Task → CMSJobState K) : (namedCMSRoster J t state).Nodup := by
  let _ := reverseCMSOrder
  exact Finset.sort_nodup _ _

theorem namedCMSActions_of_some {K : ℕ} {J : Input} {t : ℕ}
    {actions : List (CMSAction Task K)}
    (h : namedCMSResult J t (namedCMSState K J t) = some actions) :
    namedCMSActions K J t = actions := by simp [namedCMSActions, h]

theorem namedCMSActions_dispatch_mem {K : ℕ} {J : Input} {t : ℕ}
    {a : CMSAction Task K} (ha : a ∈ namedCMSActions K J t) :
    a.job ∈ namedCMSRoster J t (namedCMSState K J t) := by
  cases hs : namedCMSResult J t (namedCMSState K J t) with
  | none => simp [namedCMSActions, hs] at ha
  | some acts =>
    rw [namedCMSActions_of_some hs] at ha
    have heq := (cmsDispatch_spec _ _ _ hs).1
    exact heq ▸ List.mem_map_of_mem ha

theorem namedCMSActions_nodup_jobs (K : ℕ) (J : Input) (t : ℕ) :
    ((namedCMSActions K J t).map CMSAction.job).Nodup := by
  cases hs : namedCMSResult J t (namedCMSState K J t) with
  | none => simp [namedCMSActions, hs]
  | some acts =>
    rw [namedCMSActions_of_some hs, (cmsDispatch_spec _ _ _ hs).1]
    exact namedCMSRoster_nodup _ _ _

theorem namedCMSActions_works_iff {K : ℕ} {J : Input} {t : ℕ}
    {a : CMSAction Task K} (ha : a ∈ namedCMSActions K J t) :
    a.works = true ↔ (namedCMSState K J t a.job).budget a.bucket = 0 := by
  cases hs : namedCMSResult J t (namedCMSState K J t) with
  | none => simp [namedCMSActions, hs] at ha
  | some acts =>
    rw [namedCMSActions_of_some hs] at ha
    exact ((cmsDispatch_spec _ _ _ hs).2 a ha).2.1

private theorem found_action_unique {K : ℕ} {actions : List (CMSAction Task K)}
    {a : CMSAction Task K} (hn : (actions.map CMSAction.job).Nodup) (ha : a ∈ actions) :
    actions.find? (fun x => x.job == a.job) = some a := by
  cases hf : actions.find? (fun x => x.job == a.job) with
  | none =>
    exfalso
    exact (List.find?_eq_none.mp hf a ha) (beq_self_eq_true _)
  | some x =>
    have he := beq_iff_eq.mp (List.find?_some (p := fun (x : CMSAction Task K) => x.job == a.job) hf)
    exact congrArg some (List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some hf) ha he)

theorem namedCMSState_tick_of_mem {K : ℕ} {J : Input} {t : ℕ}
    {a : CMSAction Task K} (ha : a ∈ namedCMSActions K J t) :
    namedCMSState K J (t + 1) a.job =
      (namedCMSState K J t a.job).tick a.bucket a.works := by
  change namedCMSTick (namedCMSState K J t) (namedCMSActions K J t) a.job = _
  simp [namedCMSTick, found_action_unique (namedCMSActions_nodup_jobs K J t) ha]

theorem namedCMSState_unchanged_without_action {K : ℕ} {J : Input} {t : ℕ} {j : Task}
    (hn : ∀ a ∈ namedCMSActions K J t, a.job ≠ j) :
    namedCMSState K J (t + 1) j = namedCMSState K J t j := by
  change namedCMSTick (namedCMSState K J t) (namedCMSActions K J t) j = _
  have hf : (namedCMSActions K J t).find? (fun a => a.job == j) = none :=
    List.find?_eq_none.mpr fun a ha h => hn a ha (beq_iff_eq.mp h)
  simp [namedCMSTick, hf]

theorem namedCMSState_before_release {K : ℕ} {J : Input} {j : Task} {t : ℕ}
    (ht : t ≤ j.release) : namedCMSState K J t j = namedCMSInitial K j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [namedCMSState_unchanged_without_action (by
      intro a ha he
      have hrel := (namedCMSRoster_mem.mp (namedCMSActions_dispatch_mem ha)).2.1
      rw [he] at hrel
      omega)]
    exact ih (Nat.le_of_succ_le ht)

theorem namedCMSState_succ_remaining_le (K : ℕ) (J : Input) (t : ℕ) (j : Task) :
    (namedCMSState K J (t + 1) j).remaining ≤ (namedCMSState K J t j).remaining := by
  by_cases he : ∃ a ∈ namedCMSActions K J t, a.job = j
  · obtain ⟨a, ha, rfl⟩ := he
    rw [namedCMSState_tick_of_mem ha]
    apply CMSJobState.tick_remaining_le
  · rw [namedCMSState_unchanged_without_action (fun a ha h => he ⟨a, ha, h⟩)]


/-- The budget step is precisely one if the dispatch records a delay at
that rank, and zero otherwise. -/
theorem namedCMSState_budget_step {K : ℕ} {J : Input} {t : ℕ} (j : Task) (i : Fin K) :
    (namedCMSState K J (t + 1) j).budget i +
      (if (namedCMSActions K J t).any (fun a => a.job == j && a.bucket == i && !a.works)
        then 1 else 0) = (namedCMSState K J t j).budget i := by
  by_cases he : ∃ a ∈ namedCMSActions K J t, a.job = j
  · obtain ⟨a, ha, rfl⟩ := he
    have htest :
        (namedCMSActions K J t).any (fun x => x.job == a.job && x.bucket == i && !x.works) =
          (a.bucket == i && !a.works) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨x, hx, ⟨hjob, hi⟩, hw⟩
        have eq := List.inj_on_of_nodup_map (namedCMSActions_nodup_jobs K J t) hx ha hjob
        exact ⟨eq ▸ hi, eq ▸ hw⟩
      · rintro ⟨hi, hw⟩
        exact ⟨a, ha, ⟨rfl, hi⟩, hw⟩
    rw [namedCMSState_tick_of_mem ha, htest]
    cases hw : a.works
    · have hne : (namedCMSState K J t a.job).budget a.bucket ≠ 0 := by
        have hmatch := namedCMSActions_works_iff ha
        simpa [hw] using hmatch
      by_cases hi : i = a.bucket
      · subst i
        simp [CMSJobState.tick, Function.update]
        omega
      · simp [CMSJobState.tick, hi, Ne.symm hi]
    · simp [CMSJobState.tick]
  · rw [namedCMSState_unchanged_without_action (fun a ha h => he ⟨a, ha, h⟩)]
    have hz : (namedCMSActions K J t).any (fun a => a.job == j && a.bucket == i && !a.works) =
        false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨a, ha, ⟨hf, _⟩, _⟩ := h
      exact he ⟨a, ha, hf⟩
    simp [hz]

end PLTR.Online

import PLTR.OnlineBands

open scoped BigOperators

namespace PLTR.Online

/-- Every missed SJF job gives a set of missed slots and a collection of
interfering jobs whose windows are confined to a fivefold enlargement. -/
structure SJFObstruction (J : Input) (machines : ℕ) where
  victim : Task
  victim_mem : victim ∈ J
  missed : Finset ℕ
  inside : missed ⊆ Finset.Ico victim.release victim.deadline
  missed_volume : victim.deadline - victim.release - victim.demand < missed.card
  blocking : Input
  blocking_subset : blocking ⊆ J
  each_ply : ∀ t ∈ missed, machines ≤
    (blocking.filter fun j => j.release ≤ t ∧ t < j.deadline).card
  outer : ∀ j ∈ blocking,
    victim.release - 2 * (victim.deadline - victim.release) ≤ j.release ∧
      j.deadline ≤ victim.deadline + 2 * (victim.deadline - victim.release)

theorem exists_sjfObstruction {J : Input} {H machines : ℕ}
    (valid : Valid J) (ends : EndsBy J H)
    (tight : ∀ j ∈ J, j.deadline - j.release ≤ 2 * j.demand)
    (misses : ¬ Serves J H (execute (sjf machines) J)) :
    Nonempty (SJFObstruction J machines) := by
  classical
  let s := prioritySchedule Task.demand machines J
  have scheduleEq : execute (sjf machines) J = s :=
    funext (execute_priorityPolicy Task.demand machines J)
  rw [scheduleEq] at misses
  have unpaid : ∃ j ∈ J, priorityDone Task.demand machines J H j < j.demand := by
    by_contra! none
    apply misses
    constructor
    · intro t _ j member
      have h := prioritySchedule_pending member
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro j member
      rw [← priorityDone_eq_card]
      exact le_antisymm (priorityDone_le_demand _ _ _ _ _) (none j member)
  obtain ⟨j, jMem, short⟩ := unpaid
  let W := Finset.Ico j.release j.deadline
  let T := W.filter fun t => j ∉ s t
  let G := T.biUnion s
  have missedCount : j.deadline - j.release - j.demand < T.card := by
    have workSlots : ((Finset.range H).filter fun t => j ∈ s t) = W.filter fun t => j ∈ s t := by
      ext t
      constructor
      · intro member
        have hj := (Finset.mem_filter.mp member).2
        have info := prioritySchedule_pending hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨info.2.1, info.2.2.1⟩, hj⟩
      · intro member
        obtain ⟨window, busy⟩ := Finset.mem_filter.mp member
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((Finset.mem_Ico.mp window).2.trans_le (ends j jMem)), busy⟩
    rw [priorityDone_eq_card, workSlots] at short
    have split := Finset.card_filter_add_card_filter_not (s := W) (fun t => j ∈ s t)
    change (W.filter fun t => j ∈ s t).card + T.card = W.card at split
    rw [show W.card = j.deadline - j.release from Nat.card_Ico _ _] at split
    have positive := (valid j jMem).1
    have enough := (valid j jMem).2
    omega
  have omitted (t : ℕ) (ht : t ∈ T) :
      (s t).card = machines ∧ ∀ i ∈ s t, i.demand ≤ j.demand := by
    obtain ⟨hw, idle⟩ := Finset.mem_filter.mp ht
    obtain ⟨released, deadline⟩ := Finset.mem_Ico.mp hw
    have time : t ≤ H := deadline.le.trans (ends j jMem)
    exact prioritySchedule_delays jMem released deadline
      (((priorityDone_mono _ _ _ _) time).trans_lt short) idle
  refine ⟨⟨j, jMem, T, Finset.filter_subset _ _, missedCount, G, ?_, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨t, _, executes⟩ := Finset.mem_biUnion.mp hi
    exact (prioritySchedule_pending executes).1
  · intro t ht
    rw [← (omitted t ht).1]
    apply Finset.card_le_card
    intro i hi
    have info := prioritySchedule_pending hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, ht, hi⟩, info.2.1, info.2.2.1⟩
  · intro i hi
    obtain ⟨t, ht, executes⟩ := Finset.mem_biUnion.mp hi
    have shortJob := (omitted t ht).2 i executes
    have info := prioritySchedule_pending executes
    obtain ⟨released, due⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
    have len : i.deadline - i.release ≤ 2 * (j.deadline - j.release) := by
      have demandLe : j.demand ≤ j.deadline - j.release := by
        have := (valid j jMem).2
        omega
      have small := tight i info.1
      omega
    have iRelease := info.2.1
    have iBefore := info.2.2.1
    exact ⟨by omega, by omega⟩

/-- The obstruction produced by a missed SJF job lies in an outer slot set
of cardinality at most five times the victim's window length. -/
def SJFObstruction.outerSlots {J : Input} {machines : ℕ} (h : SJFObstruction J machines) :
    Finset ℕ :=
  Finset.Ico (h.victim.release - 2 * (h.victim.deadline - h.victim.release))
    (h.victim.deadline + 2 * (h.victim.deadline - h.victim.release))

theorem SJFObstruction.window_subset_outer {J : Input} {machines : ℕ}
    (h : SJFObstruction J machines) {i : Task} (member : i ∈ h.blocking) :
    Finset.Ico i.release i.deadline ⊆ h.outerSlots := by
  intro t ht
  obtain ⟨release, deadline⟩ := Finset.mem_Ico.mp ht
  exact Finset.mem_Ico.mpr ⟨(h.outer i member).1.trans release, deadline.trans_le (h.outer i member).2⟩

theorem SJFObstruction.card_outerSlots_le {J : Input} {machines : ℕ}
    (h : SJFObstruction J machines) :
    h.outerSlots.card ≤ 5 * (h.victim.deadline - h.victim.release) := by
  unfold SJFObstruction.outerSlots
  rw [Nat.card_Ico]
  by_cases ordered : h.victim.release ≤ h.victim.deadline
  · omega
  · have zero : h.victim.deadline - h.victim.release = 0 := by omega
    rw [zero]
    omega

end PLTR.Online

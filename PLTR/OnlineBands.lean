import PLTR.OnlineComposition
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

open scoped BigOperators

namespace PLTR.Online

private abbrev PriorityKey := ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)))

private def priorityKey (rank : Task → ℕ) (j : Task) : PriorityKey :=
  toLex (rank j, toLex (j.name, toLex (j.release, toLex (j.deadline, j.demand))))

private theorem priorityKey_injective (rank : Task → ℕ) : Function.Injective (priorityKey rank) := by
  intro a b h
  have data := congrArg (fun k : PriorityKey => (ofLex k).2) h
  change toLex (a.name, toLex (a.release, toLex (a.deadline, a.demand))) =
    toLex (b.name, toLex (b.release, toLex (b.deadline, b.demand))) at data
  have raw := toLex.injective data
  obtain ⟨name, rest⟩ := Prod.mk.inj raw
  obtain ⟨release, rest⟩ := Prod.mk.inj (toLex.injective rest)
  obtain ⟨deadline, demand⟩ := Prod.mk.inj (toLex.injective rest)
  cases a
  cases b
  simp_all

@[instance_reducible] private def priorityOrder (rank : Task → ℕ) : LinearOrder Task :=
  LinearOrder.lift' (priorityKey rank) (priorityKey_injective rank)

private def priorityList (rank : Task → ℕ) (available : Input) : List Task :=
  letI := priorityOrder rank
  available.sort

/-- Dispatch up to the first `machines` pending jobs in priority order. -/
def selectPriority (rank : Task → ℕ) (machines : ℕ) (available : Input) : Input :=
  ((priorityList rank available).take machines).toFinset

theorem selectPriority_subset (rank : Task → ℕ) (machines : ℕ) (available : Input) :
    selectPriority rank machines available ⊆ available := by
  intro j hj
  have inSort := List.mem_of_mem_take (List.mem_toFinset.mp hj)
  have sorted : (priorityList rank available).toFinset = available := by
    let _ := priorityOrder rank
    exact Finset.sort_toFinset _ _
  rw [← sorted]
  exact List.mem_toFinset.mpr inSort

theorem selectPriority_card (rank : Task → ℕ) (machines : ℕ) (available : Input) :
    (selectPriority rank machines available).card = min machines available.card := by
  let _ := priorityOrder rank
  rw [selectPriority, priorityList, List.toFinset_card_of_nodup (Finset.sort_nodup _ _).take,
    List.length_take, Finset.length_sort]

theorem selectPriority_of_pending_omitted (rank : Task → ℕ) (machines : ℕ) (available : Input)
    {j : Task} (pending : j ∈ available) (omitted : j ∉ selectPriority rank machines available) :
    (selectPriority rank machines available).card = machines ∧
      ∀ i ∈ selectPriority rank machines available, rank i ≤ rank j := by
  let _ := priorityOrder rank
  let sorted := priorityList rank available
  have complete : sorted.toFinset = available := Finset.sort_toFinset _ _
  have jIn : j ∈ sorted := List.mem_toFinset.mp (complete.symm ▸ pending)
  have omittedTake : j ∉ sorted.take machines := fun h => omitted (List.mem_toFinset.mpr h)
  have jAfter : j ∈ sorted.drop machines := by
    rw [← List.take_append_drop machines sorted, List.mem_append] at jIn
    exact jIn.resolve_left omittedTake
  have machinesLe : machines ≤ available.card := by
    by_contra! lt
    have sortedLen : sorted.length = available.card := Finset.length_sort _
    have empty : sorted.drop machines = [] :=
      List.drop_eq_nil_of_le (sortedLen ▸ lt.le)
    simp [empty] at jAfter
  refine ⟨(selectPriority_card _ _ _).trans (min_eq_left machinesLe), ?_⟩
  intro i member
  have before : i ∈ sorted.take machines := List.mem_toFinset.mp member
  have ordered : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have order := ordered.rel_of_mem_take_of_mem_drop before jAfter
  change priorityKey rank i ≤ priorityKey rank j at order
  exact (Prod.Lex.toLex_le_toLex'.mp order).1

/-- The dispatch step depends on released unfinished jobs only. -/
def dispatchPending (J : Input) (t : ℕ) (done : Task → ℕ) : Input :=
  (visible J t).filter fun j => t < j.deadline ∧ done j < j.demand

def priorityDone (rank : Task → ℕ) (machines : ℕ) (J : Input) : ℕ → Task → ℕ
  | 0 => fun _ => 0
  | t + 1 =>
    let done := priorityDone rank machines J t
    let chosen := selectPriority rank machines (dispatchPending J t done)
    fun j => done j + if j ∈ chosen then 1 else 0

def prioritySchedule (rank : Task → ℕ) (machines : ℕ) (J : Input) (t : ℕ) : Input :=
  selectPriority rank machines (dispatchPending J t (priorityDone rank machines J t))

/-- An online policy recomputes the priority dispatch from the revealed jobs.
Unrevealed jobs cannot affect any of the already elapsed slots. -/
def priorityPolicy (rank : Task → ℕ) (machines : ℕ) : Policy Input :=
  fun t seen => prioritySchedule rank machines seen t

private theorem priorityDone_congr_visible (rank : Task → ℕ) (machines : ℕ) (J K : Input)
    (t : ℕ) (same : ∀ u < t, visible J u = visible K u) :
    priorityDone rank machines J t = priorityDone rank machines K t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [priorityDone, priorityDone, ih (fun u hu => same u (by omega))]
    simp only [dispatchPending, same t (by omega)]
    rfl

theorem execute_priorityPolicy (rank : Task → ℕ) (machines : ℕ) (J : Input) (t : ℕ) :
    execute (priorityPolicy rank machines) J t = prioritySchedule rank machines J t := by
  have same (u : ℕ) (hu : u ≤ t) : visible (visible J t) u = visible J u := by
    ext j
    simp only [visible, Finset.mem_filter]
    constructor
    · rintro ⟨⟨member, _⟩, released⟩
      exact ⟨member, released⟩
    · rintro ⟨member, released⟩
      exact ⟨⟨member, released.trans hu⟩, released⟩
  simp only [execute, priorityPolicy, prioritySchedule]
  rw [priorityDone_congr_visible rank machines (visible J t) J t (fun u hu => same u hu.le)]
  simp only [dispatchPending, same t le_rfl]

theorem prioritySchedule_pending {rank : Task → ℕ} {machines : ℕ} {J : Input}
    {t : ℕ} {j : Task} (chosen : j ∈ prioritySchedule rank machines J t) :
    j ∈ J ∧ j.release ≤ t ∧ t < j.deadline ∧ priorityDone rank machines J t j < j.demand := by
  have mem := selectPriority_subset _ _ _ chosen
  simp only [dispatchPending, visible, Finset.mem_filter] at mem
  exact ⟨mem.1.1, mem.1.2, mem.2⟩

theorem prioritySchedule_fits (rank : Task → ℕ) (machines : ℕ) (J : Input) (H : ℕ) :
    Fits H machines (execute (priorityPolicy rank machines) J) := by
  intro t _
  rw [execute_priorityPolicy, prioritySchedule, selectPriority_card]
  exact min_le_left _ _

@[simp] theorem priorityDone_succ (rank : Task → ℕ) (machines : ℕ) (J : Input)
    (t : ℕ) (j : Task) :
    priorityDone rank machines J (t + 1) j =
      priorityDone rank machines J t j + if j ∈ prioritySchedule rank machines J t then 1 else 0 :=
  rfl

theorem priorityDone_le_demand (rank : Task → ℕ) (machines : ℕ) (J : Input)
    (t : ℕ) (j : Task) : priorityDone rank machines J t j ≤ j.demand := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [priorityDone_succ]
    split
    · rename_i chosen
      have pending := (prioritySchedule_pending chosen).2.2.2
      omega
    · omega

theorem priorityDone_mono (rank : Task → ℕ) (machines : ℕ) (J : Input) (j : Task) :
    Monotone fun t => priorityDone rank machines J t j :=
  monotone_nat_of_le_succ (fun t => by rw [priorityDone_succ]; exact Nat.le_add_right ..)

theorem priorityDone_eq_card (rank : Task → ℕ) (machines : ℕ) (J : Input)
    (j : Task) (t : ℕ) :
    priorityDone rank machines J t j =
      ((Finset.range t).filter fun u => j ∈ prioritySchedule rank machines J u).card := by
  induction t with
  | zero => simp [priorityDone]
  | succ t ih =>
    rw [priorityDone_succ, ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

theorem prioritySchedule_delays {rank : Task → ℕ} {machines : ℕ} {J : Input}
    {t : ℕ} {j : Task} (member : j ∈ J) (released : j.release ≤ t) (deadline : t < j.deadline)
    (unfinished : priorityDone rank machines J t j < j.demand)
    (omitted : j ∉ prioritySchedule rank machines J t) :
    (prioritySchedule rank machines J t).card = machines ∧
      ∀ i ∈ prioritySchedule rank machines J t, rank i ≤ rank j := by
  apply selectPriority_of_pending_omitted _ _ _ ?_ omitted
  simp [dispatchPending, visible, member, released, deadline, unfinished]

/-- SJF with a fixed machine quota and a deterministic priority tie break. -/
abbrev sjf (machines : ℕ) : Policy Input := priorityPolicy Task.demand machines

/-- EDF with the same slotted dispatch semantics. -/
abbrev edf (machines : ℕ) : Policy Input := priorityPolicy Task.deadline machines

end PLTR.Online

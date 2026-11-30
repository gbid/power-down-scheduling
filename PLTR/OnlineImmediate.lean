import PLTR.OnlineComposition
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace PLTR.Online

/-- Execute each newly released task continuously on its own row, with no
idle power. The execution engine already supplies only released jobs. -/
def immediate : Policy PoweredAction :=
  fun t seen =>
    let jobs := seen.filter fun j => t < j.release + j.demand
    ⟨jobs, jobs.card⟩

@[simp] theorem mem_execute_immediate {J : Input} {t : ℕ} {j : Task} :
    j ∈ (execute immediate J t).jobs ↔
      j ∈ J ∧ j.release ≤ t ∧ t < j.release + j.demand := by
  simp [execute, immediate, visible, and_assoc]

/-- One private row per task, powered exactly during the task's execution. -/
def taskPower (j : Task) (t : ℕ) : ℕ :=
  if j.release ≤ t ∧ t < j.release + j.demand then 1 else 0

theorem immediate_serves {J : Input} {H : ℕ} (valid : Valid J) (ends : EndsBy J H) :
    Serves J H (fun t => (execute immediate J t).jobs) := by
  constructor
  · intro t _ j assigned
    obtain ⟨member, release, finishes⟩ := mem_execute_immediate.mp assigned
    exact ⟨member, release, finishes.trans_le (valid j member).2⟩
  · intro j member
    have span : (Finset.range H).filter (fun t => j ∈ (execute immediate J t).jobs) =
        Finset.Ico j.release (j.release + j.demand) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, mem_execute_immediate, member,
        true_and, Finset.mem_Ico]
      exact ⟨And.right, fun h => ⟨h.2.trans_le ((valid j member).2.trans (ends j member)), h⟩⟩
    rw [span, Nat.card_Ico]
    omega

theorem immediate_compatible (J : Input) (H : ℕ) :
    Compatible H (fun t => (execute immediate J t).jobs) (fun t => (execute immediate J t).on) :=
  fun _ _ => le_rfl

theorem execute_immediate_on (J : Input) (t : ℕ) :
    (execute immediate J t).on = ∑ j ∈ J, taskPower j t := by
  change ((execute immediate J t).jobs).card = _
  have desc : (execute immediate J t).jobs =
      J.filter fun j => j.release ≤ t ∧ t < j.release + j.demand := by
    ext j
    simp
  rw [desc, Finset.card_filter]
  rfl

theorem poweredTime_taskPower (j : Task) {H : ℕ} (ends : j.release + j.demand ≤ H) :
    poweredTime H (taskPower j) = j.demand := by
  unfold poweredTime taskPower
  rw [← Finset.card_filter]
  have span : (Finset.range H).filter (fun t => j.release ≤ t ∧ t < j.release + j.demand) =
      Finset.Ico j.release (j.release + j.demand) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨And.right, fun h => ⟨h.2.trans_le ends, h⟩⟩
  rw [span, Nat.card_Ico]
  omega

private theorem taskPower_wake (j : Task) (positive : 0 < j.demand) (t : ℕ) :
    taskPower j t - previous (taskPower j) t = if t = j.release then 1 else 0 := by
  cases t with
  | zero =>
    by_cases zero : j.release = 0
    · simp [taskPower, previous, zero, positive]
    · have notActive : ¬ (j.release ≤ 0 ∧ 0 < j.release + j.demand) := by omega
      simp only [taskPower, previous, ite_eq_right notActive, ite_eq_right (Ne.symm zero)]
  | succ t =>
    simp only [previous]
    by_cases wake : t + 1 = j.release
    · have active : j.release ≤ t + 1 ∧ t + 1 < j.release + j.demand := by omega
      have before : ¬ (j.release ≤ t ∧ t < j.release + j.demand) := by omega
      simp only [taskPower, ite_eq_left active, ite_eq_right before, ite_eq_left wake, Nat.sub_zero]
    · by_cases active : j.release ≤ t + 1 ∧ t + 1 < j.release + j.demand
      · have old : j.release ≤ t ∧ t < j.release + j.demand := by omega
        simp [taskPower, active, old, wake]
      · simp [taskPower, active, wake]

theorem wakes_taskPower (j : Task) {H : ℕ} (positive : 0 < j.demand)
    (ends : j.release + j.demand ≤ H) : wakes H (taskPower j) = 1 := by
  have released : j.release < H := by omega
  unfold wakes
  simp only [taskPower_wake j positive, Finset.sum_ite_eq', Finset.mem_range.mpr released, ite_true]

/-- Exact private-row cost of one immediate task. Normalizing the total
powered count can only reduce the wake charge. -/
theorem cost_taskPower (j : Task) (q : ℝ) {H : ℕ} (positive : 0 < j.demand)
    (ends : j.release + j.demand ≤ H) : cost q H (taskPower j) = j.demand + q := by
  simp [cost, poweredTime_taskPower j ends, wakes_taskPower j positive ends]

theorem immediate_cost_le {J : Input} {H : ℕ} (valid : Valid J) (ends : EndsBy J H)
    {q : ℝ} (price : 0 ≤ q) :
    cost q H (fun t => (execute immediate J t).on) ≤
      (∑ j ∈ J, (j.demand : ℝ)) + q * J.card := by
  simp only [execute_immediate_on]
  apply (cost_sum_le J q price H taskPower).trans
  apply le_of_eq
  calc
      (∑ j ∈ J, cost q H (taskPower j)) = ∑ j ∈ J, ((j.demand : ℝ) + q) := by
        apply Finset.sum_congr rfl
        intro j member
        exact cost_taskPower j q (valid j member).1 ((valid j member).2.trans (ends j member))
      _ = _ := by simp [Finset.sum_add_distrib, mul_comm]

theorem immediate_cost_le_work {J : Input} {H : ℕ} (valid : Valid J) (ends : EndsBy J H)
    {q : ℝ} (price : 0 ≤ q) :
    cost q H (fun t => (execute immediate J t).on) ≤
      (1 + q) * ∑ j ∈ J, (j.demand : ℝ) := by
  have jobs : (J.card : ℝ) ≤ ∑ j ∈ J, (j.demand : ℝ) := by
    calc
      (J.card : ℝ) = ∑ _ ∈ J, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j member => by exact_mod_cast (valid j member).1
  have charge := mul_le_mul_of_nonneg_left jobs price
  have bound := immediate_cost_le valid ends price
  rw [add_mul, one_mul]
  linarith

/-- Restrict immediate execution to jobs longer than one block. -/
def longImmediate (B : ℕ) : Policy PoweredAction :=
  onClass (fun j => decide (B < j.demand)) immediate

def longInput (J : Input) (B : ℕ) : Input :=
  J.filter fun j => decide (B < j.demand)

theorem execute_longImmediate (J : Input) (B t : ℕ) :
    execute (longImmediate B) J t = execute immediate (longInput J B) t :=
  execute_onClass _ _ _ _

theorem longImmediate_serves {J : Input} {H : ℕ} (B : ℕ) (valid : Valid J) (ends : EndsBy J H) :
    Serves (longInput J B) H (fun t => (execute (longImmediate B) J t).jobs) := by
  simp only [execute_longImmediate]
  exact immediate_serves (valid.subset (Finset.filter_subset _ _))
    (ends.subset (Finset.filter_subset _ _))

theorem longImmediate_compatible (J : Input) (H B : ℕ) :
    Compatible H (fun t => (execute (longImmediate B) J t).jobs)
      (fun t => (execute (longImmediate B) J t).on) := by
  simp only [execute_longImmediate]
  exact immediate_compatible _ _

theorem longImmediate_cost_le {J : Input} {H B : ℕ} (valid : Valid J) (ends : EndsBy J H)
    {q : ℝ} (price : 0 ≤ q) (priceBound : q ≤ (B : ℝ) + 1) :
    cost q H (fun t => (execute (longImmediate B) J t).on) ≤
      2 * ∑ j ∈ longInput J B, (j.demand : ℝ) := by
  simp only [execute_longImmediate]
  have sub : longInput J B ⊆ J := Finset.filter_subset _ _
  refine (immediate_cost_le (valid.subset sub) (ends.subset sub) price).trans ?_
  have wakes : q * (longInput J B).card ≤ ∑ j ∈ longInput J B, (j.demand : ℝ) := by
    calc
      _ = ∑ _ ∈ longInput J B, q := by simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j member
        have large : B < j.demand := of_decide_eq_true (Finset.mem_filter.mp member).2
        have cast : (B : ℝ) + 1 ≤ (j.demand : ℝ) := by exact_mod_cast Nat.succ_le_of_lt large
        exact priceBound.trans cast
  linarith

/-- Explicit machine labels, with all machines initially off. -/
abbrev LabelledPowerTrace (Label : Type*) := ℕ → Finset Label

def labelledPrevious {Label : Type*} (on : LabelledPowerTrace Label) : ℕ → Finset Label
  | 0 => ∅
  | t + 1 => on t

def labelledWakes {Label : Type*} [DecidableEq Label] (H : ℕ)
    (on : LabelledPowerTrace Label) : ℕ :=
  ∑ t ∈ Finset.range H, ((on t) \ labelledPrevious on t).card

noncomputable def labelledCost {Label : Type*} [DecidableEq Label] (q : ℝ) (H : ℕ)
    (on : LabelledPowerTrace Label) : ℝ :=
  poweredTime H (fun t => (on t).card) + q * labelledWakes H on

/-- At each slot, free migration permits the same jobs to use a prefix of
labels. Its wake-ups are no greater than those of arbitrary label choices. -/
theorem cost_card_le_labelledCost {Label : Type*} [DecidableEq Label] (q : ℝ)
    (price : 0 ≤ q) (H : ℕ) (on : LabelledPowerTrace Label) :
    cost q H (fun t => (on t).card) ≤ labelledCost q H on := by
  have bound : wakes H (fun t => (on t).card) ≤ labelledWakes H on := by
    unfold wakes labelledWakes
    apply Finset.sum_le_sum
    intro t _
    cases t
    · simp [previous, labelledPrevious]
    · exact Finset.le_card_sdiff _ _
  have boundR : (wakes H (fun t => (on t).card) : ℝ) ≤ labelledWakes H on := by exact_mod_cast bound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left boundR price)

/-- Prefix labels realize a powered-count trace at exactly its normalized cost. -/
theorem labelledCost_prefix (q : ℝ) (H : ℕ) (on : ℕ → ℕ) :
    labelledCost q H (fun t => Finset.range (on t)) = cost q H on := by
  have wakesEq : labelledWakes H (fun t => Finset.range (on t)) = wakes H on := by
    unfold labelledWakes wakes
    apply Finset.sum_congr rfl
    intro t _
    cases t with
    | zero => simp [labelledPrevious, previous]
    | succ t =>
      have eq : Finset.range (on (t + 1)) \ Finset.range (on t) =
          Finset.Ico (on t) (on (t + 1)) := by
        ext i
        simp [and_comm]
      simp [labelledPrevious, previous, eq, Nat.card_Ico]
  simp [labelledCost, cost, wakesEq, Finset.card_range]

/-- Under free migration the existence of a feasible trace below any cost
budget is identical for normalized counts and physical natural-number labels. -/
theorem labelled_budget_iff (J : Input) (H : ℕ) (q target : ℝ) (price : 0 ≤ q) :
    (∃ s on : _, Serves J H s ∧ Compatible H s (fun t => (on t : Finset ℕ).card) ∧
      labelledCost q H on ≤ target) ↔
    ∃ s on : _, Serves J H s ∧ Compatible H s on ∧ cost q H on ≤ target := by
  constructor
  · rintro ⟨s, on, served, compatible, within⟩
    exact ⟨s, _, served, compatible, (cost_card_le_labelledCost q price H on).trans within⟩
  · rintro ⟨s, on, served, compatible, within⟩
    exact ⟨s, fun t => Finset.range (on t), served,
      by simpa using compatible, (labelledCost_prefix q H on).symm ▸ within⟩

/-- The common optimum is unchanged if processors carry individual labels. -/
theorem labelled_isLeast_iff (J : Input) (H : ℕ) (q best : ℝ) (price : 0 ≤ q) :
    IsLeast {v : ℝ | ∃ (s : Assignment) (on : LabelledPowerTrace ℕ), Serves J H s ∧
      Compatible H s (fun t => (on t).card) ∧ labelledCost q H on = v} best ↔
    IsLeast {v : ℝ | ∃ (s : Assignment) (on : ℕ → ℕ), Serves J H s ∧
      Compatible H s on ∧ cost q H on = v} best := by
  constructor
  · rintro ⟨⟨s, p, served, compatible, value⟩, least⟩
    have norm : cost q H (fun t => (p t).card) = best := by
      apply le_antisymm ((cost_card_le_labelledCost q price H p).trans value.le)
      apply least
      exact ⟨s, fun t => Finset.range (p t).card, served, by simpa using compatible, labelledCost_prefix q H _⟩
    refine ⟨⟨s, _, served, compatible, norm⟩, ?_⟩
    rintro _ ⟨s', on, hserved, hcompat, v⟩
    exact least ⟨s', fun t => Finset.range (on t), hserved, by simpa using hcompat,
      (labelledCost_prefix q H on).trans v⟩
  · rintro ⟨⟨s, on, served, compatible, value⟩, least⟩
    refine ⟨⟨s, fun t => Finset.range (on t), served, by simpa using compatible,
      (labelledCost_prefix q H on).trans value⟩, ?_⟩
    rintro _ ⟨s', p, hserved, hcompat, v⟩
    exact (least ⟨s', _, hserved, hcompat, rfl⟩).trans
      ((cost_card_le_labelledCost q price H p).trans v.le)

/-- A physically distinct row is powered only for its own immediate job. -/
def immediateLabelledPower (J : Input) : LabelledPowerTrace Task :=
  fun t => (execute immediate J t).jobs

theorem labelledCost_immediate {J : Input} {H : ℕ} (valid : Valid J) (ends : EndsBy J H)
    (q : ℝ) :
    labelledCost q H (immediateLabelledPower J) =
      (∑ j ∈ J, (j.demand : ℝ)) + q * J.card := by
  have wakeSet (t : ℕ) :
      immediateLabelledPower J t \ labelledPrevious (immediateLabelledPower J) t =
        J.filter (fun j => j.release = t) := by
    ext j
    cases t with
    | zero =>
      simp only [immediateLabelledPower, labelledPrevious, Finset.sdiff_empty,
        mem_execute_immediate, Finset.mem_filter]
      constructor
      · rintro ⟨member, released, _⟩
        exact ⟨member, Nat.eq_zero_of_le_zero released⟩
      · rintro ⟨member, released⟩
        exact ⟨member, released.le, by have pos := (valid j member).1; omega⟩
    | succ t =>
      simp only [immediateLabelledPower, labelledPrevious, Finset.mem_sdiff,
        mem_execute_immediate, Finset.mem_filter]
      constructor
      · rintro ⟨⟨member, released, beforeEnd⟩, off⟩
        refine ⟨member, ?_⟩
        by_contra ne
        exact off ⟨member, by omega, by omega⟩
      · rintro ⟨member, released⟩
        exact ⟨⟨member, released.le, by have pos := (valid j member).1; omega⟩,
          fun before => by have := before.2.1; omega⟩
  have totalWakes : labelledWakes H (immediateLabelledPower J) = J.card := by
    unfold labelledWakes
    simp only [wakeSet, Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j ∈ J, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j member
        have release : j.release < H := by
          have positive := (valid j member).1
          have endBound := (valid j member).2.trans (ends j member)
          omega
        simp only [Finset.sum_ite_eq, Finset.mem_range.mpr release, ite_true]
      _ = _ := by simp
  have time : poweredTime H (fun t => (immediateLabelledPower J t).card) =
      ∑ j ∈ J, j.demand := (immediate_serves valid ends).volume_eq_work.symm
  simp [labelledCost, totalWakes, time, Nat.cast_sum]

end PLTR.Online

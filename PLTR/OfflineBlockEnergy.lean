import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace PLTR.OfflineBlockEnergy

/-- Busy and powered processor counts at a slot. -/
structure Counts where
  busy : ℤ
  powered : ℤ

/-- Idle powered slots, excluding the fully busy anchor to the right. -/
def idle : List Counts → ℤ
  | [] => 0
  | s :: slots => (s.powered - s.busy) + idle slots

/-- Positive rises of the powered count, through the right anchor at level two. -/
def wakes (previous : ℤ) : List Counts → ℤ
  | [] => max 0 (2 - previous)
  | s :: slots => max 0 (s.powered - previous) + wakes s.powered slots

/-- Minimum busy count, capped at the two-processor capacity.
The empty block has minimum two by convention. -/
def minBusy : List Counts → ℤ
  | [] => 2
  | s :: slots => min s.busy (minBusy slots)

/-- The right anchor forces at least the net increase from the previous count. -/
theorem wakes_ge_net_rise (previous : ℤ) (slots : List Counts) :
    2 - previous ≤ wakes previous slots := by
  induction slots generalizing previous with
  | nil =>
    exact le_max_right _ _
  | cons s slots ih =>
    have hrise : s.powered - previous ≤ max 0 (s.powered - previous) :=
      le_max_right _ _
    have hrest := ih s.powered
    simp only [wakes]
    omega

theorem wakes_nonneg (previous : ℤ) (slots : List Counts) :
    0 ≤ wakes previous slots := by
  induction slots generalizing previous with
  | nil =>
    exact le_max_left _ _
  | cons s slots ih =>
    exact add_nonneg (le_max_left _ _) (ih s.powered)

theorem idle_nonneg (slots : List Counts)
    (hcompatible : ∀ s ∈ slots, s.busy ≤ s.powered) : 0 ≤ idle slots := by
  induction slots with
  | nil => simp [idle]
  | cons s slots ih =>
    have hs := hcompatible s (by simp)
    have htail := ih fun t ht => hcompatible t (List.mem_cons_of_mem s ht)
    simp only [idle]
    omega

/-- Idle slots and positive powered-count rises pay the charge of a block,
starting at any previous powered count and ending at the right anchor. -/
theorem block_overhead (previous : ℤ) (slots : List Counts)
    (hcompatible : ∀ s ∈ slots, s.busy ≤ s.powered) :
    2 - minBusy slots ≤ idle slots + wakes previous slots := by
  induction slots generalizing previous with
  | nil =>
    simpa [minBusy, idle] using wakes_nonneg previous []
  | cons s slots ih =>
    have hs := hcompatible s (by simp)
    have ht : ∀ t ∈ slots, t.busy ≤ t.powered :=
      fun t ht => hcompatible t (List.mem_cons_of_mem s ht)
    have hrise := wakes_ge_net_rise s.powered slots
    have hwake : 0 ≤ max 0 (s.powered - previous) := le_max_left _ _
    have hidle := idle_nonneg slots ht
    have htail := ih s.powered ht
    simp only [minBusy, idle, wakes]
    by_cases hmin : s.busy ≤ minBusy slots
    · rw [min_eq_left hmin]
      omega
    · rw [min_eq_right (le_of_not_ge hmin)]
      omega

/-- With two initial wakes, sum the charges over the successive blocks.
The right anchor of each block furnishes the starting count of its successor. -/
theorem total_overhead (blocks : List (List Counts))
    (hcompatible : ∀ slots ∈ blocks, ∀ s ∈ slots, s.busy ≤ s.powered) :
    2 + (blocks.map fun slots => 2 - minBusy slots).sum ≤
      2 + (blocks.map fun slots => idle slots + wakes 2 slots).sum := by
  have hsum : (blocks.map fun slots => 2 - minBusy slots).sum ≤
      (blocks.map fun slots => idle slots + wakes 2 slots).sum := by
    induction blocks with
    | nil => simp
    | cons slots blocks ih =>
      have hhead := block_overhead 2 slots (hcompatible slots (by simp))
      have htail := ih fun ts ht => hcompatible ts (List.mem_cons_of_mem slots ht)
      simp only [List.map_cons, List.sum_cons]
      omega
  omega

/-- A slot with both processors busy and powered. -/
def anchor : Counts := ⟨2, 2⟩

/-- Place a right anchor after every block. -/
def anchoredTrace : List (List Counts) → List Counts
  | [] => []
  | slots :: blocks => slots ++ anchor :: anchoredTrace blocks

/-- Positive rises over an arbitrary full trace, with no terminal anchor. -/
def traceWakes (previous : ℤ) : List Counts → ℤ
  | [] => 0
  | s :: slots => max 0 (s.powered - previous) + traceWakes s.powered slots

private theorem idle_append_anchor (slots rest : List Counts) :
    idle (slots ++ anchor :: rest) = idle slots + idle rest := by
  induction slots with
  | nil => simp [idle, anchor]
  | cons s slots ih => simp [idle, ih, add_assoc]

private theorem wakes_append_anchor (previous : ℤ) (slots rest : List Counts) :
    traceWakes previous (slots ++ anchor :: rest) =
      wakes previous slots + traceWakes 2 rest := by
  induction slots generalizing previous with
  | nil => simp [traceWakes, wakes, anchor]
  | cons s slots ih => simp [traceWakes, wakes, ih, add_assoc]

private theorem anchored_accounting (blocks : List (List Counts)) :
    idle (anchoredTrace blocks) + traceWakes 2 (anchoredTrace blocks) =
      (blocks.map fun slots => idle slots + wakes 2 slots).sum := by
  induction blocks with
  | nil => simp [anchoredTrace, idle, traceWakes]
  | cons slots blocks ih =>
    simp only [anchoredTrace, idle_append_anchor, wakes_append_anchor, List.map_cons,
      List.sum_cons]
    omega

/-- The aggregate charge is a lower bound on idle energy plus positive
powered-count rises along the entire trace, starting with all processors off. -/
theorem trace_overhead (blocks : List (List Counts))
    (hcompatible : ∀ slots ∈ blocks, ∀ s ∈ slots, s.busy ≤ s.powered) :
    2 + (blocks.map fun slots => 2 - minBusy slots).sum ≤
      idle (anchor :: anchoredTrace blocks) + traceWakes 0 (anchor :: anchoredTrace blocks) := by
  have hbound := total_overhead blocks hcompatible
  rw [← anchored_accounting] at hbound
  change _ ≤ (2 - 2) + idle (anchoredTrace blocks) +
    (max 0 (2 - 0) + traceWakes 2 (anchoredTrace blocks))
  omega

end PLTR.OfflineBlockEnergy

#print axioms PLTR.OfflineBlockEnergy.wakes_ge_net_rise
#print axioms PLTR.OfflineBlockEnergy.block_overhead
#print axioms PLTR.OfflineBlockEnergy.total_overhead
#print axioms PLTR.OfflineBlockEnergy.trace_overhead

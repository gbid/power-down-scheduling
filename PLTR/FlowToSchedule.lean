import PLTR.Flow
import PLTR.Packing

open scoped BigOperators

namespace PLTR

/-- If a family attains its total capacity, each member attains its own capacity. -/
private theorem saturated {α : Type*} [Fintype α] {x c : α → ℕ}
    (cap : ∀ i, x i ≤ c i) (total : (∑ i, x i) = ∑ i, c i) (i : α) : x i = c i := by
  by_contra h
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => cap j)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (cap i) h⟩
  omega

/-- From a flow of full value, recover a schedule using the lowest processors first. -/
theorem Flow.exists_stairSchedule {I : Instance} {b : Bounds I} (f : Flow I b)
    (hlower : (∑ t, b.lower t) ≤ I.totalVolume) (hfull : f.value = I.totalVolume) :
    ∃ s, Feasible I b s ∧ Stair s := by
  classical
  have sourceFull := saturated f.sourceCap hfull
  have sinkTotal : (∑ t, f.slotSink t) + f.auxSink = I.totalVolume := by
    calc
      _ = ∑ t, (f.slotSink t + f.slotAux t) := by rw [Finset.sum_add_distrib, f.auxBalance]
      _ = ∑ t, ∑ j, f.jobSlot j t := Finset.sum_congr rfl fun t _ => (f.slotBalance t).symm
      _ = ∑ j, ∑ t, f.jobSlot j t := Finset.sum_comm
      _ = ∑ j, f.sourceJob j := Finset.sum_congr rfl fun j _ => (f.jobBalance j).symm
      _ = I.totalVolume := hfull
  have directLe := Finset.sum_le_sum (s := Finset.univ) (fun t _ => f.directCap t)
  have auxLe := f.auxCap
  have directFull := saturated f.directCap (by omega : (∑ t, f.slotSink t) = ∑ t, b.lower t)
  let active (t : Slot I) := Finset.univ.filter fun j => f.jobSlot j t = 1
  have bit (j : Job I) (t : Slot I) :
      (if j ∈ active t then 1 else 0) = f.jobSlot j t := by
    have := f.unitCap j t
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> omega
  have count (t : Slot I) : (active t).card = ∑ j, f.jobSlot j t := by
    calc
      _ = ∑ j, (if j ∈ active t then 1 else 0 : ℕ) := by simp
      _ = _ := Finset.sum_congr rfl fun j _ => bit j t
  have bounds (t : Slot I) : b.lower t ≤ (active t).card ∧ (active t).card ≤ b.upper t := by
    rw [count, f.slotBalance, directFull]
    have := f.extraCap t
    have := b.ordered t
    omega
  obtain ⟨s, assigned_eq, busy_eq, scheduled, stair⟩ :=
    exists_packed_schedule I active fun t => (bounds t).2.trans (b.withinProcessors t)
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, stair⟩
  · intro t k j h
    have mem := scheduled t k j h
    have one : f.jobSlot j t = 1 := (Finset.mem_filter.mp mem).2
    by_contra outside
    have := f.windowCap j t outside
    omega
  · intro j t
    rw [assigned_eq, bit]
    exact f.unitCap j t
  · intro j
    calc
      _ = ∑ t, f.jobSlot j t := Finset.sum_congr rfl fun t _ => (assigned_eq j t).trans (bit j t)
      _ = f.sourceJob j := (f.jobBalance j).symm
      _ = I.volume j := sourceFull j
  · intro t
    rw [busy_eq]
    exact bounds t

end PLTR

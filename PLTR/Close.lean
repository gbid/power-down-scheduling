import PLTR.Augmentation
import Mathlib.Data.Finset.Max

namespace PLTR

/-- Occupied processors by time slot, including auxiliary occupancy. -/
abbrev Occupancy (I : Instance) := Slot I → Finset (Processor I)

def scheduleOccupancy {I : Instance} (s : Schedule I) : Occupancy I :=
  fun t => Finset.univ.filter fun p => (s t p).isSome

/-- The occupancy of the augmented schedule before realignment. -/
def augmentedOccupancy {I : Instance} (C : ℕ → Finset (Slot I)) (s : Schedule I) :
    Occupancy I :=
  fun t => Finset.univ.filter fun p => (s t p).isSome = true ∨
    (2 ≤ criticalLevel C t ∧ busy I s t = criticalLevel C t - 1 ∧
      p.val + 1 = criticalLevel C t)

@[simp] theorem mem_augmentedOccupancy {I : Instance} (C : ℕ → Finset (Slot I))
    (s : Schedule I) (t : Slot I) (p : Processor I) :
    p ∈ augmentedOccupancy C s t ↔ AugmentedBusy C s t p := by
  simp [augmentedOccupancy, AugmentedBusy]

/-- Lower-numbered occupied processors, using zero-based indices. -/
def occupiedBelow {I : Instance} (a : Finset (Processor I)) (k : Processor I) :
    Finset (Processor I) :=
  a.filter fun p => p < k

/-- Fill an idle target at one slot, moving the highest lower occupancy if
there is one, and otherwise inserting an auxiliary occupancy. -/
def closeAt {I : Instance} (a : Finset (Processor I)) (k : Processor I) :
    Finset (Processor I) :=
  if k ∈ a then a else
    if h : (occupiedBelow a k).Nonempty then
      insert k (a.erase ((occupiedBelow a k).max' h))
    else insert k a

/-- Fill the target processor throughout a valley. The other slots are untouched. -/
def closeValley {I : Instance} (a : Occupancy I) (k : Processor I)
    (V : Finset (Slot I)) : Occupancy I :=
  fun t => if t ∈ V then closeAt (a t) k else a t

@[simp] theorem closeAt_of_mem {I : Instance} {a : Finset (Processor I)} {k : Processor I}
    (hk : k ∈ a) : closeAt a k = a := by
  simp [closeAt, hk]

@[simp] theorem mem_closeAt {I : Instance} (a : Finset (Processor I)) (k : Processor I) :
    k ∈ closeAt a k := by
  by_cases hk : k ∈ a
  · simp [hk]
  · by_cases h : (occupiedBelow a k).Nonempty <;> simp [closeAt, hk, h]

theorem closeValley_of_notMem {I : Instance} (a : Occupancy I) (k : Processor I)
    {V : Finset (Slot I)} {t : Slot I} (ht : t ∉ V) :
    closeValley a k V t = a t := by
  simp [closeValley, ht]

theorem mem_closeValley {I : Instance} (a : Occupancy I) (k : Processor I)
    {V : Finset (Slot I)} {t : Slot I} (ht : t ∈ V) :
    k ∈ closeValley a k V t := by
  simp [closeValley, ht]

theorem closeValley_of_mem {I : Instance} {a : Occupancy I} {k : Processor I}
    (V : Finset (Slot I)) {t : Slot I} (hk : k ∈ a t) :
    closeValley a k V t = a t := by
  by_cases ht : t ∈ V <;> simp [closeValley, ht, hk]

/-- The exact per-slot increase from closing is the indicator that the
target was idle and no lower occupancy could be moved. -/
theorem card_closeAt {I : Instance} (a : Finset (Processor I)) (k : Processor I) :
    (closeAt a k).card =
      a.card + if k ∉ a ∧ (occupiedBelow a k) = ∅ then 1 else 0 := by
  by_cases hk : k ∈ a
  · simp [hk]
  · by_cases h : (occupiedBelow a k).Nonempty
    · have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
      have hne := Finset.Nonempty.ne_empty h
      have hk' : k ∉ a.erase ((occupiedBelow a k).max' h) := by
        intro hmem
        exact hk (Finset.mem_of_mem_erase hmem)
      simp [closeAt, hk, h, hne, Finset.card_insert_of_notMem hk',
        Finset.card_erase_add_one hm.1]
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [closeAt, hk, he, Finset.card_insert_of_notMem hk]

theorem closeValley_card {I : Instance} (a : Occupancy I) (k : Processor I)
    (V : Finset (Slot I)) (t : Slot I) :
    (a t).card ≤ (closeValley a k V t).card ∧
      (closeValley a k V t).card ≤ (a t).card + 1 := by
  by_cases ht : t ∈ V
  · rw [closeValley, ite_eq_left ht, card_closeAt]
    split <;> omega
  · simp [closeValley, ht]

theorem mem_closeAt_iff_of_lt {I : Instance} (a : Finset (Processor I))
    {k p : Processor I} (hkp : k < p) :
    p ∈ closeAt a k ↔ p ∈ a := by
  by_cases hk : k ∈ a
  · simp [hk]
  · by_cases h : (occupiedBelow a k).Nonempty
    · have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
      have hp : p ≠ (occupiedBelow a k).max' h :=
        ne_of_gt (hm.2.trans hkp)
      simp [closeAt, hk, h, ne_of_gt hkp, hp]
    · simp [closeAt, hk, h, ne_of_gt hkp]

theorem mem_closeValley_iff_of_lt {I : Instance} (a : Occupancy I)
    (V : Finset (Slot I)) (t : Slot I) {k p : Processor I} (hkp : k < p) :
    p ∈ closeValley a k V t ↔ p ∈ a t := by
  by_cases ht : t ∈ V
  · simpa [closeValley, ht] using mem_closeAt_iff_of_lt (a t) hkp
  · simp [closeValley, ht]

/-- The lower rows are downward closed within each slot. -/
def StairBelow {I : Instance} (a : Occupancy I) (k : Processor I) : Prop :=
  ∀ t p q, p ≤ q → q < k → q ∈ a t → p ∈ a t

theorem stairBelow_closeValley {I : Instance} {a : Occupancy I}
    {k : Processor I} (V : Finset (Slot I)) (ha : StairBelow a k) :
    StairBelow (closeValley a k V) k := by
  intro t p q hpq hqk hq
  by_cases ht : t ∈ V
  · by_cases hk : k ∈ a t
    · simpa [closeValley, ht, hk] using ha t p q hpq hqk (by
        simpa [closeValley, ht, hk] using hq)
    · have hpk := hpq.trans_lt hqk
      by_cases h : (occupiedBelow (a t) k).Nonempty
      · have hq' : q ∈ (a t).erase ((occupiedBelow (a t) k).max' h) := by
          simpa [closeValley, closeAt, ht, hk, h, ne_of_lt hqk] using hq
        have hmax : q ≤ (occupiedBelow (a t) k).max' h :=
          Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hq', hqk⟩)
        have hp' : p ∈ (a t).erase ((occupiedBelow (a t) k).max' h) := by
          refine Finset.mem_erase.mpr ⟨ne_of_lt (hpq.trans_lt ?_), ?_⟩
          · exact lt_of_le_of_ne hmax (Finset.mem_erase.mp hq').1
          · exact ha t p q hpq hqk (Finset.mem_of_mem_erase hq')
        simpa [closeValley, closeAt, ht, hk, h, ne_of_lt hpk] using hp'
      · have hq' : q ∈ a t := by
          simpa [closeValley, closeAt, ht, hk, h, ne_of_lt hqk] using hq
        simpa [closeValley, closeAt, ht, hk, h, ne_of_lt hpk] using ha t p q hpq hqk hq'
  · simpa [closeValley, ht] using ha t p q hpq hqk (by simpa [closeValley, ht] using hq)

theorem closeValley_idempotent {I : Instance} (a : Occupancy I) (k : Processor I)
    (V : Finset (Slot I)) : closeValley (closeValley a k V) k V = closeValley a k V := by
  funext t
  by_cases ht : t ∈ V
  · exact closeValley_of_mem V (mem_closeValley a k ht)
  · exact closeValley_of_notMem _ k ht

end PLTR

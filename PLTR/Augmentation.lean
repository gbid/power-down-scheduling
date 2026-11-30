import PLTR.CriticalFamily
import PLTR.Energy
import PLTR.Packing

namespace PLTR

/-- The highest processor level whose selected critical set contains the slot. -/
def criticalLevel {I : Instance} (C : ℕ → Finset (Slot I)) (t : Slot I) : ℕ :=
  ((Finset.Icc 1 I.processors).filter fun k => t ∈ C k).sup id

theorem le_criticalLevel {I : Instance} {C : ℕ → Finset (Slot I)} {t : Slot I} {k : ℕ}
    (positive : 0 < k) (atMost : k ≤ I.processors) (member : t ∈ C k) :
    k ≤ criticalLevel C t :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨positive, atMost⟩, member⟩)

theorem criticalLevel_spec {I : Instance} {C : ℕ → Finset (Slot I)} {t : Slot I}
    (positive : 0 < criticalLevel C t) :
    criticalLevel C t ≤ I.processors ∧ t ∈ C (criticalLevel C t) := by
  let levels := (Finset.Icc 1 I.processors).filter fun k => t ∈ C k
  have nonempty : levels.Nonempty := by
    by_contra! empty
    change 0 < levels.sup id at positive
    simp [empty] at positive
  have attained : levels.sup id ∈ id '' (levels : Set ℕ) := levels.sup_mem_of_nonempty nonempty
  obtain ⟨k, member, eqLevel⟩ := attained
  have kLevel : k = criticalLevel C t := eqLevel
  subst k
  have parts := Finset.mem_filter.mp (Finset.mem_coe.mp member)
  exact ⟨(Finset.mem_Icc.mp parts.1).2, parts.2⟩

/-- Occupancy for the analysis. An auxiliary slot carries no job and adds no volume. -/
def AugmentedBusy {I : Instance} (C : ℕ → Finset (Slot I)) (s : Schedule I)
    (t : Slot I) (p : Processor I) : Prop :=
  (s t p).isSome = true ∨
    (2 ≤ criticalLevel C t ∧ busy I s t = criticalLevel C t - 1 ∧
      p.val + 1 = criticalLevel C t)

theorem Stair.occupied_iff_lt_busy {I : Instance} {s : Schedule I}
    (stair : Stair s) (t : Slot I) (p : Processor I) :
    (s t p).isSome = true ↔ p.val < busy I s t := by
  constructor
  · intro occupied
    have subset : (Finset.univ.filter fun k : Processor I => k.val < p.val + 1) ⊆
        Finset.univ.filter fun k => (s t k).isSome = true := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        stair t k p (Nat.le_of_lt_succ (Finset.mem_filter.mp hk).2) occupied⟩
    have card := Finset.card_le_card subset
    rw [card_initial p.isLt] at card
    exact card
  · intro below
    by_contra vacant
    have subset : (Finset.univ.filter fun k => (s t k).isSome = true) ⊆
        Finset.univ.filter fun k : Processor I => k.val < p.val := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact lt_of_not_ge fun h => vacant (stair t p k h (Finset.mem_filter.mp hk).2)
    have card := Finset.card_le_card subset
    rw [card_initial p.isLt.le] at card
    exact (not_lt_of_ge card) below

/-- Lemma 16. The augmentation fills the first critical-level processors
whenever the critical level is at least two. -/
theorem augmentedBusy_of_lt_criticalLevel {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)} (stair : Stair s)
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    (t : Slot I) (p : Processor I) (level : 2 ≤ criticalLevel C t)
    (first : p.val < criticalLevel C t) : AugmentedBusy C s t p := by
  have positive : 0 < criticalLevel C t := by omega
  obtain ⟨atMost, member⟩ := criticalLevel_spec positive
  have floor := (critical _ positive atMost).1.2.2.2 t member
  by_cases occupied : p.val < busy I s t
  · exact Or.inl ((stair.occupied_iff_lt_busy t p).mpr occupied)
  · exact Or.inr ⟨level, by omega, by omega⟩

theorem powerCompatible_of_augmentedBusy {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)} {p : PowerTrace I}
    (supports : ∀ t k, AugmentedBusy C s t k → p t k = true) :
    PowerCompatible s p :=
  fun t k occupied => supports t k (Or.inl occupied)

end PLTR

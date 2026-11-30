import PLTR.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators NNRat

namespace PLTR

/-- The power state of each processor in each time slot. -/
abbrev PowerTrace (I : Instance) := Slot I → Processor I → Bool

def PowerCompatible {I : Instance} (s : Schedule I) (p : PowerTrace I) : Prop :=
  ∀ t k, (s t k).isSome = true → p t k = true

/-- A processor has no powered predecessor at slot zero. -/
def previouslyOn {I : Instance} (p : PowerTrace I) (t : Slot I) (k : Processor I) : Bool :=
  if t.val = 0 then false
  else p ⟨t.val - 1, (Nat.sub_le _ _).trans_lt t.isLt⟩ k

/-- Sum the powered slots and charge `q` for each transition from off to on. -/
def energy {I : Instance} {R : Type*} [AddCommMonoidWithOne R]
    (q : R) (p : PowerTrace I) : R :=
  ∑ k, ∑ t, if p t k then 1 + (if previouslyOn p t k then 0 else q) else 0

/-- In a one-slot horizon, an idle processor's entire horizon is a full idle
interval of length one. The literal completion rule includes that interval,
even for a processor with no assigned work. -/
def oneSlotLiteralTrace {I : Instance} (q : ℚ≥0) (s : Schedule I)
    (_ : I.lastSlot = 0) : PowerTrace I :=
  fun t k => if 1 ≤ q then true else (s t k).isSome

theorem oneSlotLiteralTrace_on_iff {I : Instance} (q : ℚ≥0) (s : Schedule I)
    (h : I.lastSlot = 0) (t : Slot I) (k : Processor I) :
    oneSlotLiteralTrace q s h t k = true ↔
      (s t k).isSome = true ∨ 1 ≤ q := by
  by_cases hq : 1 ≤ q <;> simp [oneSlotLiteralTrace, hq]

abbrev oneSlotCounterexample : Instance where
  jobs := 1
  lastSlot := 0
  processors := 3
  processors_pos := by decide
  release := fun _ => 0
  deadline := fun _ => 0
  volume := fun _ => 1

def oneSlotCounterexampleBounds : Bounds oneSlotCounterexample where
  lower := fun _ => 0
  upper := fun _ => 3
  ordered := by decide
  withinProcessors := by decide

private def oneSlotWitness : Schedule oneSlotCounterexample :=
  fun _ k => if k = 0 then some 0 else none

private def oneSlotWitnessPower : PowerTrace oneSlotCounterexample :=
  fun _ k => decide (k = 0)

private theorem oneSlotWitnessFeasible :
    Feasible oneSlotCounterexample oneSlotCounterexampleBounds oneSlotWitness := by
  constructor
  · intro t k j _
    exact ⟨Fin.zero_le _, Fin.le_last _⟩
  · intro j t
    fin_cases j
    fin_cases t
    decide
  · intro j
    fin_cases j
    decide
  · intro t
    fin_cases t
    decide

private theorem oneSlotWitnessCompatible :
    PowerCompatible oneSlotWitness oneSlotWitnessPower := by
  intro t k
  fin_cases t
  fin_cases k <;> decide

private theorem oneSlotCounterexampleEnergy (q : ℚ≥0)
    (p : PowerTrace oneSlotCounterexample) :
    energy q p = ∑ k : Fin 3, if p 0 k then 1 + q else 0 := by
  unfold energy
  apply Finset.sum_congr rfl
  intro k _
  change (∑ t : Fin 1, if p t k then 1 + (if previouslyOn p t k then 0 else q) else 0) = _
  rw [Fin.sum_univ_one]
  rfl

private theorem oneSlotEnergyLowerBound (s : Schedule oneSlotCounterexample)
    (p : PowerTrace oneSlotCounterexample)
    (hs : Feasible oneSlotCounterexample oneSlotCounterexampleBounds s)
    (hp : PowerCompatible s p) : 3 ≤ energy (2 : ℚ≥0) p := by
  have hAssigned : assigned oneSlotCounterexample s 0 0 = 1 := by
    have hv := hs.meetsVolume 0
    change (∑ t : Fin 1, assigned oneSlotCounterexample s 0 t) = 1 at hv
    rw [Fin.sum_univ_one] at hv
    exact hv
  have hNonempty :
      (Finset.univ.filter fun k => s 0 k = some 0).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < assigned oneSlotCounterexample s 0 0
    rw [hAssigned]
    decide
  obtain ⟨k, hk⟩ := hNonempty
  have hkJob := (Finset.mem_filter.mp hk).2
  have hkOn := hp 0 k (by simp [hkJob])
  rw [oneSlotCounterexampleEnergy]
  have hSum := Finset.single_le_sum
    (f := fun k : Fin 3 => if p 0 k then 1 + (2 : ℚ≥0) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ k)
  simpa [hkOn, show (1 : ℚ≥0) + 2 = 3 by norm_num] using hSum

/-- With three processors and one job confined to slot zero, the literal
rule charges nine units for every feasible assignment. Optimizing the
compatible power trace gives three units, and the literal cost exceeds
twice the optimum plus the job's unit volume. -/
theorem literal_one_slot_completion_counterexample :
    (∀ s : Schedule oneSlotCounterexample,
      Feasible oneSlotCounterexample oneSlotCounterexampleBounds s →
        energy (2 : ℚ≥0) (oneSlotLiteralTrace 2 s rfl) = 9) ∧
    IsLeast {cost : ℚ≥0 | ∃ (s : Schedule oneSlotCounterexample)
      (p : PowerTrace oneSlotCounterexample),
      Feasible oneSlotCounterexample oneSlotCounterexampleBounds s ∧
        PowerCompatible s p ∧ energy 2 p = cost} 3 ∧
    (9 : ℚ≥0) > 2 * 3 + oneSlotCounterexample.totalVolume := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro s _
    rw [oneSlotCounterexampleEnergy]
    have hThreshold : (1 : ℚ≥0) ≤ 2 := by decide
    simp [oneSlotLiteralTrace, hThreshold]
    norm_num
  · exact ⟨oneSlotWitness, oneSlotWitnessPower, oneSlotWitnessFeasible,
      oneSlotWitnessCompatible, by
        rw [oneSlotCounterexampleEnergy, Fin.sum_univ_three]
        norm_num [oneSlotWitnessPower]⟩
  · rintro c ⟨s, p, hs, hp, rfl⟩
    exact oneSlotEnergyLowerBound s p hs hp
  · rw [show oneSlotCounterexample.totalVolume = 1 by decide]
    norm_num

end PLTR

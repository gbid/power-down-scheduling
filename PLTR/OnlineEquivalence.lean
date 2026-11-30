import PLTR.OnlineForward
import PLTR.OnlineBatchCost
import PLTR.OnlineBatchCharge
import PLTR.OnlineConverse

namespace PLTR.Online

private theorem floor_block_positive {q : ℝ} (h : 1 ≤ q) : 0 < ⌊q⌋₊ :=
  Nat.le_floor (by simpa using h)

theorem energyFromMachine_serves {A ρ} (a : MachineGuarantee ρ A)
    (q : ℝ) {J H} (v : Valid J) (d : EndsBy J H) :
    Serves J H (fun t => (execute (energyFromMachine A q) J t).jobs) := by
  unfold energyFromMachine
  split
  · exact immediate_serves v d
  · rename_i price
    exact blockPolicy_serves_of_batch a v d (fullBlockBatchPolicy_serves
      (floor_block_positive (le_of_not_gt price)) d)

theorem energyFromMachine_compatible {A ρ} (a : MachineGuarantee ρ A)
    (q : ℝ) {J H} (v : Valid J) (d : EndsBy J H) :
    Compatible H (fun t => (execute (energyFromMachine A q) J t).jobs)
      (fun t => (execute (energyFromMachine A q) J t).on) := by
  unfold energyFromMachine
  split
  · exact immediate_compatible J H
  · rename_i price
    exact blockPolicy_compatible a (floor_block_positive (le_of_not_gt price)) v d

/-- Quantitative, horizon-oblivious forward reduction. The energy
comparator and the schedule witnessing a processor limit may differ. -/
theorem energyFromMachine_bound {A ρ} (a : MachineGuarantee ρ A) (mono : Monotone ρ)
    (ratio : ∀ k, 1 ≤ ρ k) {q : ℝ} (hq : 0 ≤ q) {J H m base s on}
    (v : Valid J) (d : EndsBy J H) (hb : Serves J H base) (hm : Fits H m base)
    (hs : Serves J H s) (hc : Compatible H s on) :
    cost q H (fun t => (execute (energyFromMachine A q) J t).on) ≤
      (9*ρ m+4) * cost q H on := by
  unfold energyFromMachine
  split
  · rename_i cheap
    have hP : J.card ≤ ∑ j ∈ J, j.demand := by
      simpa using Finset.sum_le_sum (fun j hj => show 1 ≤ j.demand from (v j hj).1)
    have charge := immediate_small_price_bound (∑ j ∈ J, j.demand) (poweredTime H on) (wakes H on)
      q (ρ m) ⟨hq,cheap.le⟩ (ratio m) (work_le_poweredTime hs hc)
    apply (immediate_cost_le v d hq).trans
    apply le_trans _ charge
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hP) hq
    push_cast at *
    linarith
  · rename_i price
    have hB := floor_block_positive (le_of_not_gt price)
    apply blockPolicy_cost_of_batch a mono ratio v d hb hm hs hc hB (Nat.floor_le hq)
      (Nat.lt_floor_add_one q).le
    exact ⟨_,fullBlockBatchPolicy_cost hB q hq d,fullBatch_witness_count_charge hB v hs hc⟩

theorem energy_of_machine {A C} (h : MachineGuarantee (fun _ => C) A) (hC : 1 ≤ C) :
    EnergyGuarantee (9*C+4) (energyFromMachine A) := by
  constructor
  · exact fun q _ _ _ v d => energyFromMachine_serves h q v d
  · exact fun q _ _ _ v d => energyFromMachine_compatible h q v d
  · intro q hq J H v d s on hs hc
    have fits : Fits H J.card s := fun t ht =>
      Finset.card_le_card (fun j hj => (hs.eligible t ht j hj).1)
    exact energyFromMachine_bound h monotone_const (fun _ => hC) hq v d hs fits hs hc

/-- Constant competitiveness is equivalent in the two unbounded-processor,
unit-speed, slotted, preemptive and migratory online models. -/
theorem constant_competitive_iff :
    (∃ C : ℝ, 1 ≤ C ∧ ∃ A, MachineGuarantee (fun _ => C) A) ↔
    (∃ C : ℝ, 1 ≤ C ∧ ∃ A, EnergyGuarantee C A) := by
  constructor
  · rintro ⟨C,h,A,a⟩
    exact ⟨9*C+4,by linarith,_,energy_of_machine a h⟩
  · rintro ⟨C,h,A,a⟩
    exact ⟨C,h,_,machine_of_energy a (zero_le_one.trans h)⟩

end PLTR.Online

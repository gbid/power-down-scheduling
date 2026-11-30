import PLTR.OnlineEquivalence

namespace PLTR.Online

/-- A machine augmentation bound that depends on the peak of a comparison
schedule and the largest demand in the instance being scheduled. -/
def LocalMachineBound (A : Policy Input) (ρ : ℕ → ℕ → ℝ) : Prop :=
  ∀ (J : Input) (H m : ℕ), Valid J → EndsBy J H →
    ∀ s, Serves J H s → Fits H m s → ∀ t < H,
      ((execute A J t).card : ℝ) ≤ ρ m (J.sup Task.demand) * m

theorem sup_demand_narrow_le (J : Input) (B : ℕ) :
    (narrowInput J B).sup Task.demand ≤ min B (J.sup Task.demand) := by
  apply le_min
  · apply Finset.sup_le
    intro j hj
    exact (show j.demand ≤ B ∧ ¬ FullBlockShort B j from
      of_decide_eq_true (Finset.mem_filter.mp hj).2).1
  · exact Finset.sup_mono (Finset.filter_subset _ _)

private theorem group_ratio_bound {A : Policy Input} {ρ : ℕ → ℕ → ℝ}
    (machine : LocalMachineBound A ρ) (monoPeak : ∀ p, Monotone fun m => ρ m p)
    (monoDemand : ∀ m, Monotone (ρ m)) (ratio : ∀ m p, 1 ≤ ρ m p)
    {B H m : ℕ} {J : Input} {s base : Assignment}
    (v : Valid J) (d : EndsBy J H)
    (hs : Serves J H s) (hb : Serves J H base) (fm : Fits H m base)
    (i t : ℕ) (ht : t < H) :
    (groupLoad A (narrowInput J B) B i t : ℝ) ≤
      ρ m (min B (J.sup Task.demand)) *
        localPeak B i H (narrowInput J B) (fun u => s u ∩ narrowInput J B) := by
  let jobs := narrowInput J B
  let G := releaseGroup B i jobs
  have groupSub : G ⊆ jobs := Finset.filter_subset _ _
  have narrowSub : jobs ⊆ J := Finset.filter_subset _ _
  have sub : G ⊆ J := groupSub.trans narrowSub
  have jobsRatio : G.sup Task.demand ≤ min B (J.sup Task.demand) :=
    (Finset.sup_mono groupSub).trans (sup_demand_narrow_le J B)
  have applyMachine := machine G H
  let peak := localPeak B i H jobs (fun u => s u ∩ jobs)
  have comp : ∀ u, (s u ∩ jobs) ∩ G = s u ∩ G := by
    intro u
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr groupSub]
  by_cases low : peak ≤ m
  · refine (applyMachine peak (v.subset sub) (d.subset sub) (fun u => s u ∩ G)
      (hs.restrict G sub) ?_ t ht).trans ?_
    · intro u hu
      change (s u ∩ G).card ≤ peak
      rw [← comp]
      exact Finset.le_sup (f := fun u => ((s u ∩ jobs) ∩ G).card) (Finset.mem_range.mpr hu)
    · exact mul_le_mul_of_nonneg_right
        ((monoPeak _ low).trans (monoDemand _ jobsRatio)) (Nat.cast_nonneg _)
  · refine (applyMachine m (v.subset sub) (d.subset sub) (fun u => base u ∩ G)
      (hb.restrict G sub) (fun u hu => (Finset.card_le_card Finset.inter_subset_left).trans
        (fm u hu)) t ht).trans ?_
    calc
      ρ m (G.sup Task.demand) * m ≤ ρ m (min B (J.sup Task.demand)) * m :=
        mul_le_mul_of_nonneg_right (monoDemand _ jobsRatio) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge low))) (zero_le_one.trans (ratio _ _))

/-- With a machine bound localized by demand, the reduction's factor sees
only the peak and the smaller of the block size and the global maximum
demand. The machine policy itself receives neither parameter. -/
theorem energyFromMachine_local_bound {A : Policy Input} {ρ : ℕ → ℕ → ℝ}
    (machine : LocalMachineBound A ρ) (monoPeak : ∀ p, Monotone fun m => ρ m p)
    (monoDemand : ∀ m, Monotone (ρ m)) (ratio : ∀ m p, 1 ≤ ρ m p)
    {q : ℝ} (hq : 0 ≤ q) {J : Input} {H m : ℕ} {base s : Assignment} {on : ℕ → ℕ}
    (v : Valid J) (d : EndsBy J H)
    (hb : Serves J H base) (hm : Fits H m base) (hs : Serves J H s) (hc : Compatible H s on) :
    cost q H (fun t => (execute (energyFromMachine A q) J t).on) ≤
      (9 * ρ m (min ⌊q⌋₊ (J.sup Task.demand)) + 4) * cost q H on := by
  unfold energyFromMachine
  split
  · rename_i cheap
    have power := work_le_poweredTime hs hc
    have charge := immediate_small_price_bound (∑ j ∈ J, j.demand) (poweredTime H on) (wakes H on)
      q (ρ m (min ⌊q⌋₊ (J.sup Task.demand))) ⟨hq, cheap.le⟩ (ratio _ _) power
    exact (immediate_cost_le_work v d hq).trans (by simpa [cost, Nat.cast_sum] using charge)
  · rename_i price
    have Bpos : 0 < ⌊q⌋₊ := Nat.le_floor (by simpa using le_of_not_gt price)
    apply blockPolicy_cost_of_narrow_bound (ratio _ _) v d hs hc Bpos (Nat.floor_le hq)
      (Nat.lt_floor_add_one q).le
    · simp only [groupedPolicy, execute_onClass]
      exact narrow_cost_of_groupBound hq Bpos (zero_le_one.trans (ratio _ _))
        (group_ratio_bound machine monoPeak monoDemand ratio v d hs hb hm)
    · exact ⟨_, fullBlockBatchPolicy_cost Bpos q hq d, fullBatch_witness_count_charge Bpos v hs hc⟩

/-- A local machine bound on the smaller of comparison peak and largest
demand transfers to the smaller of peak, largest demand, and break-even
block size in the energy reduction. -/
theorem energyFromMachine_min_bound {A : Policy Input} {ρ : ℕ → ℝ}
    (machine : LocalMachineBound A (fun m p => ρ (min m p)))
    (mono : Monotone ρ) (ratio : ∀ k, 1 ≤ ρ k)
    {q : ℝ} (hq : 0 ≤ q) {J : Input} {H m : ℕ} {base s : Assignment} {on : ℕ → ℕ}
    (v : Valid J) (d : EndsBy J H)
    (hb : Serves J H base) (hm : Fits H m base) (hs : Serves J H s) (hc : Compatible H s on) :
    cost q H (fun t => (execute (energyFromMachine A q) J t).on) ≤
      (9 * ρ (min m (min ⌊q⌋₊ (J.sup Task.demand))) + 4) * cost q H on :=
  energyFromMachine_local_bound machine
    (fun _ _ _ h => mono (min_le_min_right _ h)) (fun _ _ _ h => mono (min_le_min_left _ h))
    (fun _ _ => ratio _) hq v d hb hm hs hc

end PLTR.Online

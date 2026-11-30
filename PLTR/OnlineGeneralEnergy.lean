import PLTR.OnlineGeneral

namespace PLTR.Online

/-- The explicit machine coefficient as a function of the smaller available
machine or size parameter. The logarithms are base two and rounded down. -/
def generalLogLogRate (k : ℕ) : ℝ :=
  ((4 * (64 + 3600 + 41 * (Nat.log 2 (Nat.log 2 (2 + k)) + 4)) : ℕ) : ℝ)

theorem generalLogLogRate_mono : Monotone generalLogLogRate := by
  intro a b h
  have log : Nat.log 2 (Nat.log 2 (2 + a)) ≤ Nat.log 2 (Nat.log 2 (2 + b)) :=
    Nat.log_mono_right (Nat.log_mono_right (Nat.add_le_add_left h 2))
  unfold generalLogLogRate
  exact_mod_cast (show 4 * (64 + 3600 + 41 * (Nat.log 2 (Nat.log 2 (2 + a)) + 4)) ≤
      4 * (64 + 3600 + 41 * (Nat.log 2 (Nat.log 2 (2 + b)) + 4)) by omega)

theorem generalLogLogRate_ge_one (k : ℕ) : 1 ≤ generalLogLogRate k := by
  unfold generalLogLogRate
  exact_mod_cast (show 1 ≤ 4 * (64 + 3600 + 41 * (Nat.log 2 (Nat.log 2 (2 + k)) + 4)) by omega)

theorem generalMachine_localBound :
    LocalMachineBound generalMachine (fun m p => generalLogLogRate (min m p)) := by
  intro J H m valid ends s served fits t ht
  have actual := generalMachine_bound valid ends served fits ht
  have rate := bandMachineRate_le_loglog 3600 m (maxDemand J)
  dsimp only [generalLogLogRate]
  simp only [maxDemand] at actual rate
  exact_mod_cast actual.trans (Nat.mul_le_mul_right m rate)

/-- A single machine policy, with no supplied horizon or machine estimate,
gives the explicit three-parameter energy bound against every comparator. -/
theorem generalEnergy_min_bound {q : ℝ} (hq : 0 ≤ q) {J : Input} {H : ℕ}
    {s : Assignment} {on : ℕ → ℕ} (valid : Valid J) (ends : EndsBy J H)
    (served : Serves J H s) (compatible : Compatible H s on) :
    cost q H (fun t => (execute (generalEnergy q) J t).on) ≤
      (9 * generalLogLogRate (min (optimumPeak J) (min ⌊q⌋₊ (maxDemand J))) + 4) *
        cost q H on := by
  obtain ⟨base, baseServed, baseFits⟩ := optimumPeak_capacity valid H ends
  exact energyFromMachine_min_bound generalMachine_localBound generalLogLogRate_mono
    generalLogLogRate_ge_one hq valid ends baseServed baseFits served compatible

end PLTR.Online

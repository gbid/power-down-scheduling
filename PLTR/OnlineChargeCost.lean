import PLTR.OnlineCharge
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith

namespace PLTR.Online

/-- Convert the integer run-incidence bounds into monetary charges and combine
the three classes. Here `R` is powered time and `U` counts initial and later
wake-ups of the offline powered schedule. -/
theorem reduction_cost_bound
    (B R U M N PLong PBatch : ℕ) (q ρ longCost groupCost batchCost : ℝ)
    (blockPositive : 0 < B) (priceLower : (B : ℝ) ≤ q) (priceUpper : q ≤ 2 * (B : ℝ))
    (ratio : 1 ≤ ρ)
    (groupCharge : M * B ≤ R + 3 * B * U)
    (witnessCharge : N * B ≤ R + 4 * B * U)
    (work : PLong + PBatch ≤ R)
    (longBound : longCost ≤ 2 * PLong)
    (groupsBound : groupCost ≤ ρ * (q + 2 * B) * M)
    (batchesBound : batchCost ≤ (1 + q / B) * PBatch + q * N) :
    longCost + groupCost + batchCost ≤ (9 * ρ + 4) * ((R : ℝ) + q * U) := by
  have Bpos : (0 : ℝ) < B := by exact_mod_cast blockPositive
  have qpos : 0 ≤ q := Bpos.le.trans priceLower
  have rhoPos : 0 ≤ ρ := by linarith
  have nonnegR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have workLong : (0 : ℝ) ≤ PLong := Nat.cast_nonneg _
  have workBatch : (0 : ℝ) ≤ PBatch := Nat.cast_nonneg _
  have workR : (PLong : ℝ) + PBatch ≤ R := by exact_mod_cast work
  have groupR : (M : ℝ) ≤ (R : ℝ) / B + 3 * U := by
    have cast : (M : ℝ) * B ≤ (R : ℝ) + 3 * B * U := by exact_mod_cast groupCharge
    have normalized : (M : ℝ) ≤ ((R : ℝ) + 3 * B * U) / B :=
      (le_div_iff₀ Bpos).mpr cast
    convert normalized using 1
    field_simp
  have witnessR : (N : ℝ) ≤ (R : ℝ) / B + 4 * U := by
    have cast : (N : ℝ) * B ≤ (R : ℝ) + 4 * B * U := by exact_mod_cast witnessCharge
    have normalized : (N : ℝ) ≤ ((R : ℝ) + 4 * B * U) / B :=
      (le_div_iff₀ Bpos).mpr cast
    convert normalized using 1
    field_simp
  have ratioPrice : q / B ≤ 2 := (div_le_iff₀ Bpos).mpr (by linarith)
  have volumePart : (q + 2 * B) * ((R : ℝ) / B) ≤ 4 * R := calc
    _ ≤ (4 * B) * ((R : ℝ) / B) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg nonnegR Bpos.le)
    _ = _ := by field_simp
  have wakePart : (q + 2 * B) * (3 * (U : ℝ)) ≤ 9 * q * U := calc
    _ ≤ (3 * q) * (3 * (U : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
  have groups : groupCost ≤ ρ * (4 * R + 9 * q * U) := calc
    groupCost ≤ ρ * (q + 2 * B) * M := groupsBound
    _ ≤ ρ * (q + 2 * B) * ((R : ℝ) / B + 3 * U) :=
      mul_le_mul_of_nonneg_left groupR (mul_nonneg rhoPos (by positivity))
    _ = ρ * ((q + 2 * B) * ((R : ℝ) / B) + (q + 2 * B) * (3 * U)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add volumePart wakePart) rhoPos
  have batchWake : q * N ≤ 2 * R + 4 * q * U := calc
    _ ≤ q * ((R : ℝ) / B + 4 * U) := mul_le_mul_of_nonneg_left witnessR qpos
    _ = (q / B) * R + 4 * q * U := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ratioPrice nonnegR) le_rfl
  have batchWork : (1 + q / B) * (PBatch : ℝ) ≤ 3 * PBatch :=
    mul_le_mul_of_nonneg_right (by linarith) workBatch
  have coefficient : 4 * ρ + 5 ≤ 9 * ρ + 4 := by linarith
  have combined : 2 * (PLong : ℝ) + 3 * PBatch ≤ 3 * R := by linarith
  calc
    _ ≤ (4 * ρ + 5) * R + (9 * ρ + 4) * q * U := by linarith
    _ ≤ (9 * ρ + 4) * R + (9 * ρ + 4) * q * U :=
      add_le_add (mul_le_mul_of_nonneg_right coefficient nonnegR) le_rfl
    _ = _ := by ring

/-- For a wake-up price below one, immediate execution on one fresh row per
job costs at most twice the offline total powered time. -/
theorem immediate_small_price_bound (P R U : ℕ) (q ρ : ℝ)
    (price : 0 ≤ q ∧ q ≤ 1) (ratio : 1 ≤ ρ) (work : P ≤ R) :
    (1 + q) * P ≤ (9 * ρ + 4) * ((R : ℝ) + q * U) := by
  have workR : (P : ℝ) ≤ R := by exact_mod_cast work
  have factor : 0 ≤ (9 * ρ + 4) := by linarith
  calc
    _ ≤ (1 + q) * R := mul_le_mul_of_nonneg_left workR (by linarith [price.1])
    _ ≤ (9 * ρ + 4) * R :=
      mul_le_mul_of_nonneg_right (by linarith [price.2]) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg price.1 (Nat.cast_nonneg _))) factor

end PLTR.Online

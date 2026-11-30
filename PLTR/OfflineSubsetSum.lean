import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PLTR.OfflineSubsetSum

/-- An integer volume bound remains exact after undoing a positive scale
factor if the additive slack is strictly smaller than that factor. -/
theorem unscale_le {F x y I : ℤ} (hF : 0 < F) (hI : I < F)
    (h : F * x ≤ F * y + I) : x ≤ y := by
  by_contra! hxy
  have hgap : y + 1 ≤ x := by omega
  have hscaled := mul_le_mul_of_nonneg_left hgap hF.le
  rw [mul_add, mul_one] at hscaled
  omega

/-- The two volume bounds force the selected sum to equal the target.
The first inequality is an arithmetic upper bound on the selected sum.
In the slot proof this bound follows from the combined flexible volume. -/
theorem selected_sum_eq_target {F k C allA selectedSum target idle : ℤ}
    (hF : 0 < F) (hidle : idle < F)
    (hwork : F * (allA + 2 * selectedSum) ≤ F * (allA + 2 * target) + idle)
    (hfill : F * (k * C - selectedSum) ≤ F * (k * C - target) + idle) :
    selectedSum = target := by
  have hplus := unscale_le hF hidle hwork
  have hminus := unscale_le hF hidle hfill
  omega

/-- At most `k` selected blocks fit within the scaled filler budget. Each
selected block has unscaled filler demand at least `C - b`. -/
theorem selected_count_le {F k b C target idle selectedCount : ℤ}
    (hF : 0 < F) (hk : 0 ≤ k) (hb : 0 ≤ b) (htarget : 0 ≤ target)
    (hC : C = (k + 1) * (b + 1)) (hidle : idle < F)
    (hfill : F * (selectedCount * (C - b)) ≤ F * (k * C - target) + idle) :
    selectedCount ≤ k := by
  have hbudget := unscale_le hF hidle hfill
  have hkb : 0 ≤ k * b := mul_nonneg hk hb
  have hwidth : 0 ≤ C - b := by
    rw [hC]
    nlinarith only [hk, hkb]
  by_contra! hcount
  have hnext : k + 1 ≤ selectedCount := by omega
  have hmin := mul_le_mul_of_nonneg_right hnext hwidth
  have hstep : (k + 1) * (C - b) = k * C + (k + 1) := by
    rw [hC]
    ring
  rw [hstep] at hmin
  omega

/-- Summing `C - a i` over the selected blocks yields the aggregate
lower bound used by `selected_count_le`. -/
theorem selected_filler_lower_bound {ι : Type*} (selected : Finset ι)
    (a : ι → ℤ) (C b : ℤ) (ha : ∀ i ∈ selected, a i ≤ b) :
    (selected.card : ℤ) * (C - b) ≤ ∑ i ∈ selected, (C - a i) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => sub_le_sub_left (ha i hi) C

/-- Counting two initial starts, two starts per block whose minimum
powered level is zero, and one per block whose minimum level is one
forces at least `k + z` selected blocks under the energy budget. -/
theorem selected_count_ge {n k selectedCount z starts idle : ℤ}
    (hidle : 0 ≤ idle)
    (hstarts : 2 + 2 * z + (n - selectedCount - z) ≤ starts)
    (hbudget : starts + idle ≤ 2 + n - k) :
    k + z ≤ selectedCount := by
  omega

/-- The filler volume over selected blocks is the cardinality times `C`
minus the selected sum. -/
theorem selected_filler_eq {ι : Type*} (selected : Finset ι) (a : ι → ℤ) (C : ℤ) :
    (∑ i ∈ selected, (C - a i)) = (selected.card : ℤ) * C - ∑ i ∈ selected, a i := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Arithmetic soundness of the reduction from the schedule bounds.
Here `selected` consists of blocks with minimum powered level two, `z`
counts blocks with minimum powered level zero, and `allA` is the total
unscaled baseline work of the primary job. -/
theorem soundness {ι : Type*} (selected : Finset ι) (a : ι → ℤ)
    {F n k b C allA target z starts idle : ℤ}
    (hF : 0 < F) (hk : 0 ≤ k) (hb : 0 ≤ b) (htarget : 0 ≤ target)
    (hC : C = (k + 1) * (b + 1)) (ha : ∀ i ∈ selected, a i ≤ b)
    (hz : 0 ≤ z) (hidle_nonneg : 0 ≤ idle) (hidle : idle < F)
    (hstarts : 2 + 2 * z + (n - (selected.card : ℤ) - z) ≤ starts)
    (hbudget : starts + idle ≤ 2 + n - k)
    (hwork : F * (allA + 2 * ∑ i ∈ selected, a i) ≤ F * (allA + 2 * target) + idle)
    (hfill : F * (∑ i ∈ selected, (C - a i)) ≤ F * (k * C - target) + idle) :
    (selected.card : ℤ) = k ∧ z = 0 ∧ (∑ i ∈ selected, a i) = target := by
  have hminfill := selected_filler_lower_bound selected a C b ha
  have hscaled := mul_le_mul_of_nonneg_left hminfill hF.le
  have hcount_le := selected_count_le hF hk hb htarget hC hidle (hscaled.trans hfill)
  have hcount_ge := selected_count_ge hidle_nonneg hstarts hbudget
  have hcount : (selected.card : ℤ) = k := by omega
  have hz_eq : z = 0 := by omega
  rw [selected_filler_eq, hcount] at hfill
  exact ⟨hcount, hz_eq, selected_sum_eq_target hF hidle hwork hfill⟩

/-- At a minimum-busy slot, powered idle processors and the starts
from that slot to the next fully powered boundary pay the charge for
the block. -/
theorem block_charge {busy powered laterStarts : ℤ}
    (hstarts : 2 - powered ≤ laterStarts) :
    2 - busy ≤ (powered - busy) + laterStarts := by
  omega

/-- Disjoint idle and startup charges, together with the two initial
starts, bound the total charge across all blocks. -/
theorem total_block_charge {ι : Type*} (blocks : Finset ι)
    (busy powered laterStarts : ι → ℤ) {overhead : ℤ}
    (hstarts : ∀ i ∈ blocks, 2 - powered i ≤ laterStarts i)
    (hoverhead : 2 + (∑ i ∈ blocks, ((powered i - busy i) + laterStarts i)) ≤ overhead) :
    2 + (∑ i ∈ blocks, (2 - busy i)) ≤ overhead := by
  have hsum := Finset.sum_le_sum fun i hi => block_charge (busy := busy i) (hstarts i hi)
  exact (add_le_add_right hsum 2).trans hoverhead

/-- In the unscaled argument, the energy above processing volume pays the
block charges. The volume bounds use the busy levels directly. Here
`selected` consists of blocks with minimum busy level two, and `z` counts
blocks with minimum busy level zero. -/
theorem soundness_unscaled {ι : Type*} (selected : Finset ι) (a : ι → ℤ)
    {n k b C allA target z overhead : ℤ}
    (hk : 0 ≤ k) (hb : 0 ≤ b) (htarget : 0 ≤ target)
    (hC : C = (k + 1) * (b + 1)) (ha : ∀ i ∈ selected, a i ≤ b)
    (hz : 0 ≤ z)
    (hcharge : 2 + 2 * z + (n - (selected.card : ℤ) - z) ≤ overhead)
    (hbudget : overhead ≤ 2 + n - k)
    (hwork : allA + 2 * ∑ i ∈ selected, a i ≤ allA + 2 * target)
    (hfill : (∑ i ∈ selected, (C - a i)) ≤ k * C - target) :
    (selected.card : ℤ) = k ∧ z = 0 ∧ (∑ i ∈ selected, a i) = target := by
  exact soundness selected a (F := 1) (allA := allA) (idle := 0) (by decide) hk hb htarget hC ha
    hz (by decide) (by decide) hcharge (by simpa using hbudget)
    (by simpa using hwork) (by simpa using hfill)

/-- In a full first-phase slot, both flexible jobs must execute.
The single-unit upper bounds encode the ban on parallel execution of one job. -/
theorem filler_in_full_slot {x y : ℤ} (hx : x ≤ 1) (hbusy : 2 ≤ x + y) :
    1 ≤ y := by
  omega

/-- Summing the slot bounds gives the filler requirement in selected first
phases. The job may also execute in other slots, represented by the volume bound. -/
theorem filler_volume_of_slots {ι τ : Type*} (selected : Finset ι)
    (first : ι → Finset τ) (x y : τ → ℤ) {pY : ℤ}
    (hx : ∀ t, x t ≤ 1)
    (hfull : ∀ i ∈ selected, ∀ t ∈ first i, 2 ≤ x t + y t)
    (htotal : (∑ i ∈ selected, ∑ t ∈ first i, y t) ≤ pY) :
    (∑ i ∈ selected, ((first i).card : ℤ)) ≤ pY := by
  apply le_trans _ htotal
  apply Finset.sum_le_sum
  intro i hi
  calc
    ((first i).card : ℤ) = ∑ _t ∈ first i, (1 : ℤ) := by simp
    _ ≤ ∑ t ∈ first i, y t := Finset.sum_le_sum fun t ht =>
      filler_in_full_slot (hx t) (hfull i hi t ht)

/-- Sum the two flexible jobs over all blocks. Every first-phase slot
requires a flexible job when the minimum busy level is positive. A full
block requires two flexible jobs in its first phase and one in its second
phase, where a rigid job occupies the remaining processor. -/
theorem joint_volume_of_slots {ι τ : Type*} (blocks selected : Finset ι)
    (first second : ι → Finset τ) (x y : τ → ℤ) {pX pY : ℤ}
    (hselected : selected ⊆ blocks)
    (hfirst : ∀ i ∈ blocks, ∀ t ∈ first i, 1 ≤ x t + y t)
    (hfullFirst : ∀ i ∈ selected, ∀ t ∈ first i, 2 ≤ x t + y t)
    (hsecond : ∀ i ∈ blocks, ∀ t ∈ second i, 0 ≤ x t + y t)
    (hfullSecond : ∀ i ∈ selected, ∀ t ∈ second i, 2 ≤ 1 + (x t + y t))
    (htotal : (∑ i ∈ blocks, ((∑ t ∈ first i, (x t + y t)) +
      ∑ t ∈ second i, (x t + y t))) ≤ pX + pY) :
    (∑ i ∈ blocks, ((first i).card : ℤ)) +
      (∑ i ∈ selected, (((first i).card : ℤ) + ((second i).card : ℤ))) ≤ pX + pY := by
  classical
  have hsplit : blocks.filter (· ∈ selected) = selected := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hi => ⟨hselected hi, hi⟩⟩
  rw [← hsplit, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply le_trans _ htotal
  apply Finset.sum_le_sum
  intro i hi
  by_cases hs : i ∈ selected
  · have hA : (∑ _t ∈ first i, (2 : ℤ)) ≤ ∑ t ∈ first i, (x t + y t) :=
      Finset.sum_le_sum fun t ht => hfullFirst i hs t ht
    have hB : (∑ _t ∈ second i, (1 : ℤ)) ≤ ∑ t ∈ second i, (x t + y t) :=
      Finset.sum_le_sum fun t ht => by have := hfullSecond i hs t ht; omega
    simp [hs] at hA hB ⊢
    omega
  · have hA : (∑ _t ∈ first i, (1 : ℤ)) ≤ ∑ t ∈ first i, (x t + y t) :=
      Finset.sum_le_sum fun t ht => hfirst i hi t ht
    have hB : 0 ≤ ∑ t ∈ second i, (x t + y t) :=
      Finset.sum_nonneg fun t ht => hsecond i hi t ht
    simp [hs] at hA ⊢
    omega

/-- After the selected count is known, the prescribed combined job volume
and the filler volume squeeze the selected sum from opposite sides. -/
theorem selected_sum_eq_of_joint_volume {ι : Type*} (selected : Finset ι)
    (a : ι → ℤ) {k C allA target : ℤ}
    (hcount : (selected.card : ℤ) = k)
    (hfill : (∑ i ∈ selected, (C - a i)) ≤ k * C - target)
    (hjoint : allA + (∑ i ∈ selected, (C - a i + 2 * a i)) ≤
      (allA + 2 * target) + (k * C - target)) :
    (∑ i ∈ selected, a i) = target := by
  have hsum : (∑ i ∈ selected, (C - a i + 2 * a i)) =
      k * C + ∑ i ∈ selected, a i := by
    simp only [show ∀ v : ℤ, C - v + 2 * v = C + v by intro v; ring]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcount]
  rw [selected_filler_eq, hcount] at hfill
  rw [hsum] at hjoint
  omega

/-- Recover a subset using slot-level busy bounds and the actual volumes of
the two flexible jobs. The overhead and filler bounds first rule out zero
busy minima. The combined volume then forces the selected sum. -/
theorem soundness_of_slots {ι τ : Type*} [DecidableEq τ]
    (blocks selected : Finset ι) (horizon : Finset τ)
    (first second : ι → Finset τ) (x y : τ → ℤ) (a : ι → ℤ)
    {k b C target z overhead : ℤ}
    (hk : 0 ≤ k) (hb : 0 ≤ b) (htarget : 0 ≤ target)
    (hC : C = (k + 1) * (b + 1)) (ha : ∀ i ∈ selected, a i ≤ b)
    (hz : 0 ≤ z) (hselected : selected ⊆ blocks)
    (hcharge : 2 + 2 * z + ((blocks.card : ℤ) - (selected.card : ℤ) - z) ≤ overhead)
    (hbudget : overhead ≤ 2 + (blocks.card : ℤ) - k)
    (hlenFirst : ∀ i ∈ blocks, ((first i).card : ℤ) = C - a i)
    (hlenSecond : ∀ i ∈ selected, ((second i).card : ℤ) = 2 * a i)
    (hx : ∀ t, x t ≤ 1)
    (hfirst : z = 0 → ∀ i ∈ blocks, ∀ t ∈ first i, 1 ≤ x t + y t)
    (hfullFirst : ∀ i ∈ selected, ∀ t ∈ first i, 2 ≤ x t + y t)
    (hfullSecond : ∀ i ∈ selected, ∀ t ∈ second i, 2 ≤ 1 + (x t + y t))
    (hphase : ∀ i ∈ blocks, Disjoint (first i) (second i))
    (hblocks : (↑blocks : Set ι).PairwiseDisjoint (fun i => first i ∪ second i))
    (hhorizon : ∀ i ∈ blocks, first i ∪ second i ⊆ horizon)
    (hX_nonneg : ∀ t ∈ horizon, 0 ≤ x t)
    (hY_nonneg : ∀ t ∈ horizon, 0 ≤ y t)
    (hglobalY : (∑ t ∈ horizon, y t) = k * C - target)
    (hglobalX : (∑ t ∈ horizon, x t) = (∑ i ∈ blocks, ((first i).card : ℤ)) + 2 * target) :
    (selected.card : ℤ) = k ∧ z = 0 ∧ (∑ i ∈ selected, a i) = target := by
  have hfirst_disjoint : (↑selected : Set ι).PairwiseDisjoint first := by
    apply (hblocks.mono fun i => Finset.subset_union_left).subset
    exact hselected
  have hfirst_subset : selected.biUnion first ⊆ horizon :=
    Finset.biUnion_subset.mpr fun i hi =>
      Finset.subset_union_left.trans (hhorizon i (hselected hi))
  have hvolY := Finset.sum_le_sum_of_subset_of_nonneg (f := y) hfirst_subset
    (fun t ht _ => hY_nonneg t ht)
  rw [Finset.sum_biUnion hfirst_disjoint, hglobalY] at hvolY
  have hall_subset : blocks.biUnion (fun i => first i ∪ second i) ⊆ horizon :=
    Finset.biUnion_subset.mpr hhorizon
  have hvolTotal := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => x t + y t)
    hall_subset (fun t ht _ => add_nonneg (hX_nonneg t ht) (hY_nonneg t ht))
  rw [Finset.sum_biUnion hblocks, Finset.sum_add_distrib, hglobalX, hglobalY] at hvolTotal
  have hsplit : (∑ i ∈ blocks, ∑ t ∈ first i ∪ second i, (x t + y t)) =
      ∑ i ∈ blocks, ((∑ t ∈ first i, (x t + y t)) + ∑ t ∈ second i, (x t + y t)) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_union (hphase i hi)
  rw [hsplit] at hvolTotal
  have hlengths : ∀ i ∈ selected, ((first i).card : ℤ) = C - a i :=
    fun i hi => hlenFirst i (hselected hi)
  have hfill := filler_volume_of_slots selected first x y hx hfullFirst hvolY
  rw [Finset.sum_congr rfl hlengths] at hfill
  have hminfill := (selected_filler_lower_bound selected a C b ha).trans hfill
  have hcount_le := selected_count_le (F := 1) (idle := 0) (by decide)
    hk hb htarget hC (by decide) (by simpa using hminfill)
  have hcount : (selected.card : ℤ) = k := by omega
  have hz_eq : z = 0 := by omega
  have hsecond : ∀ i ∈ blocks, ∀ t ∈ second i, 0 ≤ x t + y t := by
    intro i hi t ht
    have htH := hhorizon i hi (Finset.subset_union_right ht)
    exact add_nonneg (hX_nonneg t htH) (hY_nonneg t htH)
  have hjoint := joint_volume_of_slots blocks selected first second x y
    hselected (hfirst hz_eq) hfullFirst hsecond hfullSecond hvolTotal
  have hlengthSum : ∀ i ∈ selected,
      ((first i).card : ℤ) + ((second i).card : ℤ) = C - a i + 2 * a i := by
    intro i hi
    rw [hlengths i hi, hlenSecond i hi]
  rw [Finset.sum_congr rfl hlengthSum] at hjoint
  exact ⟨hcount, hz_eq, selected_sum_eq_of_joint_volume selected a hcount hfill hjoint⟩

/-- A subset of the prescribed cardinality and sum gives the prescribed
volumes for the two jobs and meets the startup budget at zero idle volume. -/
theorem completeness {ι : Type*} (selected : Finset ι) (a : ι → ℤ)
    {F n k C allA target : ℤ} (hcount : (selected.card : ℤ) = k)
    (hsum : (∑ i ∈ selected, a i) = target) :
    F * (allA + ∑ i ∈ selected, (2 * a i)) = F * (allA + 2 * target) ∧
    F * (∑ i ∈ selected, (C - a i)) = F * (k * C - target) ∧
    2 + (n - (selected.card : ℤ)) = 2 + n - k := by
  rw [← Finset.mul_sum, selected_filler_eq, hcount, hsum]
  exact ⟨rfl, rfl, by omega⟩

end PLTR.OfflineSubsetSum

#print axioms PLTR.OfflineSubsetSum.soundness
#print axioms PLTR.OfflineSubsetSum.total_block_charge
#print axioms PLTR.OfflineSubsetSum.soundness_unscaled
#print axioms PLTR.OfflineSubsetSum.completeness
#print axioms PLTR.OfflineSubsetSum.filler_volume_of_slots
#print axioms PLTR.OfflineSubsetSum.joint_volume_of_slots
#print axioms PLTR.OfflineSubsetSum.selected_sum_eq_of_joint_volume
#print axioms PLTR.OfflineSubsetSum.soundness_of_slots

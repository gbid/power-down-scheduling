import PLTR.OnlineComposition
import Mathlib.Data.Finset.Lattice.Fold

namespace PLTR.Online

/-- Keep processors awake from their first use in a pool through its final
slot. The value only uses current and previous loads. -/
def held (lo hi : ℕ) (load : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t < hi then (Finset.Ico lo (t+1)).sup load else 0

theorem held_zero {lo hi t : ℕ} (load : ℕ → ℕ) (ht : ¬ (lo ≤ t ∧ t < hi)) :
    held lo hi load t = 0 := by
  by_cases h : t < hi
  · have : t+1 ≤ lo := by omega
    simp [held, h, Finset.Ico_eq_empty_of_le this]
  · simp [held, h]

theorem held_ge_load {lo hi t : ℕ} (load : ℕ → ℕ) (ht : lo ≤ t ∧ t < hi) :
    load t ≤ held lo hi load t := by
  simp only [held, ite_eq_left ht.2]
  exact Finset.le_sup (Finset.mem_Ico.mpr ⟨ht.1,Nat.lt_succ_self _⟩)

theorem held_mono {lo hi s t : ℕ} (f : ℕ → ℕ) (hst : s ≤ t) (ht : t < hi) :
    held lo hi f s ≤ held lo hi f t := by
  have hs := hst.trans_lt ht
  simp only [held, ite_eq_left hs, ite_eq_left ht]
  exact Finset.sup_mono (fun x hx => Finset.mem_Ico.mpr
    ⟨(Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2.trans_le (Nat.succ_le_succ hst)⟩)

private theorem wakes_held_before (lo hi : ℕ) (f : ℕ → ℕ) {h : ℕ} (hhi : h ≤ hi) :
    wakes h (held lo hi f) = previous (held lo hi f) h := by
  induction h with
  | zero => simp [wakes, previous]
  | succ h ih =>
    rw [wakes_succ, ih (by omega)]
    change _ = held lo hi f h
    apply Nat.add_sub_of_le
    cases h with
    | zero => exact Nat.zero_le _
    | succ n => exact held_mono f (Nat.le_succ _) (by omega)

theorem held_cost_le {lo hi H : ℕ} (f : ℕ → ℕ) (q M : ℝ) (hq : 0 ≤ q)
    (hM : 0 ≤ M) (bound : ∀ t < H, lo ≤ t → t < hi → (f t : ℝ) ≤ M) :
    cost q H (held lo hi f) ≤ (q + (hi-lo : ℕ)) * M := by
  let peak := (Finset.Ico lo (min H hi)).sup f
  have hp : (peak : ℝ) ≤ M := by
    by_cases ne : (Finset.Ico lo (min H hi)).Nonempty
    · obtain ⟨t,ht,eq⟩ := Finset.exists_mem_eq_sup _ ne f
      obtain ⟨lo',up⟩ := Finset.mem_Ico.mp ht
      simpa [peak,eq] using bound t (lt_of_lt_of_le up (min_le_left ..)) lo'
        (lt_of_lt_of_le up (min_le_right ..))
    · simpa [peak, Finset.not_nonempty_iff_eq_empty.mp ne] using hM
  have slotBound (t : ℕ) (ht : t < H) : held lo hi f t ≤ peak := by
    by_cases he : t < hi
    · simp only [held, ite_eq_left he]
      apply Finset.sup_mono
      intro u hu
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hu
      exact Finset.mem_Ico.mpr ⟨h1,lt_min (by omega) (by omega)⟩
    · simp [held, he]
  have timeBound : poweredTime H (held lo hi f) ≤ (hi-lo)*peak := by
    calc
      _ = ∑ t ∈ (Finset.range H).filter (fun t => lo ≤ t ∧ t < hi), held lo hi f t := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) (fun t ht hno =>
          held_zero f (fun hw => hno (Finset.mem_filter.mpr ⟨ht,hw⟩)))
      _ ≤ ∑ _t ∈ Finset.Ico lo hi, peak := by
        apply (Finset.sum_le_sum (g := fun _ => peak) _).trans
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t ht; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2
          · intros; exact Nat.zero_le _
        · intro t ht; exact slotBound _ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
      _ = _ := by simp
  have wakeBound : wakes H (held lo hi f) ≤ peak := by
    have pre := wakes_held_before lo hi f (h := min H hi) (min_le_right ..)
    have eq : wakes (min H hi) (held lo hi f) = wakes H (held lo hi f) := by
      apply Finset.sum_subset (Finset.range_mono (min_le_left ..))
      intro t ht hn
      have hh : hi ≤ t := by
        simp only [Finset.mem_range] at ht hn
        omega
      simp [held, Nat.not_lt_of_le hh]
    rw [← eq, pre]
    generalize he : min H hi = n
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      exact slotBound n (by omega)
  have hw := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr wakeBound) hq
  have hr := Nat.cast_le (α := ℝ).mpr timeBound
  push_cast only [Nat.cast_mul] at hr
  calc
    cost q H (held lo hi f) ≤ ((hi-lo : ℕ) : ℝ)*peak + q*peak := add_le_add hr hw
    _ = (q + (hi-lo : ℕ))*peak := by rw [add_mul, add_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end PLTR.Online

import PLTR.CriticalFamily
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace PLTR

/-- Removing a nonempty section entirely at the floor would strictly raise density
if the remainder were still tight. Maximality rules this out for a used level. -/
theorem IsCritical.remainder_not_tight {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)} {k : ℕ} (hk : 0 < k)
    (critical : ∀ l, 0 < l → l ≤ I.processors → IsCritical I s C l)
    (hm : k ≤ I.processors) (used : ∃ t : Slot I, Engaged (busy I s) k t)
    {A : Finset (Slot I)} (sub : A ⊆ C k) (nonempty : A.Nonempty)
    (atFloor : ∀ t ∈ A, busy I s t = k - 1) : ¬ VolumeTight I s (C k \ A) := by
  classical
  intro remTight
  obtain ⟨nested, engaged, tight, floor⟩ := (critical k hk hm).1
  have remCandidate : CriticalCandidate I s C k (C k \ A) := by
    refine ⟨?_, ?_, remTight, fun u hu => floor u (Finset.mem_sdiff.mp hu).1⟩
    · intro l hkl hl u hu
      refine Finset.mem_sdiff.mpr ⟨nested l hkl hl hu, ?_⟩
      intro ha
      have hf := (critical l (by omega) hl).1.2.2.2 u hu
      have he := atFloor u ha
      omega
    · intro t ht
      refine Finset.mem_sdiff.mpr ⟨engaged t ht, ?_⟩
      intro ha
      have ht' := ht.1
      have := atFloor t ha
      omega
  have le := (critical k hk hm).2.1 used _ remCandidate
  obtain ⟨t, ht⟩ := used
  have mem := remCandidate.2.1 t ht
  have bigger : (k - 1) * (C k \ A).card < ∑ u ∈ C k \ A, busy I s u := by
    have strict := Finset.sum_lt_sum (s := C k \ A)
      (fun u hu => floor u (Finset.mem_sdiff.mp hu).1)
      ⟨t, mem, lt_of_lt_of_le (Nat.sub_lt hk (by decide : 0 < 1)) ht.1⟩
    simpa [Nat.mul_comm] using strict
  have count : (C k \ A).card + A.card = (C k).card := Finset.card_sdiff_add_card_eq_card sub
  have split : (∑ u ∈ C k \ A, busy I s u) + (k-1) * A.card = ∑ u ∈ C k, busy I s u := by
    have repl := Finset.sum_congr (s₁ := A) rfl atFloor
    simpa [repl, Nat.mul_comm A.card] using
      (Finset.sum_sdiff sub (f := busy I s))
  unfold density at le
  rw [show (∑ j, forced I j (C k \ A)) = _ from remTight,
      show (∑ j, forced I j (C k)) = _ from tight] at le
  let ca : ℚ := A.card
  let cr : ℚ := (C k \ A).card
  let vr : ℚ := ((∑ u ∈ C k \ A, busy I s u : ℕ) : ℚ)
  let base : ℚ := (k - 1 : ℕ)
  have ha : 0 < ca := by dsimp [ca]; exact_mod_cast nonempty.card_pos
  have hr : 0 < cr := by dsimp [cr]; exact_mod_cast (Finset.card_pos.mpr ⟨t, mem⟩)
  have hv : base * cr < vr := by dsimp only [base, cr, vr]; exact_mod_cast bigger
  rw [← count, ← split] at le
  push_cast only [Nat.cast_add, Nat.cast_mul] at le
  change vr / cr ≤ (vr + base * ca) / (cr + ca) at le
  have mulLe := (div_le_div_iff₀ hr (add_pos hr ha)).mp le
  nlinarith [mul_lt_mul_of_pos_right hv ha]

end PLTR

import PLTR.OnlineModel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp

namespace PLTR.Online

/-- Running the energy scheduler at any positive price gives a peak bound,
even when tested on a horizon shorter than the price parameter. -/
theorem peak_price_bound {A C} (hA : EnergyGuarantee C A) (hC : 0 ≤ C)
    {q : ℝ} (hq : 0 ≤ q) {J H m s} (v : Valid J) (d : EndsBy J H)
    (hs : Serves J H s) (hm : Fits H m s) {t : ℕ} (ht : t < H) :
    q * ((execute (A q) J t).jobs.card : ℝ) ≤ C * ((q + H) * m) := by
  let on := fun t => (execute (A q) J t).on
  have hc := hA.compatible q hq J H v d t ht
  have hw : (execute (A q) J t).jobs.card ≤ wakes H on :=
    hc.trans (on_le_wakes on ht)
  calc
    _ ≤ q * (wakes H on : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hw) hq
    _ ≤ cost q H on := le_add_of_nonneg_left (Nat.cast_nonneg _)
    _ ≤ C * cost q H (fun _ => m) := hA.bound q hq J H v d s _ hs hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (cost_constant_le q hq H m) hC

/-- With a known positive horizon, a finite wake price yields the
constructive (1+ε)C reduction. -/
theorem known_horizon_peak {A C} (hA : EnergyGuarantee C A) (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) {J H m s} (hH : 0 < H) (v : Valid J)
    (d : EndsBy J H) (hs : Serves J H s) (hm : Fits H m s)
    {t : ℕ} (ht : t < H) :
    ((execute (A ((H : ℝ) / ε)) J t).jobs.card : ℝ) ≤ (1 + ε) * C * m := by
  let q : ℝ := H / ε
  have hq : 0 < q := div_pos (by exact_mod_cast hH) hε
  have he : q * ε = H := div_mul_cancel₀ _ hε.ne'
  apply (le_of_mul_le_mul_left _ hq)
  calc
    q * _ ≤ C * ((q + H) * m) := peak_price_bound hA hC hq.le v d hs hm ht
    _ = q * ((1+ε)*C*m) := by nth_rw 1 [← he]; ring

open Filter

private noncomputable def largePrices : Ultrafilter ℕ := Ultrafilter.of atTop

private theorem largePrices_ge (n : ℕ) : ∀ᶠ k in largePrices, n ≤ k :=
  (Ultrafilter.of_le (atTop : Filter ℕ)) (eventually_ge_atTop n)

private def clipped (A : ℝ → Policy PoweredAction) (n t : ℕ) (V : Input) : Finset Task :=
  (A n t V).jobs ∩ V

private theorem exists_stable (A : ℝ → Policy PoweredAction) (t : ℕ) (V : Input) :
    ∃ a ∈ V.powerset, ∀ᶠ n in largePrices, clipped A n t V = a := by
  apply (Ultrafilter.eventually_exists_mem_iff (f := largePrices) V.powerset.finite_toSet).mp
  exact Eventually.of_forall fun n => ⟨_, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩

/-- Shared choices on all finite arrival histories give one strategy for
unknown horizons. This compactness construction is noncomputable. -/
noncomputable def limitingPolicy (A : ℝ → Policy PoweredAction) : Policy (Finset Task) :=
  fun t V => (exists_stable A t V).choose

private theorem stabilizes {A C} (hA : EnergyGuarantee C A) {J H}
    (v : Valid J) (d : EndsBy J H) :
    ∀ᶠ n : ℕ in largePrices, ∀ t ∈ Finset.range H,
      (execute (A n) J t).jobs = execute (limitingPolicy A) J t := by
  apply (Finset.eventually_all _).mpr
  intro t ht
  apply ((exists_stable A t (visible J t)).choose_spec.2).mono
  intro n hn
  have ha : (execute (A n) J t).jobs ⊆ visible J t := by
    intro j hj
    have he := (hA.serves n (Nat.cast_nonneg _) J H v d).eligible t (Finset.mem_range.mp ht) j hj
    exact Finset.mem_filter.mpr ⟨he.1, he.2.1⟩
  change (execute (A n) J t).jobs ∩ visible J t = _ at hn
  simpa only [execute, limitingPolicy, Finset.inter_eq_left.mpr ha] using (show (execute (A n) J t).jobs = (exists_stable A t (visible J t)).choose from (Finset.inter_eq_left.mpr ha).symm.trans hn)

theorem serves_congr {J H s u} (hs : Serves J H s)
    (h : ∀ t ∈ Finset.range H, s t = u t) : Serves J H u := by
  constructor
  · intro t ht j hj
    exact hs.eligible t ht j (h t (Finset.mem_range.mpr ht) ▸ hj)
  · intro j hj
    rw [← hs.volume j hj]
    congr 1
    exact Finset.filter_congr fun t ht => by rw [h t ht]

/-- A strict C-competitive energy strategy implies a strict C-competitive
machine strategy with no horizon information, for real nonnegative C. -/
theorem machine_of_energy {A C} (hA : EnergyGuarantee C A) (hC : 0 ≤ C) :
    MachineGuarantee (fun _ => C) (limitingPolicy A) := by
  constructor
  · intro J H v d
    obtain ⟨n, hn⟩ := (stabilizes hA v d).exists
    exact serves_congr (hA.serves n (Nat.cast_nonneg _) J H v d) hn
  · intro J H v d m s hs hm t ht
    let k : ℝ := (execute (limitingPolicy A) J t).card
    change k ≤ C * m
    by_contra! hlt
    have hpos : 0 < k - C * m := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (C * H * m / (k - C*m))
    obtain ⟨n, hn, hstab⟩ := ((largePrices_ge N).and (stabilizes hA v d)).exists
    have hstrict := (div_lt_iff₀ hpos).mp (hN.trans_le (Nat.cast_le.mpr hn))
    have hb := peak_price_bound hA hC (q := (n : ℝ)) (Nat.cast_nonneg _) v d hs hm ht
    rw [hstab t (Finset.mem_range.mpr ht)] at hb
    change (n : ℝ) * k ≤ _ at hb
    linarith only [hstrict, hb]

end PLTR.Online

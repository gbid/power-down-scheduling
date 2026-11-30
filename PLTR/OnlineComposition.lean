import PLTR.OnlineModel
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat

namespace PLTR.Online

theorem Valid.subset {J K : Input} (v : Valid J) (h : K ⊆ J) : Valid K :=
  fun j hj => v j (h hj)

theorem EndsBy.subset {J K : Input} {H} (d : EndsBy J H) (h : K ⊆ J) : EndsBy K H :=
  fun j hj => d j (h hj)

theorem Serves.restrict {J H s} (hs : Serves J H s) (K : Input) (sub : K ⊆ J) :
    Serves K H (fun t => s t ∩ K) := by
  constructor
  · intro t ht j hj
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hj
    exact ⟨b,(hs.eligible t ht j a).2⟩
  · intro j hj
    simpa [hj] using hs.volume j (sub hj)

theorem Serves.volume_eq_work {J H s} (hs : Serves J H s) :
    ∑ j ∈ J, j.demand = ∑ t ∈ Finset.range H, (s t).card := by
  calc
    _ = ∑ j ∈ J, ∑ t ∈ Finset.range H, if j ∈ s t then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← hs.volume j hj, Finset.card_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.card_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hj => (hs.eligible t (Finset.mem_range.mp ht) j hj).1

theorem work_le_poweredTime {J H s on} (hs : Serves J H s) (hc : Compatible H s on) :
    ∑ j ∈ J, j.demand ≤ poweredTime H on := by
  rw [hs.volume_eq_work]
  exact Finset.sum_le_sum fun t ht => hc t (Finset.mem_range.mp ht)

theorem cost_congr {H : ℕ} {a b : ℕ → ℕ} (q : ℝ)
    (h : ∀ t < H, a t = b t) : cost q H a = cost q H b := by
  have hr : poweredTime H a = poweredTime H b :=
    Finset.sum_congr rfl (fun t ht => h t (Finset.mem_range.mp ht))
  have hw : wakes H a = wakes H b := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hp : previous a t = previous b t := by
      cases t with
      | zero => rfl
      | succ n => exact h n (by omega)
    rw [h t ht', hp]
  simp [cost, hr, hw]

theorem cost_add_le (q : ℝ) (hq : 0 ≤ q) (H : ℕ) (a b : ℕ → ℕ) :
    cost q H (fun t => a t + b t) ≤ cost q H a + cost q H b := by
  have hw : wakes H (fun t => a t + b t) ≤ wakes H a + wakes H b := by
    unfold wakes
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    cases t <;> simp only [previous] <;> omega
  have hr : poweredTime H (fun t => a t + b t) = poweredTime H a + poweredTime H b := by
    simp [poweredTime, Finset.sum_add_distrib]
  have hw' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hw) hq
  push_cast at hw'
  unfold cost
  rw [hr, Nat.cast_add, mul_add] at *
  linarith

theorem cost_sum_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (q : ℝ) (hq : 0 ≤ q)
    (H : ℕ) (on : ι → ℕ → ℕ) :
    cost q H (fun t => ∑ i ∈ I, on i t) ≤ ∑ i ∈ I, cost q H (on i) := by
  induction I using Finset.induction_on with
  | empty =>
    have hz : wakes H (fun _ => 0) = 0 := by
      cases H with
      | zero => simp [wakes]
      | succ k => exact wakes_constant_succ _ _
    simp [cost, poweredTime, hz]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (cost_add_le q hq H _ _).trans (add_le_add_right ih _)

theorem Serves.union {J K : Input} {H : ℕ} {a b : Assignment}
    (ha : Serves J H a) (hb : Serves K H b) (hd : Disjoint J K) :
    Serves (J ∪ K) H (fun t => a t ∪ b t) := by
  constructor
  · intro t ht j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨hm,w⟩ := ha.eligible t ht j hj
      exact ⟨Finset.mem_union_left _ hm,w⟩
    · obtain ⟨hm,w⟩ := hb.eligible t ht j hj
      exact ⟨Finset.mem_union_right _ hm,w⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · rw [← ha.volume j h]
      congr 1
      apply Finset.filter_congr
      intro t ht
      have no : j ∉ b t := fun hb' => Finset.disjoint_left.mp hd h
        (hb.eligible t (Finset.mem_range.mp ht) j hb').1
      simp [no]
    · rw [← hb.volume j h]
      congr 1
      apply Finset.filter_congr
      intro t ht
      have no : j ∉ a t := fun ha' => Finset.disjoint_left.mp hd
        (ha.eligible t (Finset.mem_range.mp ht) j ha').1 h
      simp [no]

def combine (A B : Policy PoweredAction) : Policy PoweredAction :=
  fun t J => ⟨(A t J).jobs ∪ (B t J).jobs, (A t J).on + (B t J).on⟩

def onClass (P : Task → Bool) (A : Policy PoweredAction) : Policy PoweredAction :=
  fun t J => A t (J.filter fun j => P j)

theorem execute_onClass (P : Task → Bool) (A : Policy PoweredAction) (J : Input) (t : ℕ) :
    execute (onClass P A) J t = execute A (J.filter fun j => P j) t := by
  unfold execute onClass visible
  rw [Finset.filter_comm]

end PLTR.Online

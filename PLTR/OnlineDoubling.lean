import PLTR.OnlineComposition
import PLTR.OnlineImmediate
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace PLTR.Online

/-- The ability to serve a finite input on the given number of processors.
The horizon has no effect once it contains every deadline. -/
def HasCapacity (J : Input) (m : ℕ) : Prop :=
  ∀ H, EndsBy J H → ∃ s : Assignment, Serves J H s ∧ Fits H m s

theorem Serves.hasCapacity {J : Input} {H m : ℕ} {s : Assignment} (hs : Serves J H s)
    (fit : Fits H m s) : HasCapacity J m := by
  classical
  intro K ends
  let clipped (t : ℕ) := if t < H then s t else ∅
  refine ⟨clipped, ⟨?_,?_⟩, ?_⟩
  · intro t ht j hm
    by_cases h : t < H
    · exact hs.eligible t h j (by simpa [clipped,h] using hm)
    · simp [clipped,h] at hm
  · intro j hj
    rw [← hs.volume j hj]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases h : t < H
    · simp only [clipped,h,ite_true,true_and]
      exact and_iff_right_iff_imp.mpr fun hm => (hs.eligible t h j hm).2.2.trans_le (ends j hj)
    · simp [clipped,h]
  · intro t ht
    by_cases h : t < H
    · simpa [clipped,h] using fit t h
    · simp [clipped,h]

theorem HasCapacity.subset {J K : Input} {m : ℕ} (h : HasCapacity J m) (sub : K ⊆ J) :
    HasCapacity K m := by
  intro H ends
  -- Choose a horizon containing the larger input, then transfer the restriction.
  let H' := J.sup Task.deadline
  have full : EndsBy J H' := fun j hj => Finset.le_sup hj
  obtain ⟨s, hs, fit⟩ := h H' full
  have shrunk : Fits H' m (fun t => s t ∩ K) := by
    intro t ht
    exact (Finset.card_le_card Finset.inter_subset_left).trans (fit t ht)
  exact ((hs.restrict K sub).hasCapacity shrunk) H ends

theorem HasCapacity.mono {J : Input} {m n : ℕ} (h : HasCapacity J m) (le : m ≤ n) :
    HasCapacity J n := by
  intro H ends
  obtain ⟨s,hs,fit⟩ := h H ends
  exact ⟨s,hs,fun t ht => (fit t ht).trans le⟩

theorem valid_has_capacity {J : Input} (valid : Valid J) : HasCapacity J J.card := by
  intro H ends
  have hs := immediate_serves valid ends
  exact ⟨_,hs,fun t ht => Finset.card_le_card fun j hj => (hs.eligible t ht j hj).1⟩

/-- Exact optimum peak of the revealed finite prefix. Invalid inputs are
outside the guarantee and take the default value zero. -/
noncomputable def optimumPeak (J : Input) : ℕ := by
  classical
  exact if h : ∃ m, HasCapacity J m then Nat.find h else 0

theorem optimumPeak_capacity {J : Input} (valid : Valid J) : HasCapacity J (optimumPeak J) := by
  classical
  have h : ∃ m, HasCapacity J m := ⟨J.card,valid_has_capacity valid⟩
  unfold optimumPeak
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem optimumPeak_le {J : Input} {m : ℕ} (fit : HasCapacity J m) : optimumPeak J ≤ m := by
  classical
  have h : ∃ n, HasCapacity J n := ⟨m,fit⟩
  unfold optimumPeak
  rw [dite_eq_left h]
  exact Nat.find_min' h fit

noncomputable def poolIndex (J : Input) (j : Task) : ℕ :=
  Nat.clog 2 (optimumPeak (visible J j.release))

noncomputable def poolJobs (J : Input) (e : ℕ) : Input := by
  classical
  exact J.filter fun j => poolIndex J j = e

theorem mem_poolJobs {J : Input} {j : Task} {e : ℕ} :
    j ∈ poolJobs J e ↔ j ∈ J ∧ poolIndex J j = e := by
  classical
  simp [poolJobs]

noncomputable def usedPools (J : Input) : Finset ℕ := J.image (poolIndex J)

private theorem visible_subset (J : Input) (t : ℕ) : visible J t ⊆ J := Finset.filter_subset _ _

private theorem visible_visible_of_le {r t : ℕ} (le : r ≤ t) (J : Input) :
    visible (visible J t) r = visible J r := by
  ext j
  simp only [visible, Finset.mem_filter]
  exact ⟨fun ⟨⟨hm,_⟩,hr⟩ => ⟨hm,hr⟩, fun ⟨hm,hr⟩ => ⟨⟨hm,hr.trans le⟩,hr⟩⟩

theorem poolIndex_visible {J : Input} {t : ℕ} {j : Task} (hj : j ∈ visible J t) :
    poolIndex (visible J t) j = poolIndex J j := by
  unfold poolIndex
  rw [visible_visible_of_le (Finset.mem_filter.mp hj).2]

theorem poolJobs_visible (J : Input) (t e : ℕ) :
    poolJobs (visible J t) e = visible (poolJobs J e) t := by
  ext j
  rw [mem_poolJobs]
  change _ ↔ j ∈ (poolJobs J e).filter (fun k => k.release ≤ t)
  rw [Finset.mem_filter, mem_poolJobs]
  constructor
  · rintro ⟨hv,he⟩
    obtain ⟨hj,hr⟩ := Finset.mem_filter.mp hv
    exact ⟨⟨hj,(poolIndex_visible hv).symm.trans he⟩,hr⟩
  · rintro ⟨⟨hj,he⟩,hr⟩
    have hv : j ∈ visible J t := Finset.mem_filter.mpr ⟨hj,hr⟩
    exact ⟨hv,(poolIndex_visible hv).trans he⟩

theorem poolJobs_capacity {J : Input} (valid : Valid J) {e : ℕ} (he : e ∈ usedPools J) :
    HasCapacity (poolJobs J e) (2^e) := by
  classical
  obtain ⟨j,hj,idx⟩ := Finset.mem_image.mp he
  let jobs := poolJobs J e
  let R := jobs.image Task.release
  have jm : j ∈ jobs := mem_poolJobs.mpr ⟨hj,idx⟩
  let nonempty : R.Nonempty := ⟨j.release, Finset.mem_image_of_mem _ jm⟩
  let latest := R.max' nonempty
  obtain ⟨u,hu,rel⟩ := Finset.mem_image.mp (Finset.max'_mem R nonempty)
  have subset : jobs ⊆ visible J u.release := by
    intro v hv
    have most := Finset.le_max' R v.release (Finset.mem_image_of_mem _ hv)
    exact Finset.mem_filter.mpr ⟨(mem_poolJobs.mp hv).1, rel.symm ▸ most⟩
  have vp := valid.subset (visible_subset J u.release)
  have bound : optimumPeak (visible J u.release) ≤ 2^e := by
    rw [← (mem_poolJobs.mp hu).2]
    exact Nat.le_pow_clog (by decide) _
  exact ((optimumPeak_capacity vp).mono bound).subset subset

/-- Every job permanently enters the pool determined at its original release. -/
noncomputable def doublingPolicy (A : ℕ → Policy Input) : Policy Input := fun t J =>
  (usedPools J).biUnion fun e => A (2^e) t (poolJobs J e)

/-- A known-capacity algorithm need only work on inputs with that capacity. -/
structure KnownCapacityPolicy (A : ℕ → Policy Input) (limit : ℕ → Input → ℕ) : Prop where
  serves : ∀ m J H, 0 < m → Valid J → EndsBy J H → HasCapacity J m →
    Serves J H (execute (A m) J)
  fits : ∀ m J H, 0 < m → Valid J → EndsBy J H → HasCapacity J m →
    Fits H (limit m J) (execute (A m) J)

private theorem pool_plan {A : ℕ → Policy Input} {limit : ℕ → Input → ℕ}
    (known : KnownCapacityPolicy A limit) {J : Input} {H e : ℕ} (valid : Valid J)
    (ends : EndsBy J H) (he : e ∈ usedPools J) :
    Serves (poolJobs J e) H (execute (A (2^e)) (poolJobs J e)) ∧
      Fits H (limit (2^e) (poolJobs J e)) (execute (A (2^e)) (poolJobs J e)) := by
  have sub : poolJobs J e ⊆ J := fun _ hj => (mem_poolJobs.mp hj).1
  have mpos : 0 < (2 : ℕ)^e := by positivity
  have cap := poolJobs_capacity valid he
  exact ⟨known.serves _ _ _ mpos (valid.subset sub) (ends.subset sub) cap,
    known.fits _ _ _ mpos (valid.subset sub) (ends.subset sub) cap⟩

/-- The online action agrees with independently executing the permanent
pools on their own revealed prefixes. -/
theorem execute_doubling_eq {A : ℕ → Policy Input} {limit : ℕ → Input → ℕ}
    (known : KnownCapacityPolicy A limit) {J : Input} {H t : ℕ}
    (valid : Valid J) (ends : EndsBy J H) (ht : t < H) :
    execute (doublingPolicy A) J t =
      (usedPools J).biUnion fun e => execute (A (2^e)) (poolJobs J e) t := by
  classical
  ext j
  change j ∈ (usedPools (visible J t)).biUnion _ ↔ _
  rw [Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨e,he,job⟩
    obtain ⟨k,hk,idx⟩ := Finset.mem_image.mp he
    have global : e ∈ usedPools J :=
      Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, (poolIndex_visible hk).symm.trans idx⟩
    refine ⟨e,global,?_⟩
    change j ∈ A (2^e) t (visible (poolJobs J e) t)
    rwa [← poolJobs_visible]
  · rintro ⟨e,he,job⟩
    have eligible := (pool_plan known valid ends he).1.eligible t ht j job
    obtain ⟨orig,idx⟩ := mem_poolJobs.mp eligible.1
    have visibleJ : j ∈ visible J t := Finset.mem_filter.mpr ⟨orig,eligible.2.1⟩
    refine ⟨e,Finset.mem_image.mpr ⟨j,visibleJ,(poolIndex_visible visibleJ).trans idx⟩,?_⟩
    rwa [poolJobs_visible]

theorem doubling_serves {A : ℕ → Policy Input} {limit : ℕ → Input → ℕ}
    (known : KnownCapacityPolicy A limit) {J : Input} {H : ℕ}
    (valid : Valid J) (ends : EndsBy J H) :
    Serves J H (execute (doublingPolicy A) J) := by
  classical
  constructor
  · intro t ht j hj
    rw [execute_doubling_eq known valid ends ht] at hj
    obtain ⟨e,he,hj⟩ := Finset.mem_biUnion.mp hj
    have h := (pool_plan known valid ends he).1.eligible t ht j hj
    exact ⟨(mem_poolJobs.mp h.1).1,h.2⟩
  · intro j hj
    let e := poolIndex J j
    have he : e ∈ usedPools J := Finset.mem_image_of_mem _ hj
    have own : j ∈ poolJobs J e := mem_poolJobs.mpr ⟨hj,rfl⟩
    rw [← (pool_plan known valid ends he).1.volume j own]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    apply and_congr_right
    intro ht
    rw [execute_doubling_eq known valid ends ht, Finset.mem_biUnion]
    constructor
    · rintro ⟨d,hd,hj'⟩
      have eq := (mem_poolJobs.mp ((pool_plan known valid ends hd).1.eligible t ht j hj').1).2
      have ed : e = d := eq
      simpa only [ed] using hj'
    · exact fun h => ⟨e,he,h⟩

theorem doubling_card_le_pool_sum {A : ℕ → Policy Input} {limit : ℕ → Input → ℕ}
    (known : KnownCapacityPolicy A limit) {J : Input} {H t : ℕ}
    (valid : Valid J) (ends : EndsBy J H) (ht : t < H) :
    (execute (doublingPolicy A) J t).card ≤ ∑ e ∈ usedPools J, limit (2^e) (poolJobs J e) := by
  classical
  rw [execute_doubling_eq known valid ends ht]
  apply Finset.card_biUnion_le.trans
  exact Finset.sum_le_sum fun e he => (pool_plan known valid ends he).2 t ht

theorem usedPools_le_clog {J : Input} {m : ℕ} (cap : HasCapacity J m)
    {e : ℕ} (he : e ∈ usedPools J) : e ≤ Nat.clog 2 m := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  exact Nat.clog_mono_right 2 (optimumPeak_le (cap.subset (visible_subset _ _)))

theorem pow_clog_two_le_twice {m : ℕ} (positive : 0 < m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases one : m ≤ 1
  · have eq : m = 1 := by omega
    simp [eq]
  · have big : 1 < m := lt_of_not_ge one
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) big
    change (2 : ℕ) ^ (Nat.clog 2 m - 1) < m at hlt
    have hp := Nat.clog_pos (b := 2) (by decide) big
    have e : Nat.clog 2 m - 1 + 1 = Nat.clog 2 m := by omega
    rw [← e, pow_succ]
    omega

theorem usedPools_sum_pow_le {J : Input} {m : ℕ} (cap : HasCapacity J m)
    (positive : 0 < m) : (∑ e ∈ usedPools J, (2 : ℕ)^e) ≤ 4 * m := by
  have sub : usedPools J ⊆ Finset.range (Nat.clog 2 m + 1) :=
    fun e he => Finset.mem_range.mpr (Nat.lt_succ_of_le (usedPools_le_clog cap he))
  have series (n : ℕ) : (∑ e ∈ Finset.range n, (2 : ℕ)^e) + 1 = 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have h := series (Nat.clog 2 m + 1)
  rw [pow_succ] at h
  exact (Finset.sum_le_sum_of_subset sub).trans (by
    have := pow_clog_two_le_twice positive
    omega)

/-- A common per-processor rate across the nonempty pools multiplies the
geometric budget, even when each pool has an input-dependent bound. -/
theorem doubling_card_adaptive {A : ℕ → Policy Input} {limit : ℕ → Input → ℕ}
    (known : KnownCapacityPolicy A limit) {J : Input} {H t m rate : ℕ}
    (valid : Valid J) (ends : EndsBy J H) (ht : t < H)
    (positive : 0 < m) (cap : HasCapacity J m)
    (perPool : ∀ e ∈ usedPools J, limit (2^e) (poolJobs J e) ≤ rate * 2^e) :
    (execute (doublingPolicy A) J t).card ≤ 4 * rate * m := by
  calc
    _ ≤ ∑ e ∈ usedPools J, limit (2^e) (poolJobs J e) :=
      doubling_card_le_pool_sum known valid ends ht
    _ ≤ ∑ e ∈ usedPools J, rate * 2^e := Finset.sum_le_sum perPool
    _ = rate * ∑ e ∈ usedPools J, (2 : ℕ)^e := by rw [Finset.mul_sum]
    _ ≤ rate * (4 * m) := Nat.mul_le_mul_left _ (usedPools_sum_pow_le cap positive)
    _ = _ := by ac_rfl

theorem HasCapacity.pos_of_nonempty {J : Input} {m : ℕ} (cap : HasCapacity J m)
    (valid : Valid J) (nonempty : J.Nonempty) : 0 < m := by
  let H := J.sup Task.deadline
  obtain ⟨s,hs,fit⟩ := cap H (fun _ hj => Finset.le_sup hj)
  obtain ⟨j,hj⟩ := nonempty
  have positive := (valid j hj).1
  have nonemptySlots : ((Finset.range H).filter fun t => j ∈ s t).Nonempty := by
    apply Finset.card_pos.mp
    rwa [hs.volume j hj]
  obtain ⟨t,ht⟩ := nonemptySlots
  obtain ⟨range,hj⟩ := Finset.mem_filter.mp ht
  exact (Finset.card_pos.mpr ⟨j,hj⟩).trans_le (fit t (Finset.mem_range.mp range))

end PLTR.Online

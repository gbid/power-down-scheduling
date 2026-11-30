import PLTR.OnlineHold
import PLTR.OnlineCharge
import Mathlib.Tactic.Ring

namespace PLTR.Online

def releaseGroup (B i : ℕ) (J : Input) := J.filter fun j => j.release / B = i

def groupLoad (A : Policy (Finset Task)) (J : Input) (B i t : ℕ) :=
  (execute A (releaseGroup B i J) t).card

def groupOn (A : Policy (Finset Task)) (J : Input) (B i : ℕ) :=
  held (i*B) ((i+2)*B) (groupLoad A J B i)

def narrowPolicy (A : Policy (Finset Task)) (B : ℕ) : Policy PoweredAction :=
  fun t J =>
    ⟨(Finset.range (t+1)).biUnion (fun i => execute A (releaseGroup B i J) t),
     ∑ i ∈ Finset.range (t+1), groupOn A J B i t⟩

theorem visible_group_visible {t u : ℕ} (hut : u ≤ t) (B i : ℕ) (J : Input) :
    visible (releaseGroup B i (visible J t)) u = visible (releaseGroup B i J) u := by
  ext j
  simp only [visible, releaseGroup, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨h,_⟩,g⟩,r⟩; exact ⟨⟨h,g⟩,r⟩
  · rintro ⟨⟨h,g⟩,r⟩; exact ⟨⟨⟨h,r.trans hut⟩,g⟩,r⟩

theorem groupOn_visible (A : Policy (Finset Task)) (J : Input) (B i t : ℕ) :
    groupOn A (visible J t) B i t = groupOn A J B i t := by
  unfold groupOn held
  split
  · apply Finset.sup_congr rfl
    intro u hu
    unfold groupLoad execute
    rw [visible_group_visible (by have := (Finset.mem_Ico.mp hu).2; omega)]
  · rfl

theorem narrow_jobs (A : Policy (Finset Task)) (B : ℕ) (J : Input) (t : ℕ) :
    (execute (narrowPolicy A B) J t).jobs =
      (Finset.range (t+1)).biUnion (fun i => execute A (releaseGroup B i J) t) := by
  change (Finset.range _).biUnion _ = _
  apply Finset.biUnion_congr rfl
  intro i _
  exact congrArg (A t) (visible_group_visible (le_refl t) B i J)

theorem narrow_on (A : Policy (Finset Task)) {B : ℕ} (hB : 0 < B)
    (J : Input) {t H : ℕ} (ht : t < H) :
    (execute (narrowPolicy A B) J t).on = ∑ i ∈ Finset.range H, groupOn A J B i t := by
  change (∑ i ∈ Finset.range (t+1), groupOn A (visible J t) B i t) = _
  simp_rw [groupOn_visible]
  apply Finset.sum_subset (Finset.range_mono ht)
  intro i _ hi
  apply held_zero
  have hi' : t < i := by simp only [Finset.mem_range] at hi; omega
  have : i ≤ i*B := Nat.le_mul_of_pos_right i hB
  omega

theorem narrow_serves {A ρ} (a : MachineGuarantee ρ A) (B : ℕ) {J H}
    (v : Valid J) (d : EndsBy J H) :
    Serves J H (fun t => (execute (narrowPolicy A B) J t).jobs) := by
  have group (i : ℕ) := a.serves (releaseGroup B i J) H
    (v.subset (Finset.filter_subset _ _)) (d.subset (Finset.filter_subset _ _))
  constructor
  · intro t ht j hj
    rw [narrow_jobs] at hj
    obtain ⟨i,_,hij⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hg,win⟩ := (group i).eligible t ht j hij
    exact ⟨(Finset.mem_filter.mp hg).1,win⟩
  · intro j hj
    let i := j.release / B
    have hjg : j ∈ releaseGroup B i J := Finset.mem_filter.mpr ⟨hj,rfl⟩
    rw [← (group i).volume j hjg]
    congr 1
    apply Finset.filter_congr
    intro t ht
    rw [narrow_jobs, Finset.mem_biUnion]
    constructor
    · rintro ⟨k,_,hjk⟩
      have eq := (Finset.mem_filter.mp ((group k).eligible t (Finset.mem_range.mp ht) j hjk).1).2
      subst k
      exact hjk
    · intro hji
      have rel := ((group i).eligible t (Finset.mem_range.mp ht) j hji).2.1
      exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self ..).trans rel)),hji⟩

def InTwoBlocks (B : ℕ) (J : Input) : Prop :=
  ∀ j ∈ J, j.deadline ≤ (j.release / B + 2) * B

private theorem within_group {B J i t j} {s : Assignment} {H}
    (hs : Serves (releaseGroup B i J) H s) (win : InTwoBlocks B J) (ht : t < H)
    (hj : j ∈ s t) : i*B ≤ t ∧ t < (i+2)*B := by
  obtain ⟨hg,rel,dead⟩ := hs.eligible t ht j hj
  obtain ⟨hm,eq⟩ := Finset.mem_filter.mp hg
  subst i
  exact ⟨(Nat.div_mul_le_self ..).trans rel,dead.trans_le (win j hm)⟩

theorem narrow_compatible {A ρ} (a : MachineGuarantee ρ A) {B J H}
    (hB : 0 < B) (v : Valid J) (d : EndsBy J H) (win : InTwoBlocks B J) :
    Compatible H (fun t => (execute (narrowPolicy A B) J t).jobs)
      (fun t => (execute (narrowPolicy A B) J t).on) := by
  intro t ht
  change (execute (narrowPolicy A B) J t).jobs.card ≤ (execute (narrowPolicy A B) J t).on
  rw [narrow_jobs,narrow_on A hB J (H := t+1) (by omega)]
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro i _
  let G := releaseGroup B i J
  have g := a.serves G H (v.subset (Finset.filter_subset _ _)) (d.subset (Finset.filter_subset _ _))
  by_cases ne : (execute A G t).Nonempty
  · obtain ⟨j,hj⟩ := ne
    exact held_ge_load (groupLoad A J B i) (within_group g win ht hj)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne, G] at *

/-- Offline group peak of a restricted comparison schedule. -/
def localPeak (B i H : ℕ) (J : Input) (s : Assignment) :=
  (Finset.range H).sup fun t => (s t ∩ releaseGroup B i J).card

theorem localPeak_witness {B i H J s on} (hs : Serves J H s)
    (hc : Compatible H s on) (win : InTwoBlocks B J)
    (hp : 0 < localPeak B i H J s) :
    ∃ t < H, i*B ≤ t ∧ t < (i+2)*B ∧ localPeak B i H J s ≤ on t := by
  have ne : (Finset.range H).Nonempty := by
    by_contra! emp
    simp only [localPeak,emp,Finset.sup_empty,bot_eq_zero,lt_self_iff_false] at hp
  obtain ⟨t,ht,eq⟩ := Finset.exists_mem_eq_sup (Finset.range H) ne
    (fun t => (s t ∩ releaseGroup B i J).card)
  change localPeak B i H J s = _ at eq
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (eq ▸ hp)
  have h := within_group (hs.restrict _ (Finset.filter_subset _ _)) win (Finset.mem_range.mp ht) hj
  exact ⟨t,Finset.mem_range.mp ht,h.1,h.2,eq ▸
    (Finset.card_le_card Finset.inter_subset_left).trans (hc t (Finset.mem_range.mp ht))⟩

/-- The group holding cost only requires a per-group load bound. This lets
the multiplier depend on a bound for the jobs in the relevant class. -/
theorem narrow_cost_of_groupBound {A : Policy (Finset Task)} {B H : ℕ}
    {J : Input} {s : Assignment} {q factor : ℝ}
    (hq : 0 ≤ q) (hB : 0 < B) (factorNonneg : 0 ≤ factor)
    (groupBound : ∀ i t, t < H →
      (groupLoad A J B i t : ℝ) ≤ factor * localPeak B i H J s) :
    cost q H (fun t => (execute (narrowPolicy A B) J t).on) ≤
      factor * (q + 2 * B) * (∑ i ∈ Finset.range H, localPeak B i H J s : ℕ) := by
  calc
    _ = cost q H (fun t => ∑ i ∈ Finset.range H, groupOn A J B i t) :=
      cost_congr q (fun _ ht => narrow_on A hB J ht)
    _ ≤ ∑ i ∈ Finset.range H, cost q H (groupOn A J B i) := cost_sum_le _ q hq _ _
    _ ≤ ∑ i ∈ Finset.range H, (factor * (q + 2 * B)) * localPeak B i H J s := by
      apply Finset.sum_le_sum
      intro i _
      have hold := held_cost_le (lo := i*B) (hi := (i+2)*B) (groupLoad A J B i)
        q (factor * localPeak B i H J s) hq (mul_nonneg factorNonneg (Nat.cast_nonneg _))
        (fun t ht _ _ => groupBound i t ht)
      have width : (i+2)*B-i*B = 2*B := by rw [Nat.add_mul]; omega
      change cost q H (groupOn A J B i) ≤ _ at hold
      rw [width, Nat.cast_mul, Nat.cast_ofNat] at hold
      convert hold using 1; ring
    _ = _ := by simp [Finset.mul_sum]

/-- Each local copy can be compared either to the local peak of the energy
comparator or to the global feasible processor bound, whichever is smaller. -/
theorem narrow_cost {A ρ} (a : MachineGuarantee ρ A) (mono : Monotone ρ)
    (pos : ∀ k, 0 ≤ ρ k) {B H m : ℕ} {J : Input} {s base : Assignment} {q : ℝ}
    (hq : 0 ≤ q) (hB : 0 < B) (v : Valid J) (d : EndsBy J H)
    (hs : Serves J H s) (hb : Serves J H base) (fm : Fits H m base) :
    cost q H (fun t => (execute (narrowPolicy A B) J t).on) ≤
      ρ m * (q + 2 * B) * (∑ i ∈ Finset.range H, localPeak B i H J s : ℕ) := by
  have groupBound (i : ℕ) (t : ℕ) (ht : t < H) :
      (groupLoad A J B i t : ℝ) ≤ ρ m * localPeak B i H J s := by
    let G := releaseGroup B i J
    have sub : G ⊆ J := Finset.filter_subset _ _
    have g := a.bound G H (v.subset sub) (d.subset sub)
    by_cases low : localPeak B i H J s ≤ m
    · apply (g _ _ (hs.restrict G sub)
        (fun u hu => Finset.le_sup (f := fun u => (s u ∩ G).card) (Finset.mem_range.mpr hu))
        t ht).trans
      exact mul_le_mul_of_nonneg_right (mono low) (Nat.cast_nonneg _)
    · apply (g m _ (hb.restrict G sub)
        (fun u hu => (Finset.card_le_card Finset.inter_subset_left).trans (fm u hu)) t ht).trans
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge low))) (pos m)
  exact narrow_cost_of_groupBound hq hB (pos m) groupBound

end PLTR.Online

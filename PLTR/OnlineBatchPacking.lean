import PLTR.OnlineBatch
import PLTR.CompactBlock
import PLTR.CompactBlockVolume
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators

namespace PLTR.Online

def Batch.pieces (b : Batch) : List (ℕ × ℕ) :=
  b.jobs.map fun j => (j.id, j.volume)

def Batch.volume (b : Batch) : ℕ :=
  (b.pieces.map Prod.snd).sum

/-- A batch is packed into one aligned block of length `B`. -/
def Batch.segments (b : Batch) (B : ℕ) : List (ℕ × BlockSegment) :=
  compactBlock B b.pieces

def Batch.rows (b : Batch) (B : ℕ) : ℕ :=
  (b.volume + (B - 1)) / B

theorem Batch.row_lt_iff (b : Batch) {B r : ℕ} (hB : 0 < B) :
    r < b.rows B ↔ r * B < b.volume := by
  unfold Batch.rows
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hB, Nat.succ_mul]
  omega

theorem Batch.cap (b : Batch) {B : ℕ}
    (short : ∀ j ∈ b.jobs, j.volume ≤ B) :
    ∀ i n, (i,n) ∈ b.pieces → n ≤ B := by
  intro i n hm
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
  have count : j.volume = n := congrArg Prod.snd he
  exact count ▸ short j hj

theorem Batch.segments_length_le (b : Batch) (B : ℕ) :
    (b.segments B).length ≤ 2 * (b.pieces.filter fun p => p.2 != 0).length :=
  compactBlock_length _ _

theorem Batch.segments_occupancy (b : Batch) {B r t : ℕ}
    (hB : 0 < B) (ht : t < B) (short : ∀ j ∈ b.jobs, j.volume ≤ B) :
    (∃ i s, (i,s) ∈ b.segments B ∧ s.Covers r t) ↔ r * B + t < b.volume :=
  compactBlock_has_job_iff b.pieces hB ht (b.cap short)

theorem Batch.segments_no_parallel (b : Batch) {B t r r' i : ℕ}
    (hB : 0 < B) (ht : t < B) (short : ∀ j ∈ b.jobs, j.volume ≤ B)
    (ids : (b.jobs.map BlockJob.id).Nodup)
    (h1 : ∃ s, (i,s) ∈ b.segments B ∧ s.Covers r t)
    (h2 : ∃ s, (i,s) ∈ b.segments B ∧ s.Covers r' t) : r = r' := by
  apply compactBlock_no_parallel b.pieces hB ht (b.cap short) _ h1 h2
  simpa [Batch.pieces, List.map_map, Function.comp_def] using ids

theorem Batch.segments_no_conflict (b : Batch) {B t r i j : ℕ}
    (hB : 0 < B) (ht : t < B) (short : ∀ j ∈ b.jobs, j.volume ≤ B)
    (h1 : ∃ s, (i,s) ∈ b.segments B ∧ s.Covers r t)
    (h2 : ∃ s, (j,s) ∈ b.segments B ∧ s.Covers r t) : i = j :=
  compactBlock_no_job_conflict b.pieces hB ht (b.cap short) h1 h2

theorem Batch.segments_job_volume (b : Batch) {B : ℕ} (hB : 0 < B) (i : ℕ) :
    ((b.segments B).map fun p => if p.1 = i then p.2.stop - p.2.first else 0).sum =
      (b.jobs.map fun j => if j.id = i then j.volume else 0).sum := by
  unfold Batch.segments compactBlock
  rw [compactBlockFrom_job_volume b.pieces hB i]
  simp [Batch.pieces, List.map_map, Function.comp_def]

theorem Batch.segments_valid (b : Batch) {B i : ℕ} (hB : 0 < B)
    (short : ∀ j ∈ b.jobs, j.volume ≤ B) {s : BlockSegment}
    (hs : (i,s) ∈ b.segments B) :
    s.processor < b.rows B ∧ s.first < s.stop ∧ s.stop ≤ B := by
  obtain ⟨nonempty,within,_,_,_⟩ :=
    compactBlockFrom_segments_valid b.pieces hB (b.cap short) hs
  have h := (b.segments_occupancy hB (nonempty.trans_le within) short).mp
    ⟨i,s,hs,rfl,le_rfl,nonempty⟩
  exact ⟨(b.row_lt_iff hB).mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h), nonempty, within⟩

/-- The occupied slots on each used row form a nonempty prefix, so power
that row exactly on those slots and wake it once. -/
theorem Batch.segments_row_prefix (b : Batch) {B : ℕ} (hB : 0 < B)
    (short : ∀ j ∈ b.jobs, j.volume ≤ B) (r : Fin (b.rows B)) :
    (∃ i s, (i,s) ∈ b.segments B ∧ s.Covers r.val 0) ∧
      ∀ t u : Fin B, t ≤ u →
        (∃ i s, (i,s) ∈ b.segments B ∧ s.Covers r.val u.val) →
          ∃ i s, (i,s) ∈ b.segments B ∧ s.Covers r.val t.val := by
  refine ⟨(b.segments_occupancy hB hB short).mpr ?_, ?_⟩
  · simpa using (b.row_lt_iff hB).mp r.isLt
  · intro t u htu h
    exact (b.segments_occupancy hB t.isLt short).mpr
      ((Nat.add_le_add_left htu _).trans_lt ((b.segments_occupancy hB u.isLt short).mp h))

/-- The processor-major cell interpretation executes exactly the pieces'
volume on the rows that can be used. -/
theorem Batch.total_residency (b : Batch) {B : ℕ} (hB : 0 < B) :
    (∑ r : Fin (b.rows B), ∑ t : Fin B,
      if r.val * B + t.val < b.volume then (1 : ℕ) else 0) = b.volume := by
  have fits : b.volume ≤ b.rows B * B := by
    by_contra! h
    exact (Nat.lt_irrefl _) ((b.row_lt_iff hB).mpr h)
  calc
    _ = ∑ p : Fin (b.rows B) × Fin B, if p.1.val * B + p.2.val < b.volume then (1 : ℕ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ i : Fin (b.rows B * B), if i.val < b.volume then (1 : ℕ) else 0 := by
      apply Fintype.sum_equiv finProdFinEquiv
      intro p
      have eq : (finProdFinEquiv p).val = p.1.val * B + p.2.val := by
        change p.2.val + B * p.1.val = p.1.val * B + p.2.val
        ac_rfl
      rw [eq]
    _ = _ := by
      rw [Finset.sum_boole]
      exact card_initial fits

def Batch.energy (b : Batch) (B : ℕ) (q : ℝ) : ℝ :=
  (b.volume : ℝ) + (b.rows B : ℝ) * q

/-- Physical residency plus one wake per nonempty processor row. -/
theorem Batch.energy_eq_residency_wakes (b : Batch) {B : ℕ} (hB : 0 < B) (q : ℝ) :
    b.energy B q = ((∑ r : Fin (b.rows B), ∑ t : Fin B,
      if r.val * B + t.val < b.volume then (1 : ℕ) else 0 : ℕ) : ℝ) +
        (b.rows B : ℝ) * q := by
  rw [b.total_residency hB]
  rfl

theorem Batch.energy_le_volume_add (b : Batch) {B : ℕ} (hB : 0 < B)
    (q : ℝ) (hq : 0 ≤ q) :
    b.energy B q ≤ (b.volume : ℝ) + ((b.volume : ℝ) / B + 1) * q := by
  have step : b.rows B * B ≤ b.volume + B := by
    exact (Nat.div_mul_le_self _ _).trans (Nat.add_le_add_left (Nat.sub_le _ _) _)
  have hp : (0 : ℝ) < B := by exact_mod_cast hB
  have bound : (b.rows B : ℝ) ≤ (b.volume : ℝ) / B + 1 := by
    have castStep : (b.rows B : ℝ) * B ≤ (b.volume : ℝ) + B := by exact_mod_cast step
    rw [← div_self hp.ne', ← add_div]
    exact (le_div_iff₀ hp).mpr castStep
  exact add_le_add_right (mul_le_mul_of_nonneg_right bound hq) _

def Batch.jobPresent (b : Batch) (B i t : ℕ) : Prop :=
  ∃ s, (i,s) ∈ b.segments B ∧ s.first ≤ t ∧ t < s.stop

/-- Ignoring the processor labels in the packed output preserves a job's
exact slot volume, since no job appears on two rows in one slot. -/
theorem Batch.job_slot_count (b : Batch) {B : ℕ} (hB : 0 < B)
    (short : ∀ j ∈ b.jobs, j.volume ≤ B) (ids : (b.jobs.map BlockJob.id).Nodup) (i : ℕ) :
    (∑ t : Fin B, @ite ℕ (b.jobPresent B i t.val) (Classical.propDecidable _) 1 0) =
      (b.jobs.map fun j => if j.id = i then j.volume else 0).sum := by
  classical
  let present (r : Fin (b.rows B)) (t : Fin B) : Prop :=
    ∃ s, (i,s) ∈ b.segments B ∧ s.Covers r.val t.val
  have col (t : Fin B) :
      (∑ r : Fin (b.rows B), if present r t then 1 else 0) =
        if b.jobPresent B i t.val then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]
    let S := Finset.univ.filter fun r : Fin (b.rows B) => present r t
    change S.card = _
    by_cases hp : b.jobPresent B i t.val
    · obtain ⟨s, hm, h1, h2⟩ := hp
      let r : Fin (b.rows B) := ⟨s.processor, (b.segments_valid hB short hm).1⟩
      have hr : present r t := ⟨s,hm,rfl,h1,h2⟩
      have he : S = {r} := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hx => Fin.ext (b.segments_no_parallel hB t.isLt short ids hx hr),
          fun hx => hx.symm ▸ hr⟩
      simp [he, show b.jobPresent B i t.val from ⟨s,hm,h1,h2⟩]
    · have he : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        have pp : present r t := (Finset.mem_filter.mp hr).2
        obtain ⟨s, hm, _, h1, h2⟩ := pp
        exact hp ⟨s,hm,h1,h2⟩
      simp [he, hp]
  have fits : 0 + (b.pieces.map Prod.snd).sum ≤ b.rows B * B := by
    simp only [zero_add]
    change b.volume ≤ _
    by_contra! h
    exact (Nat.lt_irrefl _) ((b.row_lt_iff hB).mpr h)
  simp_rw [← col]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p : Fin (b.rows B) × Fin B, if present p.1 p.2 then (1 : ℕ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ u : Fin (b.rows B * B),
        if LinearBlockAssignment i u.val 0 b.pieces then (1 : ℕ) else 0 := by
      apply Fintype.sum_equiv finProdFinEquiv
      intro p
      have eq : (finProdFinEquiv p).val = p.1.val * B + p.2.val := by
        change p.2.val + B * p.1.val = p.1.val * B + p.2.val
        ac_rfl
      rw [eq]
      exact if_congr (compactBlockFrom_covers_iff b.pieces hB p.2.isLt (b.cap short) i) rfl rfl
    _ = _ := by
      rw [sum_indicator_linearBlockAssignment b.pieces i fits]
      simp [Batch.pieces, List.map_map, Function.comp_def]

end PLTR.Online

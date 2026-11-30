import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.ByContra

namespace PLTR.Online

/-- A job eligible in all aligned blocks from `first` through `last`,
using zero-based inclusive block indices. -/
structure BlockJob where
  id : ℕ
  first : ℕ
  last : ℕ
  volume : ℕ
  deriving DecidableEq

structure Batch where
  block : ℕ
  witness : BlockJob
  jobs : List BlockJob
  deriving DecidableEq

def visibleBlocks (t : ℕ) (jobs : List BlockJob) : List BlockJob :=
  jobs.filter fun j => decide (j.first ≤ t)

def trigger (t : ℕ) (jobs : List BlockJob) : Option BlockJob :=
  (visibleBlocks t jobs).find? fun j => decide (j.last = t)

private def future (t : ℕ) (jobs : List BlockJob) : List BlockJob :=
  jobs.filter fun j => decide (t < j.first)

/-- Scan forward. Only a revealed job at its last eligible block can
trigger a flush. When triggered, flush every revealed pending job. -/
def batchesFrom (t : ℕ) : ℕ → List BlockJob → List Batch
  | 0, _ => []
  | n + 1, jobs =>
    match trigger t jobs with
    | none => batchesFrom (t + 1) n jobs
    | some j => ⟨t, j, visibleBlocks t jobs⟩ :: batchesFrom (t + 1) n (future t jobs)

@[simp] theorem mem_visibleBlocks {t : ℕ} {jobs : List BlockJob} {j : BlockJob} :
    j ∈ visibleBlocks t jobs ↔ j ∈ jobs ∧ j.first ≤ t := by
  simp [visibleBlocks]

@[simp] private theorem mem_future {t : ℕ} {jobs : List BlockJob} {j : BlockJob} :
    j ∈ future t jobs ↔ j ∈ jobs ∧ t < j.first := by
  simp [future]

private theorem trigger_spec {t : ℕ} {jobs : List BlockJob} {j : BlockJob}
    (h : trigger t jobs = some j) : j ∈ visibleBlocks t jobs ∧ j.last = t := by
  have eq := List.find?_some (p := fun x : BlockJob => decide (x.last = t)) h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true eq⟩

private theorem no_trigger_advance {t : ℕ} {jobs : List BlockJob}
    (windows : ∀ j ∈ jobs, j.first ≤ j.last)
    (noPast : ∀ j ∈ jobs, t ≤ j.last)
    (h : trigger t jobs = none) : ∀ j ∈ jobs, t + 1 ≤ j.last := by
  intro j hj
  have hlast := noPast j hj
  by_contra! bad
  have eq : j.last = t := by omega
  have seen : j ∈ visibleBlocks t jobs := mem_visibleBlocks.mpr ⟨hj, eq ▸ windows j hj⟩
  exact (List.find?_eq_none.mp h j seen) (decide_eq_true eq)

private theorem future_advance {t : ℕ} {jobs : List BlockJob}
    (windows : ∀ j ∈ jobs, j.first ≤ j.last) :
    ∀ j ∈ future t jobs, t + 1 ≤ j.last := by
  intro j hj
  obtain ⟨old, late⟩ := mem_future.mp hj
  exact Nat.le_trans (Nat.succ_le_of_lt late) (windows j old)

theorem batchesFrom_valid {t n : ℕ} {jobs : List BlockJob}
    (windows : ∀ j ∈ jobs, j.first ≤ j.last)
    (noPast : ∀ j ∈ jobs, t ≤ j.last) {b : Batch} (hb : b ∈ batchesFrom t n jobs) :
    (t ≤ b.block ∧ b.block < t + n) ∧ b.witness ∈ b.jobs ∧ b.witness.last = b.block ∧
      ∀ j ∈ b.jobs, j ∈ jobs ∧ j.first ≤ b.block ∧ b.block ≤ j.last := by
  induction n generalizing t jobs with
  | zero => simp [batchesFrom] at hb
  | succ n ih =>
    cases h : trigger t jobs with
    | none =>
      simp only [batchesFrom, h] at hb
      obtain ⟨⟨lo, hi⟩, hw, he, each⟩ := ih windows (no_trigger_advance windows noPast h) hb
      exact ⟨⟨by omega, by omega⟩, hw, he, each⟩
    | some w =>
      simp only [batchesFrom, h, List.mem_cons] at hb
      rcases hb with rfl | hb
      · obtain ⟨hw, he⟩ := trigger_spec h
        refine ⟨⟨le_rfl, show t < t + (n + 1) by omega⟩, hw, he, ?_⟩
        intro j hj
        obtain ⟨old, seen⟩ := mem_visibleBlocks.mp hj
        exact ⟨old, seen, noPast j old⟩
      · have wFuture : ∀ j ∈ future t jobs, j.first ≤ j.last :=
          fun j hj => windows j (mem_future.mp hj).1
        obtain ⟨⟨lo, hi⟩, hw, he, each⟩ := ih wFuture (future_advance windows) hb
        refine ⟨⟨by omega, by omega⟩, hw, he, ?_⟩
        intro j hj
        obtain ⟨old, seen, valid⟩ := each j hj
        exact ⟨(mem_future.mp old).1, seen, valid⟩

/-- Every job is assigned by the end of its window. -/
theorem batchesFrom_covers {t n : ℕ} {jobs : List BlockJob}
    (windows : ∀ j ∈ jobs, j.first ≤ j.last)
    (noPast : ∀ j ∈ jobs, t ≤ j.last) (finish : ∀ j ∈ jobs, j.last < t + n)
    {j : BlockJob} (hj : j ∈ jobs) : ∃ b ∈ batchesFrom t n jobs, j ∈ b.jobs := by
  induction n generalizing t jobs with
  | zero =>
    have lo := noPast j hj
    have hi := finish j hj
    omega
  | succ n ih =>
    cases h : trigger t jobs with
    | none =>
      simp only [batchesFrom, h]
      exact ih windows (no_trigger_advance windows noPast h)
        (fun j hj => by have := finish j hj; omega) hj
    | some w =>
      simp only [batchesFrom, h]
      by_cases seen : j.first ≤ t
      · exact ⟨_, List.mem_cons_self, mem_visibleBlocks.mpr ⟨hj, seen⟩⟩
      · obtain ⟨b, hb, hmem⟩ := ih (t := t + 1) (jobs := future t jobs)
          (fun j hj => windows j (mem_future.mp hj).1) (future_advance windows)
          (fun j hj => by have := finish j (mem_future.mp hj).1; omega)
          (mem_future.mpr ⟨hj, lt_of_not_ge seen⟩)
        exact ⟨b, List.mem_cons_of_mem _ hb, hmem⟩

/-- Witnesses' eligible-block windows are disjoint in chronological order.
The emitted batches also have no common job. -/
theorem batchesFrom_disjoint {t n : ℕ} {jobs : List BlockJob}
    (windows : ∀ j ∈ jobs, j.first ≤ j.last) (noPast : ∀ j ∈ jobs, t ≤ j.last) :
    (batchesFrom t n jobs).Pairwise (fun a b =>
      a.witness.last < b.witness.first ∧ ∀ j ∈ a.jobs, j ∉ b.jobs) := by
  induction n generalizing t jobs with
  | zero => simp [batchesFrom]
  | succ n ih =>
    cases h : trigger t jobs with
    | none =>
      simp only [batchesFrom, h]
      exact ih windows (no_trigger_advance windows noPast h)
    | some w =>
      simp only [batchesFrom, h, List.pairwise_cons]
      have wf : ∀ j ∈ future t jobs, j.first ≤ j.last :=
        fun j hj => windows j (mem_future.mp hj).1
      have nf := future_advance (t := t) windows
      refine ⟨?_, ih wf nf⟩
      intro b hb
      obtain ⟨_, hw, _, each⟩ := batchesFrom_valid wf nf hb
      refine ⟨(trigger_spec h).2 ▸ (mem_future.mp (each b.witness hw).1).2, ?_⟩
      intro j hj hn
      exact (not_lt_of_ge (mem_visibleBlocks.mp hj).2) (mem_future.mp (each j hn).1).2

private theorem visibleBlocks_visibleBlocks {t cutoff : ℕ} (ht : t ≤ cutoff) (jobs : List BlockJob) :
    visibleBlocks t (visibleBlocks cutoff jobs) = visibleBlocks t jobs := by
  unfold visibleBlocks
  rw [List.filter_filter]
  apply List.filter_congr
  intro j _
  by_cases h : j.first ≤ t
  · simp [h, Nat.le_trans h ht]
  · simp [h]

private theorem future_visibleBlocks (t cutoff : ℕ) (jobs : List BlockJob) :
    future t (visibleBlocks cutoff jobs) = visibleBlocks cutoff (future t jobs) := by
  simp [future, visibleBlocks, Bool.and_comm]

/-- Truncating the input to jobs revealed by a cutoff leaves all earlier
batch decisions unchanged. -/
theorem batchesFrom_prefix_causal (t n cutoff : ℕ) (jobs : List BlockJob)
    (early : t + n ≤ cutoff + 1) :
    batchesFrom t n jobs = batchesFrom t n (visibleBlocks cutoff jobs) := by
  induction n generalizing t jobs with
  | zero => rfl
  | succ n ih =>
    have ht : t ≤ cutoff := by omega
    have hVisible := visibleBlocks_visibleBlocks ht jobs
    have hTrigger : trigger t (visibleBlocks cutoff jobs) = trigger t jobs := by
      unfold trigger
      rw [hVisible]
    cases h : trigger t jobs with
    | none =>
      simp only [batchesFrom, hTrigger, h]
      apply ih
      omega
    | some w =>
      simp only [batchesFrom, hTrigger, h, hVisible, future_visibleBlocks]
      rw [ih]
      omega

theorem batchesFrom_activated_iff_prefix {t small big p : ℕ} (jobs : List BlockJob)
    (le : small ≤ big) (inside : p < t + small) {b : Batch} (hb : b.block = p) :
    b ∈ batchesFrom t small jobs ↔ b ∈ batchesFrom t big jobs := by
  have lo {n t : ℕ} {jobs : List BlockJob} {b : Batch}
      (hmem : b ∈ batchesFrom t n jobs) : t ≤ b.block := by
    induction n generalizing t jobs with
    | zero => simp [batchesFrom] at hmem
    | succ n ih =>
      cases f : trigger t jobs with
      | none => exact Nat.le_trans (Nat.le_succ _) (ih (by simpa [batchesFrom, f] using hmem))
      | some w =>
        simp only [batchesFrom, f, List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_succ _) (ih hm)
  induction small generalizing t big jobs with
  | zero =>
    simp only [batchesFrom, List.not_mem_nil, false_iff]
    intro hm
    have hb' := lo hm
    omega
  | succ n ih =>
    cases big with
    | zero => omega
    | succ m =>
      have le' := Nat.le_of_succ_le_succ le
      have inside' : p < t + 1 + n := by omega
      cases f : trigger t jobs with
      | none =>
        simp only [batchesFrom, f]
        exact ih jobs le' inside'
      | some w =>
        simp only [batchesFrom, f, List.mem_cons]
        exact or_congr Iff.rfl (ih (future t jobs) le' inside')

/-- Batches partition the input list, with multiplicities retained. -/
theorem batchesFrom_partition {t n : ℕ} {jobs : List BlockJob}
    (windows : ∀ j ∈ jobs, j.first ≤ j.last)
    (noPast : ∀ j ∈ jobs, t ≤ j.last) (finish : ∀ j ∈ jobs, j.last < t + n) :
    ((batchesFrom t n jobs).flatMap Batch.jobs).Perm jobs := by
  induction n generalizing t jobs with
  | zero =>
    cases jobs with
    | nil => simp [batchesFrom]
    | cons j rest =>
      have h1 := noPast j List.mem_cons_self
      have h2 := finish j List.mem_cons_self
      omega
  | succ n ih =>
    cases fire : trigger t jobs with
    | none =>
      simp only [batchesFrom, fire]
      exact ih windows (no_trigger_advance windows noPast fire)
        (fun j hj => by have := finish j hj; omega)
    | some w =>
      simp only [batchesFrom, fire, List.flatMap_cons]
      have rest := ih (t := t+1) (jobs := future t jobs)
        (fun j hj => windows j (mem_future.mp hj).1) (future_advance windows)
        (fun j hj => by have := finish j (mem_future.mp hj).1; omega)
      apply (rest.append_left (visibleBlocks t jobs)).trans
      have future_eq : future t jobs = jobs.filter (fun j => !decide (j.first ≤ t)) := by
        unfold future
        apply List.filter_congr
        intro j _
        by_cases h : t < j.first
        · simp [h, Nat.not_le_of_gt h]
        · simp [h, Nat.le_of_not_gt h]
      rw [future_eq]
      exact List.filter_append_perm _ _

theorem batchesFrom_jobs_sublist {t n : ℕ} {jobs : List BlockJob}
    {b : Batch} (h : b ∈ batchesFrom t n jobs) : b.jobs.Sublist jobs := by
  induction n generalizing t jobs with
  | zero => simp [batchesFrom] at h
  | succ n ih =>
    cases fire : trigger t jobs with
    | none => exact ih (by simpa [batchesFrom, fire] using h)
    | some w =>
      simp only [batchesFrom, fire, List.mem_cons] at h
      rcases h with rfl | rest
      · exact List.filter_sublist
      · exact (ih rest).trans List.filter_sublist

theorem batchesFrom_block_ge {t n : ℕ} {jobs : List BlockJob}
    {b : Batch} (mem : b ∈ batchesFrom t n jobs) : t ≤ b.block := by
  induction n generalizing t jobs with
  | zero => simp [batchesFrom] at mem
  | succ n ih =>
    cases fire : trigger t jobs with
    | none => exact Nat.le_trans (Nat.le_succ _) (ih (by simpa [batchesFrom, fire] using mem))
    | some w =>
      simp only [batchesFrom, fire, List.mem_cons] at mem
      rcases mem with rfl | rest
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (ih rest)

theorem batchesFrom_blocks_pairwise (t n : ℕ) (jobs : List BlockJob) :
    (batchesFrom t n jobs).Pairwise (fun a b => a.block < b.block) := by
  induction n generalizing t jobs with
  | zero => simp [batchesFrom]
  | succ n ih =>
    cases fire : trigger t jobs with
    | none => simpa [batchesFrom, fire] using ih (t+1) jobs
    | some w =>
      simp only [batchesFrom, fire, List.pairwise_cons]
      exact ⟨fun _ hb => batchesFrom_block_ge hb, ih (t+1) (future t jobs)⟩

/-- The first aligned block starting no earlier than release, and the last
aligned block ending no later than the exclusive deadline. -/
def BlockJob.ofWindow (B id release deadline volume : ℕ) : BlockJob :=
  ⟨id, (release + (B - 1)) / B, deadline / B - 1, volume⟩

theorem BlockJob.ofWindow_first_le_iff {B id r d p i : ℕ} (hB : 0 < B) :
    (BlockJob.ofWindow B id r d p).first ≤ i ↔ r ≤ i * B := by
  change (r + (B - 1)) / B ≤ i ↔ _
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hB, Nat.succ_mul]
  omega

theorem BlockJob.ofWindow_le_last_iff {B id r d p i : ℕ} (hB : 0 < B) (positive : B ≤ d) :
    i ≤ (BlockJob.ofWindow B id r d p).last ↔ (i + 1) * B ≤ d := by
  change i ≤ d / B - 1 ↔ _
  have hd : 1 ≤ d / B := (Nat.le_div_iff_mul_le hB).mpr (by simpa using positive)
  rw [← Nat.le_div_iff_mul_le hB]
  omega

/-- Translating a half-open window that contains a whole aligned block
gives exactly its eligible block indices and a valid inclusive interval. -/
theorem BlockJob.ofWindow_bounds {B id r d p : ℕ} (hB : 0 < B)
    (full : ∃ i, r ≤ i * B ∧ (i + 1) * B ≤ d) :
    (BlockJob.ofWindow B id r d p).first ≤ (BlockJob.ofWindow B id r d p).last ∧
      ∀ i, ((BlockJob.ofWindow B id r d p).first ≤ i ∧
          i ≤ (BlockJob.ofWindow B id r d p).last) ↔ r ≤ i * B ∧ (i + 1) * B ≤ d := by
  obtain ⟨i, left, right⟩ := full
  have hd : B ≤ d := Nat.le_trans
    (by simpa using Nat.mul_le_mul_right B (Nat.succ_pos i)) right
  have hAt (j : ℕ) := and_congr (BlockJob.ofWindow_first_le_iff
    (id := id) (r := r) (d := d) (p := p) (i := j) hB)
    (BlockJob.ofWindow_le_last_iff (id := id) (r := r) (p := p) (i := j) hB hd)
  obtain ⟨a,b⟩ := (hAt i).mpr ⟨left,right⟩
  exact ⟨Nat.le_trans a b, hAt⟩

end PLTR.Online

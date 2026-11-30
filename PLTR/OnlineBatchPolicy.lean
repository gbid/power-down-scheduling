import PLTR.OnlineBatchPacking
import PLTR.OnlineModel
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Pairing

namespace PLTR.Online

/-- A stable code uses all fields, so distinct tasks need not have distinct names. -/
def Task.code (j : Task) : ℕ :=
  Nat.pair j.name (Nat.pair j.release (Nat.pair j.deadline j.demand))

def Task.ofCode (n : ℕ) : Task :=
  let nd := Nat.unpair n
  let rel := Nat.unpair nd.2
  let rest := Nat.unpair rel.2
  ⟨nd.1, rel.1, rest.1, rest.2⟩

@[simp] theorem Task.ofCode_code (j : Task) : Task.ofCode j.code = j := by
  cases j
  simp [Task.ofCode, Task.code]

@[simp] theorem Task.code_ofCode (i : ℕ) : (Task.ofCode i).code = i := by
  simp only [Task.ofCode, Task.code, Nat.pair_unpair]

theorem Task.code_injective : Function.Injective Task.code := by
  intro j k e
  simpa using congrArg Task.ofCode e

def Task.blockJob (j : Task) (B : ℕ) : BlockJob :=
  BlockJob.ofWindow B j.code j.release j.deadline j.demand

@[simp] theorem Task.blockJob_id (j : Task) (B : ℕ) : (j.blockJob B).id = j.code := rfl

def FullBlockShort (B : ℕ) (j : Task) : Prop :=
  j.demand ≤ B ∧ ((j.blockJob B).first + 1) * B ≤ j.deadline

instance (B : ℕ) (j : Task) : Decidable (FullBlockShort B j) := by
  unfold FullBlockShort
  infer_instance

theorem FullBlockShort.hasBlock {B : ℕ} {j : Task} (hB : 0 < B) (hj : FullBlockShort B j) :
    ∃ i, j.release ≤ i * B ∧ (i + 1) * B ≤ j.deadline := by
  refine ⟨(j.blockJob B).first, ?_, hj.2⟩
  exact (BlockJob.ofWindow_first_le_iff (id := j.code) (d := j.deadline)
    (p := j.demand) hB).mp le_rfl

theorem fullBlockShort_iff {B : ℕ} {j : Task} (hB : 0 < B) :
    FullBlockShort B j ↔ j.demand ≤ B ∧
      ∃ i, j.release ≤ i * B ∧ (i + 1) * B ≤ j.deadline := by
  refine ⟨fun h => ⟨h.1, h.hasBlock hB⟩, ?_⟩
  rintro ⟨short,i,first,last⟩
  have h := (BlockJob.ofWindow_first_le_iff (id := j.code) (d := j.deadline)
    (p := j.demand) hB).mpr first
  exact ⟨short, (Nat.mul_le_mul_right B (Nat.succ_le_succ h)).trans last⟩

def blockJobs (B : ℕ) (J : Input) : List BlockJob :=
  (((J.filter (FullBlockShort B)).image Task.code).sort (· ≤ ·)).map
    (fun i => (Task.ofCode i).blockJob B)

theorem mem_blockJobs {B : ℕ} {J : Input} {j : BlockJob} :
    j ∈ blockJobs B J ↔ ∃ k ∈ J, FullBlockShort B k ∧ k.blockJob B = j := by
  constructor
  · intro h
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hi)
    obtain ⟨kin, sh⟩ := Finset.mem_filter.mp hk
    exact ⟨k, kin, sh, by simpa using eq⟩
  · rintro ⟨k, hk, sh, rfl⟩
    apply List.mem_map.mpr
    refine ⟨k.code, (Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_image.mpr ⟨k, ?_, rfl⟩), by simp⟩
    exact Finset.mem_filter.mpr ⟨hk, sh⟩

private theorem sort_filter_nat (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (S.filter p).sort (· ≤ ·) = (S.sort (· ≤ ·)).filter (fun i => decide (p i)) := by
  have h := (List.perm_ext_iff_of_nodup
    ((S.filter p).sort_nodup (· ≤ ·))
    ((S.sort_nodup (· ≤ ·)).filter (fun i => decide (p i)))).mpr (by simp)
  exact h.eq_of_pairwise' ((S.filter p).pairwise_sort (· ≤ ·))
    ((S.pairwise_sort (· ≤ ·)).filter (fun i => decide (p i)))

/-- At the start of a fitting block every job visible in block time has
already been released, including when queried inside that block. -/
theorem blockJobs_visible_prefix (B t : ℕ) (hB : 0 < B) (J : Input) :
    visibleBlocks (t / B) (blockJobs B (visible J t)) =
      visibleBlocks (t / B) (blockJobs B J) := by
  unfold visibleBlocks blockJobs
  simp only [List.filter_map]
  let p (i : ℕ) := ((Task.ofCode i).blockJob B).first ≤ t / B
  change (((_ : Finset ℕ).sort (· ≤ ·)).filter fun i => decide (p i)).map _ =
    (((_ : Finset ℕ).sort (· ≤ ·)).filter fun i => decide (p i)).map _
  rw [← sort_filter_nat, ← sort_filter_nat]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_image, visible]
  constructor
  · rintro ⟨⟨j, ⟨⟨hm, _⟩, hsh⟩, rfl⟩, hi⟩
    exact ⟨⟨j, ⟨hm,hsh⟩, rfl⟩, hi⟩
  · rintro ⟨⟨j, ⟨hm,hsh⟩, rfl⟩, hi⟩
    have hlo : (j.blockJob B).first ≤ t / B := by simpa [p] using hi
    have rel := (BlockJob.ofWindow_first_le_iff (id := j.code) (d := j.deadline)
      (p := j.demand) hB).mp hlo
    exact ⟨⟨j, ⟨⟨hm, rel.trans (Nat.div_mul_le_self _ _)⟩,hsh⟩, rfl⟩, hi⟩

def fullBatchesThrough (B t : ℕ) (J : Input) : List Batch :=
  batchesFrom 0 (t / B + 1) (blockJobs B J)

theorem fullBatchesThrough_visible_eq (B t : ℕ) (hB : 0 < B) (J : Input) :
    fullBatchesThrough B t (visible J t) = fullBatchesThrough B t J := by
  unfold fullBatchesThrough
  rw [batchesFrom_prefix_causal 0 (t / B + 1) (t / B) _ (by omega),
    batchesFrom_prefix_causal 0 (t / B + 1) (t / B) (blockJobs B J) (by omega),
    blockJobs_visible_prefix B t hB J]

/-- Recompute the online batches through this block, then interpret the
McNaughton segments of the current batch. `execute` supplies the released prefix. -/
def fullBlockBatchPolicy (B : ℕ) : Policy PoweredAction := fun t J =>
  let codes := ((fullBatchesThrough B t J).filterMap fun b =>
    if b.block = t / B then some (b.segments B) else none).flatten
  let active := J.filter fun j =>
    codes.any fun p => decide (p.1 = j.code ∧ p.2.first ≤ t % B ∧ t % B < p.2.stop)
  ⟨active, active.card⟩

theorem fullBlockBatchPolicy_compatible (B H : ℕ) (J : Input) :
    Compatible H (fun t => (execute (fullBlockBatchPolicy B) J t).jobs)
      (fun t => (execute (fullBlockBatchPolicy B) J t).on) :=
  fun _ _ => le_rfl


theorem blockJobs_windows {B : ℕ} (hB : 0 < B) (J : Input) :
    ∀ j ∈ blockJobs B J, j.first ≤ j.last := by
  intro j hj
  obtain ⟨k, _, hk, rfl⟩ := mem_blockJobs.mp hj
  exact (BlockJob.ofWindow_bounds hB (hk.hasBlock hB)).1

theorem fullBatchesThrough_witness {B t : ℕ} (hB : 0 < B) {J : Input}
    {b : Batch} (hb : b ∈ fullBatchesThrough B t J) :
    ∃ j ∈ J, FullBlockShort B j ∧ j.blockJob B = b.witness ∧ b.witness.last = b.block := by
  obtain ⟨_, hw, last, each⟩ :=
    batchesFrom_valid (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _) hb
  obtain ⟨j, hj, hs, eq⟩ := mem_blockJobs.mp (each _ hw).1
  exact ⟨j, hj, hs, eq, last⟩

theorem fullBatchesThrough_disjoint {B t : ℕ} (hB : 0 < B) (J : Input) :
    (fullBatchesThrough B t J).Pairwise (fun a b =>
      a.witness.last < b.witness.first ∧ ∀ j ∈ a.jobs, j ∉ b.jobs) :=
  batchesFrom_disjoint (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _)

theorem fullBatchesThrough_short {B t : ℕ} (hB : 0 < B) {J : Input}
    {b : Batch} (hb : b ∈ fullBatchesThrough B t J) :
    ∀ j ∈ b.jobs, j.volume ≤ B := by
  intro j hj
  obtain ⟨_, _, _, each⟩ :=
    batchesFrom_valid (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _) hb
  obtain ⟨k, _, h, rfl⟩ := mem_blockJobs.mp (each j hj).1
  exact h.1

theorem fullBlockBatchPolicy_mem {B t : ℕ} (hB : 0 < B) {J : Input} {j : Task} :
    j ∈ (execute (fullBlockBatchPolicy B) J t).jobs ↔
      j ∈ visible J t ∧ ∃ b ∈ fullBatchesThrough B t J, b.block = t / B ∧
        ∃ s, (j.code, s) ∈ b.segments B ∧ s.first ≤ t % B ∧ t % B < s.stop := by
  unfold execute fullBlockBatchPolicy
  rw [fullBatchesThrough_visible_eq B t hB]
  simp only [Finset.mem_filter, List.any_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p, hp, he, h1, h2⟩
    obtain ⟨xs, hxs, hm⟩ := List.mem_flatten.mp hp
    obtain ⟨b, hb, hbs⟩ := List.mem_filterMap.mp hxs
    by_cases atBlock : b.block = t / B
    · simp [atBlock] at hbs
      subst xs
      obtain ⟨i, s⟩ := p
      change i = j.code at he
      subst i
      exact ⟨b, hb, atBlock, s, hm, h1, h2⟩
    · simp [atBlock] at hbs
  · rintro ⟨b, hb, he, s, hs, h1, h2⟩
    refine ⟨(j.code,s), List.mem_flatten.mpr ⟨b.segments B, ?_, hs⟩, rfl, h1, h2⟩
    exact List.mem_filterMap.mpr ⟨b, hb, by simp [he]⟩

/-- Every action of the policy executes only a released, short, full-block
job, within its original half-open eligibility window. -/
theorem fullBlockBatchPolicy_eligible {B t : ℕ} (hB : 0 < B) {J : Input} {j : Task}
    (hj : j ∈ (execute (fullBlockBatchPolicy B) J t).jobs) :
    j ∈ J ∧ FullBlockShort B j ∧ j.release ≤ t ∧ t < j.deadline := by
  obtain ⟨_, b, hb, atBlock, seg, hm, _, _⟩ := (fullBlockBatchPolicy_mem hB).mp hj
  obtain ⟨_, _, n, _, hp⟩ := compactBlockFrom_segments_valid b.pieces hB
    (b.cap (fullBatchesThrough_short hB hb)) hm
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp hp
  have codeEq : k.id = j.code := congrArg Prod.fst eq
  obtain ⟨_, _, _, each⟩ :=
    batchesFrom_valid (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _) hb
  obtain ⟨old, first, last⟩ := each k hk
  obtain ⟨j', hJ, hFull, rfl⟩ := mem_blockJobs.mp old
  have he : j' = j := Task.code_injective codeEq
  subst j'
  obtain ⟨release, deadline⟩ := ((BlockJob.ofWindow_bounds hB (hFull.hasBlock hB)).2
    b.block).mp ⟨first, last⟩
  have left : t / B * B ≤ t := Nat.div_mul_le_self _ _
  rw [atBlock] at release deadline
  exact ⟨hJ, hFull, release.trans left,
    ((Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)).trans_le deadline⟩

end PLTR.Online

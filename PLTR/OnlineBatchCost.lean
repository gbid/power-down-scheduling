import PLTR.OnlineBatchService
import PLTR.OnlineComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PLTR.Online

private theorem same_block_same_batch {B H : ℕ} (hB : 0 < B) {J : Input}
    {a b : Batch} (ha : a ∈ fullBatchesThrough B H J) (hb : b ∈ fullBatchesThrough B H J)
    (he : a.block = b.block) : a = b := by
  obtain ⟨_, aw, al, ae⟩ := batchesFrom_valid
    (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _) ha
  obtain ⟨_, bw, bl, be⟩ := batchesFrom_valid
    (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _) hb
  have af := (ae a.witness aw).2.1
  have bf := (be b.witness bw).2.1
  by_contra ne
  rcases List.pairwise_either (fullBatchesThrough_disjoint hB J) ha hb ne with ab | ba
  · have h := ab.1
    omega
  · have h := ba.1
    omega

def Batch.poweredRows (b : Batch) (B t : ℕ) : Finset (Fin (b.rows B)) :=
  Finset.univ.filter fun r => r.val * B + t < b.volume

private theorem action_card_eq_rows {B H t : ℕ} (hB : 0 < B) (ht : t < H) {J : Input}
    {b : Batch} (hb : b ∈ fullBatchesThrough B H J) (loc : t / B = b.block) :
    (execute (fullBlockBatchPolicy B) J t).on = (b.poweredRows B (t % B)).card := by
  classical
  let active := (execute (fullBlockBatchPolicy B) J t).jobs
  change active.card = _
  have sub (j : Task) : j ∈ active ↔ b.jobPresent B j.code (t % B) := by
    constructor
    · intro hj
      obtain ⟨_, b', hb', eq, s, hs, lo, hi⟩ := (fullBlockBatchPolicy_mem hB).mp hj
      have mem := (batchesThrough_mem_later ht.le J eq).mp hb'
      have same := same_block_same_batch hB mem hb (eq.trans loc)
      subst b'
      exact ⟨s,hs,lo,hi⟩
    · rintro ⟨s, hs, lo, hi⟩
      exact (fullBatch_executes_iff hB ht hb (input_job_of_segment hB hb hs)).mpr
        ⟨loc,s,hs,lo,hi⟩
  let short := fullBatchesThrough_short hB hb
  have placement (j : Task) (hj : j ∈ active) : ∃ r : Fin (b.rows B),
      ∃ s, (j.code,s) ∈ b.segments B ∧ s.Covers r.val (t % B) := by
    obtain ⟨s, hs, lo, hi⟩ := (sub j).mp hj
    let r : Fin (b.rows B) := ⟨s.processor,(b.segments_valid hB short hs).1⟩
    exact ⟨r,s,hs,rfl,lo,hi⟩
  have hmod := Nat.mod_lt t hB
  apply Finset.card_bij (fun j hj => (placement j hj).choose)
  · intro j hj
    apply Finset.mem_filter.mpr
    obtain ⟨s, hs, h⟩ := (placement j hj).choose_spec
    exact ⟨Finset.mem_univ _, (b.segments_occupancy hB hmod short).mp ⟨j.code,s,hs,h⟩⟩
  · intro j hj k hk eq
    apply Task.code_injective
    have h1 := (placement j hj).choose_spec
    have h2 := (placement k hk).choose_spec
    rw [eq] at h1
    exact b.segments_no_conflict hB hmod short h1 h2
  · intro r hr
    obtain ⟨i,s,hm,hc⟩ := (b.segments_occupancy hB hmod short).mpr
      (Finset.mem_filter.mp hr).2
    let j := Task.ofCode i
    have code : j.code = i := Task.code_ofCode i
    have jobMem : (j.code,s) ∈ b.segments B := code.symm ▸ hm
    have hj : j ∈ active := (sub j).mpr ⟨s,jobMem,hc.2.1,hc.2.2⟩
    refine ⟨j,hj,Fin.ext ?_⟩
    exact b.segments_no_parallel hB hmod short (fullBatchesThrough_nodup_ids hb)
      (placement j hj).choose_spec ⟨s,jobMem,hc⟩

private theorem action_on_zero_of_no_batch {B H t : ℕ} (hB : 0 < B) (h : t ≤ H)
    (J : Input) (noBatch : ¬ ∃ b ∈ fullBatchesThrough B H J, b.block = t / B) :
    (execute (fullBlockBatchPolicy B) J t).on = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨_, b, hb, eq, _⟩ := (fullBlockBatchPolicy_mem hB).mp hj
  exact noBatch ⟨b,(batchesThrough_mem_later h J eq).mp hb,eq⟩

private theorem previous_in_same_block {B n : ℕ} (hB : 0 < B)
    (notBoundary : (n+1) % B ≠ 0) :
    n / B = (n+1) / B ∧ n % B ≤ (n+1) % B := by
  let k := (n+1) / B
  let t := (n+1) % B
  have tlt : t < B := Nat.mod_lt _ hB
  have tp : 0 < t := Nat.pos_of_ne_zero notBoundary
  have rep : n = (t - 1) + k * B := by
    have eq : t + k * B = n + 1 := Nat.mod_add_div' _ _
    omega
  have div : n / B = k := by
    rw [rep, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (show t-1 < B by omega), Nat.zero_add]
  have mod : n % B = t - 1 := by
    rw [rep, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show t-1 < B by omega)]
  exact ⟨div, mod ▸ Nat.sub_le t 1⟩

theorem fullBatch_wakes_le {B : ℕ} (hB : 0 < B) (J : Input) (H : ℕ) :
    wakes H (fun t => (execute (fullBlockBatchPolicy B) J t).on) ≤
      ∑ b ∈ (fullBatchesThrough B H J).toFinset, b.rows B := by
  classical
  let on (t : ℕ) := (execute (fullBlockBatchPolicy B) J t).on
  let all := (fullBatchesThrough B H J).toFinset
  have step (t : ℕ) (ht : t < H) :
      on t - previous on t ≤ ∑ b ∈ all, if t = b.block * B then b.rows B else 0 := by
    by_cases batch : ∃ b ∈ fullBatchesThrough B H J, b.block = t / B
    · obtain ⟨b,hb,eq⟩ := batch
      have here := action_card_eq_rows hB ht hb eq.symm
      by_cases boundary : t % B = 0
      · have te : t = b.block * B := by
          have e := Nat.mod_add_div' t B
          rw [boundary, ← eq, Nat.zero_add] at e
          exact e.symm
        calc
          on t - previous on t ≤ on t := Nat.sub_le _ _
          _ ≤ b.rows B := by
            rw [show on t = _ from here]
            simpa using Finset.card_le_univ (b.poweredRows B (t % B))
          _ ≤ _ := by
            have hmem : b ∈ all := List.mem_toFinset.mpr hb
            simpa [te] using Finset.single_le_sum
              (f := fun c : Batch => if t = c.block * B then c.rows B else 0)
              (fun _ _ => Nat.zero_le _) hmem
      · cases t with
        | zero => simp at boundary
        | succ n =>
          obtain ⟨pr,mod⟩ := previous_in_same_block hB boundary
          have earlier := action_card_eq_rows hB (show n < H by omega) hb (pr.trans eq.symm)
          have rowLe : (b.poweredRows B ((n+1)%B)).card ≤ (b.poweredRows B (n%B)).card := by
            apply Finset.card_le_card
            intro r hr
            obtain ⟨_,h⟩ := Finset.mem_filter.mp hr
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.add_le_add_left mod _).trans_lt h⟩
          change on (n+1) - on n ≤ _
          rw [show on (n+1) = _ from here, show on n = _ from earlier, Nat.sub_eq_zero_of_le rowLe]
          exact Nat.zero_le _
    · have zero := action_on_zero_of_no_batch hB ht.le J batch
      rw [show on t = 0 from zero, Nat.zero_sub]
      exact Nat.zero_le _
  unfold wakes
  calc
    _ ≤ ∑ t ∈ Finset.range H, ∑ b ∈ all, if t = b.block * B then b.rows B else 0 :=
      Finset.sum_le_sum fun t ht => step t (Finset.mem_range.mp ht)
    _ = ∑ b ∈ all, ∑ t ∈ Finset.range H, if t = b.block * B then b.rows B else 0 :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      rw [Finset.sum_ite_eq']
      split <;> omega


theorem fullBatch_volume_sum {B H : ℕ} (hB : 0 < B) {J : Input} (ends : EndsBy J H) :
    (∑ b ∈ (fullBatchesThrough B H J).toFinset, b.volume) =
      ∑ j ∈ J.filter (FullBlockShort B), j.demand := by
  let bs := fullBatchesThrough B H J
  have bsOrder : bs.Pairwise (fun a b : Batch => a.block < b.block) :=
    batchesFrom_blocks_pairwise _ _ _
  have bsNd : bs.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact bsOrder.imp (fun {a b} h (eq : a = b) => by subst b; exact (Nat.lt_irrefl _) h)
  have hp : (bs.flatMap Batch.jobs).Perm (blockJobs B J) := by
    apply batchesFrom_partition (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _)
    intro z hz
    obtain ⟨u,hu,_,rfl⟩ := mem_blockJobs.mp hz
    change u.deadline / B - 1 < 0 + (H / B + 1)
    have hdiv : u.deadline / B ≤ H / B := Nat.div_le_div_right (ends u hu)
    simpa only [Nat.zero_add] using Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hdiv)
  have expand (xs : List Batch) :
      (xs.map Batch.volume).sum = ((xs.flatMap Batch.jobs).map BlockJob.volume).sum := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp [Batch.volume, Batch.pieces, List.map_map, Function.comp_def, ← ih]
  have input : ((blockJobs B J).map BlockJob.volume).sum =
      ∑ j ∈ J.filter (FullBlockShort B), j.demand := by
    unfold blockJobs
    rw [List.map_map, ← List.sum_toFinset _ (Finset.sort_nodup _ _),
      Finset.sort_toFinset, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j _
      simp [Task.blockJob, BlockJob.ofWindow]
    · intro i _ j _ he
      exact Task.code_injective he
  change (∑ b ∈ bs.toFinset, b.volume) = _
  rw [List.sum_toFinset _ bsNd, expand, (hp.map BlockJob.volume).sum_eq, input]

/-- Full-block short jobs consume their work for residency and at most
one rounded-up block-row count of wakeups per batch. -/
theorem fullBlockBatchPolicy_cost {B : ℕ} (hB : 0 < B) (q : ℝ) (hq : 0 ≤ q)
    {J : Input} {H : ℕ} (ends : EndsBy J H) :
    cost q H (fun t => (execute (fullBlockBatchPolicy B) J t).on) ≤
      (1 + q / B) * (∑ j ∈ J.filter (FullBlockShort B), j.demand : ℕ) +
        q * (fullBatchesThrough B H J).toFinset.card := by
  let all := (fullBatchesThrough B H J).toFinset
  let work := (∑ j ∈ J.filter (FullBlockShort B), j.demand)
  have timeEq : poweredTime H (fun t => (execute (fullBlockBatchPolicy B) J t).on) = work :=
    (fullBlockBatchPolicy_serves hB ends).volume_eq_work.symm
  have count : ((∑ b ∈ all, b.rows B) : ℝ) ≤ (work : ℝ) / B + (all.card : ℝ) := by
    have workEq : work = ∑ b ∈ all, b.volume := (fullBatch_volume_sum hB ends).symm
    rw [workEq]
    have oneEq : (∑ _ ∈ all, (1 : ℝ)) = (all.card : ℝ) := by simp
    simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    rw [← oneEq, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    rw [← div_eq_mul_inv]
    have hmul : b.rows B * B ≤ b.volume + B :=
      (Nat.div_mul_le_self _ _).trans (Nat.add_le_add_left (Nat.sub_le _ _) _)
    have hp : (0 : ℝ) < B := by exact_mod_cast hB
    rw [← div_self hp.ne', ← add_div]
    exact (le_div_iff₀ hp).mpr (by exact_mod_cast hmul)
  have wakes : ((wakes H (fun t => (execute (fullBlockBatchPolicy B) J t).on)) : ℝ) ≤
      (work : ℝ) / B + (all.card : ℝ) :=
    (by exact_mod_cast fullBatch_wakes_le hB J H :
      ((wakes H (fun t => (execute (fullBlockBatchPolicy B) J t).on)) : ℝ) ≤
        ((∑ b ∈ all, b.rows B) : ℝ)).trans count
  rw [cost, timeEq]
  calc
    _ ≤ (work : ℝ) + q * ((work : ℝ) / B + all.card) :=
      add_le_add_right (mul_le_mul_of_nonneg_left wakes hq) _
    _ = _ := by
      change (work : ℝ) + q * ((work : ℝ) / B + all.card) =
        (1 + q / B) * (work : ℝ) + q * all.card
      ring

end PLTR.Online

import PLTR.OnlineBatchPolicy

open scoped BigOperators

namespace PLTR.Online

theorem List.pairwise_either {A : Type*} {R : A → A → Prop} {xs : List A}
    (pair : xs.Pairwise R) {a b : A} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨across,rest⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp ha with ea | ha
    · subst a
      rcases List.mem_cons.mp hb with eb | hb
      · exact (hne eb.symm).elim
      · exact Or.inl (across _ hb)
    · rcases List.mem_cons.mp hb with eb | hb
      · subst b
        exact Or.inr (across _ ha)
      · exact ih rest ha hb

theorem blockJobs_nodup_ids (B : ℕ) (J : Input) :
    ((blockJobs B J).map BlockJob.id).Nodup := by
  simp only [blockJobs, List.map_map, Function.comp_def, Task.blockJob_id, Task.code_ofCode]
  simp

theorem fullBatchesThrough_nodup_ids {B T : ℕ} {J : Input} {b : Batch}
    (hb : b ∈ fullBatchesThrough B T J) : (b.jobs.map BlockJob.id).Nodup :=
  ((batchesFrom_jobs_sublist hb).map BlockJob.id).nodup (blockJobs_nodup_ids B J)

private theorem sum_by_id {xs : List BlockJob} {j : BlockJob}
    (nodup : (xs.map BlockJob.id).Nodup) (hj : j ∈ xs) :
    (xs.map fun k => if k.id = j.id then k.volume else 0).sum = j.volume := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    have ⟨hn, nd⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp hj with rfl | hrest
    · have zero : (xs.map fun k => if k.id = j.id then k.volume else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro n hm
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
        have ne : k.id ≠ j.id := fun he => hn (List.mem_map.mpr ⟨k,hk,he⟩)
        simp [ne]
      simp [zero]
    · have ne : a.id ≠ j.id := fun he => hn (List.mem_map.mpr ⟨j,hrest,he.symm⟩)
      simp [ne, ih nd hrest]

theorem batchesThrough_mem_later {B t H : ℕ} (ht : t ≤ H)
    (J : Input) {b : Batch} (he : b.block = t / B) :
    b ∈ fullBatchesThrough B t J ↔ b ∈ fullBatchesThrough B H J :=
  batchesFrom_activated_iff_prefix _ (Nat.succ_le_succ (Nat.div_le_div_right ht))
    (by omega) he

theorem fullBatch_covers_task {B H : ℕ} (hB : 0 < B) {J : Input}
    (ends : EndsBy J H) {j : Task} (hj : j ∈ J) (hs : FullBlockShort B j) :
    ∃ b ∈ fullBatchesThrough B H J, j.blockJob B ∈ b.jobs := by
  apply batchesFrom_covers (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _) ?_
    (mem_blockJobs.mpr ⟨j,hj,hs,rfl⟩)
  intro z hz
  obtain ⟨u,hu,_,rfl⟩ := mem_blockJobs.mp hz
  change u.deadline / B - 1 < 0 + (H / B + 1)
  have hdiv : u.deadline / B ≤ H / B := Nat.div_le_div_right (ends u hu)
  simpa only [Nat.zero_add] using Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hdiv)

theorem input_job_of_segment {B H : ℕ} (hB : 0 < B) {J : Input}
    {b : Batch} (hb : b ∈ fullBatchesThrough B H J) {j : Task} {s : BlockSegment}
    (hs : (j.code,s) ∈ b.segments B) :
    j.blockJob B ∈ b.jobs := by
  obtain ⟨_,_,n,_,hp⟩ := compactBlockFrom_segments_valid b.pieces hB
    (b.cap (fullBatchesThrough_short hB hb)) hs
  obtain ⟨k,hk,he⟩ := List.mem_map.mp hp
  have code : k.id = j.code := congrArg Prod.fst he
  obtain ⟨_,_,_,each⟩ :=
    batchesFrom_valid (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _) hb
  obtain ⟨u, _, _, rfl⟩ := mem_blockJobs.mp (each k hk).1
  have e : u = j := Task.code_injective code
  simpa only [e] using hk

/-- Within the horizon, a job appears exactly in the offsets encoded by its
one assigned batch. -/
theorem fullBatch_executes_iff {B t H : ℕ} (hB : 0 < B) (ht : t < H) {J : Input}
    {b : Batch} (hb : b ∈ fullBatchesThrough B H J) {j : Task} (hj : j.blockJob B ∈ b.jobs) :
    j ∈ (execute (fullBlockBatchPolicy B) J t).jobs ↔
      t / B = b.block ∧ b.jobPresent B j.code (t % B) := by
  rw [fullBlockBatchPolicy_mem hB]
  constructor
  · rintro ⟨_, b', hb', eq, s, hs, lo, hi⟩
    have mem := (batchesThrough_mem_later ht.le J eq).mp hb'
    have hJ := input_job_of_segment hB mem hs
    have same : b' = b := by
      by_contra ne
      rcases List.pairwise_either (fullBatchesThrough_disjoint hB J) mem hb ne with before | after
      · exact before.2 _ hJ hj
      · exact after.2 _ hj hJ
    subst b'
    exact ⟨eq.symm,s,hs,lo,hi⟩
  · rintro ⟨eq, s, hs, lo, hi⟩
    obtain ⟨_,_,_,each⟩ :=
      batchesFrom_valid (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _) hb
    obtain ⟨old, left, right⟩ := each _ hj
    obtain ⟨u,hu,hfull,e⟩ := mem_blockJobs.mp old
    have uEq : u = j := Task.code_injective (congrArg BlockJob.id e)
    subst u
    have rel := ((BlockJob.ofWindow_bounds hB (hfull.hasBlock hB)).2 b.block).mp
      ⟨left,right⟩
    have visibleJ : j ∈ visible J t := Finset.mem_filter.mpr
      ⟨hu, rel.1.trans (eq ▸ Nat.div_mul_le_self t B)⟩
    exact ⟨visibleJ,b,(batchesThrough_mem_later ht.le J eq.symm).mpr hb,eq.symm,s,hs,lo,hi⟩

theorem fullBlockBatchPolicy_serves {B : ℕ} (hB : 0 < B) {J : Input} {H : ℕ}
    (ends : EndsBy J H) :
    Serves (J.filter (FullBlockShort B)) H (fun t => (execute (fullBlockBatchPolicy B) J t).jobs) := by
  classical
  constructor
  · intro t _ j hj
    obtain ⟨hJ, hfull, lo, hi⟩ := fullBlockBatchPolicy_eligible hB hj
    exact ⟨Finset.mem_filter.mpr ⟨hJ,hfull⟩,lo,hi⟩
  · intro j hj
    obtain ⟨hj,hshort⟩ := Finset.mem_filter.mp hj
    obtain ⟨b,hb,hjob⟩ := fullBatch_covers_task hB ends hj hshort
    obtain ⟨_,_,_,each⟩ :=
      batchesFrom_valid (blockJobs_windows hB J) (fun _ _ => Nat.zero_le _) hb
    obtain ⟨_,first,last⟩ := each _ hjob
    have fit : (b.block + 1) * B ≤ H :=
      (((BlockJob.ofWindow_bounds hB (hshort.hasBlock hB)).2 b.block).mp ⟨first,last⟩).2.trans
        (ends j hj)
    have count : (∑ u : Fin B, if b.jobPresent B j.code u.val then (1 : ℕ) else 0) =
        j.demand := by
      rw [b.job_slot_count hB (fullBatchesThrough_short hB hb) (fullBatchesThrough_nodup_ids hb)]
      exact sum_by_id (fullBatchesThrough_nodup_ids hb) hjob
    rw [Finset.sum_boole] at count
    let S := Finset.univ.filter (fun u : Fin B => b.jobPresent B j.code u.val)
    let T := (Finset.range H).filter fun t => j ∈ (execute (fullBlockBatchPolicy B) J t).jobs
    change T.card = j.demand
    have eq : S.card = T.card := by
      apply Finset.card_nbij (fun u : Fin B => b.block * B + u.val)
      · intro u hs
        have present := (Finset.mem_filter.mp hs).2
        have bound : b.block * B + u.val < H := by
          rw [Nat.add_mul, Nat.one_mul] at fit
          have := u.isLt
          omega
        have div : (b.block * B + u.val) / B = b.block := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt u.isLt, Nat.zero_add]
        have mod : (b.block * B + u.val) % B = u.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound,
          (fullBatch_executes_iff hB bound hb hjob).mpr ⟨div,mod.symm ▸ present⟩⟩
      · intro a ha b hb he
        exact Fin.ext (Nat.add_left_cancel he)
      · intro t ht
        obtain ⟨range, ran⟩ := Finset.mem_filter.mp ht
        obtain ⟨loc,present⟩ := (fullBatch_executes_iff hB (Finset.mem_range.mp range) hb hjob).mp ran
        let u : Fin B := ⟨t%B, Nat.mod_lt _ hB⟩
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, present⟩, ?_⟩
        change b.block * B + t % B = t
        rw [← loc, Nat.add_comm]
        exact Nat.mod_add_div' _ _
    exact eq.symm.trans count

end PLTR.Online

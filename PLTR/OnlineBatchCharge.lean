import PLTR.OnlineBatchService
import PLTR.OnlineChargeTrace

namespace PLTR.Online

def Batch.witnessTask (b : Batch) : Task := Task.ofCode b.witness.id

theorem fullBatchesThrough_witnessTask {B H : ℕ} (hB : 0 < B) {J : Input}
    {b : Batch} (hb : b ∈ fullBatchesThrough B H J) :
    b.witnessTask ∈ J ∧ FullBlockShort B b.witnessTask ∧ b.witnessTask.blockJob B = b.witness := by
  obtain ⟨j,hj,short,eq,_⟩ := fullBatchesThrough_witness hB hb
  have id : j.code = b.witness.id := congrArg BlockJob.id eq
  have same : b.witnessTask = j := by simp [Batch.witnessTask, ← id]
  simpa only [same] using And.intro hj (And.intro short eq)

theorem fullBatch_witness_count_charge {B H : ℕ} (hB : 0 < B) {J : Input}
    (valid : Valid J) {s : Assignment} {on : ℕ → ℕ} (serves : Serves J H s)
    (compatible : Compatible H s on) :
    (fullBatchesThrough B H J).toFinset.card * B ≤ poweredTime H on + 4 * B * wakes H on := by
  classical
  let bs := (fullBatchesThrough B H J).toFinset
  let W := bs.image Batch.witnessTask
  have witness (b : Batch) (hb : b ∈ bs) :=
    fullBatchesThrough_witnessTask hB (List.mem_toFinset.mp hb)
  have disjoint (b c : Batch) (hb : b ∈ bs) (hc : c ∈ bs) (ne : b ≠ c)
      (i : ℕ) (bi : eligibleBlock B b.witnessTask.release b.witnessTask.deadline i)
      (ci : eligibleBlock B c.witnessTask.release c.witnessTask.deadline i) : False := by
    have wb := witness b hb
    have wc := witness c hc
    have bi' := ((BlockJob.ofWindow_bounds (id := b.witnessTask.code) (p := b.witnessTask.demand)
      hB (wb.2.1.hasBlock hB)).2 i).mpr bi
    have ci' := ((BlockJob.ofWindow_bounds (id := c.witnessTask.code) (p := c.witnessTask.demand)
      hB (wc.2.1.hasBlock hB)).2 i).mpr ci
    change (b.witnessTask.blockJob B).first ≤ i ∧ i ≤ (b.witnessTask.blockJob B).last at bi'
    change (c.witnessTask.blockJob B).first ≤ i ∧ i ≤ (c.witnessTask.blockJob B).last at ci'
    rw [wb.2.2] at bi'
    rw [wc.2.2] at ci'
    rcases List.pairwise_either (fullBatchesThrough_disjoint hB J)
      (List.mem_toFinset.mp hb) (List.mem_toFinset.mp hc) ne with left | right
    · exact (not_lt_of_ge (ci'.1.trans bi'.2)) left.1
    · exact (not_lt_of_ge (bi'.1.trans ci'.2)) right.1
  have injective : Set.InjOn Batch.witnessTask bs := by
    intro b hb c hc eq
    by_contra ne
    obtain ⟨i,hi⟩ := (witness b hb).2.1.hasBlock hB
    exact disjoint b c hb hc ne i hi (eq ▸ hi)
  have wc : W.card = bs.card := Finset.card_image_of_injOn injective
  have charge := prefix_batch_jobs_charge serves compatible valid W
    (by
      intro j hj
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
      exact (witness b hb).1) hB
    (by
      intro j hj
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
      exact (witness b hb).2.1.hasBlock hB)
    (by
      intro j hj k hk ne i hi hki
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hk
      exact disjoint b c hb hc (fun e => ne (congrArg Batch.witnessTask e)) i hi hki)
  simpa only [wc] using charge

end PLTR.Online

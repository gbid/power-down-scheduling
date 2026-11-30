import PLTR.OnlineNarrow
import PLTR.OnlineImmediate
import PLTR.OnlineBatchPolicy
import PLTR.OnlineChargeCost
import PLTR.OnlineChargeTrace
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace PLTR.Online

def narrowTest (B : ℕ) (j : Task) : Bool := decide (j.demand ≤ B ∧ ¬ FullBlockShort B j)
def narrowInput (J : Input) (B : ℕ) := J.filter fun j => narrowTest B j
def batchInput (J : Input) (B : ℕ) := J.filter (FullBlockShort B)

theorem narrow_window {J : Input} {B : ℕ} (hB : 0 < B) :
    InTwoBlocks B (narrowInput J B) := by
  intro j hj
  have hj' : j.demand ≤ B ∧ ¬ FullBlockShort B j :=
    of_decide_eq_true (Finset.mem_filter.mp hj).2
  by_contra! late
  apply hj'.2
  refine ⟨hj'.1,?_⟩
  have leFirst : (j.blockJob B).first ≤ j.release / B + 1 :=
    (BlockJob.ofWindow_first_le_iff (id := j.code) (p := j.demand) (d := j.deadline) hB).mpr
      ((Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)).le
  exact (Nat.mul_le_mul_right B (Nat.succ_le_succ leFirst)).trans late.le

theorem class_partition (J : Input) (B : ℕ) :
    (longInput J B ∪ narrowInput J B) ∪ batchInput J B = J := by
  ext j
  simp only [longInput,narrowInput,narrowTest,batchInput,Finset.mem_union,Finset.mem_filter,
    decide_eq_true_eq]
  by_cases l : B < j.demand
  · have s : ¬ j.demand ≤ B := Nat.not_le.mpr l
    simp [l,s]; tauto
  · have s : j.demand ≤ B := Nat.le_of_not_gt l
    by_cases f : FullBlockShort B j <;> simp [l,s,f]

theorem class_disjoint (J : Input) (B : ℕ) :
    Disjoint (longInput J B) (narrowInput J B) ∧
    Disjoint (longInput J B ∪ narrowInput J B) (batchInput J B) := by
  simp only [Finset.disjoint_left, Finset.mem_union, longInput, narrowInput, narrowTest,
    batchInput, Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro j ⟨_,l⟩ ⟨_,s,_⟩
    omega
  · rintro j (⟨_,l⟩ | ⟨_,_,nf⟩) ⟨_,f⟩
    · exact (Nat.not_le.mpr l) f.1
    · exact nf f

def groupedPolicy (A : Policy (Finset Task)) (B : ℕ) :=
  onClass (narrowTest B) (narrowPolicy A B)

def blockPolicy (A : Policy (Finset Task)) (B : ℕ) :=
  combine (combine (longImmediate B) (groupedPolicy A B)) (fullBlockBatchPolicy B)

noncomputable def energyFromMachine (A : Policy (Finset Task)) (q : ℝ) : Policy PoweredAction :=
  if q < 1 then immediate else blockPolicy A ⌊q⌋₊

theorem combine_compatible {A B : Policy PoweredAction} {J H}
    (a : Compatible H (fun t => (execute A J t).jobs) (fun t => (execute A J t).on))
    (b : Compatible H (fun t => (execute B J t).jobs) (fun t => (execute B J t).on)) :
    Compatible H (fun t => (execute (combine A B) J t).jobs)
      (fun t => (execute (combine A B) J t).on) := by
  intro t ht
  exact (Finset.card_union_le ..).trans (Nat.add_le_add (a t ht) (b t ht))

theorem blockPolicy_compatible {A ρ} (a : MachineGuarantee ρ A) {J H B}
    (hB : 0 < B) (v : Valid J) (d : EndsBy J H) :
    Compatible H (fun t => (execute (blockPolicy A B) J t).jobs)
      (fun t => (execute (blockPolicy A B) J t).on) := by
  apply combine_compatible _ (fullBlockBatchPolicy_compatible B H J)
  apply combine_compatible (longImmediate_compatible J H B)
  simp only [groupedPolicy,execute_onClass]
  exact narrow_compatible a hB (v.subset (Finset.filter_subset _ _))
    (d.subset (Finset.filter_subset _ _)) (narrow_window hB)

theorem blockPolicy_serves_of_batch {A ρ} (a : MachineGuarantee ρ A) {J H B}
    (v : Valid J) (d : EndsBy J H)
    (batch : Serves (batchInput J B) H (fun t => (execute (fullBlockBatchPolicy B) J t).jobs)) :
    Serves J H (fun t => (execute (blockPolicy A B) J t).jobs) := by
  have grp : Serves (narrowInput J B) H (fun t => (execute (groupedPolicy A B) J t).jobs) := by
    simp only [groupedPolicy,execute_onClass]
    exact narrow_serves a B (v.subset (Finset.filter_subset _ _)) (d.subset (Finset.filter_subset _ _))
  have served := ((longImmediate_serves B v d).union grp (class_disjoint J B).1).union batch
    (class_disjoint J B).2
  rw [class_partition] at served
  exact served

/-- The forward reduction only needs a bound for the grouped class at
the price-specific ratio. The other classes are independent of the machine
algorithm's ratio. -/
theorem blockPolicy_cost_of_narrow_bound {A : Policy (Finset Task)} {factor : ℝ}
    (ratio : 1 ≤ factor) {q : ℝ} {J : Input} {H B : ℕ} {s : Assignment} {on : ℕ → ℕ}
    (v : Valid J) (d : EndsBy J H) (hs : Serves J H s) (hc : Compatible H s on)
    (hB : 0 < B) (lq : (B : ℝ) ≤ q) (uq : q ≤ (B : ℝ)+1)
    (narrow : cost q H (fun t => (execute (groupedPolicy A B) J t).on) ≤
      factor * (q + 2 * B) * (∑ i ∈ Finset.range H,
        localPeak B i H (narrowInput J B) (fun t => s t ∩ narrowInput J B) : ℕ))
    (batch : ∃ N : ℕ, cost q H (fun t => (execute (fullBlockBatchPolicy B) J t).on) ≤
      (1 + q/B) * (∑ j ∈ batchInput J B, j.demand : ℕ) + q*N ∧
      N*B ≤ poweredTime H on + 4*B*wakes H on) :
    cost q H (fun t => (execute (blockPolicy A B) J t).on) ≤
      (9*factor+4) * cost q H on := by
  obtain ⟨N,bc,bw⟩ := batch
  let G := narrowInput J B
  let M := ∑ i ∈ Finset.range H, localPeak B i H G (fun t => s t ∩ G)
  have sub : G ⊆ J := Finset.filter_subset _ _
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans lq
  have gComp : Compatible H (fun t => s t ∩ G) on := fun t ht =>
    (Finset.card_le_card Finset.inter_subset_left).trans (hc t ht)
  have gc : M * B ≤ poweredTime H on + 3*B*wakes H on :=
    prefix_group_peaks_charge H on _ _ hB (fun _ _ hp =>
      localPeak_witness (hs.restrict G sub) gComp (narrow_window hB) hp)
  have lb := longImmediate_cost_le (B := B) v d hq uq
  have disj : Disjoint (longInput J B) (batchInput J B) :=
    (class_disjoint J B).2.mono_left Finset.subset_union_left
  have total : (∑ j ∈ longInput J B, j.demand) + (∑ j ∈ batchInput J B, j.demand) ≤ poweredTime H on := by
    rw [← Finset.sum_union disj]
    apply (Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; exact Nat.zero_le _)).trans
      (work_le_poweredTime hs hc)
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let lc := cost q H (fun t => (execute (longImmediate B) J t).on)
  let nc := cost q H (fun t => (execute (groupedPolicy A B) J t).on)
  let fc := cost q H (fun t => (execute (fullBlockBatchPolicy B) J t).on)
  have addCost : cost q H (fun t => (execute (blockPolicy A B) J t).on) ≤ lc+nc+fc :=
    (cost_add_le q hq H _ _).trans (add_le_add_left (cost_add_le q hq H _ _) fc)
  have B1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  apply addCost.trans
  apply reduction_cost_bound B _ _ M N _ _ q factor lc nc fc hB lq (by linarith) ratio
    gc bw total _ narrow bc
  simpa using lb

theorem blockPolicy_cost_of_batch {A ρ} (a : MachineGuarantee ρ A) (mono : Monotone ρ)
    (ratio : ∀ k, 1 ≤ ρ k) {q : ℝ} {J : Input} {H B m : ℕ} {base s : Assignment} {on : ℕ → ℕ}
    (v : Valid J) (d : EndsBy J H) (hb : Serves J H base) (hm : Fits H m base)
    (hs : Serves J H s) (hc : Compatible H s on)
    (hB : 0 < B) (lq : (B : ℝ) ≤ q) (uq : q ≤ (B : ℝ)+1)
    (batch : ∃ N : ℕ, cost q H (fun t => (execute (fullBlockBatchPolicy B) J t).on) ≤
      (1 + q/B) * (∑ j ∈ batchInput J B, j.demand : ℕ) + q*N ∧
      N*B ≤ poweredTime H on + 4*B*wakes H on) :
    cost q H (fun t => (execute (blockPolicy A B) J t).on) ≤
      (9*ρ m+4) * cost q H on := by
  apply blockPolicy_cost_of_narrow_bound (ratio m) v d hs hc hB lq uq _ batch
  let G := narrowInput J B
  have sub : G ⊆ J := Finset.filter_subset _ _
  have hq : 0 ≤ q := (Nat.cast_nonneg _).trans lq
  simp only [groupedPolicy, execute_onClass]
  exact narrow_cost a mono (fun k => zero_le_one.trans (ratio k)) hq hB
    (v.subset sub) (d.subset sub) (hs.restrict G sub) (hb.restrict G sub)
    (fun t ht => (Finset.card_le_card Finset.inter_subset_left).trans (hm t ht))

end PLTR.Online

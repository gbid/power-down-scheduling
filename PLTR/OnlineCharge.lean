import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

namespace PLTR.Online

/-- A half-open powered run on a single physical row. -/
structure ChargedRun where
  start : ℕ
  stop : ℕ
  nonempty : start < stop

def ChargedRun.length (run : ChargedRun) : ℕ := run.stop - run.start

def ChargedRun.contains (run : ChargedRun) (t : ℕ) : Prop :=
  run.start ≤ t ∧ t < run.stop

instance (run : ChargedRun) (t : ℕ) : Decidable (run.contains t) := by
  unfold ChargedRun.contains
  infer_instance

/-- All group indices hit by a run lie between the block before its first
block and its last block. Witness indices allow one additional right block. -/
def ChargedRun.chargeWindow (run : ChargedRun) (B extra : ℕ) : Finset ℕ :=
  Finset.Icc (run.start / B - 1) ((run.stop - 1) / B + extra)

theorem ChargedRun.card_chargeWindow_mul (run : ChargedRun) {B : ℕ} (hB : 0 < B)
    (extra : ℕ) :
    (run.chargeWindow B extra).card * B ≤ run.length + (3 + extra) * B := by
  let a := run.start / B
  let b := (run.stop - 1) / B
  have ab : a ≤ b := Nat.div_le_div_right (by have := run.nonempty; omega)
  have low : run.start < a * B + B := by
    have rem := Nat.mod_lt run.start hB
    have eq := Nat.div_add_mod run.start B
    rw [Nat.mul_comm B] at eq
    exact show run.start < run.start / B * B + B by omega
  have high : b * B ≤ run.stop - 1 := Nat.div_mul_le_self _ _
  have product : (b - a) * B ≤ run.length + B := by
    rw [Nat.sub_mul]
    unfold ChargedRun.length
    have := run.nonempty
    omega
  have windowBound : (run.chargeWindow B extra).card ≤ (b - a) + (2 + extra) := by
    unfold ChargedRun.chargeWindow
    rw [Nat.card_Icc]
    change b + extra + 1 - (a - 1) ≤ b - a + (2 + extra)
    omega
  apply (Nat.mul_le_mul_right B windowBound).trans
  rw [Nat.add_mul, Nat.add_mul 2, Nat.add_mul 3]
  omega

theorem ChargedRun.block_bounds {run : ChargedRun} {t B : ℕ} (ht : run.contains t) :
    run.start / B ≤ t / B ∧ t / B ≤ (run.stop - 1) / B :=
  ⟨Nat.div_le_div_right ht.1, Nat.div_le_div_right (Nat.le_sub_one_of_lt ht.2)⟩

/-- The two-block group beginning at block `i` counts a run if any of its
slots belongs to the group's horizon. -/
def ChargedRun.hitsGroup (run : ChargedRun) (B i : ℕ) : Prop :=
  ∃ t ∈ Finset.Ico run.start run.stop, i * B ≤ t ∧ t < (i + 2) * B

instance (run : ChargedRun) (B i : ℕ) : Decidable (run.hitsGroup B i) := by
  unfold ChargedRun.hitsGroup
  infer_instance

theorem ChargedRun.hitsGroup_mem_chargeWindow {run : ChargedRun} {B i : ℕ}
    (hB : 0 < B) (hit : run.hitsGroup B i) :
    i ∈ run.chargeWindow B 0 := by
  obtain ⟨t, inRun, low, high⟩ := hit
  have tRun : run.contains t := Finset.mem_Ico.mp inRun
  have block := run.block_bounds (B := B) tRun
  have groupFirst : i ≤ t / B := (Nat.le_div_iff_mul_le hB).mpr low
  have groupLast : t / B < i + 2 := (Nat.div_lt_iff_lt_mul hB).mpr high
  apply Finset.mem_Icc.mpr
  omega

/-- Number of powered runs covering a slot. Runs from different rows are
distinct, and maximal runs within any one row are disjoint. -/
def poweredCount {A : Type*} [DecidableEq A] (runs : Finset A) (span : A → ChargedRun)
    (t : ℕ) : ℕ := (runs.filter fun r => (span r).contains t).card

def hittingRuns {A : Type*} [DecidableEq A] (runs : Finset A) (span : A → ChargedRun)
    (B i : ℕ) : Finset A := runs.filter fun r => (span r).hitsGroup B i

/-- A group peak is bounded by the number of powered runs meeting its
horizon. A comparison using only that group's jobs may have a lower peak. -/
theorem poweredCount_le_hittingRuns {A : Type*} [DecidableEq A]
    (runs : Finset A) (span : A → ChargedRun) {B i t : ℕ}
    (inside : i * B ≤ t ∧ t < (i + 2) * B) :
    poweredCount runs span t ≤ (hittingRuns runs span B i).card := by
  apply Finset.card_le_card
  intro r hr
  obtain ⟨mem, rt⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨mem, t, Finset.mem_Ico.mpr rt, inside⟩

/-- Sum of group-local peak requirements, charged to comparison runs.
Each positive peak can be witnessed at some slot of its own two-block horizon. -/
theorem group_peaks_charge {A : Type*} [DecidableEq A]
    (runs : Finset A) (span : A → ChargedRun) (groups : Finset ℕ) (peak : ℕ → ℕ)
    {B : ℕ} (hB : 0 < B)
    (witness : ∀ i ∈ groups, 0 < peak i → ∃ t, i * B ≤ t ∧
      t < (i + 2) * B ∧ peak i ≤ poweredCount runs span t) :
    (∑ i ∈ groups, peak i) * B ≤
      (∑ r ∈ runs, (span r).length) + 3 * B * runs.card := by
  have groupBound (i : ℕ) (hi : i ∈ groups) : peak i ≤ (hittingRuns runs span B i).card := by
    by_cases hp : 0 < peak i
    · obtain ⟨t, low, high, bound⟩ := witness i hi hp
      exact bound.trans (poweredCount_le_hittingRuns runs span ⟨low, high⟩)
    · omega
  have doubleCount : (∑ i ∈ groups, (hittingRuns runs span B i).card) =
      ∑ r ∈ runs, (groups.filter fun i => (span r).hitsGroup B i).card := by
    unfold hittingRuns
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  calc
    (∑ i ∈ groups, peak i) * B ≤ (∑ i ∈ groups, (hittingRuns runs span B i).card) * B :=
      Nat.mul_le_mul_right _ (Finset.sum_le_sum groupBound)
    _ = ∑ r ∈ runs, (groups.filter fun i => (span r).hitsGroup B i).card * B := by
      rw [doubleCount, Finset.sum_mul]
    _ ≤ ∑ r ∈ runs, ((span r).length + 3 * B) := by
      apply Finset.sum_le_sum
      intro r _
      have sub : groups.filter (fun i => (span r).hitsGroup B i) ⊆ (span r).chargeWindow B 0 :=
        fun i hi => ChargedRun.hitsGroup_mem_chargeWindow hB (Finset.mem_filter.mp hi).2
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans
        (by simpa using (span r).card_chargeWindow_mul hB 0)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [Nat.mul_comm runs.card]

/-- A witness is charged to a powered run executing it and to an eligible
block no more than one block from that execution. Distinct batches have
disjoint eligible blocks, so witnesses sharing a run give distinct charges. -/
theorem batch_witnesses_charge {A W : Type*} [DecidableEq A] [DecidableEq W]
    (runs : Finset A) (span : A → ChargedRun) (witnesses : Finset W)
    (runOf : W → A) (blockOf : W → ℕ) (eligible : W → ℕ → Prop)
    {B : ℕ} (hB : 0 < B)
    (assigned : ∀ w ∈ witnesses, runOf w ∈ runs ∧ eligible w (blockOf w) ∧
      ∃ t, (span (runOf w)).contains t ∧ blockOf w ≤ t / B + 1 ∧ t / B ≤ blockOf w + 1)
    (disjoint : ∀ w ∈ witnesses, ∀ v ∈ witnesses, w ≠ v →
      ∀ i, eligible w i → ¬ eligible v i) :
    witnesses.card * B ≤ (∑ r ∈ runs, (span r).length) + 4 * B * runs.card := by
  let image := witnesses.image runOf
  let fiber (r : A) := witnesses.filter fun w => runOf w = r
  have perRun (r : A) : (fiber r).card * B ≤ (span r).length + 4 * B := by
    have inject : (fiber r).card ≤ ((span r).chargeWindow B 1).card := by
      apply Finset.card_le_card_of_injOn blockOf
      · intro w hw
        obtain ⟨member, eq⟩ := Finset.mem_filter.mp hw
        obtain ⟨_, _, t, exec, high, low⟩ := assigned w member
        rw [eq] at exec
        have bounds := (span r).block_bounds (B := B) exec
        apply Finset.mem_Icc.mpr
        omega
      · intro w hw v hv equal
        have memW := (Finset.mem_filter.mp hw).1
        have memV := (Finset.mem_filter.mp hv).1
        by_contra distinct
        exact disjoint w memW v memV distinct (blockOf w) (assigned w memW).2.1
          (equal.symm ▸ (assigned v memV).2.1)
    exact (Nat.mul_le_mul_right _ inject).trans (by simpa using (span r).card_chargeWindow_mul hB 1)
  have sub : image ⊆ runs := by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
    exact (assigned w hw).1
  calc
    witnesses.card * B = ∑ r ∈ image, (fiber r).card * B := by
      rw [Finset.card_eq_sum_card_image runOf witnesses, Finset.sum_mul]
    _ ≤ ∑ r ∈ runs, (fiber r).card * B := Finset.sum_le_sum_of_subset sub
    _ ≤ ∑ r ∈ runs, ((span r).length + 4 * B) := Finset.sum_le_sum fun r _ => perRun r
    _ = _ := by rw [Finset.sum_add_distrib]; simp [Nat.mul_comm runs.card]

/-- The whole aligned block is contained in the job's half-open window. -/
def eligibleBlock (B release deadline i : ℕ) : Prop :=
  release ≤ i * B ∧ (i + 1) * B ≤ deadline

/-- If the window contains no complete aligned block, all its work lies
in the two-block interval starting at its release block. -/
theorem window_fits_two_blocks {B release deadline t : ℕ} (hB : 0 < B)
    (window : release ≤ t ∧ t < deadline)
    (noFull : ¬ ∃ i, eligibleBlock B release deadline i) :
    (release / B) * B ≤ t ∧ t < (release / B + 2) * B := by
  have first : release < (release / B + 1) * B :=
    (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
  have endBound : deadline < (release / B + 2) * B := by
    by_contra! later
    exact noFull ⟨release / B + 1, first.le, later⟩
  exact ⟨(Nat.div_mul_le_self release B).trans window.1, window.2.trans endBound⟩

/-- A slot in a window containing a full block is itself in an eligible
block or in one of the two neighboring partial blocks. -/
theorem eligibleBlock_near_execution {B release deadline t : ℕ} (hB : 0 < B)
    (window : release ≤ t ∧ t < deadline)
    (existsFull : ∃ i, eligibleBlock B release deadline i) :
    ∃ i, eligibleBlock B release deadline i ∧ i ≤ t / B + 1 ∧ t / B ≤ i + 1 := by
  obtain ⟨j, releaseJ, deadlineJ⟩ := existsFull
  let i := t / B
  have lower : i * B ≤ t := Nat.div_mul_le_self _ _
  have upper : t < (i + 1) * B :=
    (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self i)
  by_cases first : release ≤ i * B
  · by_cases last : (i + 1) * B ≤ deadline
    · exact ⟨i, ⟨first, last⟩, Nat.le_succ _, Nat.le_succ _⟩
    · have ji : j < i := by
        by_contra! ij
        exact last ((Nat.mul_le_mul_right B (Nat.succ_le_succ ij)).trans deadlineJ)
      have blockLeft : release ≤ (i - 1) * B :=
        releaseJ.trans (Nat.mul_le_mul_right B (by omega))
      have blockRight : (i - 1 + 1) * B ≤ deadline := by
        rw [show i - 1 + 1 = i by omega]
        exact lower.trans window.2.le
      exact ⟨i - 1, ⟨blockLeft, blockRight⟩, by omega, by omega⟩
  · have ij : i < j := by
      by_contra! ji
      exact first (releaseJ.trans (Nat.mul_le_mul_right B ji))
    have blockLeft : release ≤ (i + 1) * B := window.1.trans upper.le
    have blockRight : (i + 1 + 1) * B ≤ deadline :=
      (Nat.mul_le_mul_right B (by omega)).trans deadlineJ
    exact ⟨i + 1, ⟨blockLeft, blockRight⟩, le_rfl, by omega⟩

/-- Choose a representative eligible block from each offline witness
execution. No block assignment is assumed in this form of the charge. -/
theorem window_batch_witnesses_charge {A W : Type*} [DecidableEq A] [DecidableEq W]
    (runs : Finset A) (span : A → ChargedRun) (witnesses : Finset W)
    (release deadline : W → ℕ) {B : ℕ} (hB : 0 < B)
    (executes : ∀ w ∈ witnesses, ∃ r ∈ runs, ∃ t, (span r).contains t ∧
      release w ≤ t ∧ t < deadline w)
    (existsFull : ∀ w ∈ witnesses, ∃ i, eligibleBlock B (release w) (deadline w) i)
    (disjoint : ∀ w ∈ witnesses, ∀ v ∈ witnesses, w ≠ v → ∀ i,
      eligibleBlock B (release w) (deadline w) i → ¬ eligibleBlock B (release v) (deadline v) i) :
    witnesses.card * B ≤ (∑ r ∈ runs, (span r).length) + 4 * B * runs.card := by
  classical
  by_cases any : witnesses.Nonempty
  · obtain ⟨w₀, hw₀⟩ := any
    obtain ⟨r₀, _, _, _, _⟩ := executes w₀ hw₀
    have assignment (w : W) :
        ∃ r : A, ∃ i : ℕ, w ∈ witnesses →
          r ∈ runs ∧ eligibleBlock B (release w) (deadline w) i ∧
          ∃ t, (span r).contains t ∧ i ≤ t / B + 1 ∧ t / B ≤ i + 1 := by
      by_cases member : w ∈ witnesses
      · obtain ⟨r, rh, t, hRun, hWindow⟩ := executes w member
        obtain ⟨i, eligible, before, after⟩ :=
          eligibleBlock_near_execution hB hWindow (existsFull w member)
        exact ⟨r, i, fun _ => ⟨rh, eligible, t, hRun, before, after⟩⟩
      · exact ⟨r₀, 0, fun h => (member h).elim⟩
    choose runOf blockOf assigned using assignment
    exact batch_witnesses_charge runs span witnesses runOf blockOf _ hB assigned disjoint
  · simp [Finset.not_nonempty_iff_eq_empty.mp any]

end PLTR.Online

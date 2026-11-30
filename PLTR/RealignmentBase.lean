import PLTR.CloseShift
import PLTR.Hierarchy
import PLTR.Valley

namespace PLTR

/-- The row has a maximal busy run entirely contained in the given slot set. -/
def hasFullRunIn {I : Instance} (w : Occupancy I) (V : Finset (Slot I))
    (row : Processor I) : Prop :=
  ∃ a z, FullRun w row a z ∧ Finset.Icc a z ⊆ V

private noncomputable def criticalProcessorRows {I : Instance} (w : Occupancy I)
    (V : Finset (Slot I)) (remaining : ℕ) (covered : Processor I → Prop) :
    Finset (Processor I) := by
  classical
  exact Finset.univ.filter fun row =>
    row.val + 1 ≤ remaining ∧ ¬ covered row ∧ hasFullRunIn w V row

/-- Highest unfinished row with a full run in the valley and no covering close.
Rows are numbered from one. Zero means that no row qualifies. -/
noncomputable def criticalProcessor {I : Instance} (w : Occupancy I)
    (V : Finset (Slot I)) (remaining : ℕ) (covered : Processor I → Prop) : ℕ :=
  (criticalProcessorRows w V remaining covered).sup fun row => row.val + 1

theorem le_criticalProcessor {I : Instance} {w : Occupancy I} {V : Finset (Slot I)}
    {remaining : ℕ} {covered : Processor I → Prop} {row : Processor I}
    (unfinished : row.val + 1 ≤ remaining) (notCovered : ¬ covered row)
    (run : hasFullRunIn w V row) : row.val + 1 ≤ criticalProcessor w V remaining covered := by
  unfold criticalProcessor
  apply Finset.le_sup (f := fun p : Processor I => p.val + 1)
  classical
  simp [criticalProcessorRows, unfinished, notCovered, run]

theorem criticalProcessor_le {I : Instance} {w : Occupancy I} {V : Finset (Slot I)}
    {remaining bound : ℕ} {covered : Processor I → Prop}
    (rowBound : ∀ row : Processor I, row.val + 1 ≤ remaining → ¬ covered row →
      hasFullRunIn w V row → row.val + 1 ≤ bound) :
    criticalProcessor w V remaining covered ≤ bound := by
  classical
  apply Finset.sup_le
  intro row member
  simp only [criticalProcessorRows, Finset.mem_filter, Finset.mem_univ, true_and] at member
  exact rowBound row member.1 member.2.1 member.2.2

theorem criticalProcessor_spec {I : Instance} {w : Occupancy I} {V : Finset (Slot I)}
    {remaining : ℕ} {covered : Processor I → Prop}
    (positive : 0 < criticalProcessor w V remaining covered) :
    ∃ row : Processor I, row.val + 1 = criticalProcessor w V remaining covered ∧
      row.val + 1 ≤ remaining ∧ ¬ covered row ∧ hasFullRunIn w V row := by
  classical
  let rows := criticalProcessorRows w V remaining covered
  have nonempty : rows.Nonempty := by
    by_contra! empty
    change 0 < rows.sup _ at positive
    simp [empty] at positive
  obtain ⟨row, member, eq⟩ :=
    rows.sup_mem_of_nonempty (f := fun row => row.val + 1) nonempty
  refine ⟨row, eq, ?_⟩
  simpa [rows, criticalProcessorRows] using (Finset.mem_coe.mp member)

theorem FullRun.le_criticalLevel_at_start {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)} (stair : Stair s)
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {row : Processor I} {a z : Slot I} (run : FullRun (augmentedOccupancy C s) row a z) :
    row.val + 1 ≤ criticalLevel C a := by
  have busyA := (mem_augmentedOccupancy C s a row).mp (run.busy a le_rfl run.ordered)
  rcases busyA with original | auxiliary
  · have engagement : Engaged (PLTR.busy I s) (row.val + 1) a := by
      refine ⟨(stair.occupied_iff_lt_busy a row).mp original, ?_⟩
      intro u predecessor
      by_contra! occupied
      have originalU := (stair.occupied_iff_lt_busy u row).mpr occupied
      exact run.left_idle u predecessor ((mem_augmentedOccupancy C s u row).mpr (Or.inl originalU))
    have positive : 0 < row.val + 1 := Nat.succ_pos _
    have atMost : row.val + 1 ≤ I.processors := row.isLt
    exact le_criticalLevel positive atMost ((critical _ positive atMost).1.2.1 a engagement)
  · exact auxiliary.2.2.le

theorem criticalProcessor_augmented_le {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)} (stair : Stair s)
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {V : Finset (Slot I)} {c : ℕ} (below : ∀ t ∈ V, criticalLevel C t ≤ c)
    (remaining : ℕ) (covered : Processor I → Prop) :
    criticalProcessor (augmentedOccupancy C s) V remaining covered ≤ c := by
  apply criticalProcessor_le
  rintro row _ _ ⟨a, z, run, inside⟩
  exact (run.le_criticalLevel_at_start stair critical).trans
    (below a (inside (Finset.mem_Icc.mpr ⟨le_rfl, run.ordered⟩)))

/-- The algorithm initializes each valley's supply to twice its crossing-job capacity. -/
def initialReserve (I : Instance) (s : Schedule I) (V : Finset (Slot I)) : ℕ :=
  2 * (valleyJobs I s V).card

/-- Invariant 1 at the start of realignment. -/
theorem Feasible.initial_reserve_invariant {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) {C : ℕ → Finset (Slot I)} (stair : Stair s)
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {l r : Slot I} {c : ℕ} (region : IsValleyRegion (criticalLevel C) l r c) (positive : 0 < c)
    {a z : Slot I} (sectionOf : IsSection (C c) a z) {δ : ℕ} (deficit : 0 < δ)
    (sparse : density I (sectionSlots (C c) a z) ≤
      (criticalProcessor (augmentedOccupancy C s) (Finset.Icc l r) I.processors
        (fun _ => False) : ℚ) - δ) :
    ((leftValley (C c) a).Nonempty ∨ (rightValley (C c) z).Nonempty) ∧
      2 * δ ≤ initialReserve I s (leftValley (C c) a) + initialReserve I s (rightValley (C c) z) := by
  obtain ⟨t, _, eq⟩ := region.attained
  have tPositive : 0 < criticalLevel C t := eq ▸ positive
  obtain ⟨atMost, belongs⟩ := criticalLevel_spec tPositive
  rw [eq] at atMost belongs
  have used : CriticalUsed (busy I s) c := by
    by_contra unused
    rw [(critical c positive atMost).2.2 unused] at belongs
    exact Finset.notMem_empty t belongs
  have lev := criticalProcessor_augmented_le stair critical region.below I.processors (fun _ => False)
  have levQ : (criticalProcessor (augmentedOccupancy C s) (Finset.Icc l r) I.processors
      (fun _ => False) : ℚ) ≤ (c : ℚ) := by exact_mod_cast lev
  obtain ⟨valley, supplies⟩ := hs.section_valleys critical positive atMost used deficit sectionOf
    (sparse.trans (sub_le_sub_right levQ _))
  exact ⟨valley, by simpa only [initialReserve, Nat.mul_add] using Nat.mul_le_mul_left 2 supplies⟩

/-- Invariant 2 at the start of realignment on the levels processed by filling. -/
theorem initial_occupation_invariant {I : Instance} {s : Schedule I}
    {C : ℕ → Finset (Slot I)} (stair : Stair s)
    (critical : ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k)
    {l r : Slot I} {c : ℕ} (region : IsValleyRegion (criticalLevel C) l r c) (level : 2 ≤ c)
    {t : Slot I} (inside : t ∈ Finset.Icc l r) (belongs : t ∈ C c)
    {row : Processor I}
    (rowBelow : row.val < criticalProcessor (augmentedOccupancy C s) (Finset.Icc l r)
      I.processors (fun _ => False)) :
    row ∈ augmentedOccupancy C s t := by
  have positive : 0 < c := by omega
  obtain ⟨u, _, eq⟩ := region.attained
  have uPositive : 0 < criticalLevel C u := eq ▸ positive
  have atMost : c ≤ I.processors := eq ▸ (criticalLevel_spec uPositive).1
  have eqLevel := le_antisymm (region.below t inside) (le_criticalLevel positive atMost belongs)
  have below := rowBelow.trans_le
    (criticalProcessor_augmented_le stair critical region.below I.processors (fun _ => False))
  exact (mem_augmentedOccupancy C s t row).mpr
    (augmentedBusy_of_lt_criticalLevel stair critical t row (eqLevel.symm ▸ level) (eqLevel.symm ▸ below))

end PLTR

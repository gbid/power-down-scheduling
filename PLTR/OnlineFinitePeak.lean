import PLTR.OnlineDoubling
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

namespace PLTR.Online

/-- A finite binary assignment matrix. Each slot chooses a subset of
input jobs, so the representation enforces nonparallel execution. -/
abbrev FinitePlan (J : Input) (H : ℕ) := Fin H → Finset ↥J

private def planCorrect {J : Input} {H : ℕ} (a : FinitePlan J H) : Prop :=
  (∀ t : Fin H, ∀ j ∈ a t, j.val.release ≤ t.val ∧ t.val < j.val.deadline) ∧
    ∀ j : ↥J, ((Finset.univ : Finset (Fin H)).filter fun t => j ∈ a t).card = j.val.demand

private instance (J : Input) (H : ℕ) (a : FinitePlan J H) : Decidable (planCorrect a) := by
  unfold planCorrect
  infer_instance

private def peakOfPlan {J : Input} {H : ℕ} (a : FinitePlan J H) : ℕ :=
  (Finset.univ : Finset (Fin H)).sup fun t => (a t).card

private def planToAssignment {J : Input} {H : ℕ} (a : FinitePlan J H) : Assignment :=
  fun t => if h : t < H then (a ⟨t,h⟩).image Subtype.val else ∅

private theorem count_fin_filter (H : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Fin H)).filter fun t => p t.val).card =
      ((Finset.range H).filter p).card := by
  apply Finset.card_nbij Fin.val
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t.isLt,(Finset.mem_filter.mp ht).2⟩
  · intro t _ u _ he
    exact Fin.ext he
  · intro t ht
    obtain ⟨inside,hp⟩ := Finset.mem_filter.mp ht
    exact ⟨⟨t,Finset.mem_range.mp inside⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩

private theorem planAssignment_mem {J : Input} {H t : ℕ} (a : FinitePlan J H) (ht : t < H)
    (j : ↥J) : j.val ∈ planToAssignment a t ↔ j ∈ a ⟨t,ht⟩ := by
  simp only [planToAssignment, ht, dite_true, Finset.mem_image, Subtype.coe_inj]
  exact ⟨fun ⟨k,hk,eq⟩ => eq ▸ hk,fun h => ⟨j,h,rfl⟩⟩

private theorem plan_valid {J : Input} {H : ℕ} {a : FinitePlan J H}
    (h : planCorrect a) : Serves J H (planToAssignment a) := by
  constructor
  · intro t ht j hj
    simp only [planToAssignment, ht, dite_true, Finset.mem_image] at hj
    obtain ⟨k,hk,rfl⟩ := hj
    exact ⟨k.property,h.1 ⟨t,ht⟩ k hk⟩
  · intro j hj
    let k : ↥J := ⟨j,hj⟩
    rw [← count_fin_filter]
    convert h.2 k using 2
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact planAssignment_mem a t.isLt k

private theorem plan_fits {J : Input} {H : ℕ} (a : FinitePlan J H) :
    Fits H (peakOfPlan a) (planToAssignment a) := by
  intro t ht
  simp only [planToAssignment, ht, dite_true]
  exact (Finset.card_image_le).trans
    (Finset.le_sup (f := fun t : Fin H => (a t).card) (Finset.mem_univ (⟨t,ht⟩ : Fin H)))

private def assignmentToPlan {J : Input} {H : ℕ} (s : Assignment) : FinitePlan J H :=
  fun t => Finset.univ.filter fun j => j.val ∈ s t.val

private theorem assignment_valid {J : Input} {H : ℕ} {s : Assignment} (hs : Serves J H s) :
    planCorrect (assignmentToPlan (J := J) (H := H) s) := by
  constructor
  · intro t j hj
    exact (hs.eligible t.val t.isLt j.val (Finset.mem_filter.mp hj).2).2
  · intro j
    simp only [assignmentToPlan, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [count_fin_filter H (fun t => j.val ∈ s t)]
    exact hs.volume j.val j.property

private theorem assignment_peak_le {J : Input} {H m : ℕ} {s : Assignment} (fit : Fits H m s) :
    peakOfPlan (assignmentToPlan (J := J) (H := H) s) ≤ m := by
  apply Finset.sup_le
  intro t _
  have sub : (assignmentToPlan (J := J) (H := H) s t).image Subtype.val ⊆ s t.val := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hk).2
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  exact (Finset.card_le_card sub).trans (fit _ t.isLt)

private def finitePeaks (J : Input) (H : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (FinitePlan J H)).filter planCorrect).image peakOfPlan

/-- Exact exhaustive peak oracle. It enumerates only finite binary plans
up to the maximum revealed deadline. -/
def finitePeakOracle (J : Input) : ℕ :=
  let peaks := finitePeaks J (J.sup Task.deadline)
  if h : peaks.Nonempty then peaks.min' h else 0

theorem finitePeakOracle_eq_optimumPeak {J : Input} (valid : Valid J) :
    finitePeakOracle J = optimumPeak J := by
  let H := J.sup Task.deadline
  let peaks := finitePeaks J H
  have ends : EndsBy J H := fun _ hj => Finset.le_sup hj
  obtain ⟨s,hs,hfit⟩ := optimumPeak_capacity valid H ends
  let a := assignmentToPlan (J := J) (H := H) s
  have am : peakOfPlan a ∈ peaks := Finset.mem_image.mpr
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,assignment_valid hs⟩,rfl⟩
  let nonempty : peaks.Nonempty := ⟨_,am⟩
  have eq : finitePeakOracle J = peaks.min' nonempty := by
    unfold finitePeakOracle
    simp [nonempty, peaks, H]
  rw [eq]
  apply le_antisymm
  · exact (Finset.min'_le _ _ am).trans (assignment_peak_le hfit)
  · obtain ⟨b,hb,hval⟩ := Finset.mem_image.mp (Finset.min'_mem peaks nonempty)
    rw [← hval]
    exact optimumPeak_le ((plan_valid (Finset.mem_filter.mp hb).2).hasCapacity (plan_fits b))

private def finitePoolIndex (J : Input) (j : Task) : ℕ :=
  Nat.clog 2 (finitePeakOracle (visible J j.release))

/-- Executable doubling wrapper for a computable family of known-capacity policies. -/
def finiteDoublingPolicy (A : ℕ → Policy Input) : Policy Input := fun t J =>
  (J.image (finitePoolIndex J)).biUnion fun e =>
    A (2 ^ e) t (J.filter fun j => finitePoolIndex J j = e)

theorem finiteDoublingPolicy_eq_doublingPolicy (A : ℕ → Policy Input) {J : Input}
    (valid : Valid J) (t : ℕ) :
    finiteDoublingPolicy A t J = doublingPolicy A t J := by
  have index : finitePoolIndex J = poolIndex J := by
    funext j
    unfold finitePoolIndex poolIndex
    rw [finitePeakOracle_eq_optimumPeak (J := visible J j.release) (valid.subset (Finset.filter_subset _ _))]
  unfold finiteDoublingPolicy doublingPolicy usedPools poolJobs
  simp only [index]

theorem execute_finiteDoublingPolicy (A : ℕ → Policy Input) {J : Input}
    (valid : Valid J) (t : ℕ) :
    execute (finiteDoublingPolicy A) J t = execute (doublingPolicy A) J t :=
  finiteDoublingPolicy_eq_doublingPolicy A (valid.subset (Finset.filter_subset _ _)) t

end PLTR.Online

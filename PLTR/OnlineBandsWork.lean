import PLTR.OnlineBands
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace PLTR.Online

def completedBy (s : Assignment) (j : Task) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun u => j ∈ s u).card

def remainingAt (s : Assignment) (j : Task) (t : ℕ) : ℕ := j.demand - completedBy s j t

def remainingWork (s : Assignment) (jobs : Input) (t : ℕ) : ℕ :=
  ∑ j ∈ jobs, remainingAt s j t

def intervalWork (s : Assignment) (jobs : Input) (a t : ℕ) : ℕ :=
  ∑ u ∈ Finset.Ico a t, (s u ∩ jobs).card

theorem completedBy_mono (s : Assignment) (j : Task) :
    Monotone (completedBy s j) :=
  fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem completedBy_add_in {s : Assignment} {j : Task} {a t : ℕ} (leTime : a ≤ t) :
    completedBy s j a + ((Finset.Ico a t).filter fun u => j ∈ s u).card =
      completedBy s j t := by
  have eq : Finset.range t \ Finset.range a = Finset.Ico a t := by
    ext u
    simp [and_comm]
  unfold completedBy
  simp only [Finset.card_filter]
  rw [← eq, ← Finset.sum_sdiff (Finset.range_mono leTime)]
  exact Nat.add_comm _ _

theorem completedBy_succ (s : Assignment) (j : Task) (t : ℕ) :
    completedBy s j (t + 1) = completedBy s j t + if j ∈ s t then 1 else 0 := by
  simp only [completedBy, Finset.card_filter, Finset.sum_range_succ]

theorem priority_completedBy (rank : Task → ℕ) (machines : ℕ) (jobs : Input)
    (j : Task) (t : ℕ) :
    completedBy (prioritySchedule rank machines jobs) j t = priorityDone rank machines jobs t j :=
  (priorityDone_eq_card _ _ _ _ _).symm

theorem remainingWork_add_intervalWork {s : Assignment} {jobs : Input} {a t : ℕ}
    (leTime : a ≤ t) (within : ∀ j ∈ jobs, completedBy s j t ≤ j.demand) :
    remainingWork s jobs t + intervalWork s jobs a t = remainingWork s jobs a := by
  have counts (u : ℕ) : (s u ∩ jobs).card = ∑ j ∈ jobs, if j ∈ s u then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp [and_comm]
  unfold intervalWork
  simp only [counts]
  rw [Finset.sum_comm]
  simp only [remainingWork, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.card_filter]
  unfold remainingAt
  have split := completedBy_add_in (s := s) (j := j) leTime
  have bound := within j hj
  omega

theorem intervalWork_le {s : Assignment} (jobs : Input) {a t cap : ℕ}
    (fit : ∀ u ∈ Finset.Ico a t, (s u).card ≤ cap) :
    intervalWork s jobs a t ≤ cap * (t - a) := by
  apply (Finset.sum_le_sum (fun u hu => (Finset.card_le_card Finset.inter_subset_left).trans (fit u hu))).trans_eq
  simp [Nat.card_Ico, Nat.mul_comm]

theorem Serves.completedBy_le_demand {s : Assignment} {J : Input} {H t : ℕ}
    (serves : Serves J H s) {j : Task} (member : j ∈ J) (inside : t ≤ H) :
    completedBy s j t ≤ j.demand :=
  (completedBy_mono s j inside).trans_eq (serves.volume j member)

theorem completedBy_eq_zero_before {s : Assignment} {J : Input} {H t : ℕ} {j : Task}
    (serves : Serves J H s) (inside : t ≤ H) (before : t ≤ j.release) :
    completedBy s j t = 0 := by
  unfold completedBy
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u member
  obtain ⟨ht, hj⟩ := Finset.mem_filter.mp member
  have hu := Finset.mem_range.mp ht
  exact (not_lt_of_ge (serves.eligible u (hu.trans_le inside) j hj).2.1) (hu.trans_le before)

theorem Serves.remainingWork_le_capacity {s : Assignment} {K : Input} {H D m t : ℕ}
    (serves : Serves K H s) (fits : Fits H m s) (ends : EndsBy K D)
    (within : D ≤ H) (time : t ≤ D) :
    remainingWork s K t ≤ m * (D - t) := by
  have allDone (j : Task) (hj : j ∈ K) : completedBy s j D = j.demand := by
    have eq : (Finset.range D).filter (fun u => j ∈ s u) =
        (Finset.range H).filter fun u => j ∈ s u := by
      ext u
      constructor
      · intro mem
        obtain ⟨hu, hj⟩ := Finset.mem_filter.mp mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hu).trans_le within), hj⟩
      · intro mem
        obtain ⟨hu, chosen⟩ := Finset.mem_filter.mp mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((serves.eligible u (Finset.mem_range.mp hu) j chosen).2.2.trans_le (ends j hj)), chosen⟩
    unfold completedBy
    rw [eq]
    exact serves.volume j hj
  have empty : remainingWork s K D = 0 := by
    unfold remainingWork remainingAt
    exact Finset.sum_eq_zero fun j hj => by rw [allDone j hj, Nat.sub_self]
  have split := remainingWork_add_intervalWork (s := s) (jobs := K) time
    (fun j hj => (allDone j hj).le)
  rw [empty, Nat.zero_add] at split
  rw [← split]
  exact intervalWork_le K (fun u hu => fits u ((Finset.mem_Ico.mp hu).2.trans_le within))

end PLTR.Online

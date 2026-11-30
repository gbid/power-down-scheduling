import PLTR.Network
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace PLTR.FigureOne

open PlanarFlow.Network (netOut value)

variable {I : Instance} {b : Bounds I} (f : Arc I → ℤ)

theorem netOut_src :
    (network I b).netOut f src = ∑ j, f (sourceJob j) := by
  simp only [netOut, Finset.sum_filter, Fintype.sum_sum_type]
  simp [network, src, job, slot, aux, sink, sourceJob]

theorem netOut_job (j : Job I) :
    (network I b).netOut f (job j) = (∑ t, f (jobSlot j t)) - f (sourceJob j) := by
  simp only [netOut, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [network, src, job, slot, aux, sink, sourceJob, jobSlot]

theorem netOut_slot (t : Slot I) :
    (network I b).netOut f (slot t) =
      f (slotSink t) + f (slotAux t) - ∑ j, f (jobSlot j t) := by
  simp only [netOut, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [network, src, job, slot, aux, sink, jobSlot, slotSink, slotAux]

theorem netOut_aux :
    (network I b).netOut f aux = f auxSink - ∑ t, f (slotAux t) := by
  simp only [netOut, Finset.sum_filter, Fintype.sum_sum_type]
  simp [network, src, job, slot, aux, sink, slotAux, auxSink]

/-- Reading each nonnegative integral arc amount as a natural number produces
a layered flow with the same value. -/
theorem network_to_flow {f : Arc I → ℤ}
    (hf : (network I b).IsFlow {src} {sink} f) :
    ∃ g : PLTR.Flow I b, (g.value : ℤ) = (network I b).value {src} f := by
  have hcast (a : Arc I) : ((f a).toNat : ℤ) = f a := Int.toNat_of_nonneg (hf.nonneg a)
  have hcap (a : Arc I) (n : ℕ) (h : (network I b).cap a ≤ (n : ℤ)) :
      (f a).toNat ≤ n := by
    exact_mod_cast ((hcast a).le.trans ((hf.le_cap a).trans h))
  have hjob (j : Job I) : f (sourceJob j) = ∑ t, f (jobSlot j t) := by
    have h := hf.conserve (job j) (by simp [job, src]) (by simp [job, sink])
    rw [netOut_job] at h
    exact (sub_eq_zero.mp h).symm
  have hslot (t : Slot I) : (∑ j, f (jobSlot j t)) = f (slotSink t) + f (slotAux t) := by
    have h := hf.conserve (slot t) (by simp [slot, src]) (by simp [slot, sink])
    rw [netOut_slot] at h
    exact (sub_eq_zero.mp h).symm
  have haux : (∑ t, f (slotAux t)) = f auxSink := by
    have h := hf.conserve aux (by simp [aux, src]) (by simp [aux, sink])
    rw [netOut_aux] at h
    exact (sub_eq_zero.mp h).symm
  let g : PLTR.Flow I b :=
    { sourceJob := fun j => (f (sourceJob j)).toNat
      jobSlot := fun j t => (f (jobSlot j t)).toNat
      slotSink := fun t => (f (slotSink t)).toNat
      slotAux := fun t => (f (slotAux t)).toNat
      auxSink := (f auxSink).toNat
      sourceCap := fun j => hcap (sourceJob j) _ le_rfl
      unitCap := fun j t => hcap (jobSlot j t) 1 (by
        change (if I.release j ≤ t ∧ t ≤ I.deadline j then (1 : ℤ) else 0) ≤ 1
        split <;> decide)
      windowCap := fun j t h => by
        apply Nat.eq_zero_of_le_zero
        apply hcap (jobSlot j t) 0
        change ¬ (I.release j ≤ t ∧ t ≤ I.deadline j) at h
        change (if I.release j ≤ t ∧ t ≤ I.deadline j then (1 : ℤ) else 0) ≤ 0
        simp [h]
      directCap := fun t => hcap (slotSink t) _ le_rfl
      extraCap := fun t => hcap (slotAux t) _ le_rfl
      auxCap := hcap auxSink _ le_rfl
      jobBalance := fun j => by
        apply Int.ofNat_inj.mp
        simpa only [Nat.cast_sum, hcast] using hjob j
      slotBalance := fun t => by
        apply Int.ofNat_inj.mp
        simpa only [Nat.cast_sum, Int.natCast_add, hcast] using hslot t
      auxBalance := by
        apply Int.ofNat_inj.mp
        simpa only [Nat.cast_sum, hcast] using haux }
  refine ⟨g, ?_⟩
  simp only [Flow.value, Nat.cast_sum, g, hcast, value, Finset.sum_singleton, netOut_src]

end PLTR.FigureOne

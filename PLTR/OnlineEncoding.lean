import PLTR.OnlineComposition
import PLTR.OnlineCriticalDepth
import Mathlib.Algebra.BigOperators.Fin

namespace PLTR.Online

/-- Enumerate only for offline comparison proofs. The causal policies do
not observe these indices or the horizon. -/
noncomputable def taskOf (J : Input) (i : Fin J.card) : Task := J.equivFin.symm i

theorem taskOf_mem (J : Input) (i : Fin J.card) : taskOf J i ∈ J := (J.equivFin.symm i).2

theorem taskOf_injective (J : Input) : Function.Injective (taskOf J) := by
  intro i k h
  exact J.equivFin.symm.injective (Subtype.ext h)

noncomputable def jobIndices (J K : Input) := Finset.univ.filter (fun i => taskOf J i ∈ K)

theorem jobIndices_card {J K : Input} (sub : K ⊆ J) : (jobIndices J K).card = K.card := by
  have eq : (jobIndices J K).image (taskOf J) = K := by
    ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      let f : ↥J := ⟨j,sub hj⟩
      have he : taskOf J (J.equivFin f) = j := by simp [taskOf,f]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hj⟩,he⟩
  rw [← Finset.card_image_of_injective (jobIndices J K) (taskOf_injective J),eq]

/-- Include one empty terminal slot so that an empty horizon also has an
encoding in the inclusive-slot offline library. -/
noncomputable abbrev encodeInstance (J : Input) (H m : ℕ) (hm : 0 < m) : Instance where
  jobs := J.card
  lastSlot := H
  processors := m
  processors_pos := hm
  release i := ⟨min (taskOf J i).release H, by omega⟩
  deadline i := ⟨min ((taskOf J i).deadline - 1) H, by omega⟩
  volume i := (taskOf J i).demand

theorem encoded_window_iff {J H m hm} (v : Valid J) (d : EndsBy J H)
    (i : Fin J.card) (u : Fin (H+1)) :
    u ∈ window (encodeInstance J H m hm) i ↔
      (taskOf J i).release ≤ u.val ∧ u.val < (taskOf J i).deadline := by
  rw [mem_window]
  change min _ H ≤ u.val ∧ u.val ≤ min _ H ↔ _
  have t := v _ (taskOf_mem J i)
  have e := d _ (taskOf_mem J i)
  have := u.isLt
  omega

def slotIndices (H : ℕ) (S : Finset ℕ) := Finset.univ.filter (fun t : Fin (H+1) => t.val ∈ S)

theorem slotIndices_card {H S} (sub : ∀ t ∈ S, t ≤ H) : (slotIndices H S).card = S.card := by
  have he : (slotIndices H S).image Fin.val = S := by
    ext t
    simp only [slotIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,h,rfl⟩; exact h
    · intro h; exact ⟨⟨t,Nat.lt_succ_of_le (sub t h)⟩,h,rfl⟩
  rw [← Finset.card_image_of_injective (slotIndices H S) Fin.val_injective,he]

theorem encoded_window {J H m hm} (v : Valid J) (d : EndsBy J H) (i : Fin J.card) :
    window (encodeInstance J H m hm) i =
      slotIndices H (Finset.Ico (taskOf J i).release (taskOf J i).deadline) := by
  ext t
  simp [encoded_window_iff v d,slotIndices]

theorem encoded_window_card {J H m hm} (v : Valid J) (d : EndsBy J H) (i : Fin J.card) :
    (window (encodeInstance J H m hm) i).card = (taskOf J i).deadline - (taskOf J i).release := by
  rw [encoded_window v d,slotIndices_card,Nat.card_Ico]
  exact fun t ht => (Finset.mem_Ico.mp ht).2.le.trans (d _ (taskOf_mem J i))

theorem encode_feasible {J H m} (hm : 0 < m) (v : Valid J) (d : EndsBy J H)
    {s : Assignment} (hs : Serves J H s) (fits : Fits H m s) :
    ∃ y, Feasible (encodeInstance J H m hm) (Greedy.initialBounds _) y := by
  let I := encodeInstance J H m hm
  let active (t : Slot I) : Finset (Job I) := if t.val < H then jobIndices J (s t.val) else ∅
  have cap (t : Slot I) : (active t).card ≤ m := by
    by_cases ht : t.val < H
    · simp only [active,ite_eq_left ht]
      rw [jobIndices_card (fun j hj => (hs.eligible t.val ht j hj).1)]
      exact fits _ ht
    · simp [active,ht]
  obtain ⟨y,assigned',busy',selected,_⟩ := exists_packed_schedule I active cap
  refine ⟨y,⟨?_,?_,?_,?_⟩⟩
  · intro t k j he
    have hj := selected t k j he
    by_cases ht : t.val < H
    · rw [mem_window.symm,encoded_window_iff v d]
      simp [active,ht,jobIndices] at hj
      exact (hs.eligible _ ht _ hj).2
    · simp [active,ht] at hj
  · intro j t; rw [assigned']; split <;> decide
  · intro j
    let act (t : ℕ) : ℕ := if t < H ∧ taskOf J j ∈ s t then 1 else 0
    have point (t : Slot I) : assigned I y j t = act t.val := by
      rw [assigned']
      by_cases ht : t.val < H <;> simp [active,act,jobIndices,ht]
    calc
      (∑ t, assigned I y j t) = ∑ t : Fin (H+1), act t.val := Finset.sum_congr rfl fun t _ => point t
      _ = ∑ t ∈ Finset.range (H+1), act t := Fin.sum_univ_eq_sum_range _ _
      _ = ∑ t ∈ Finset.range H, if taskOf J j ∈ s t then 1 else 0 := by
        rw [Finset.sum_range_succ]
        simp only [act,lt_self_iff_false,false_and,ite_false,add_zero]
        apply Finset.sum_congr rfl; intro t ht; simp [Finset.mem_range.mp ht]
      _ = _ := by rw [← Finset.card_filter]; exact hs.volume _ (taskOf_mem J j)
  · intro t; rw [busy']; exact ⟨Nat.zero_le _,cap t⟩

end PLTR.Online

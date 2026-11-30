import PLTR.Model

namespace PLTR

/-- Occupied processors in every slot form an initial segment of the processor order. -/
def Stair {I : Instance} (s : Schedule I) : Prop :=
  ∀ t k l, k ≤ l → (s t l).isSome = true → (s t k).isSome = true

theorem card_initial {n m : ℕ} (h : m ≤ n) :
    (Finset.univ.filter fun k : Fin n => k.val < m).card = m := by
  let embed : Fin m ↪ Fin n :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le h⟩, fun _ _ he =>
      Fin.ext (congrArg (fun i : Fin n => i.val) he)⟩
  have eqMap : (Finset.univ.filter fun k : Fin n => k.val < m) = Finset.univ.map embed := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hk
      exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  simp [eqMap]

/-- Place each active job on its own processor, starting at processor zero. -/
theorem exists_packed_schedule
    (I : Instance) (A : Slot I → Finset (Job I))
    (hA : ∀ t, (A t).card ≤ I.processors) :
    ∃ s : Schedule I,
      (∀ j t, assigned I s j t = if j ∈ A t then 1 else 0) ∧
      (∀ t, busy I s t = (A t).card) ∧
      (∀ t k j, s t k = some j → j ∈ A t) ∧ Stair s := by
  classical
  let e (t : Slot I) : Fin (A t).card ≃ ↥(A t) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let embed (t : Slot I) : Fin (A t).card ↪ Processor I :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt (hA t)⟩,
      fun _ _ h => Fin.ext (congrArg (Fin.val (n := I.processors)) h)⟩
  let s : Schedule I := fun t k =>
    if h : k.val < (A t).card then some (e t ⟨k.val, h⟩).val else none
  have occupied (t : Slot I) (k : Processor I) :
      (s t k).isSome = true ↔ k.val < (A t).card := by
    by_cases h : k.val < (A t).card <;> simp [s, h]
  have active (t : Slot I) (k : Processor I) (j : Job I)
      (hk : s t k = some j) : j ∈ A t := by
    have h := (occupied t k).mp (by simp [hk])
    have hj : (e t ⟨k.val, h⟩).val = j := by simpa [s, h] using hk
    rw [← hj]
    exact (e t ⟨k.val, h⟩).property
  refine ⟨s, ?_, ?_, active, ?_⟩
  · intro j t
    by_cases hj : j ∈ A t
    · let i := (e t).symm ⟨j, hj⟩
      have hi : e t i = ⟨j, hj⟩ := (e t).apply_symm_apply _
      have hfilter :
          (Finset.univ.filter fun k => s t k = some j) = {embed t i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          have h := (occupied t k).mp (by simp [hk])
          have hval : (e t ⟨k.val, h⟩).val = j := by simpa [s, h] using hk
          have he : (⟨k.val, h⟩ : Fin (A t).card) = i := by
            apply (e t).injective
            rw [hi]
            exact Subtype.ext hval
          exact Fin.ext (congrArg (Fin.val (n := (A t).card)) he)
        · rintro rfl
          change (if h : i.val < (A t).card then some (e t ⟨i.val, h⟩).val else none) =
            some j
          rw [dite_eq_left i.isLt]
          exact congrArg (fun x : ↥(A t) => some x.val) hi
      simp [assigned, hfilter, hj]
    · have hfilter :
          (Finset.univ.filter fun k => s t k = some j) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hk => hj (active t k j hk)
      simp [assigned, hfilter, hj]
  · intro t
    have hfilter :
        (Finset.univ.filter fun k => (s t k).isSome = true) =
          Finset.univ.map (embed t) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, occupied, Finset.mem_map]
      constructor
      · intro h
        exact ⟨⟨k.val, h⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩
        exact i.isLt
    simp [busy, hfilter]
  · intro t k l hkl hl
    exact (occupied t k).mpr (lt_of_le_of_lt hkl ((occupied t l).mp hl))

end PLTR

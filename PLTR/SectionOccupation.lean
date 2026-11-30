import PLTR.CloseGeometry

namespace PLTR

/-- A full run that meets a critical set spans whole components of that set if
the two immediate neighboring critical slots, whenever present, are occupied. -/
theorem FullRun.extract_section {I : Instance} {w : Occupancy I} {row : Processor I}
    {a z : Slot I} (run : FullRun w row a z) (C : Finset (Slot I))
    (meets : (C ∩ Finset.Icc a z).Nonempty)
    (neighborBusy : ∀ t ∈ C, (t.val + 1 = a.val ∨ z.val + 1 = t.val) → row ∈ w t) :
    ∃ first last : Slot I, IsSection C first last ∧
      first ∈ Finset.Icc a z ∧ last ∈ Finset.Icc a z ∧
      sectionSlots C first last = C ∩ Finset.Icc a z := by
  let A := C ∩ Finset.Icc a z
  let first := A.min' meets
  let last := A.max' meets
  have firstA : first ∈ A := A.min'_mem meets
  have lastA : last ∈ A := A.max'_mem meets
  obtain ⟨firstC, firstRun⟩ := Finset.mem_inter.mp firstA
  obtain ⟨lastC, lastRun⟩ := Finset.mem_inter.mp lastA
  have af : a ≤ first := (Finset.mem_Icc.mp firstRun).1
  have fz : first ≤ z := (Finset.mem_Icc.mp firstRun).2
  have al : a ≤ last := (Finset.mem_Icc.mp lastRun).1
  have lz : last ≤ z := (Finset.mem_Icc.mp lastRun).2
  refine ⟨first, last, ⟨A.le_max' first firstA, firstC, lastC, ?_, ?_⟩,
    firstRun, lastRun, ?_⟩
  · intro t ht predecessor
    have tf : t < first := show t.val < first.val by omega
    by_cases atMost : a ≤ t
    · have htA : t ∈ A := Finset.mem_inter.mpr ⟨ht, Finset.mem_Icc.mpr ⟨atMost, tf.le.trans fz⟩⟩
      exact (not_lt_of_ge (A.min'_le t htA)) tf
    · have tBefore : t.val < a.val := lt_of_not_ge atMost
      have aBefore : a.val ≤ first.val := af
      have adjacent : t.val + 1 = a.val := by omega
      exact run.left_idle t adjacent (neighborBusy t ht (Or.inl adjacent))
  · intro t ht successor
    have lt : last < t := show last.val < t.val by omega
    by_cases atMost : t ≤ z
    · have htA : t ∈ A := Finset.mem_inter.mpr ⟨ht, Finset.mem_Icc.mpr ⟨al.trans lt.le, atMost⟩⟩
      exact (not_lt_of_ge (A.le_max' t htA)) lt
    · have tAfter : z.val < t.val := lt_of_not_ge atMost
      have lastBefore : last.val ≤ z.val := lz
      have adjacent : z.val + 1 = t.val := by omega
      exact run.right_idle t adjacent (neighborBusy t ht (Or.inr adjacent))
  · ext t
    constructor
    · intro ht
      obtain ⟨htC, hft, htl⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_inter.mpr ⟨htC, Finset.mem_Icc.mpr ⟨af.trans hft, htl.trans lz⟩⟩
    · intro ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp ht).1, A.min'_le t ht, A.le_max' t ht⟩

/-- Enlarge the candidate region without losing an eligible row. -/
theorem criticalProcessor_mono_region {I : Instance} {w : Occupancy I}
    {V W : Finset (Slot I)} {remaining : ℕ} {coveredV coveredW : Processor I → Prop}
    (sub : V ⊆ W) (covered : ∀ row, coveredW row → coveredV row) :
    criticalProcessor w V remaining coveredV ≤ criticalProcessor w W remaining coveredW := by
  apply criticalProcessor_le
  intro row unfinished eligible run
  exact criticalProcessor_ge_of_parent_run sub run unfinished (fun hc => eligible (covered row hc))

/-- Every slot belongs to a valley region at its own level. -/
theorem exists_valleyRegion_at {I : Instance} (load : Slot I → ℕ) (t : Slot I) :
    ∃ l r : Slot I, t ∈ Finset.Icc l r ∧ IsValleyRegion load l r (load t) := by
  classical
  let L := Finset.univ.filter fun l : Slot I =>
    l ≤ t ∧ ∀ v ∈ Finset.Icc l t, load v ≤ load t
  let R := Finset.univ.filter fun r : Slot I =>
    t ≤ r ∧ ∀ v ∈ Finset.Icc t r, load v ≤ load t
  have selfBound (v : Slot I) (hv : v ∈ Finset.Icc t t) : load v ≤ load t := by
    obtain ⟨tv, vt⟩ := Finset.mem_Icc.mp hv
    rw [le_antisymm vt tv]
  have leftMem : t ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, selfBound⟩
  have rightMem : t ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, selfBound⟩
  let l := L.min' ⟨t, leftMem⟩
  let r := R.max' ⟨t, rightMem⟩
  have ⟨lt, leftBound⟩ := (Finset.mem_filter.mp (show l ∈ L from L.min'_mem _)).2
  have ⟨tr, rightBound⟩ := (Finset.mem_filter.mp (show r ∈ R from R.max'_mem _)).2
  have tmem : t ∈ Finset.Icc l r := Finset.mem_Icc.mpr ⟨lt, tr⟩
  refine ⟨l, r, tmem, ⟨lt.trans tr, ?_, ⟨t, tmem, rfl⟩, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨lv, vr⟩ := Finset.mem_Icc.mp hv
    rcases le_total v t with vt | tv
    · exact leftBound v (Finset.mem_Icc.mpr ⟨lv, vt⟩)
    · exact rightBound v (Finset.mem_Icc.mpr ⟨tv, vr⟩)
  · intro u prev
    by_contra! level
    have ul : u < l := show u.val < l.val by omega
    have uL : u ∈ L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ul.le.trans lt, ?_⟩
      intro v hv
      obtain ⟨uv, vt⟩ := Finset.mem_Icc.mp hv
      rcases uv.lt_or_eq with uv | rfl
      · have hval : u.val < v.val := uv
        exact leftBound v (Finset.mem_Icc.mpr ⟨show l.val ≤ v.val by omega, vt⟩)
      · exact level
    exact (not_lt_of_ge (L.min'_le u uL)) ul
  · intro u next
    by_contra! level
    have ru : r < u := show r.val < u.val by omega
    have uR : u ∈ R := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tr.trans ru.le, ?_⟩
      intro v hv
      obtain ⟨tv, vu⟩ := Finset.mem_Icc.mp hv
      rcases vu.lt_or_eq with vu | rfl
      · have hval : v.val < u.val := vu
        exact rightBound v (Finset.mem_Icc.mpr ⟨tv, show v.val ≤ r.val by omega⟩)
      · exact level
    exact (not_lt_of_ge (R.le_max' u uR)) ru

/-- An outside neighboring slot belongs to a higher valley containing the original valley. -/
theorem IsValleyRegion.exists_containing_at_neighbor {I : Instance} {load : Slot I → ℕ}
    {l r t u : Slot I} {c : ℕ} (region : IsValleyRegion load l r c)
    (inside : t ∈ Finset.Icc l r) (outside : u ∉ Finset.Icc l r)
    (adjacent : u.val + 1 = t.val ∨ t.val + 1 = u.val) :
    ∃ l' r' : Slot I, IsValleyRegion load l' r' (load u) ∧
      u ∈ Finset.Icc l' r' ∧ Finset.Icc l r ⊆ Finset.Icc l' r' := by
  have higher := region.outside_neighbor inside outside adjacent
  obtain ⟨l', r', uInside, outer⟩ := exists_valleyRegion_at load u
  have tInside : t ∈ Finset.Icc l' r' := by
    by_contra tOutside
    have hlt := outer.outside_neighbor uInside tOutside (adjacent.elim Or.inr Or.inl)
    exact (not_lt_of_ge ((region.below t inside).trans higher.le)) hlt
  exact ⟨l', r', outer, uInside,
    outer.contains_interval (fun v hv => (region.below v hv).trans higher.le)
      ⟨t, Finset.mem_inter.mpr ⟨inside, tInside⟩⟩⟩

/-- Lemma 17(3) follows from the occupancy invariant of the parent and its
containing regions. Eligibility of the row transfers to any containing valley. -/
theorem FullRun.extract_section_of_region_occupation {I : Instance}
    {C : ℕ → Finset (Slot I)} {w : Occupancy I}
    {remaining : ℕ} (covered : Finset (Slot I) → Processor I → Prop)
    (covered_downward : ∀ {V W : Finset (Slot I)}, V ⊆ W → ∀ row, covered W row → covered V row)
    {l r a z : Slot I} {c : ℕ} {row : Processor I}
    (parent : IsValleyRegion (criticalLevel C) l r c) (positive : 0 < c)
    (run : FullRun w row a z) (inside : Finset.Icc a z ⊆ Finset.Icc l r)
    (unfinished : row.val + 1 ≤ remaining) (uncovered : ¬ covered (Finset.Icc l r) row)
    (peak : ∃ t ∈ Finset.Icc a z, criticalLevel C t = c)
    (occupation : ∀ (l' r' : Slot I) (c' : ℕ), c ≤ c' →
      IsValleyRegion (criticalLevel C) l' r' c' →
      ∀ t ∈ Finset.Icc l' r', t ∈ C c' →
        ∀ p : Processor I, p.val < criticalProcessor w (Finset.Icc l' r') remaining
          (covered (Finset.Icc l' r')) → p ∈ w t) :
    ∃ first last : Slot I, IsSection (C c) first last ∧
      first ∈ Finset.Icc a z ∧ last ∈ Finset.Icc a z ∧
      sectionSlots (C c) first last = C c ∩ Finset.Icc a z := by
  obtain ⟨t, ht, hlevel⟩ := peak
  have tPositive : 0 < criticalLevel C t := hlevel ▸ positive
  obtain ⟨_, tCritical⟩ := criticalLevel_spec tPositive
  rw [hlevel] at tCritical
  refine run.extract_section (C c) ⟨t, Finset.mem_inter.mpr ⟨tCritical, ht⟩⟩ ?_
  intro u hu adjacent
  have eligible : row.val + 1 ≤ criticalProcessor w (Finset.Icc l r) remaining
      (covered (Finset.Icc l r)) := le_criticalProcessor unfinished uncovered ⟨a, z, run, inside⟩
  by_cases uInside : u ∈ Finset.Icc l r
  · exact occupation l r c le_rfl parent u uInside hu row eligible
  · have neighbor : ∃ v ∈ Finset.Icc l r, u.val + 1 = v.val ∨ v.val + 1 = u.val := by
      rcases adjacent with prev | next
      · exact ⟨a, inside (Finset.mem_Icc.mpr ⟨le_rfl, run.ordered⟩), Or.inl prev⟩
      · exact ⟨z, inside (Finset.mem_Icc.mpr ⟨run.ordered, le_rfl⟩), Or.inr next⟩
    obtain ⟨v, hv, adjacent⟩ := neighbor
    have higher := parent.outside_neighbor hv uInside adjacent
    obtain ⟨l', r', outer, toOuter, containing⟩ :=
      parent.exists_containing_at_neighbor hv uInside adjacent
    have uPositive : 0 < criticalLevel C u := positive.trans higher
    have uCritical := (criticalLevel_spec uPositive).2
    have rank := criticalProcessor_mono_region (w := w) (remaining := remaining)
      containing (covered_downward containing)
    exact occupation l' r' _ higher.le outer u toOuter uCritical row (eligible.trans rank)

end PLTR

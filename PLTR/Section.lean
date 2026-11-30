import PLTR.Volume

namespace PLTR

/-- A section spans whole consecutive components of a slot set. -/
structure IsSection {I : Instance} (C : Finset (Slot I)) (a z : Slot I) : Prop where
  ordered : a ≤ z
  first_mem : a ∈ C
  last_mem : z ∈ C
  before : ∀ u ∈ C, u.val + 1 ≠ a.val
  after : ∀ u ∈ C, z.val + 1 ≠ u.val

def sectionSlots {I : Instance} (C : Finset (Slot I)) (a z : Slot I) : Finset (Slot I) :=
  C.filter fun t => a ≤ t ∧ t ≤ z

/-- The gap immediately before the section, when a prior slot of `C` exists. -/
def leftValley {I : Instance} (C : Finset (Slot I)) (a : Slot I) : Finset (Slot I) := by
  classical
  exact Finset.univ.filter fun t =>
    t < a ∧ (∃ v ∈ C, v < t) ∧ ∀ v ∈ C, t ≤ v → a ≤ v

/-- The gap immediately after the section, when a later slot of `C` exists. -/
def rightValley {I : Instance} (C : Finset (Slot I)) (z : Slot I) : Finset (Slot I) := by
  classical
  exact Finset.univ.filter fun t =>
    z < t ∧ (∃ v ∈ C, t < v) ∧ ∀ v ∈ C, v ≤ t → v ≤ z

@[simp] theorem mem_leftValley {I : Instance} {C : Finset (Slot I)} {a t : Slot I} :
    t ∈ leftValley C a ↔ t < a ∧ (∃ v ∈ C, v < t) ∧ ∀ v ∈ C, t ≤ v → a ≤ v := by
  simp [leftValley]

@[simp] theorem mem_rightValley {I : Instance} {C : Finset (Slot I)} {z t : Slot I} :
    t ∈ rightValley C z ↔ z < t ∧ (∃ v ∈ C, t < v) ∧ ∀ v ∈ C, v ≤ t → v ≤ z := by
  simp [rightValley]

/-- An eligibility window meeting the section and another component of `C`
contains at least one entire adjacent valley. -/
theorem IsSection.eligible_crosses_valley {I : Instance} {C : Finset (Slot I)}
    {a z : Slot I} (h : IsSection C a z) (j : Job I)
    (inside : (window I j ∩ sectionSlots C a z).Nonempty)
    (outside : (window I j ∩ (C \ sectionSlots C a z)).Nonempty) :
    ((leftValley C a).Nonempty ∧ leftValley C a ⊆ window I j \ C) ∨
      ((rightValley C z).Nonempty ∧ rightValley C z ⊆ window I j \ C) := by
  obtain ⟨y, hy⟩ := inside
  obtain ⟨x, hx⟩ := outside
  obtain ⟨hyWindow, hySection⟩ := Finset.mem_inter.mp hy
  obtain ⟨_, hay, hyz⟩ := Finset.mem_filter.mp hySection
  obtain ⟨hxWindow, hxOutside⟩ := Finset.mem_inter.mp hx
  obtain ⟨hxC, hxNotSection⟩ := Finset.mem_sdiff.mp hxOutside
  have hyEligible := mem_window.mp hyWindow
  have hxEligible := mem_window.mp hxWindow
  by_cases hxa : x < a
  · left
    have hlt : x.val < a.val := hxa
    let p : Slot I := ⟨a.val - 1, by have := a.isLt; omega⟩
    have hpval : p.val + 1 = a.val := by dsimp [p]; omega
    have hpPrior : p < a := show p.val < a.val by omega
    have hpNotC : p ∉ C := fun hp => h.before p hp hpval
    have hxp : x < p := by
      apply lt_of_le_of_ne
      · exact show x.val ≤ p.val by omega
      · intro eq
        exact hpNotC (eq ▸ hxC)
    constructor
    · refine ⟨p, mem_leftValley.mpr ⟨hpPrior, ⟨x, hxC, hxp⟩, ?_⟩⟩
      intro v hv hpv
      by_contra! hva
      have hvVal : v.val = p.val := by
        have hpv' : p.val ≤ v.val := hpv
        have hva' : v.val < a.val := hva
        omega
      exact hpNotC (Fin.ext hvVal ▸ hv)
    · intro t ht
      obtain ⟨hta, _, noC⟩ := mem_leftValley.mp ht
      have hxt : x ≤ t := by
        by_contra! htx
        exact (not_le_of_gt hxa) (noC x hxC htx.le)
      exact Finset.mem_sdiff.mpr ⟨mem_window.mpr
        ⟨hxEligible.1.trans hxt, (hta.le.trans hay).trans hyEligible.2⟩,
        fun htC => (not_le_of_gt hta) (noC t htC le_rfl)⟩
  · right
    have hzx : z < x := by
      by_contra! hxz
      exact hxNotSection (Finset.mem_filter.mpr ⟨hxC, not_lt.mp hxa, hxz⟩)
    have hlt : z.val < x.val := hzx
    let p : Slot I := ⟨z.val + 1, by have := x.isLt; omega⟩
    have hzPrior : z < p := show z.val < z.val + 1 by omega
    have hpNotC : p ∉ C := fun hp => h.after p hp rfl
    have hpx : p < x := by
      apply lt_of_le_of_ne
      · exact show z.val + 1 ≤ x.val by omega
      · intro eq
        exact hpNotC (eq.symm ▸ hxC)
    constructor
    · refine ⟨p, mem_rightValley.mpr ⟨hzPrior, ⟨x, hxC, hpx⟩, ?_⟩⟩
      intro v hv hvp
      by_contra! hzv
      have hvVal : v.val = p.val := by
        have hvp' : v.val ≤ z.val + 1 := hvp
        have hzv' : z.val < v.val := hzv
        change v.val = z.val + 1
        omega
      exact hpNotC (Fin.ext hvVal ▸ hv)
    · intro t ht
      obtain ⟨hzt, _, noC⟩ := mem_rightValley.mp ht
      have htx : t ≤ x := by
        by_contra! hxt
        exact (not_le_of_gt hzx) (noC x hxC hxt.le)
      exact Finset.mem_sdiff.mpr ⟨mem_window.mpr
        ⟨hyEligible.1.trans (hyz.trans hzt.le), htx.trans hxEligible.2⟩,
        fun htC => (not_le_of_gt hzt) (noC t htC le_rfl)⟩

end PLTR

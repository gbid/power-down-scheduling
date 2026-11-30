import PLTR.CriticalUnion
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

namespace PLTR

/-- Processor `k` starts a busy interval at `t` in the vertically ordered load profile. -/
def Engaged {I : Instance} (load : Slot I → ℕ) (k : ℕ) (t : Slot I) : Prop :=
  k ≤ load t ∧ ∀ u : Slot I, u.val + 1 = t.val → load u < k

/-- A processor level is used when it starts a busy interval. -/
def CriticalUsed {I : Instance} (load : Slot I → ℕ) (k : ℕ) : Prop :=
  ∃ t, Engaged load k t

theorem criticalUsed_iff_exists_load {I : Instance} (load : Slot I → ℕ) (k : ℕ) :
    CriticalUsed load k ↔ ∃ t, k ≤ load t := by
  classical
  constructor
  · rintro ⟨t, engaged⟩
    exact ⟨t, engaged.1⟩
  · rintro ⟨t, occupied⟩
    have existsIndex : ∃ n : ℕ, ∃ u : Slot I, u.val = n ∧ k ≤ load u :=
      ⟨t.val, t, rfl, occupied⟩
    obtain ⟨first, index, firstUsed⟩ := Nat.find_spec existsIndex
    refine ⟨first, firstUsed, ?_⟩
    intro u prev
    by_contra! uUsed
    have tooEarly : u.val < Nat.find existsIndex := by omega
    exact (Nat.find_min existsIndex tooEarly) ⟨u, rfl, uUsed⟩

/-- Average forced volume per slot, with density zero for the empty set. -/
def density (I : Instance) (Q : Finset (Slot I)) : ℚ :=
  ((∑ j, forced I j Q : ℕ) : ℚ) / (Q.card : ℚ)

/-- Requirements on a critical set before maximizing density. -/
def CriticalCandidate (I : Instance) (s : Schedule I) (C : ℕ → Finset (Slot I))
    (k : ℕ) (Q : Finset (Slot I)) : Prop :=
  (∀ l, k < l → l ≤ I.processors → C l ⊆ Q) ∧
    (∀ t, Engaged (busy I s) k t → t ∈ Q) ∧
    VolumeTight I s Q ∧ (∀ t ∈ Q, k - 1 ≤ busy I s t)

/-- Used levels have density-maximal critical sets. Unused levels are empty. -/
def IsCritical (I : Instance) (s : Schedule I) (C : ℕ → Finset (Slot I)) (k : ℕ) : Prop :=
  CriticalCandidate I s C k (C k) ∧
    (CriticalUsed (busy I s) k → ∀ Q, CriticalCandidate I s C k Q →
      density I Q ≤ density I (C k)) ∧
    (¬ CriticalUsed (busy I s) k → C k = ∅)

private theorem criticalCandidate_congr {I : Instance} {s : Schedule I}
    {C D : ℕ → Finset (Slot I)} {k : ℕ} {Q : Finset (Slot I)}
    (same : ∀ l, k < l → C l = D l) :
    CriticalCandidate I s C k Q ↔ CriticalCandidate I s D k Q := by
  unfold CriticalCandidate
  constructor <;> intro h
  · exact ⟨fun l hl hm => by rw [← same l hl]; exact h.1 l hl hm, h.2⟩
  · exact ⟨fun l hl hm => by rw [same l hl]; exact h.1 l hl hm, h.2⟩

private theorem candidate_of_higher {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) (C : ℕ → Finset (Slot I)) (k : ℕ)
    (higher : ∀ l, k < l → l ≤ I.processors → IsCritical I s C l)
    (hTight : ∀ t, Engaged (busy I s) k t → ∃ Q : Finset (Slot I),
      t ∈ Q ∧ VolumeTight I s Q ∧ ∀ u ∈ Q, k - 1 ≤ busy I s u) :
    ∃ Q, CriticalCandidate I s C k Q ∧ (CriticalUsed (busy I s) k ∨ Q = ∅) := by
  classical
  have emptyTight : VolumeTight I s ∅ := by
    simpa using h.volumeTight_biUnion (∅ : Finset (Slot I))
      (fun _ => ∅) (by simp)
  by_cases used : CriticalUsed (busy I s) k
  swap
  · refine ⟨∅, ⟨?_, ?_, emptyTight, by simp⟩, Or.inr rfl⟩
    · intro l hl hm
      have higherUnused : ¬ CriticalUsed (busy I s) l := by
        intro higherUsed
        obtain ⟨t, ht⟩ := (criticalUsed_iff_exists_load _ _).mp higherUsed
        exact used ((criticalUsed_iff_exists_load _ _).mpr ⟨t, hl.le.trans ht⟩)
      rw [(higher l hl hm).2.2 higherUnused]
    · intro t engaged
      exact (used ⟨t, engaged⟩).elim
  have witnesses : ∀ t : Slot I, ∃ Q : Finset (Slot I),
      (Engaged (busy I s) k t → t ∈ Q) ∧
      VolumeTight I s Q ∧ ∀ u ∈ Q, k - 1 ≤ busy I s u := by
    intro t
    by_cases engaged : Engaged (busy I s) k t
    · obtain ⟨Q, member, tight, floor⟩ := hTight t engaged
      exact ⟨Q, fun _ => member, tight, floor⟩
    · exact ⟨∅, fun hEngaged => (engaged hEngaged).elim, emptyTight, by simp⟩
  choose W member tight floor using witnesses
  let H := (Finset.Ioc k I.processors).biUnion C
  let E := (Finset.univ : Finset (Slot I)).biUnion W
  have tightH : VolumeTight I s H := by
    apply h.volumeTight_biUnion
    intro l hl
    have range := Finset.mem_Ioc.mp hl
    exact (higher l range.1 range.2).1.2.2.1
  have tightE : VolumeTight I s E :=
    h.volumeTight_biUnion _ _ fun t _ => tight t
  refine ⟨H ∪ E, ⟨?_, ?_, h.volumeTight_union tightH tightE, ?_⟩, Or.inl used⟩
  · intro l hl hm t ht
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_Ioc.mpr ⟨hl, hm⟩, ht⟩)
  · intro t engaged
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, member t engaged⟩)
  · intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨l, hl, hu⟩ := Finset.mem_biUnion.mp hu
      have range := Finset.mem_Ioc.mp hl
      exact (Nat.sub_le_sub_right range.1.le 1).trans ((higher l range.1 range.2).1.2.2.2 u hu)
    · obtain ⟨t, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact floor t u hu

/-- Lemma 11. Select a nested family of density-maximal critical sets from
engagement witnesses, in descending processor order. -/
theorem Feasible.exists_critical_family {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s)
    (hTight : ∀ k, 0 < k → k ≤ I.processors → ∀ t, Engaged (busy I s) k t →
      ∃ Q : Finset (Slot I), t ∈ Q ∧ VolumeTight I s Q ∧
        ∀ u ∈ Q, k - 1 ≤ busy I s u) :
    ∃ C : ℕ → Finset (Slot I), ∀ k, 0 < k → k ≤ I.processors → IsCritical I s C k := by
  classical
  let P (n : ℕ) := ∃ C : ℕ → Finset (Slot I),
    ∀ k, n < k → k ≤ I.processors → IsCritical I s C k
  have allLevels : P 0 := by
    apply Nat.decreasingInduction (motive := fun n _ => P n) _ _ (Nat.zero_le I.processors)
    · intro n ltTop ih
      obtain ⟨C, higher⟩ := ih
      let k := n + 1
      have positive : 0 < k := Nat.succ_pos n
      have atMost : k ≤ I.processors := ltTop
      let eligible (Q : Finset (Slot I)) :=
        CriticalCandidate I s C k Q ∧ (CriticalUsed (busy I s) k ∨ Q = ∅)
      let candidates := (Finset.univ : Finset (Slot I)).powerset.filter eligible
      have candidateMem (Q : Finset (Slot I)) : Q ∈ candidates ↔ eligible Q := by
        simp [candidates]
      obtain ⟨Q, qualifies⟩ := candidate_of_higher h C k higher (hTight k positive atMost)
      obtain ⟨A, inCandidates, maxDensity⟩ :=
        Finset.exists_max_image candidates (density I) ⟨Q, (candidateMem Q).mpr qualifies⟩
      let D (l : ℕ) := if l = k then A else C l
      have unchanged (l : ℕ) (hl : k < l) : C l = D l := by
        simp [D, ne_of_gt hl]
      have updated : D k = A := by simp [D]
      refine ⟨D, ?_⟩
      intro l hl hm
      by_cases same : l = k
      · subst l
        unfold IsCritical
        rw [updated]
        obtain ⟨qualifies, allowed⟩ := (candidateMem A).mp inCandidates
        refine ⟨(criticalCandidate_congr unchanged).mp qualifies, ?_, ?_⟩
        · intro used B hB
          exact maxDensity B ((candidateMem B).mpr
            ⟨(criticalCandidate_congr unchanged).mpr hB, Or.inl used⟩)
        · intro unused
          exact allowed.resolve_left unused
      · have strictlyHigher : k < l := by dsimp [k] at *; omega
        have congrCandidate (B : Finset (Slot I)) :
            CriticalCandidate I s C l B ↔ CriticalCandidate I s D l B :=
          criticalCandidate_congr fun j hj => unchanged j (strictlyHigher.trans hj)
        have prior := higher l strictlyHigher hm
        unfold IsCritical
        rw [← unchanged l strictlyHigher]
        exact ⟨(congrCandidate _).mp prior.1,
          fun used B hB => prior.2.1 used B ((congrCandidate B).mpr hB), prior.2.2⟩
    · exact ⟨fun _ => ∅, fun k hk hm => (not_lt_of_ge hm hk).elim⟩
  exact allLevels

end PLTR

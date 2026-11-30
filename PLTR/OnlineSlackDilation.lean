import PLTR.SectionOccupation

open scoped BigOperators

namespace PLTR.OnlineSlack

abbrev SlotInterval (I : Instance) := Slot I × Slot I

def span {I : Instance} (p : SlotInterval I) : Finset (Slot I) :=
  Finset.Icc p.1 p.2

/-- The nonempty intervals in which at least half the slots are marked. -/
def denseIntervals {I : Instance} (Q : Finset (Slot I)) : Finset (SlotInterval I) :=
  Finset.univ.filter fun p =>
    p.1 ≤ p.2 ∧ (span p).card ≤ 2 * (Q ∩ span p).card

/-- Discrete uncentered half-density enlargement. -/
def dilate {I : Instance} (Q : Finset (Slot I)) : Finset (Slot I) :=
  (denseIntervals Q).biUnion span

private def expanded {I : Instance} (p : SlotInterval I) : Finset (Slot I) :=
  Finset.univ.filter fun t =>
    p.1.val ≤ t.val + (span p).card ∧ t.val ≤ p.2.val + (span p).card

private theorem expanded_card {I : Instance} (p : SlotInterval I) (hp : p.1 ≤ p.2) :
    (expanded p).card ≤ 3 * (span p).card := by
  have hL : (span p).card = p.2.val + 1 - p.1.val := Fin.card_Icc _ _
  have hp' : p.1.val ≤ p.2.val := hp
  have hinj : (expanded p).card ≤
      (Finset.Icc (p.1.val - (span p).card) (p.2.val + (span p).card)).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro t ht
      have hb := (Finset.mem_filter.mp ht).2
      exact Finset.mem_Icc.mpr ⟨by omega, hb.2⟩
    · intro s _ t _ h
      exact Fin.ext h
  rw [Nat.card_Icc] at hinj
  omega

private theorem span_subset_expanded_of_overlap {I : Instance} {p q : SlotInterval I}
    (order : (span q).card ≤ (span p).card)
    (overlap : ¬ Disjoint (span p) (span q)) :
    span q ⊆ expanded p := by
  obtain ⟨u, hu⟩ := Finset.not_disjoint_iff_nonempty_inter.mp overlap
  obtain ⟨hpu, hup⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).1
  obtain ⟨hqu, huq⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).2
  have hpu' : p.1.val ≤ u.val := hpu
  have hup' : u.val ≤ p.2.val := hup
  have hqu' : q.1.val ≤ u.val := hqu
  have huq' : u.val ≤ q.2.val := huq
  have hL : (span q).card = q.2.val + 1 - q.1.val := Fin.card_Icc _ _
  intro t ht
  obtain ⟨hqt, htq⟩ := Finset.mem_Icc.mp ht
  have hqt' : q.1.val ≤ t.val := hqt
  have htq' : t.val ≤ q.2.val := htq
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩

private theorem family_union_card_le {I : Instance} (Q : Finset (Slot I))
    (F : Finset (SlotInterval I)) (hdense : F ⊆ denseIntervals Q) :
    (F.biUnion span).card ≤ 6 * (Q ∩ F.biUnion span).card := by
  classical
  induction F using Finset.strongInductionOn
  rename_i F ih
  by_cases hF : F.Nonempty
  · obtain ⟨p, hp, hmax⟩ := F.exists_max_image (fun p => (span p).card) hF
    let rest := F.filter fun q => Disjoint (span p) (span q)
    have hpDense := (Finset.mem_filter.mp (hdense hp)).2
    have pNonempty : (span p).Nonempty :=
      ⟨p.1, Finset.mem_Icc.mpr ⟨le_rfl, hpDense.1⟩⟩
    have hpNot : p ∉ rest := by
      intro h
      obtain ⟨t, ht⟩ := pNonempty
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 ht ht
    have smaller : rest ⊂ F :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => hpNot (he ▸ hp)⟩
    have hrest := ih rest smaller (smaller.subset.trans hdense)
    have hcover : F.biUnion span ⊆ expanded p ∪ rest.biUnion span := by
      intro t ht
      obtain ⟨q, hq, htq⟩ := Finset.mem_biUnion.mp ht
      by_cases hd : Disjoint (span p) (span q)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hd⟩, htq⟩)
      · exact Finset.mem_union_left _
          (span_subset_expanded_of_overlap (hmax q hq) hd htq)
    have hdisj : Disjoint (Q ∩ span p) (Q ∩ rest.biUnion span) := by
      apply Finset.disjoint_left.mpr
      intro t h₁ h₂
      obtain ⟨q, hq, hqt⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h₂).2
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hq).2 (Finset.mem_inter.mp h₁).2 hqt
    have hmarked : (Q ∩ span p).card + (Q ∩ rest.biUnion span).card ≤
        (Q ∩ F.biUnion span).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      apply Finset.card_le_card
      intro t ht
      rcases Finset.mem_union.mp ht with ht | ht
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ht).1,
          Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_inter.mp ht).2⟩⟩
      · obtain ⟨q, hq, hqt⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp ht).2
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ht).1,
          Finset.mem_biUnion.mpr ⟨q, smaller.subset hq, hqt⟩⟩
    have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have he := expanded_card p hpDense.1
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF]

/-- The enlargement costs at most six times the original cardinality. -/
theorem dilate_card_le {I : Instance} (Q : Finset (Slot I)) :
    (dilate Q).card ≤ 6 * Q.card := by
  exact (family_union_card_le Q (denseIntervals Q) (fun _ h => h)).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_left))


private def localDilation {I : Instance} (Q : Finset (Slot I)) (w : SlotInterval I) :
    Finset (Slot I) :=
  ((denseIntervals Q).filter fun p => span p ⊆ span w).biUnion span

private def componentLoad {I : Instance} (U : Finset (Slot I)) (t : Slot I) : ℕ :=
  if t ∈ U then 0 else 1

private noncomputable def components {I : Instance} (U : Finset (Slot I)) :
    Finset (Finset (Slot I)) := by
  classical
  exact (Finset.univ.filter fun p : SlotInterval I =>
    IsValleyRegion (componentLoad U) p.1 p.2 0).image span

private theorem mem_components {I : Instance} {U J : Finset (Slot I)} :
    J ∈ components U ↔ ∃ p : SlotInterval I, IsValleyRegion (componentLoad U) p.1 p.2 0 ∧
      span p = J := by
  classical
  simp [components]

private theorem components_union {I : Instance} (U : Finset (Slot I)) :
    (components U).biUnion id = U := by
  ext t
  constructor
  · intro hm
    obtain ⟨J, hJ, ht⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨p, hp, rfl⟩ := mem_components.mp hJ
    have h := hp.below t ht
    by_contra htU
    simp [componentLoad, htU] at h
  · intro ht
    obtain ⟨l, r, hm, hregion⟩ := exists_valleyRegion_at (componentLoad U) t
    have hz : componentLoad U t = 0 := by simp [componentLoad, ht]
    rw [hz] at hregion
    exact Finset.mem_biUnion.mpr ⟨span (l, r), mem_components.mpr ⟨(l, r), hregion, rfl⟩, hm⟩

private theorem components_disjoint {I : Instance} (U : Finset (Slot I)) :
    (components U : Set (Finset (Slot I))).PairwiseDisjoint id := by
  intro J hj L hl hn
  obtain ⟨p, hp, rfl⟩ := mem_components.mp (Finset.mem_coe.mp hj)
  obtain ⟨q, hq, rfl⟩ := mem_components.mp (Finset.mem_coe.mp hl)
  by_contra hd
  have hcap := Finset.not_disjoint_iff_nonempty_inter.mp hd
  change (span p ∩ span q).Nonempty at hcap
  have h₁ := hq.contains_interval hp.below hcap
  have h₂ := hp.contains_interval hq.below (by simpa only [span, Finset.inter_comm] using hcap)
  exact hn (Finset.Subset.antisymm h₁ h₂)

private theorem extend_span {I : Instance} (p w : SlotInterval I) (hp : p.1 ≤ p.2)
    (hsub : span p ⊂ span w) :
    ∃ (u : Slot I) (q : SlotInterval I), u ∈ span w ∧ u ∉ span p ∧
      (u.val + 1 = p.1.val ∨ p.2.val + 1 = u.val) ∧ q.1 ≤ q.2 ∧
      span q = insert u (span p) := by
  obtain ⟨hleft, _⟩ := Finset.mem_Icc.mp (hsub.subset
    (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩ : p.1 ∈ span p))
  obtain ⟨_, hright⟩ := Finset.mem_Icc.mp (hsub.subset
    (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩ : p.2 ∈ span p))
  rcases hleft.lt_or_eq with hlt | he
  · let u : Slot I := ⟨p.1.val - 1, (Nat.sub_le _ _).trans_lt p.1.isLt⟩
    have hlt' : w.1.val < p.1.val := hlt
    have huLeft : w.1 ≤ u := show w.1.val ≤ p.1.val - 1 by omega
    have huLt : u < p.1 := show p.1.val - 1 < p.1.val by omega
    have hadj : u.val + 1 = p.1.val := by dsimp [u]; omega
    refine ⟨u, (u, p.2), Finset.mem_Icc.mpr ⟨huLeft, huLt.le.trans (hp.trans hright)⟩,
      fun hu => (not_le_of_gt huLt) (Finset.mem_Icc.mp hu).1,
      Or.inl hadj, huLt.le.trans hp, ?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨hut, htz⟩ := Finset.mem_Icc.mp ht
      by_cases htu : t = u
      · exact Finset.mem_insert.mpr (Or.inl htu)
      · have hut' : u.val < t.val := lt_of_le_of_ne hut (fun he => htu (Fin.ext he.symm))
        exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨show p.1.val ≤ t.val by omega, htz⟩)
    · intro ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Finset.mem_Icc.mpr ⟨le_rfl, huLt.le.trans hp⟩
      · exact Finset.mem_Icc.mpr ⟨huLt.le.trans (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩
  · have hlt : p.2 < w.2 := lt_of_le_of_ne hright (by
      intro he'
      apply hsub.ne
      exact congrArg span (Prod.ext he.symm he'))
    let u : Slot I := ⟨p.2.val + 1, (Nat.succ_le_of_lt hlt).trans_lt w.2.isLt⟩
    have huHigh : u ≤ w.2 := Nat.succ_le_of_lt hlt
    have huGt : p.2 < u := Nat.lt_succ_self _
    refine ⟨u, (p.1, u), Finset.mem_Icc.mpr ⟨hleft.trans (hp.trans huGt.le), huHigh⟩,
      fun hu => (not_le_of_gt huGt) (Finset.mem_Icc.mp hu).2, Or.inr rfl, hp.trans huGt.le, ?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨hpt, htu⟩ := Finset.mem_Icc.mp ht
      by_cases htu' : t = u
      · exact Finset.mem_insert.mpr (Or.inl htu')
      · have hval : t.val < u.val := lt_of_le_of_ne htu (fun he => htu' (Fin.ext he))
        change t.val < p.2.val + 1 at hval
        exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hpt, show t.val ≤ p.2.val by omega⟩)
    · intro ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Finset.mem_Icc.mpr ⟨hp.trans huGt.le, le_rfl⟩
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans huGt.le⟩

private theorem localDilation_contains_marks {I : Instance} (Q : Finset (Slot I))
    (w : SlotInterval I) : Q ∩ span w ⊆ localDilation Q w := by
  intro t ht
  obtain ⟨htQ, htw⟩ := Finset.mem_inter.mp ht
  have hspan : span (t, t) = {t} := Finset.Icc_self t
  have hm : (t, t) ∈ denseIntervals Q := by
    apply Finset.mem_filter.mpr
    simp [hspan, htQ]
  exact Finset.mem_biUnion.mpr ⟨(t, t),
    Finset.mem_filter.mpr ⟨hm, by rw [hspan]; exact Finset.singleton_subset_iff.mpr htw⟩,
    by simp [hspan]⟩

private theorem localDilation_subset_window {I : Instance} (Q : Finset (Slot I))
    (w : SlotInterval I) : localDilation Q w ⊆ span w := by
  intro t ht
  obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp ht
  exact (Finset.mem_filter.mp hp).2 hp'

private theorem localDilation_subset_dilate {I : Instance} (Q : Finset (Slot I))
    (w : SlotInterval I) : localDilation Q w ⊆ dilate Q := by
  intro t ht
  obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp ht
  exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_filter.mp hp).1, hp'⟩

private theorem component_card_of_localDilation {I : Instance} (Q : Finset (Slot I))
    (w : SlotInterval I) (hneq : localDilation Q w ≠ span w)
    {J : Finset (Slot I)} (hJ : J ∈ components (localDilation Q w)) :
    2 * (Q ∩ J).card ≤ J.card := by
  let U := localDilation Q w
  obtain ⟨p, hp, rfl⟩ := mem_components.mp hJ
  have hsub : span p ⊆ U := by
    intro t ht
    have hlo : componentLoad U t ≤ 0 := hp.below t ht
    by_contra h
    simp [componentLoad, h] at hlo
  have hw := localDilation_subset_window Q w
  have hstrict : span p ⊂ span w := Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub.trans hw, fun he => hneq (Finset.Subset.antisymm hw (he ▸ hsub))⟩
  obtain ⟨u, q, huw, hun, hadj, hq, he⟩ := extend_span p w hp.ordered hstrict
  have huOutside : u ∉ U := by
    have h : 0 < componentLoad U u := hadj.elim (hp.before u) (hp.after u)
    intro hu
    simp [componentLoad, hu] at h
  by_contra! ht
  have hc : (span q).card = (span p).card + 1 := by
    rw [he, Finset.card_insert_of_notMem hun]
  have hmark : (Q ∩ span p).card ≤ (Q ∩ span q).card := by
    apply Finset.card_le_card
    intro t tmem
    rw [he]
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp tmem).1,
      Finset.mem_insert_of_mem (Finset.mem_inter.mp tmem).2⟩
  have hqDense : q ∈ denseIntervals Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, by omega⟩
  have hqw : span q ⊆ span w := by
    rw [he]
    intro t ht'
    exact (Finset.mem_insert.mp ht').elim (fun eq => eq.symm ▸ huw) (fun h => hstrict.subset h)
  exact huOutside (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqDense, hqw⟩,
    he.symm ▸ Finset.mem_insert_self _ _⟩)

/-- In every interval, the enlargement doubles its marked mass unless
it already covers the interval. -/
theorem dilate_inter_span_card_ge {I : Instance} (Q : Finset (Slot I)) (w : SlotInterval I) :
    min (2 * (Q ∩ span w).card) (span w).card ≤ (dilate Q ∩ span w).card := by
  classical
  let U := localDilation Q w
  have hUw := localDilation_subset_window Q w
  have hd : U ⊆ dilate Q ∩ span w := fun t ht =>
    Finset.mem_inter.mpr ⟨localDilation_subset_dilate Q w ht, hUw ht⟩
  apply le_trans _ (Finset.card_le_card hd)
  by_cases he : U = span w
  · rw [he]
    exact min_le_right _ _
  · apply (min_le_left ..).trans
    let F := components U
    have hunion : F.biUnion id = U := components_union U
    have hdisj := components_disjoint U
    have hmarkedDisj : (F : Set (Finset (Slot I))).PairwiseDisjoint (fun J => Q ∩ J) := by
      intro J hJ L hL hn
      exact (hdisj hJ hL hn).mono Finset.inter_subset_right Finset.inter_subset_right
    have hmarked : F.biUnion (fun J => Q ∩ J) = Q ∩ span w := by
      ext t
      constructor
      · intro ht
        obtain ⟨J, hJ, ht⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨htQ, htJ⟩ := Finset.mem_inter.mp ht
        have hu : t ∈ U := hunion ▸ Finset.mem_biUnion.mpr ⟨J, hJ, htJ⟩
        exact Finset.mem_inter.mpr ⟨htQ, hUw hu⟩
      · intro ht
        have hu : t ∈ U := localDilation_contains_marks Q w ht
        obtain ⟨J, hJ, htJ⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ hu)
        exact Finset.mem_biUnion.mpr ⟨J, hJ, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ht).1, htJ⟩⟩
    rw [← hmarked, ← hunion, Finset.card_biUnion hmarkedDisj, Finset.card_biUnion hdisj, Finset.mul_sum]
    exact Finset.sum_le_sum fun J hJ => component_card_of_localDilation Q w he hJ

end PLTR.OnlineSlack

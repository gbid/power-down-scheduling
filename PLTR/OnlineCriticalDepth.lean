import PLTR.OnlinePeeling

namespace PLTR.OnlineSlack

private theorem incidence (I : Instance) (X : Finset (Job I)) (Q : Finset (Slot I)) :
    ∑ j ∈ X, (window I j ∩ Q).card = ∑ t ∈ Q, (covering I X t).card := by
  unfold covering
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.card_filter]
  congr 1
  ext t
  simp [and_comm]

/-- If k selected windows cover every queried slot, then k times the query
length is paid for by offline work in that query and the selected slack. -/
theorem depth_work_slack {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) (X : Finset (Job I)) (Q : Finset (Slot I)) (k : ℕ)
    (deep : ∀ t ∈ Q, k ≤ (covering I X t).card) :
    k*Q.card ≤ I.processors*Q.card + ∑ j ∈ X, laxity I j := by
  have cap : (∑ j ∈ X, forced I j Q) ≤ I.processors * Q.card := calc
    _ ≤ ∑ j, forced I j Q := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := (hs.cut_conditions Q).1
    _ ≤ ∑ _t ∈ Q, I.processors := Finset.sum_le_sum fun t _ => b.withinProcessors t
    _ = _ := by simp [Nat.mul_comm]
  have single (j : Job I) : (window I j ∩ Q).card ≤ forced I j Q + laxity I j := by
    have e := Finset.card_sdiff_add_card_inter (window I j) Q
    have v := feasible_volume_le_window hs j
    unfold forced laxity
    omega
  calc
    k*Q.card = ∑ _t ∈ Q, k := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ Q, (covering I X t).card := Finset.sum_le_sum deep
    _ = _ := (incidence I X Q).symm
    _ ≤ ∑ j ∈ X, (forced I j Q + laxity I j) := Finset.sum_le_sum fun j _ => single j
    _ ≤ _ := by rw [Finset.sum_add_distrib]; omega

private theorem sum_incidence_le {I : Instance} {X : Finset (Job I)} (Q : Finset (Slot I))
    {k : ℕ} (thin : ∀ t, (covering I X t).card ≤ k) :
    (∑ j ∈ X, (window I j ∩ Q).card) ≤ k * Q.card := by
  rw [incidence]
  exact (Finset.sum_le_sum (fun t (_ : t ∈ Q) => thin t)).trans_eq (by simp [Nat.mul_comm])

theorem sum_lengths_le {I : Instance} {X G : Finset (Job I)} (sub : X ⊆ G)
    {k : ℕ} (thin : ∀ t, (covering I X t).card ≤ k) :
    (∑ j ∈ X, (window I j).card) ≤ k * (support I G).card := by
  apply (le_of_eq _).trans (sum_incidence_le (support I G) thin)
  apply Finset.sum_congr rfl
  intro j hj
  have st : window I j ⊆ support I G := Finset.subset_biUnion_of_mem (window I) (sub hj)
  rw [Finset.inter_eq_left.mpr st]

private theorem remaining_depth {I : Instance} {G X : Finset (Job I)} (sub : X ⊆ G)
    (t : Slot I) :
    (covering I G t).card = (covering I (G \ X) t).card + (covering I X t).card := by
  rw [covering_sdiff]
  exact (Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset_filter (fun _ => t ∈ window I _) sub)).symm

/-- Removing 2m thin covers shrinks the union of surviving windows by a
factor at least L/4 whenever each job has relative slack at most 1/L. -/
theorem shrink_once {I : Instance} {b : Bounds I} {s : Schedule I} (hs : Feasible I b s)
    (G : Finset (Job I)) (L : ℕ)
    (tight : ∀ j ∈ G, L*laxity I j ≤ (window I j).card) :
    ∃ R ⊆ G, (∀ t, (covering I G t).card ≤ (covering I R t).card + 4*I.processors) ∧
      L*(support I R).card ≤ 4*(support I G).card := by
  let m := I.processors
  obtain ⟨X,sub,thin,deep⟩ := exists_peel I G (2*m)
  let R := G \ X
  let Q := support I R
  have rem (t) := remaining_depth sub t
  refine ⟨R,Finset.sdiff_subset,fun t => ?_,?_⟩
  · have := thin t; have := rem t; dsimp [R,m] at *; omega
  · have charge := depth_work_slack hs X Q (2*m) deep
    have hwork : m*Q.card ≤ ∑ j ∈ X, laxity I j := by
      change 2*m*Q.card ≤ m*Q.card + _ at charge
      rw [Nat.mul_assoc] at charge
      omega
    have slim := sum_lengths_le sub thin
    calc
      L * Q.card ≤ 4 * (support I G).card := by
        apply Nat.le_of_mul_le_mul_left _ I.processors_pos
        calc
          m*(L*Q.card) = L*(m*Q.card) := by ring
          _ ≤ L*∑ j ∈ X, laxity I j := Nat.mul_le_mul_left _ hwork
          _ = ∑ j ∈ X, L*laxity I j := Finset.mul_sum ..
          _ ≤ ∑ j ∈ X, (window I j).card := Finset.sum_le_sum (fun j hj => tight j (sub hj))
          _ ≤ _ := slim.trans_eq (by ring)

theorem shrink_many {I : Instance} {b : Bounds I} {s : Schedule I} (hs : Feasible I b s)
    (G : Finset (Job I)) (L n : ℕ) (tight : ∀ j ∈ G, L*laxity I j ≤ (window I j).card) :
    ∃ R ⊆ G, (∀ t, (covering I G t).card ≤ (covering I R t).card + 4*I.processors*n) ∧
      L^n*(support I R).card ≤ 4^n*(support I G).card := by
  induction n generalizing G with
  | zero => exact ⟨G,Finset.Subset.rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,sub,depth,vol⟩ := shrink_once hs G L tight
    obtain ⟨R,rsub,rd,rv⟩ := ih S (fun j hj => tight j (sub hj))
    refine ⟨R,rsub.trans sub,fun t => ?_,?_⟩
    · rw [Nat.mul_succ]
      have := depth t; have := rd t; omega
    · calc
        L^(n+1)*(support I R).card = L*(L^n*(support I R).card) := by ring
        _ ≤ L*(4^n*(support I S).card) := Nat.mul_le_mul_left _ rv
        _ = 4^n*(L*(support I S).card) := by ring
        _ ≤ 4^n*(4*(support I G).card) := Nat.mul_le_mul_left _ vol
        _ = _ := by ring

/-- If high multiplicity persists on a test set, the surrounding window
union must grow geometrically. All constants are explicit. -/
theorem depth_expansion {I : Instance} {b : Bounds I} {s : Schedule I} (hs : Feasible I b s)
    (G : Finset (Job I)) (T : Finset (Slot I)) (L n : ℕ)
    (tight : ∀ j ∈ G, L*laxity I j ≤ (window I j).card)
    (deep : ∀ t ∈ T, 4*I.processors*n < (covering I G t).card) :
    L^n*T.card ≤ 4^n*(support I G).card := by
  obtain ⟨R,_,depth,vol⟩ := shrink_many hs G L n tight
  have sub : T ⊆ support I R := by
    intro t ht
    apply mem_support_iff.mpr
    apply Finset.card_pos.mp
    have := deep t ht; have := depth t; omega
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans vol

/-- For a strong critical pair, a first group of 2m thin covers pays
its slack from intersections with T, independent of the total time span. -/
theorem critical_first_peel {I : Instance} {b : Bounds I} {s : Schedule I} (hs : Feasible I b s)
    (G : Finset (Job I)) (T : Finset (Slot I)) (K : ℕ)
    (hit : ∀ j ∈ G, laxity I j ≤ K*(window I j ∩ T).card) :
    ∃ R ⊆ G, (∀ t, (covering I G t).card ≤ (covering I R t).card + 4*I.processors) ∧
      (support I R).card ≤ 4*K*T.card := by
  let m := I.processors
  obtain ⟨X,sub,thin,deep⟩ := exists_peel I G (2*m)
  let R := G \ X
  let Q := support I R
  refine ⟨R,Finset.sdiff_subset,fun t => ?_,?_⟩
  · have := remaining_depth sub t; have := thin t; dsimp [R,m] at *; omega
  · have h := depth_work_slack hs X Q (2*m) deep
    have hwork : m*Q.card ≤ ∑ j ∈ X, laxity I j := by
      change 2*m*Q.card ≤ m*Q.card + _ at h
      rw [Nat.mul_assoc] at h; omega
    have inc := sum_incidence_le T thin
    apply Nat.le_of_mul_le_mul_left _ I.processors_pos
    calc
      m*Q.card ≤ _ := hwork
      _ ≤ ∑ j ∈ X, K*(window I j ∩ T).card := Finset.sum_le_sum (fun j hj => hit j (sub hj))
      _ = K*(∑ j ∈ X, (window I j ∩ T).card) := (Finset.mul_sum ..).symm
      _ ≤ K*(2*(2*m)*T.card) := Nat.mul_le_mul_left _ inc
      _ = _ := by ring

/-- Explicit constant in the very-tight case of the critical-pair bound.
If the instance fits on at most M machines, M ≥ 12, critical depth 128M
is impossible at relative slack at most 1/M. -/
theorem no_very_tight_critical {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) (M : ℕ) (hm : I.processors ≤ M) (large : 12 ≤ M)
    (G : Finset (Job I)) (T : Finset (Slot I)) (ne : T.Nonempty)
    (tight : ∀ j ∈ G, M*laxity I j ≤ (window I j).card)
    (depth : ∀ t ∈ T, 128*M ≤ (covering I G t).card)
    (hit : ∀ j ∈ G, laxity I j ≤ (128*M)*(T ∩ window I j).card) : False := by
  obtain ⟨R,sub,rem,size⟩ := critical_first_peel hs G T (128*M) (by simpa [Finset.inter_comm] using hit)
  have de (t) (ht : t ∈ T) : 4*I.processors*10 < (covering I R t).card := by
    have := depth t ht; have := rem t; omega
  have exp := depth_expansion hs R T M 10 (fun j hj => tight j (sub hj)) de
  have cancel : M^10 ≤ 4^10*(4*(128*M)) := by
    apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr ne)
    exact exp.trans ((Nat.mul_le_mul_left _ size).trans_eq (by ring))
  have nine : 12^9 ≤ M^9 := Nat.pow_le_pow_left large _
  have last : M^9 ≤ 4^10*(4*128) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < M)
    simpa only [pow_succ M 9, Nat.mul_assoc] using cancel
  omega

end PLTR.OnlineSlack

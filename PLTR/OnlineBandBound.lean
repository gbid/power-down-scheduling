import PLTR.OnlineEncoding
import PLTR.OnlineBandsSJF

namespace PLTR.Online

theorem slot_depth_expansion {J G : Input} {H m : ℕ} {s : Assignment}
    (hm : 0 < m) (v : Valid J) (d : EndsBy J H) (hs : Serves J H s) (fm : Fits H m s)
    (gsub : G ⊆ J) (T outer : Finset ℕ) (endT : ∀ t ∈ T, t < H)
    (windows : ∀ j ∈ G, Finset.Ico j.release j.deadline ⊆ outer)
    (L n : ℕ) (tight : ∀ j ∈ G,
      L*(j.deadline - j.release - j.demand) ≤ j.deadline - j.release)
    (deep : ∀ t ∈ T, 4*m*n < (G.filter fun j => j.release ≤ t ∧ t < j.deadline).card) :
    L^n*T.card ≤ 4^n*outer.card := by
  let I := encodeInstance J H m hm
  let jobs := jobIndices J G
  let slots := slotIndices H T
  obtain ⟨y,feas⟩ := encode_feasible hm v d hs fm
  have cardT : slots.card = T.card := slotIndices_card (fun t ht => (endT t ht).le)
  have cardG : (OnlineSlack.support I jobs).card ≤ outer.card := by
    apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro u hu
    obtain ⟨i,hi,hwin⟩ := Finset.mem_biUnion.mp hu
    exact windows _ (Finset.mem_filter.mp hi).2
      (Finset.mem_Ico.mpr ((encoded_window_iff v d i u).mp hwin))
  have expand := OnlineSlack.depth_expansion feas jobs slots L n (by
    intro i hi
    simp only [OnlineSlack.laxity,encoded_window_card v d]
    exact tight _ (Finset.mem_filter.mp hi).2) (by
    intro u hu
    have he : OnlineSlack.covering I jobs u =
        jobIndices J (G.filter fun j => j.release ≤ u.val ∧ u.val < j.deadline) := by
      ext i
      simp only [OnlineSlack.covering,jobs,jobIndices,Finset.mem_filter,Finset.mem_univ,
        true_and]
      exact and_congr_right fun _ => encoded_window_iff v d i u
    rw [he,jobIndices_card ((Finset.filter_subset _ _).trans gsub)]
    exact deep u.val (Finset.mem_filter.mp hu).2)
  rw [cardT] at expand
  exact expand.trans (Nat.mul_le_mul_left _ cardG)

/-- SJF needs 41m processors in a relative-slack band [1/L²,1/L]
when L ≥ 8. All decisions take whole slots. -/
theorem sjf_band_serves {J : Input} {H m L : ℕ} {s : Assignment}
    (hm : 0 < m) (hL : 8 ≤ L) (v : Valid J) (ends : EndsBy J H)
    (hs : Serves J H s) (fits : Fits H m s)
    (low : ∀ j ∈ J, j.deadline-j.release ≤ L^2*(j.deadline-j.release-j.demand))
    (high : ∀ j ∈ J, L*(j.deadline-j.release-j.demand) ≤ j.deadline-j.release) :
    Serves J H (execute (sjf (41*m)) J) := by
  by_contra fail
  have half (j) (hj : j ∈ J) : j.deadline-j.release ≤ 2*j.demand := by
    have h1 := high j hj
    have h2 := Nat.mul_le_mul_right (j.deadline-j.release-j.demand) (show 2 ≤ L by omega)
    omega
  obtain ⟨a⟩ := exists_sjfObstruction v ends half fail
  let T := a.missed
  let w := a.victim.deadline-a.victim.release
  have geom := slot_depth_expansion hm v ends hs fits a.blocking_subset T a.outerSlots
    (fun t ht => (Finset.mem_Ico.mp (a.inside ht)).2.trans_le (ends _ a.victim_mem))
    (fun _ => a.window_subset_outer) L 10 (fun j hj => high j (a.blocking_subset hj))
    (fun t ht => by have := a.each_ply t ht; omega)
  have wid : w ≤ L^2*T.card :=
    (low _ a.victim_mem).trans (Nat.mul_le_mul_left _ a.missed_volume.le)
  have enough : L^10*T.card ≤ 4^10*(5*(L^2*T.card)) :=
    geom.trans (Nat.mul_le_mul_left _ (a.card_outerSlots_le.trans (Nat.mul_le_mul_left _ wid)))
  have cardPos : 0 < T.card := (Nat.zero_le _).trans_lt a.missed_volume
  have eq : (L^8)*(L^2*T.card) = L^10*T.card := by ring
  have cancel : L^8 ≤ 4^10*5 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos (by omega : 0 < L) 2) cardPos)
    rw [eq]
    exact enough.trans_eq (by ring)
  have eight : 8^8 ≤ L^8 := Nat.pow_le_pow_left hL _
  omega

end PLTR.Online

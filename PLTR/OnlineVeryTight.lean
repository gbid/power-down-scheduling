import PLTR.OnlineEncoding
import PLTR.OnlineSlackSmall
import PLTR.OnlineImmediate

namespace PLTR.Online

/-- Below the integer subbudget threshold K, very tight jobs run
immediately. Charge the three possible types of overlaps to the offline
schedule. This theorem bounds actual simultaneous executions. -/
theorem veryTightImmediate_fits {J : Input} {H m : ℕ} {s : Assignment}
    (hm : 0 < m) (v : Valid J) (d : EndsBy J H) (hs : Serves J H s) (fm : Fits H m s)
    (tight : ∀ j ∈ J, (12*m)*(j.deadline-j.release-j.demand) ≤ j.deadline-j.release)
    (small : ∀ j ∈ J, j.deadline-j.release-j.demand < 128*(12*m)) :
    Fits H (2055*m) (fun t => (execute immediate J t).jobs) := by
  classical
  let I := encodeInstance J H m hm
  obtain ⟨y,feas⟩ := encode_feasible hm v d hs fm
  intro t ht
  let u : Slot I := ⟨t,show t < H+1 by omega⟩
  let X := (execute immediate J t).jobs
  let D := jobIndices J X
  let Z := D.filter fun j => OnlineSlack.laxity I j = 0
  let L := (D \ Z).filter fun j => 4*(128*(12*m)) ≤ (window I j).card
  let S := (D \ Z) \ L
  have elig := (immediate_serves v d).eligible t ht
  have mem (i : Job I) (hi : i ∈ D) : taskOf J i ∈ X := (Finset.mem_filter.mp hi).2
  have w (i : Job I) (hi : i ∈ D) : u ∈ window I i :=
    (encoded_window_iff v d i u).mpr (elig _ (mem i hi)).2
  have eq (i : Job I) : OnlineSlack.laxity I i =
      (taskOf J i).deadline-(taskOf J i).release-(taskOf J i).demand := by
    unfold OnlineSlack.laxity
    rw [encoded_window_card v d]
  have z := OnlineSlack.zeroSlack_overlap_le feas u Z (fun j hj =>
    ⟨w j (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩)
  have l := OnlineSlack.longSmallSlack_overlap_le feas u L
    (K := 128*(12*m)) (by omega) (fun j hj => by
      obtain ⟨h,lg⟩ := Finset.mem_filter.mp hj
      exact ⟨w j (Finset.mem_sdiff.mp h).1,lg,(eq j).symm ▸ small _ (taskOf_mem J j)⟩)
  have sm := OnlineSlack.shortSmallSlack_overlap_mul_le feas u S
    (K := 128*(12*m)) (M := 12*m) (by omega) (fun j hj => by
      obtain ⟨inS,noL⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨inD,noZ⟩ := Finset.mem_sdiff.mp inS
      refine ⟨w j inD,?_,?_,?_⟩
      · by_contra! lg; exact noL (Finset.mem_filter.mpr ⟨inS,lg⟩)
      · by_contra! zero; exact noZ (Finset.mem_filter.mpr ⟨inD,Nat.eq_zero_of_le_zero zero⟩)
      · rw [eq,encoded_window_card v d]; exact tight _ (taskOf_mem J j))
  have div : 12*m/2 = 6*m := by omega
  change S.card * (12*m/2) ≤ (8*(128*(12*m))+1)*m at sm
  have sb : S.card ≤ 2049*m := by
    rw [div] at sm
    have c : S.card*6 ≤ 8*(128*(12*m))+1 := Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc] using sm) hm
    omega
  have zcard := Finset.card_sdiff_add_card_eq_card (show Z ⊆ D from Finset.filter_subset _ _)
  have lcard := Finset.card_sdiff_add_card_eq_card (show L ⊆ D \ Z from Finset.filter_subset _ _)
  change S.card + L.card = (D \ Z).card at lcard
  have dc : D.card = X.card := jobIndices_card (fun j hj => (elig j hj).1)
  change Z.card ≤ m at z
  change L.card ≤ 5*m at l
  change X.card ≤ _
  omega

end PLTR.Online

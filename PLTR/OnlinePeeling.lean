import PLTR.OnlineSlackRounding
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace PLTR.OnlineSlack

def support (I : Instance) (G : Finset (Job I)) := G.biUnion (window I)

def covering (I : Instance) (G : Finset (Job I)) (t : Slot I) :=
  G.filter (fun j => t ∈ window I j)

theorem mem_support_iff {I G t} : t ∈ support I G ↔ (covering I G t).Nonempty := by
  simp [support, covering, Finset.Nonempty]

/-- A minimal subcover of intervals has depth at most two. At any marked
slot, its leftmost and rightmost intervals cover every other interval
through that slot. -/
theorem exists_thin_cover (I : Instance) (G : Finset (Job I)) :
    ∃ S ⊆ G, support I S = support I G ∧ ∀ t, (covering I S t).card ≤ 2 := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases redundant : ∃ j ∈ G, support I (G.erase j) = support I G
    · obtain ⟨j,hj,he⟩ := redundant
      obtain ⟨S,sub,eq,thin⟩ := ih _ (Finset.erase_ssubset hj)
      exact ⟨S,sub.trans (Finset.erase_subset ..),eq.trans he,thin⟩
    · refine ⟨G,Finset.Subset.rfl,rfl,?_⟩
      intro t
      let D := covering I G t
      by_cases ne : D.Nonempty
      · obtain ⟨a,ha,amin⟩ := D.exists_min_image I.release ne
        obtain ⟨b,hb,bmax⟩ := D.exists_max_image I.deadline ne
        have sub : D ⊆ {a,b} := by
          intro j hj
          by_contra no
          simp only [Finset.mem_insert,Finset.mem_singleton] at no
          have hjG := (Finset.mem_filter.mp hj).1
          apply redundant
          refine ⟨j,hjG,Finset.Subset.antisymm ?_ ?_⟩
          · exact Finset.biUnion_subset_biUnion_of_subset_left (window I) (Finset.erase_subset ..)
          · intro u hu
            obtain ⟨k,hk,hku⟩ := Finset.mem_biUnion.mp hu
            by_cases same : k = j
            · subst k
              obtain ⟨jlo,jhi⟩ := mem_window.mp hku
              by_cases ut : u ≤ t
              · refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_erase.mpr
                  ⟨fun e => no (Or.inl e.symm),(Finset.mem_filter.mp ha).1⟩,mem_window.mpr ⟨?_,?_⟩⟩
                · exact (amin j hj).trans jlo
                · exact ut.trans (mem_window.mp (Finset.mem_filter.mp ha).2).2
              · refine Finset.mem_biUnion.mpr ⟨b,Finset.mem_erase.mpr
                  ⟨fun e => no (Or.inr e.symm),(Finset.mem_filter.mp hb).1⟩,mem_window.mpr ⟨?_,?_⟩⟩
                · exact (mem_window.mp (Finset.mem_filter.mp hb).2).1.trans (le_of_not_ge ut)
                · exact jhi.trans (bmax j hj)
            · exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_erase.mpr ⟨same,hk⟩,hku⟩
        exact (Finset.card_le_card sub).trans (Finset.card_le_two)
      · simp [D, Finset.not_nonempty_iff_eq_empty.mp ne] at *

theorem covering_union {I : Instance} (G S : Finset (Job I)) (t : Slot I) :
    covering I (G ∪ S) t = covering I G t ∪ covering I S t := by
  ext j
  simp [covering]
  tauto

theorem covering_sdiff {I : Instance} (G S : Finset (Job I)) (t : Slot I) :
    covering I (G \ S) t = covering I G t \ covering I S t := by
  ext j
  simp [covering]
  tauto

/-- Remove k successive thin covers. Each surviving slot was covered at
least k times by removed jobs. No slot loses more than 2k jobs. -/
theorem exists_peel (I : Instance) (G : Finset (Job I)) (k : ℕ) :
    ∃ X ⊆ G, (∀ t, (covering I X t).card ≤ 2*k) ∧
      ∀ t ∈ support I (G \ X), k ≤ (covering I X t).card := by
  classical
  induction k generalizing G with
  | zero => exact ⟨∅,by simp,by simp [covering],by simp⟩
  | succ k ih =>
    obtain ⟨S,sub,supp,thin⟩ := exists_thin_cover I G
    obtain ⟨Y,ysub,ythin,ydense⟩ := ih (G \ S)
    have yG := ysub.trans Finset.sdiff_subset
    have disj : Disjoint S Y := Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp (ysub hy)).2 hx
    have add (t) : (covering I (S ∪ Y) t).card = (covering I S t).card + (covering I Y t).card := by
      rw [covering_union, Finset.card_union_of_disjoint]
      exact disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    refine ⟨S ∪ Y,Finset.union_subset sub yG,fun t => ?_,?_⟩
    · rw [add]; have := thin t; have := ythin t; omega
    · intro t ht
      have r : G \ (S ∪ Y) = (G \ S) \ Y := by ext j; simp; tauto
      rw [r] at ht
      have den := ydense t ht
      have tg : t ∈ support I G := Finset.biUnion_subset_biUnion_of_subset_left (window I)
        (Finset.sdiff_subset.trans Finset.sdiff_subset) ht
      have st := Finset.card_pos.mpr (mem_support_iff.mp (supp.symm ▸ tg))
      rw [add]; omega

end PLTR.OnlineSlack

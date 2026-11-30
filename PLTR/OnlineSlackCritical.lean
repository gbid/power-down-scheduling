import PLTR.OnlineSlackCMS

namespace PLTR.OnlineSlack

/-- Integer events of the CMS scanner through its first failure, with the
forbidden worker recorded as a working request in the final slot. -/
structure CMSHistory (I : Instance) (K : ℕ) (P : Type) [LinearOrder P] where
  priority : Job I → P
  release_mono : ∀ {j x}, priority j ≤ priority x → I.release j ≤ I.release x
  works : Slot I → Fin K → Job I → Prop
  delays : Slot I → Fin K → Job I → Prop
  work_window : ∀ {t i j}, works t i j → t ∈ window I j
  delay_window : ∀ {t i j}, delays t i j → t ∈ window I j
  work_unique : ∀ {t i j x}, works t i j → works t i x → j = x
  work_priority : ∀ {t i l j x}, i < l → works t i j → works t l x → priority x < priority j
  delay_workers : ∀ {t i j}, delays t i j → ∀ l < i, ∃ x,
    works t l x ∧ priority j < priority x
  prior_delay : ∀ {t u i j}, delays t i j → works u i j → t < u
  spent : ∀ {t i j}, works t i j → ∃ T : Finset (Slot I),
    T.Nonempty ∧ laxity I j ≤ K * T.card ∧ ∀ u ∈ T, delays u i j

variable {I : Instance} {K : ℕ} {P : Type} [LinearOrder P] (hist : CMSHistory I K P)

private theorem CMSHistory.earlier_window {t u : Slot I} {j x : Job I}
    (hj : t ∈ window I j) (hx : u ∈ window I x) (htu : t ≤ u)
    (hold : hist.priority x ≤ hist.priority j) : t ∈ window I x :=
  mem_window.mpr ⟨(hist.release_mono hold).trans (mem_window.mp hj).1,
    htu.trans (mem_window.mp hx).2⟩

private theorem CMSHistory.worker_set {t : Slot I} {i : Fin K} {j : Job I}
    (delayed : hist.delays t i j) (R : Finset (Fin K)) (hR : ∀ l ∈ R, l < i) :
    ∃ S : Finset (Job I), S.card = R.card ∧ ∀ x ∈ S, ∃ l ∈ R, hist.works t l x ∧
      hist.priority j < hist.priority x := by
  classical
  let pick (l : Fin K) : Job I := if h : l ∈ R then
    (hist.delay_workers delayed l (hR l h)).choose else j
  have hpick {l : Fin K} (hl : l ∈ R) :
      hist.works t l (pick l) ∧ hist.priority j < hist.priority (pick l) := by
    simpa only [pick, dite_eq_left hl] using (hist.delay_workers delayed l (hR l hl)).choose_spec
  have hthat : Set.InjOn pick R := by
    intro a ha b hb he
    have hne : ¬ a < b := by
      intro h
      have hlt := hist.work_priority h (hpick ha).1 (hpick hb).1
      rw [he] at hlt
      exact (lt_irrefl _) hlt
    have hne' : ¬ b < a := by
      intro h
      have hlt := hist.work_priority h (hpick hb).1 (hpick ha).1
      rw [he] at hlt
      exact (lt_irrefl _) hlt
    exact le_antisymm (le_of_not_gt hne') (le_of_not_gt hne)
  refine ⟨R.image pick, Finset.card_image_of_injOn hthat, ?_⟩
  intro x hx
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨l, hl, hpick hl⟩

/-- Follow the dependency of a working request on earlier slots when the
job spent its budget, adding the workers in smaller ranks at those slots. -/
inductive CMSDependency (hist : CMSHistory I K P) (root : Fin K) (job : Job I) :
    Fin K → Job I → Prop where
  | start : CMSDependency hist root job root job
  | worker {i l : Fin K} {j x : Job I} {t : Slot I} :
      CMSDependency hist root job i j → hist.delays t i j → l < i → hist.works t l x →
      CMSDependency hist root job l x

private theorem CMSDependency.ever_works {root : Fin K} {job : Job I}
    (hroot : ∃ t, hist.works t root job) {i : Fin K} {j : Job I}
    (reached : CMSDependency hist root job i j) : ∃ t, hist.works t i j := by
  cases reached with
  | start => exact hroot
  | worker _ _ _ hwork => exact ⟨_, hwork⟩

private theorem older_covering_workers {root : Fin K} {job : Job I}
    (hroot : root.val + 1 = K)
    {i : Fin K} {j : Job I} (reached : CMSDependency hist root job i j)
    {t : Slot I} (ht : hist.delays t i j) :
    ∃ S : Finset (Job I), K - 1 - i.val ≤ S.card ∧
      ∀ x ∈ S, (∃ l, CMSDependency hist root job l x) ∧ t ∈ window I x ∧
        hist.priority x < hist.priority j := by
  classical
  induction reached generalizing t with
  | start =>
    exact ⟨∅, by simp; omega, by simp⟩
  | @worker high low higher lower u reached delayed rankOrder worked ih =>
    have timeOrder : t < u := hist.prior_delay ht worked
    obtain ⟨old, hcard, hold⟩ := ih delayed
    let ranks : Finset (Fin K) := Finset.Ioo low high
    obtain ⟨middle, hmidcard, hmid⟩ := hist.worker_set delayed ranks
      (fun l hl => (Finset.mem_Ioo.mp hl).2)
    have dhigher : hist.priority higher < hist.priority lower := by
      obtain ⟨x, hx, hpriority⟩ := hist.delay_workers delayed low rankOrder
      exact hist.work_unique hx worked ▸ hpriority
    have hmiddle (x : Job I) (hx : x ∈ middle) :
        hist.priority higher < hist.priority x ∧ hist.priority x < hist.priority lower ∧
        (∃ l, CMSDependency hist root job l x) ∧ u ∈ window I x := by
      obtain ⟨l, hl, hwork, hhi⟩ := hmid x hx
      obtain ⟨hlo, hrank⟩ := Finset.mem_Ioo.mp hl
      exact ⟨hhi, hist.work_priority hlo worked hwork, ⟨l, .worker reached delayed hrank hwork⟩,
        hist.work_window hwork⟩
    have holdMid : Disjoint old middle := by
      apply Finset.disjoint_left.mpr
      intro x hx hm
      exact (not_lt_of_ge ((hold x hx).2.2).le) (hmiddle x hm).1
    have hnot : higher ∉ old ∪ middle := by
      intro hm
      exact (Finset.mem_union.mp hm).elim
        (fun ho => (lt_irrefl _) (hold higher ho).2.2)
        (fun hm => (lt_irrefl _) (hmiddle higher hm).1)
    refine ⟨insert higher (old ∪ middle), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint holdMid, hmidcard]
      have hlen : ranks.card = high.val - low.val - 1 := Fin.card_Ioo _ _
      rw [hlen]
      have hlt : low.val < high.val := rankOrder
      have hhigh := high.isLt
      omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨⟨high, reached⟩,
          hist.earlier_window (hist.delay_window ht) (hist.delay_window delayed) timeOrder.le dhigher.le,
          dhigher⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨dep, hw, hpri⟩ := hold x hx
          exact ⟨dep, hist.earlier_window (hist.delay_window ht) hw timeOrder.le (hpri.trans dhigher).le,
            hpri.trans dhigher⟩
        · obtain ⟨_, hpri, dep, hw⟩ := hmiddle x hx
          exact ⟨dep, hist.earlier_window (hist.delay_window ht) hw timeOrder.le hpri.le, hpri⟩


/-- A request on the forbidden CMS rank produces the critical pair used in
the IMPS lower bound. The witness includes only windows of jobs reachable
from the failed request through earlier budget charges. -/
theorem criticalPair_of_forbidden_work {root : Fin K} {job : Job I} {time : Slot I}
    (hroot : root.val + 1 = K) (hwork : hist.works time root job) :
    ∃ G : Finset (Job I), ∃ T : Finset (Slot I), T.Nonempty ∧
      (∀ t ∈ T, K ≤ (G.filter fun j => t ∈ window I j).card) ∧
      (∀ j ∈ G, laxity I j ≤ K * (T ∩ window I j).card) ∧
      (∀ j ∈ G, ∃ t i, hist.works t i j) := by
  classical
  let G : Finset (Job I) := Finset.univ.filter fun j => ∃ i, CMSDependency hist root job i j
  let T : Finset (Slot I) := Finset.univ.filter fun t =>
    ∃ i j, CMSDependency hist root job i j ∧ hist.delays t i j
  have makeSlot {i : Fin K} {j : Job I} (reach : CMSDependency hist root job i j)
      {t : Slot I} (delayed : hist.delays t i j) : t ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, reach, delayed⟩
  have makeJob {i : Fin K} {j : Job I} (reach : CMSDependency hist root job i j) : j ∈ G :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, reach⟩
  obtain ⟨U, ⟨t₀, ht₀⟩, _, hU⟩ := hist.spent hwork
  refine ⟨G, T, ⟨t₀, makeSlot CMSDependency.start (hU _ ht₀)⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, i, j, reach, delay⟩ := Finset.mem_filter.mp ht
    obtain ⟨older, holdCount, hold⟩ := older_covering_workers hist hroot reach delay
    let ranks : Finset (Fin K) := Finset.Iio i
    obtain ⟨newer, hnewCount, hnew⟩ := hist.worker_set delay ranks
      (fun l hl => Finset.mem_Iio.mp hl)
    have hdisjoint : Disjoint older newer := by
      apply Finset.disjoint_left.mpr
      intro x ho hn
      obtain ⟨_, _, _, hl⟩ := hnew x hn
      exact (not_lt_of_ge (hold x ho).2.2.le) hl
    have hnot : j ∉ older ∪ newer := by
      intro hm
      rcases Finset.mem_union.mp hm with ho | hn
      · exact (lt_irrefl _) (hold j ho).2.2
      · obtain ⟨_, _, _, hl⟩ := hnew j hn
        exact (lt_irrefl _) hl
    have hsub : insert j (older ∪ newer) ⊆ G.filter (fun x => t ∈ window I x) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨makeJob reach, hist.delay_window delay⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨⟨l, hreach⟩, hw, _⟩ := hold x hx
          exact Finset.mem_filter.mpr ⟨makeJob hreach, hw⟩
        · obtain ⟨l, hl, hw, _⟩ := hnew x hx
          exact Finset.mem_filter.mpr ⟨makeJob (.worker reach delay (Finset.mem_Iio.mp hl) hw),
            hist.work_window hw⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisjoint, hnewCount] at hc
    have hlen : ranks.card = i.val := Fin.card_Iio _
    rw [hlen] at hc
    have hi := i.isLt
    omega
  · intro j hj
    obtain ⟨_, i, reach⟩ := Finset.mem_filter.mp hj
    obtain ⟨t, work⟩ := reach.ever_works hist ⟨time, hwork⟩
    obtain ⟨U, _, hcount, hU⟩ := hist.spent work
    have hsub : U ⊆ T ∩ window I j := fun t ht =>
      Finset.mem_inter.mpr ⟨makeSlot reach (hU t ht), hist.delay_window (hU t ht)⟩
    exact hcount.trans (Nat.mul_le_mul_left K (Finset.card_le_card hsub))
  · intro j hj
    obtain ⟨_, i, reach⟩ := Finset.mem_filter.mp hj
    obtain ⟨t, works⟩ := reach.ever_works hist ⟨time, hwork⟩
    exact ⟨t, i, works⟩

end PLTR.OnlineSlack

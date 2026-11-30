import PLTR.OnlineSlackCritical
import PLTR.OnlineCriticalDepth

namespace PLTR.OnlineSlack

/-- One delay indicator read from the actual action list. -/
def cmsCharged {I : Instance} {K : ℕ} (actions : Slot I → List (CMSAction (Job I) K))
    (j : Job I) (i : Fin K) (t : ℕ) : Bool :=
  if h : t < I.lastSlot + 1 then
    (actions ⟨t, h⟩).any fun a => a.job == j && a.bucket == i && !a.works
  else false

theorem cmsCharged_at_slot {I : Instance} {K : ℕ}
    (actions : Slot I → List (CMSAction (Job I) K)) (j : Job I) (i : Fin K) (t : Slot I) :
    cmsCharged actions j i t.val = true ↔
      ∃ a ∈ actions t, a.job = j ∧ a.bucket = i ∧ a.works = false := by
  simp [cmsCharged, t.isLt, List.any_eq_true, and_assoc]

/-- A finite trace of integer CMS ending at its first forbidden request.
The virtual budgets are initialized once and tick exactly on recorded
delays. Only released, still eligible jobs are supplied to each dispatch. -/
structure CMSFailureTrace (I : Instance) (K : ℕ) (failure : Slot I) (P : Type) [LinearOrder P] where
  priority : Job I → P
  release_mono : ∀ {j x}, priority j ≤ priority x → I.release j ≤ I.release x
  state : ℕ → Job I → CMSJobState K
  jobs : Slot I → List (Job I)
  actions : Slot I → List (CMSAction (Job I) K)
  order : ∀ t ≤ failure, (jobs t).Pairwise (fun x y => priority y < priority x)
  eligible : ∀ t ≤ failure, ∀ j ∈ jobs t, t ∈ window I j
  enough : ∀ t ≤ failure, ∀ j ∈ jobs t, K ≤ laxity I j
  divisible : ∀ t ≤ failure, ∀ j ∈ jobs t, laxity I j % K = 0
  success : ∀ t < failure, cmsDispatch (state t.val) (jobs t) 0 = some (actions t)
  overflow : cmsDispatch (state failure.val) (jobs failure) 0 = none
  initial : ∀ j i, (state 0 j).budget i = laxity I j / K
  charge_step : ∀ t < failure.val, ∀ j i,
    (state (t + 1) j).budget i + (if cmsCharged actions j i t then 1 else 0) =
      (state t j).budget i

namespace CMSFailureTrace
variable {I : Instance} {K : ℕ} {failure : Slot I} {P : Type} [LinearOrder P]
  (trace : CMSFailureTrace I K failure P)

private def workAt (t : Slot I) (i : Fin K) (j : Job I) : Prop :=
  ∃ a ∈ trace.actions t, a.job = j ∧ a.bucket = i ∧ a.works = true

private def delayAt (t : Slot I) (i : Fin K) (j : Job I) : Prop :=
  t < failure ∧ cmsCharged trace.actions j i t.val = true

private theorem workAt_unique {t : Slot I} (ht : t < failure) {i : Fin K} {j x : Job I}
    (hj : trace.workAt t i j) (hx : trace.workAt t i x) : j = x := by
  obtain ⟨a, ha, hj₁, hj₂, hj₃⟩ := hj
  obtain ⟨b, hb, hx₁, hx₂, hx₃⟩ := hx
  have hn := cmsDispatch_working_buckets_nodup _ _ _ (trace.success t ht)
  have he : a = b := List.inj_on_of_nodup_map hn
    (List.mem_filter.mpr ⟨ha, hj₃⟩) (List.mem_filter.mpr ⟨hb, hx₃⟩) (hj₂.trans hx₂.symm)
  exact hj₁.symm.trans (he ▸ hx₁)

private theorem workAt_priority {t : Slot I} (ht : t < failure) {i l : Fin K}
    {j x : Job I} (hil : i < l) (hj : trace.workAt t i j) (hx : trace.workAt t l x) :
    trace.priority x < trace.priority j := by
  obtain ⟨b, hb, hx₁, hx₂, _⟩ := hx
  have hr : i.val < b.bucket.val := hx₂.symm ▸ hil
  obtain ⟨a, ha, haw, hai, hpri⟩ := cmsDispatch_smallerRank_works _
    trace.priority _ (trace.order t ht.le) 0 (trace.success t ht) hb (Nat.zero_le _) hr
  have hja : trace.workAt t i a.job := ⟨a, ha, rfl, Fin.ext hai, haw⟩
  have hjobs := trace.workAt_unique ht hja hj
  simpa only [hx₁, hjobs] using hpri

private theorem delayAt_workers {t : Slot I} {i : Fin K} {j : Job I} (hd : trace.delayAt t i j)
    (l : Fin K) (hl : l < i) :
    ∃ x, trace.workAt t l x ∧ trace.priority j < trace.priority x := by
  obtain ⟨ht, hdelay⟩ := hd
  obtain ⟨a, ha, hname, hrank, _⟩ := (cmsCharged_at_slot _ _ _ _).mp hdelay
  have hlt : l.val < a.bucket.val := hrank.symm ▸ hl
  obtain ⟨b, hb, hwork, he, hpriority⟩ := cmsDispatch_smallerRank_works _
    trace.priority _ (trace.order t ht.le) 0 (trace.success t ht) ha (Nat.zero_le _) hlt
  exact ⟨b.job, ⟨b, hb, rfl, Fin.ext he, hwork⟩, hname ▸ hpriority⟩

private theorem mem_jobs_of_action {t : Slot I} (ht : t < failure)
    {a : CMSAction (Job I) K} (ha : a ∈ trace.actions t) : a.job ∈ trace.jobs t :=
  (cmsDispatch_spec _ _ _ (trace.success t ht)).1 ▸ List.mem_map_of_mem ha

private theorem workAt_window {t : Slot I} (ht : t < failure) {i : Fin K} {j : Job I}
    (hx : trace.workAt t i j) : t ∈ window I j := by
  obtain ⟨a, ha, rfl, _, _⟩ := hx
  exact trace.eligible t ht.le _ (trace.mem_jobs_of_action ht ha)

private theorem delayAt_window {t : Slot I} {i : Fin K} {j : Job I}
    (hd : trace.delayAt t i j) : t ∈ window I j := by
  obtain ⟨ht, hdelay⟩ := hd
  obtain ⟨a, ha, rfl, _, _⟩ := (cmsCharged_at_slot _ _ _ _).mp hdelay
  exact trace.eligible t ht.le _ (trace.mem_jobs_of_action ht ha)

private theorem workAt_depleted {t : Slot I} (ht : t < failure) {i : Fin K} {j : Job I}
    (hx : trace.workAt t i j) : (trace.state t.val j).budget i = 0 := by
  obtain ⟨a, ha, rfl, rfl, hw⟩ := hx
  exact ((cmsDispatch_spec _ _ _ (trace.success t ht)).2 a ha).2.1.mp hw

private theorem charge_before_depleted {t u : Slot I} {i : Fin K} {j : Job I}
    (ht : trace.delayAt t i j) (_hu : u ≤ failure) (zero : (trace.state u.val j).budget i = 0) :
    t < u := by
  by_contra! hle
  have hmono (n : ℕ) (hn : u.val ≤ n) (hbound : n ≤ failure.val) :
      (trace.state n j).budget i = 0 := by
    induction n with
    | zero =>
      have he : u.val = 0 := by omega
      simpa [he] using zero
    | succ n ih =>
      by_cases eq : u.val = n + 1
      · rw [← eq]; exact zero
      · have hprev := ih (by omega) (by omega)
        have hstep := trace.charge_step n (by omega) j i
        rw [hprev] at hstep
        omega
  have hf : t.val < failure.val := ht.1
  have hh := hmono t.val hle hf.le
  have hstep := trace.charge_step t.val hf j i
  rw [hh, ht.2] at hstep
  simp at hstep

private theorem count_charges {t : Slot I} (ht : t ≤ failure) (j : Job I) (i : Fin K) :
    (trace.state t.val j).budget i + (List.range t.val).countP (cmsCharged trace.actions j i) =
      laxity I j / K := by
  have hcount (n : ℕ) (hn : n ≤ failure.val) :
      (trace.state n j).budget i + (List.range n).countP (cmsCharged trace.actions j i) =
        laxity I j / K := by
    induction n with
    | zero => simpa using trace.initial j i
    | succ n ih =>
      rw [List.range_succ, List.countP_append]
      have hstep := trace.charge_step n (by omega) j i
      have hprior := ih (by omega)
      cases h : cmsCharged trace.actions j i n <;> simp [h] at hstep ⊢ <;> omega
  exact hcount t.val ht

private theorem spent_of_depleted {t : Slot I} (ht : t ≤ failure) {j : Job I} {i : Fin K}
    (zero : (trace.state t.val j).budget i = 0) (hK : 0 < K)
    (enough : K ≤ laxity I j) (divisible : laxity I j % K = 0) :
    ∃ T : Finset (Slot I), T.Nonempty ∧ laxity I j ≤ K * T.card ∧
      ∀ u ∈ T, trace.delayAt u i j := by
  let f := cmsCharged trace.actions j i
  let ls := (List.range t.val).filter f
  let T : Finset (Slot I) := Finset.univ.filter fun u => u < t ∧ f u.val = true
  have hh := trace.count_charges ht j i
  rw [zero, Nat.zero_add, List.countP_eq_length_filter] at hh
  change ls.length = laxity I j / K at hh
  have hN : ls.Nodup := List.nodup_range.filter _
  have hCard : ls.length ≤ T.card := by
    rw [← List.toFinset_card_of_nodup hN]
    let embed (n : ℕ) : Slot I := if h : n < I.lastSlot + 1 then ⟨n, h⟩ else 0
    apply Finset.card_le_card_of_injOn embed
    · intro n hn
      obtain ⟨h₁, h₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hn)
      have hn' : n < t.val := List.mem_range.mp h₁
      have hlt := hn'.trans t.isLt
      change embed n ∈ T
      rw [show embed n = ⟨n, hlt⟩ by simp only [embed, dite_eq_left hlt]]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn', h₂⟩
    · intro a ha b hb he
      have ha' : a < I.lastSlot + 1 :=
        (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1).trans t.isLt
      have hb' : b < I.lastSlot + 1 :=
        (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1).trans t.isLt
      simpa only [embed, dite_eq_left ha', dite_eq_left hb', Fin.val_mk] using congrArg Fin.val he
  have hq : 0 < laxity I j / K :=
    (Nat.le_div_iff_mul_le hK).mpr (by simpa using enough)
  have hmul : K * (laxity I j / K) = laxity I j := by
    simpa [divisible] using Nat.mod_add_div (laxity I j) K
  rw [hh] at hCard
  refine ⟨T, Finset.card_pos.mp (hq.trans_le hCard), ?_, ?_⟩
  · rw [← hmul]
    exact Nat.mul_le_mul_left K hCard
  intro u hu
  obtain ⟨htu, hc⟩ := (Finset.mem_filter.mp hu).2
  exact ⟨htu.trans_le ht, hc⟩

include trace in
/-- A failed execution of the actual integer dispatcher yields the IMPS
critical pair, with all its per-slot and jobwise cardinal certificates. -/
theorem criticalPair (hK : 0 < K) :
    ∃ G : Finset (Job I), ∃ T : Finset (Slot I), T.Nonempty ∧
      (∀ t ∈ T, K ≤ (G.filter fun j => t ∈ window I j).card) ∧
      (∀ j ∈ G, laxity I j ≤ K * (T ∩ window I j).card) ∧
      (∀ j ∈ G, ∃ t ≤ failure, j ∈ trace.jobs t) := by
  obtain ⟨before, rootJob, after, _, hsplit, _, _, hz⟩ :=
    cmsDispatch_none_overflow _ _ 0 hK trace.overflow
  let root : Fin K := ⟨K - 1, by omega⟩
  have hroot : root.val + 1 = K := by change K - 1 + 1 = K; omega
  have hrootJob : rootJob ∈ trace.jobs failure := by simp [hsplit]
  let work (t : Slot I) (i : Fin K) (j : Job I) :=
    (t < failure ∧ trace.workAt t i j) ∨ (t = failure ∧ i = root ∧ j = rootJob)
  have bounds {t i j} (h : work t i j) :
      t ≤ failure ∧ j ∈ trace.jobs t ∧ (trace.state t.val j).budget i = 0 := by
    rcases h with ⟨hlt, e⟩ | ⟨rfl, rfl, rfl⟩
    · have deplete := trace.workAt_depleted hlt e
      obtain ⟨a, ha, he, _, _⟩ := e
      exact ⟨hlt.le, he ▸ trace.mem_jobs_of_action hlt ha, deplete⟩
    · exact ⟨le_rfl, hrootJob, hz⟩
  let history : CMSHistory I K P :=
    { priority := trace.priority
      release_mono := trace.release_mono
      works := work
      delays := trace.delayAt
      work_window := fun hw => trace.eligible _ (bounds hw).1 _ (bounds hw).2.1
      delay_window := trace.delayAt_window
      work_unique := by
        intro t i j x hj hx
        rcases hj with ⟨ht, hj⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases hx with ⟨ht', hx⟩ | ⟨he, hr, hj'⟩
        · exact trace.workAt_unique ht hj hx
        · exact ((ne_of_lt ht) he).elim
        · exact (lt_irrefl _ ht').elim
        · exact hj'.symm
      work_priority := by
        intro t i l j x hlt hj hx
        rcases hj with ⟨ht, hj⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases hx with ⟨ht', hx⟩ | ⟨he, hr, hj'⟩
        · exact trace.workAt_priority ht hlt hj hx
        · exact ((ne_of_lt ht) he).elim
        · exact (lt_irrefl _ ht').elim
        · exact ((ne_of_lt hlt) hr.symm).elim
      delay_workers := by
        intro t i j hd l hl
        obtain ⟨x, hx, hp⟩ := trace.delayAt_workers hd l hl
        exact ⟨x, Or.inl ⟨hd.1, hx⟩, hp⟩
      prior_delay := fun hd hw => trace.charge_before_depleted hd (bounds hw).1 (bounds hw).2.2
      spent := fun hw => trace.spent_of_depleted (bounds hw).1 (bounds hw).2.2 hK
        (trace.enough _ (bounds hw).1 _ (bounds hw).2.1)
        (trace.divisible _ (bounds hw).1 _ (bounds hw).2.1) }
  obtain ⟨G, T, hT, hdeep, hhits, hworks⟩ :=
    criticalPair_of_forbidden_work history hroot (Or.inr ⟨rfl, rfl, rfl⟩)
  refine ⟨G, T, hT, hdeep, hhits, ?_⟩
  intro j hj
  obtain ⟨t, _, hw⟩ := hworks j hj
  exact ⟨t, (bounds hw).1, (bounds hw).2.1⟩

/-- A feasible very-tight virtual instance cannot produce a CMS
overflow trace with 128 times the machine bound as its rank count. -/
theorem impossible {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) (M : ℕ) (hm : I.processors ≤ M) (large : 12 ≤ M)
    {failure : Slot I} (run : CMSFailureTrace I (128 * M) failure P)
    (tight : ∀ t ≤ failure, ∀ j ∈ run.jobs t, M * laxity I j ≤ (window I j).card) :
    False := by
  obtain ⟨G, T, hT, hdeep, hhits, listed⟩ := run.criticalPair (by omega)
  apply no_very_tight_critical hs M hm large G T hT _ hdeep hhits
  intro j hj
  obtain ⟨t, ht, hm⟩ := listed j hj
  exact tight t ht j hm

end CMSFailureTrace
end PLTR.OnlineSlack

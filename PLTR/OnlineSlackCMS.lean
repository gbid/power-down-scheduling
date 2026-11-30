import PLTR.OnlineSlackRounding

open scoped BigOperators

namespace PLTR.OnlineSlack

/-- The integer state of one virtual CMS job. -/
structure CMSJobState (K : ℕ) where
  remaining : ℕ
  budget : Fin K → ℕ

/-- The list scanner uses an order of available jobs supplied by the
caller. For CMS this is decreasing release time with fixed tie breaking.
The last bucket can be used to delay a job but not to process it. -/
structure CMSAction (J : Type) (K : ℕ) where
  job : J
  bucket : Fin K
  works : Bool

def cmsDispatch {J : Type} {K : ℕ} (state : J → CMSJobState K) :
    List J → ℕ → Option (List (CMSAction J K))
  | [], _ => some []
  | j :: js, used =>
    if hr : used < K then
      let bucket : Fin K := ⟨used, hr⟩
      if (state j).budget bucket = 0 then
        if used + 1 < K then
          (cmsDispatch state js (used + 1)).map (⟨j, bucket, true⟩ :: ·)
        else none
      else
        (cmsDispatch state js used).map (⟨j, bucket, false⟩ :: ·)
    else none

/-- A successful dispatch gives one action per listed job. A zero
budget means work on a non-forbidden bucket. -/
theorem cmsDispatch_spec {J : Type} {K : ℕ} (state : J → CMSJobState K)
    (jobs : List J) (used : ℕ) {actions : List (CMSAction J K)}
    (h : cmsDispatch state jobs used = some actions) :
    actions.map CMSAction.job = jobs ∧
      ∀ a ∈ actions, used ≤ a.bucket.val ∧
        (a.works = true ↔ (state a.job).budget a.bucket = 0) ∧
        (a.works = true → a.bucket.val + 1 < K) := by
  induction jobs generalizing used actions with
  | nil =>
    have he : actions = [] := by simpa [cmsDispatch] using h.symm
    simp [he]
  | cons j js ih =>
    rw [cmsDispatch] at h
    split at h
    · rename_i hvalid
      let bucket : Fin K := ⟨used, hvalid⟩
      by_cases hz : (state j).budget bucket = 0
      · rw [ite_eq_left hz] at h
        split at h
        · rename_i hwork
          obtain ⟨tail, htail, he⟩ := Option.map_eq_some_iff.mp h
          subst actions
          obtain ⟨hjobs, hacts⟩ := ih (used + 1) htail
          refine ⟨by simp [hjobs], ?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨le_rfl, by simpa using hz, fun _ => hwork⟩
          · obtain ⟨ha₁, ha₂, ha₃⟩ := hacts a ha
            exact ⟨(Nat.le_succ _).trans ha₁, ha₂, ha₃⟩
        · simp at h
      · rw [ite_eq_right hz] at h
        obtain ⟨tail, htail, he⟩ := Option.map_eq_some_iff.mp h
        subst actions
        obtain ⟨hjobs, hacts⟩ := ih used htail
        refine ⟨by simp [hjobs], ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨le_rfl, by simpa using hz, by simp⟩
        · exact hacts a ha
    · simp at h

/-- Two working actions in a successful dispatch use distinct buckets. -/
theorem cmsDispatch_working_buckets_nodup {J : Type} {K : ℕ} (state : J → CMSJobState K)
    (jobs : List J) (used : ℕ) {actions : List (CMSAction J K)}
    (h : cmsDispatch state jobs used = some actions) :
    ((actions.filter CMSAction.works).map CMSAction.bucket).Nodup := by
  induction jobs generalizing used actions with
  | nil =>
    have he : actions = [] := by simpa [cmsDispatch] using h.symm
    simp [he]
  | cons j js ih =>
    rw [cmsDispatch] at h
    split at h
    · rename_i hvalid
      let bucket : Fin K := ⟨used, hvalid⟩
      by_cases hz : (state j).budget bucket = 0
      · rw [ite_eq_left hz] at h
        split at h
        · obtain ⟨tail, htail, he⟩ := Option.map_eq_some_iff.mp h
          subst actions
          simp only [List.filter_cons, ite_true, List.map_cons]
          refine List.nodup_cons.mpr ⟨?_, ih (used + 1) htail⟩
          intro hmem
          obtain ⟨a, ha, he⟩ := List.mem_map.mp hmem
          have hle := (cmsDispatch_spec state js (used + 1) htail).2 a (List.mem_filter.mp ha).1
          rw [he] at hle
          change used + 1 ≤ used ∧ _ at hle
          omega
        · simp at h
      · rw [ite_eq_right hz] at h
        obtain ⟨tail, htail, he⟩ := Option.map_eq_some_iff.mp h
        subst actions
        simpa only [List.filter_cons, CMSAction.works, Bool.false_eq_true, ite_false] using ih used htail
    · simp at h

/-- Initialize a job with its rounded work and equal integer subbudgets. -/
def CMSJobState.initial (K length slack : ℕ) : CMSJobState K where
  remaining := length - roundedLaxity K slack
  budget := fun _ => slack / K

def CMSJobState.total {K : ℕ} (job : CMSJobState K) : ℕ :=
  job.remaining + ∑ b, job.budget b

theorem CMSJobState.total_initial {K length slack : ℕ} (hslack : slack ≤ length) :
    (CMSJobState.initial K length slack).total = length := by
  have hr := (roundedLaxity_le K slack).trans hslack
  simp only [CMSJobState.total, CMSJobState.initial, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change length - roundedLaxity K slack + roundedLaxity K slack = length
  exact Nat.sub_add_cancel hr

/-- Consume one whole slot of processing or one whole slot of laxity. -/
def CMSJobState.tick {K : ℕ} (job : CMSJobState K) (bucket : Fin K)
    (works : Bool) : CMSJobState K :=
  if works then {job with remaining := job.remaining - 1}
  else {job with budget := Function.update job.budget bucket (job.budget bucket - 1)}

theorem CMSJobState.tick_remaining_le {K : ℕ} (job : CMSJobState K)
    (bucket : Fin K) (works : Bool) :
    (job.tick bucket works).remaining ≤ job.remaining := by
  cases works <;> simp [CMSJobState.tick]

theorem CMSJobState.tick_total {K : ℕ} (job : CMSJobState K)
    (bucket : Fin K) (works : Bool) (live : 0 < job.remaining)
    (agrees : works = true ↔ job.budget bucket = 0) :
    (job.tick bucket works).total + 1 = job.total := by
  cases works
  · have positive : 0 < job.budget bucket := by simp at agrees; omega
    let new := Function.update job.budget bucket (job.budget bucket - 1)
    have eqsum : (∑ b ∈ (Finset.univ : Finset (Fin K)).erase bucket, new b) =
        ∑ b ∈ (Finset.univ : Finset (Fin K)).erase bucket, job.budget b := by
      apply Finset.sum_congr rfl
      intro b hb
      simp [new, (Finset.mem_erase.mp hb).1]
    change job.remaining + (∑ b, new b) + 1 = job.remaining + ∑ b, job.budget b
    rw [← Finset.sum_erase_add _ new (Finset.mem_univ bucket),
      ← Finset.sum_erase_add _ job.budget (Finset.mem_univ bucket), eqsum]
    have atBucket : new bucket = job.budget bucket - 1 := by simp [new]
    omega
  · change job.remaining - 1 + (∑ b, job.budget b) + 1 =
      job.remaining + ∑ b, job.budget b
    omega

/-- A job completing one definite action per live slot cannot remain
unfinished past the length of its window, if its total initial budget and
work equal that length. -/
theorem cmsJob_complete_of_ticks {K n : ℕ} (state : ℕ → CMSJobState K)
    (initial : (state 0).total = n)
    (advance : ∀ t < n, 0 < (state t).remaining → ∃ bucket works,
      (works = true ↔ (state t).budget bucket = 0) ∧
      state (t + 1) = (state t).tick bucket works)
    (finished : ∀ t < n, (state t).remaining = 0 → (state (t + 1)).remaining = 0) :
    (state n).remaining = 0 := by
  have monotoneFromZero (t : ℕ) (ht : t ≤ n) :
      (state t).total + t ≤ n ∨ (state t).remaining = 0 := by
    induction t with
    | zero => exact Or.inl (by simpa using initial.le)
    | succ t ih =>
      have ht' : t < n := ht
      by_cases hzero : (state t).remaining = 0
      · exact Or.inr (finished t ht' hzero)
      · have hpos := Nat.pos_of_ne_zero hzero
        obtain ⟨bucket, works, hagree, hstep⟩ := advance t ht' hpos
        have htick := (state t).tick_total bucket works hpos hagree
        rw [← hstep] at htick
        have hprior := (ih ht'.le).resolve_right hzero
        exact Or.inl (by omega)
  rcases monotoneFromZero n le_rfl with h | h
  · have hle : (state n).remaining ≤ (state n).total := Nat.le_add_right _ _
    omega
  · exact h


/-- The successful working ranks are precisely the successive ranks
starting at the already-used count. -/
theorem cmsDispatch_working_ranks {J : Type} {K : ℕ} (state : J → CMSJobState K)
    (jobs : List J) (used : ℕ) {actions : List (CMSAction J K)}
    (h : cmsDispatch state jobs used = some actions) :
    ((actions.filter CMSAction.works).map fun a => a.bucket.val) =
      List.range' used (actions.filter CMSAction.works).length := by
  induction jobs generalizing used actions with
  | nil =>
    have he : actions = [] := by simpa [cmsDispatch] using h.symm
    simp [he]
  | cons j js ih =>
    rw [cmsDispatch] at h
    split at h
    · rename_i hvalid
      let bucket : Fin K := ⟨used, hvalid⟩
      by_cases hz : (state j).budget bucket = 0
      · rw [ite_eq_left hz] at h
        split at h
        · obtain ⟨tail, htail, he⟩ := Option.map_eq_some_iff.mp h
          subst actions
          simp only [List.filter_cons, ite_true, List.map_cons, List.length_cons]
          exact congrArg (used :: ·) (ih (used + 1) htail)
        · simp at h
      · rw [ite_eq_right hz] at h
        obtain ⟨tail, htail, he⟩ := Option.map_eq_some_iff.mp h
        subst actions
        simpa only [List.filter_cons, Bool.false_eq_true, ite_false] using ih used htail
    · simp at h

/-- Failure exposes the prefix that successfully occupied every allowed
machine and a subsequent job with zero budget on the forbidden rank. -/
theorem cmsDispatch_none_overflow {J : Type} {K : ℕ}
    (state : J → CMSJobState K) (jobs : List J) (used : ℕ) (hused : used < K)
    (h : cmsDispatch state jobs used = none) :
    ∃ (before : List J) (job : J) (after : List J) (actions : List (CMSAction J K)),
      jobs = before ++ job :: after ∧ cmsDispatch state before used = some actions ∧
      used + (actions.filter CMSAction.works).length = K - 1 ∧
      (state job).budget ⟨K - 1, by omega⟩ = 0 := by
  induction jobs generalizing used with
  | nil => simp [cmsDispatch] at h
  | cons j js ih =>
    rw [cmsDispatch, dite_eq_left hused] at h
    let bucket : Fin K := ⟨used, hused⟩
    by_cases hz : (state j).budget bucket = 0
    · rw [ite_eq_left hz] at h
      by_cases har : used + 1 < K
      · rw [ite_eq_left har] at h
        have htail : cmsDispatch state js (used + 1) = none := Option.map_eq_none_iff.mp h
        obtain ⟨before, job, after, acts, he, hdisp, hcount, hbudget⟩ := ih (used + 1) har htail
        refine ⟨j :: before, job, after, ⟨j, bucket, true⟩ :: acts, by simp [he], ?_, ?_, hbudget⟩
        · rw [cmsDispatch, dite_eq_left hused, ite_eq_left hz, ite_eq_left har, hdisp]
          rfl
        · simp only [List.filter_cons, ite_true, List.length_cons]
          omega
      · have he : bucket = (⟨K - 1, by omega⟩ : Fin K) :=
          Fin.ext (by change used = K - 1; omega)
        refine ⟨[], j, js, [], rfl, rfl, by simp; omega, ?_⟩
        rw [← he]
        exact hz
    · rw [ite_eq_right hz] at h
      have htail : cmsDispatch state js used = none := Option.map_eq_none_iff.mp h
      obtain ⟨before, job, after, acts, he, hdisp, hcount, hbudget⟩ := ih used hused htail
      refine ⟨j :: before, job, after, ⟨j, bucket, false⟩ :: acts, by simp [he], ?_, hcount, hbudget⟩
      rw [cmsDispatch, dite_eq_left hused, ite_eq_right hz, hdisp]
      rfl


/-- A job can reach a rank only after every smaller rank in the scan is
occupied by a job that appeared earlier in the priority order. -/
theorem cmsDispatch_smallerRank_works {J P : Type} [LinearOrder P] {K : ℕ}
    (state : J → CMSJobState K) (priority : J → P) (jobs : List J)
    (ordered : jobs.Pairwise (fun x y => priority y < priority x))
    (used : ℕ) {actions : List (CMSAction J K)}
    (h : cmsDispatch state jobs used = some actions)
    {a : CMSAction J K} (ha : a ∈ actions) {rank : ℕ} (hlo : used ≤ rank)
    (hhi : rank < a.bucket.val) :
    ∃ b ∈ actions, b.works = true ∧ b.bucket.val = rank ∧ priority a.job < priority b.job := by
  induction jobs generalizing used actions with
  | nil =>
    have he : actions = [] := by simpa [cmsDispatch] using h.symm
    simp [he] at ha
  | cons j js ih =>
    obtain ⟨hpriority, htailOrdered⟩ := List.pairwise_cons.mp ordered
    rw [cmsDispatch] at h
    split at h
    · rename_i hvalid
      let bucket : Fin K := ⟨used, hvalid⟩
      by_cases hz : (state j).budget bucket = 0
      · rw [ite_eq_left hz] at h
        split at h
        · obtain ⟨tail, htail, he⟩ := Option.map_eq_some_iff.mp h
          subst actions
          rcases List.mem_cons.mp ha with he | ha
          · subst a
            change rank < used at hhi
            omega
          · by_cases he : used = rank
            · have hmap := (cmsDispatch_spec state js (used + 1) htail).1
              have haJob : a.job ∈ js := hmap ▸ List.mem_map_of_mem ha
              exact ⟨⟨j, bucket, true⟩, List.mem_cons_self, rfl, he, hpriority _ haJob⟩
            · obtain ⟨b, hb, hinfo⟩ := ih htailOrdered (used + 1) htail ha (by omega)
              exact ⟨b, List.mem_cons_of_mem _ hb, hinfo⟩
        · simp at h
      · rw [ite_eq_right hz] at h
        obtain ⟨tail, htail, he⟩ := Option.map_eq_some_iff.mp h
        subst actions
        rcases List.mem_cons.mp ha with he | ha
        · subst a
          change rank < used at hhi
          omega
        · obtain ⟨b, hb, hinfo⟩ := ih htailOrdered used htail ha hlo
          exact ⟨b, List.mem_cons_of_mem _ hb, hinfo⟩
    · simp at h

/-- Exact bookkeeping at a single rank. Each charged slot consumes a
positive integral budget, and other slots keep that budget unchanged. -/
theorem budget_add_charges (budget : ℕ → ℕ) (charged : ℕ → Bool)
    (step : ∀ t, budget (t + 1) + (if charged t then 1 else 0) = budget t)
    (t : ℕ) : budget t + (List.range t).countP charged = budget 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.countP_append]
    have h := step t
    cases ht : charged t <;> simp [ht] at h ⊢ <;> omega

/-- Once a rank has been used to process a job, all integer charges for
that job and rank are already in the past. -/
theorem charge_lt_depleted (budget : ℕ → ℕ) (charged : ℕ → Bool)
    (step : ∀ t, budget (t + 1) + (if charged t then 1 else 0) = budget t)
    {t z : ℕ} (ht : charged t = true) (hz : budget z = 0) : t < z := by
  have hm : Antitone budget := antitone_nat_of_succ_le (fun k => by
    have ht' := step k
    omega)
  by_contra! hle
  have h := hm hle
  have hpos := step t
  simp [ht] at hpos
  omega

end PLTR.OnlineSlack

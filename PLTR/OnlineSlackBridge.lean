import PLTR.OnlineSlackNamed

namespace PLTR.OnlineSlack

/-- Rename a dispatch action without changing its virtual rank or whether
it processes work. -/
def CMSAction.rename {A B : Type} {K : ℕ} (f : A → B) (a : CMSAction A K) : CMSAction B K :=
  ⟨f a.job, a.bucket, a.works⟩

theorem cmsDispatch_map {A B : Type} {K : ℕ} (f : A → B)
    (state : B → CMSJobState K) (jobs : List A) (used : ℕ) :
    (cmsDispatch (state ∘ f) jobs used).map (List.map (CMSAction.rename f)) =
      cmsDispatch state (jobs.map f) used := by
  induction jobs generalizing used with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, cmsDispatch, Function.comp_apply]
    split
    · split
      · split <;> simp only [Option.map_none, Option.map_map]
        rw [← ih (used + 1), Option.map_map]
        rfl
      · simp only [Option.map_map]
        rw [← ih used, Option.map_map]
        rfl
    · rfl

end PLTR.OnlineSlack

namespace PLTR.Online

open OnlineSlack

private noncomputable def indexedRoster {K : ℕ} (J : Input) (t : ℕ)
    (state : Task → CMSJobState K) : List (Fin J.card) :=
  (namedCMSRoster J t state).attach.map fun j =>
    J.equivFin ⟨j.val, (namedCMSRoster_mem.mp j.property).1⟩

private theorem indexedRoster_eq {K : ℕ} (J : Input) (t : ℕ) (state : Task → CMSJobState K) :
    (indexedRoster J t state).map (taskOf J) = namedCMSRoster J t state := by
  unfold indexedRoster
  rw [List.map_map]
  have he : taskOf J ∘ (fun j : {x // x ∈ namedCMSRoster J t state} =>
      J.equivFin ⟨j.val, (namedCMSRoster_mem.mp j.property).1⟩) = Subtype.val := by
    funext j
    simp [taskOf]
  rw [he]
  exact (List.attach_map_val (l := namedCMSRoster J t state) (f := id)).trans (List.map_id _)

private noncomputable def indexedResult (K : ℕ) (J : Input) (t : ℕ) :
    Option (List (CMSAction (Fin J.card) K)) :=
  cmsDispatch (namedCMSState K J t ∘ taskOf J) (indexedRoster J t (namedCMSState K J t)) 0

private theorem indexedResult_eq (K : ℕ) (J : Input) (t : ℕ) :
    (indexedResult K J t).map (List.map (CMSAction.rename (taskOf J))) =
      namedCMSResult J t (namedCMSState K J t) := by
  rw [indexedResult, cmsDispatch_map, indexedRoster_eq]
  rfl

private noncomputable def indexedActions (K : ℕ) (J : Input) (t : ℕ) :
    List (CMSAction (Fin J.card) K) :=
  (indexedResult K J t).getD []

private theorem indexedActions_eq (K : ℕ) (J : Input) (t : ℕ) :
    (indexedActions K J t).map (CMSAction.rename (taskOf J)) = namedCMSActions K J t := by
  unfold indexedActions namedCMSActions
  rw [← indexedResult_eq]
  cases indexedResult K J t <;> rfl

private theorem indexedRoster_named_mem {K : ℕ} {J : Input} {t : ℕ}
    {state : Task → CMSJobState K} {j : Fin J.card} (hj : j ∈ indexedRoster J t state) :
    taskOf J j ∈ namedCMSRoster J t state := by
  rw [← indexedRoster_eq J t state]
  exact List.mem_map_of_mem hj

private theorem indexedRoster_ordered {K : ℕ} (J : Input) (t : ℕ) (state : Task → CMSJobState K) :
    (indexedRoster J t state).Pairwise (fun a b => cmsPriority (taskOf J b) < cmsPriority (taskOf J a)) := by
  apply (List.pairwise_map (f := taskOf J) (R := fun x y => cmsPriority y < cmsPriority x)).mp
  rw [indexedRoster_eq]
  exact namedCMSRoster_ordered _ _ _

private theorem indexed_charge_eq {J H K m hm} (t : Fin (H + 1)) (j : Fin J.card) (i : Fin K) :
    cmsCharged (I := roundedInstance (encodeInstance J H m hm) K (fun _ => true))
      (fun u => indexedActions K J u.val) j i t.val =
      (namedCMSActions K J t.val).any
        (fun a => a.job == taskOf J j && a.bucket == i && !a.works) := by
  apply Bool.eq_iff_iff.mpr
  let u : Slot (roundedInstance (encodeInstance J H m hm) K (fun _ => true)) := t
  rw [cmsCharged_at_slot (I := roundedInstance (encodeInstance J H m hm) K (fun _ => true))
    (fun x => indexedActions K J x.val) j i u]
  rw [← indexedActions_eq, List.any_eq_true]
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl, hr, hn⟩
    exact ⟨a.rename (taskOf J), ⟨a, ha, rfl⟩, ⟨rfl, hr⟩, hn⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, ⟨hj, hr⟩, hn⟩
    exact ⟨a, ha, taskOf_injective J hj, hr, hn⟩

def taskWindowLength (j : Task) : ℕ := j.deadline - j.release

private theorem encoded_laxity {J H m hm} (valid : Valid J) (ends : EndsBy J H) (j : Fin J.card) :
    laxity (encodeInstance J H m hm) j = taskLaxity (taskOf J j) := by
  unfold laxity taskLaxity
  rw [encoded_window_card valid ends]

private theorem virtual_laxity {J H m hm K} (valid : Valid J) (ends : EndsBy J H) (j : Fin J.card) :
    laxity (roundedInstance (encodeInstance J H m hm) K (fun _ => true)) j =
      roundedLaxity K (taskLaxity (taskOf J j)) := by
  rw [laxity_roundedInstance _ _ _ rfl, encoded_laxity valid ends]

/-- An online execution of the large-slack very-tight subclass has no
forbidden dispatch. The offline encoding appears only in the proof. -/
theorem namedCMS_ne_none {J : Input} {H m : ℕ} (hm : 0 < m)
    (valid : Valid J) (ends : EndsBy J H) {s : Assignment} (serves : Serves J H s) (fits : Fits H m s)
    (tight : ∀ j ∈ J, (12 * m) * taskLaxity j ≤ taskWindowLength j)
    (large : ∀ j ∈ J, 128 * (12 * m) ≤ taskLaxity j) :
    ∀ t ≤ H, namedCMSResult J t (namedCMSState (128 * (12 * m)) J t) ≠ none := by
  classical
  let M := 12 * m
  let K := 128 * M
  let original := encodeInstance J H m hm
  let virtual := roundedInstance original K (fun _ => true)
  have hM : 12 ≤ M := by dsimp [M]; omega
  have hK : 0 < K := by dsimp [K]; omega
  have htight (j : Fin J.card) : M * laxity original j ≤ (window original j).card := by
    rw [encoded_laxity valid ends, encoded_window_card valid ends]
    exact tight _ (taskOf_mem J _)
  have hlarge (j : Fin J.card) : K ≤ laxity original j := by
    rw [encoded_laxity valid ends]
    exact large _ (taskOf_mem J _)
  obtain ⟨ss, hs⟩ := encode_feasible hm valid ends serves fits
  have halfTight (j : Job original) : (window original j).card ≤ 2 * original.volume j := by
    have hw := feasible_volume_le_window hs j
    have hh := (Nat.mul_le_mul_right (laxity original j) (show 2 ≤ M by omega)).trans (htight j)
    unfold laxity at hh
    omega
  obtain ⟨vs, hv⟩ := roundedInstance_feasible hs hK (fun _ => true) (fun j _ => halfTight j)
    (fun j _ => hlarge j)
  intro t ht bad
  let badSlots : Finset (Slot virtual) := Finset.univ.filter fun x =>
    namedCMSResult J x.val (namedCMSState K J x.val) = none
  have hne : badSlots.Nonempty :=
    ⟨⟨t, Nat.lt_succ_of_le ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩⟩
  let failure := badSlots.min' hne
  have hfailure := (Finset.mem_filter.mp (badSlots.min'_mem hne)).2
  have prior (u : Slot virtual) (hu : u < failure) :
      namedCMSResult J u.val (namedCMSState K J u.val) ≠ none := by
    intro h
    exact (not_lt_of_ge (badSlots.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) hu
  have vl (j : Job virtual) : laxity virtual j = roundedLaxity K (taskLaxity (taskOf J j)) :=
    virtual_laxity valid ends j
  have budgetEq (j : Job virtual) :
      laxity virtual j / K = taskLaxity (taskOf J j) / K := by
    rw [vl j]
    unfold roundedLaxity
    rw [Nat.mul_div_cancel_left _ hK]
  let tr : CMSFailureTrace virtual K failure CMSPriority :=
    { priority := cmsPriority ∘ taskOf J
      release_mono := by
        intro j x h
        have h' := release_le_of_cmsPriority_le h
        exact min_le_min h' le_rfl
      state := fun n => namedCMSState K J n ∘ taskOf J
      jobs := fun u => indexedRoster J u.val (namedCMSState K J u.val)
      actions := fun u => indexedActions K J u.val
      order := fun u _ => indexedRoster_ordered J u.val _
      eligible := by
        intro u _ j hj
        have he := namedCMSRoster_mem.mp (indexedRoster_named_mem hj)
        change u ∈ window (roundedInstance original K (fun _ => true)) j
        rw [roundedInstance_window original K (fun _ => true) j]
        exact (encoded_window_iff (hm := hm) valid ends j u).mpr ⟨he.2.1, he.2.2.1⟩
      enough := by
        intro u _ j _
        rw [vl j]
        have h : 1 ≤ taskLaxity (taskOf J j) / K :=
          (Nat.le_div_iff_mul_le hK).mpr (by simpa using large _ (taskOf_mem J j))
        unfold roundedLaxity
        simpa using Nat.mul_le_mul_left K (show 1 ≤ taskLaxity (taskOf J j) / K from h)
      divisible := by
        intro _ _ j _
        rw [vl j]
        simp [roundedLaxity]
      success := by
        intro u hu
        change indexedResult K J u.val = some (indexedActions K J u.val)
        have e := indexedResult_eq K J u.val
        cases h : indexedResult K J u.val with
        | none => exact False.elim (prior u hu (by simpa [h] using e.symm))
        | some acts => simp [indexedActions, h]
      overflow := by
        change indexedResult K J failure.val = none
        exact Option.map_eq_none_iff.mp ((indexedResult_eq K J failure.val).trans hfailure)
      initial := by
        intro j i
        change taskLaxity (taskOf J j) / K = laxity virtual j / K
        exact (budgetEq j).symm
      charge_step := by
        intro n hn j i
        let u : Slot virtual := ⟨n, hn.trans failure.isLt⟩
        have h := indexed_charge_eq (J := J) (K := K) (m := m) (hm := hm) u j i
        change (namedCMSState K J (n + 1) (taskOf J j)).budget i +
          (if cmsCharged (I := roundedInstance (encodeInstance J H m hm) K (fun _ => true))
            (fun x => indexedActions K J x.val) j i n then 1 else 0) =
          (namedCMSState K J n (taskOf J j)).budget i
        dsimp [u] at h
        erw [h]
        exact namedCMSState_budget_step (taskOf J j) i }
  apply tr.impossible hv M (by rfl) hM
  intro _ _ j _
  have ww : window virtual j = window original j := roundedInstance_window _ _ _ _
  change M * laxity virtual j ≤ (window virtual j).card
  rw [vl j, ww]
  have hh := htight j
  rw [show laxity original j = taskLaxity (taskOf J j) from encoded_laxity valid ends j] at hh
  exact (Nat.mul_le_mul_left _ (roundedLaxity_le _ _)).trans hh

end PLTR.Online

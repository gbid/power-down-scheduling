import PLTR.OnlineSlackDilation
import PLTR.CutCriterion
import PLTR.Greedy

open scoped BigOperators

namespace PLTR.OnlineSlack

/-- A job's available idle slots. The release and deadline in the model
are inclusive, so this uses the cardinality of its eligible window. -/
def laxity (I : Instance) (j : Job I) : ℕ :=
  (window I j).card - I.volume j

/-- Round the idle budget down to a multiple of the number of subbudgets. -/
def roundedLaxity (K slack : ℕ) : ℕ := K * (slack / K)

theorem roundedLaxity_le (K slack : ℕ) : roundedLaxity K slack ≤ slack := by
  have he := Nat.mod_add_div slack K
  unfold roundedLaxity
  omega

theorem self_le_twice_roundedLaxity {K slack : ℕ} (hK : 0 < K) (hslack : K ≤ slack) :
    slack ≤ 2 * roundedLaxity K slack := by
  have hdiv : 1 ≤ slack / K :=
    (Nat.le_div_iff_mul_le hK).mpr (by simpa using hslack)
  have hprod : K ≤ roundedLaxity K slack := by
    simpa [roundedLaxity] using Nat.mul_le_mul_left K hdiv
  have hmod := Nat.mod_lt slack hK
  have he : slack % K + roundedLaxity K slack = slack := Nat.mod_add_div slack K
  omega

/-- Preserve the release/deadline windows while inflating the processing
of selected jobs. Nonselected jobs have zero processing in this instance. -/
def roundedInstance (I : Instance) (K : ℕ) (selected : Job I → Bool) : Instance where
  jobs := I.jobs
  lastSlot := I.lastSlot
  processors := 12 * I.processors
  processors_pos := Nat.mul_pos (by decide) I.processors_pos
  release := I.release
  deadline := I.deadline
  volume j := if selected j then (window I j).card - roundedLaxity K (laxity I j) else 0

@[simp] theorem roundedInstance_window (I : Instance) (K : ℕ) (selected : Job I → Bool)
    (j : Job I) : window (roundedInstance I K selected) j = window I j := rfl

theorem feasible_volume_le_window {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) (j : Job I) : I.volume j ≤ (window I j).card := by
  have hbound := h.volumeIn_le_possible j Finset.univ
  simpa [volumeIn, h.meetsVolume, possible] using hbound

/-- Inflating a selected job never removes real work. -/
theorem volume_le_rounded {I : Instance} {b : Bounds I} {s : Schedule I}
    (h : Feasible I b s) (K : ℕ) (selected : Job I → Bool) {j : Job I}
    (hj : selected j = true) :
    I.volume j ≤ (roundedInstance I K selected).volume j := by
  have hwin := feasible_volume_le_window h j
  have hr := roundedLaxity_le K (laxity I j)
  simp only [roundedInstance, hj, ite_true]
  unfold laxity at hr ⊢
  omega

/-- The actual idle budget of a selected virtual job splits into `K`
equal integer portions. -/
theorem laxity_roundedInstance (I : Instance) (K : ℕ) (selected : Job I → Bool)
    {j : Job I} (hj : selected j = true) :
    laxity (roundedInstance I K selected) j = roundedLaxity K (laxity I j) := by
  have hr := (roundedLaxity_le K (laxity I j)).trans (Nat.sub_le _ _)
  simp only [laxity, roundedInstance_window]
  change (window I j).card - (if selected j = true then
    (window I j).card - roundedLaxity K (laxity I j) else 0) = _
  rw [ite_eq_left hj]
  change (window I j).card - ((window I j).card - roundedLaxity K (laxity I j)) =
    roundedLaxity K (laxity I j)
  omega

theorem window_eq_span (I : Instance) (j : Job I) :
    window I j = span (I.release j, I.deadline j) := by
  ext t
  simp [span, Instance.eligible]

private theorem forced_comparison (L p slack a d a' d' : ℕ)
    (hp : p ≤ L) (htight : L ≤ 2 * p) (hslack : L - p ≤ 2 * slack)
    (hmark : d + a = L) (hdil : d' + a' = L) (hlocal : min (2 * a) L ≤ a') :
    L - slack - d ≤ 2 * (p - d') := by
  by_cases hsmall : 2 * a ≤ L
  · rw [min_eq_left hsmall] at hlocal
    omega
  · rw [min_eq_right (Nat.le_of_not_ge hsmall)] at hlocal
    omega

/-- For each selected tight job, forcing work into a query set after
rounding costs at most twice the work forced into its dilation before rounding. -/
theorem forced_roundedInstance_le {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) {K : ℕ} (hK : 0 < K) (selected : Job I → Bool)
    (tight : ∀ j, selected j = true → (window I j).card ≤ 2 * I.volume j)
    (enough : ∀ j, selected j = true → K ≤ laxity I j)
    (j : Job I) (Q : Finset (Slot I)) :
    forced (roundedInstance I K selected) j Q ≤ 2 * forced I j (dilate Q) := by
  by_cases hj : selected j = true
  · have hvol := feasible_volume_le_window hs j
    have hround := self_le_twice_roundedLaxity hK (enough j hj)
    have hlocal := dilate_inter_span_card_ge Q (I.release j, I.deadline j)
    rw [← window_eq_span] at hlocal
    have hmark := Finset.card_sdiff_add_card_inter (window I j) Q
    have hdil := Finset.card_sdiff_add_card_inter (window I j) (dilate Q)
    rw [Finset.inter_comm (window I j) Q] at hmark
    rw [Finset.inter_comm (window I j) (dilate Q)] at hdil
    have htight := tight j hj
    unfold forced
    rw [roundedInstance_window]
    rw [show (roundedInstance I K selected).volume j = (window I j).card -
      roundedLaxity K (laxity I j) by simp [roundedInstance, hj]]
    exact forced_comparison _ _ _ _ _ _ _ hvol htight hround hmark hdil hlocal
  · simp [forced, roundedInstance, hj]

/-- The rounded virtual jobs are feasible on at most twelve times the
original machine count. The proof checks all ordinary flow cuts. -/
theorem roundedInstance_feasible {I : Instance} {b : Bounds I} {s : Schedule I}
    (hs : Feasible I b s) {K : ℕ} (hK : 0 < K) (selected : Job I → Bool)
    (tight : ∀ j, selected j = true → (window I j).card ≤ 2 * I.volume j)
    (enough : ∀ j, selected j = true → K ≤ laxity I j) :
    Greedy.Possible (Greedy.initialBounds (roundedInstance I K selected)) := by
  apply (feasible_iff_cut_conditions (roundedInstance I K selected) _).mpr
  intro Q
  constructor
  · have base := (hs.cut_conditions (dilate Q)).1
    have upper : (∑ t ∈ dilate Q, b.upper t) ≤ (dilate Q).card * I.processors := by
      simpa using (Finset.sum_le_sum (s := dilate Q)
        (fun t _ => b.withinProcessors t))
    have marked := dilate_card_le Q
    calc
      (∑ j, forced (roundedInstance I K selected) j Q) ≤
          ∑ j, 2 * forced I j (dilate Q) :=
        Finset.sum_le_sum fun j _ => forced_roundedInstance_le hs hK selected tight enough j Q
      _ = 2 * (∑ j, forced I j (dilate Q)) := (Finset.mul_sum ..).symm
      _ ≤ 2 * ((dilate Q).card * I.processors) :=
        Nat.mul_le_mul_left _ (base.trans upper)
      _ ≤ 2 * ((6 * Q.card) * I.processors) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ marked)
      _ = ∑ t ∈ Q, (Greedy.initialBounds (roundedInstance I K selected)).upper t := by
        simp [Greedy.initialBounds, roundedInstance, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]; omega
  · simp [Greedy.initialBounds]

end PLTR.OnlineSlack

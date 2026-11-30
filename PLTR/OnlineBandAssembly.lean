import PLTR.OnlineDoubling
import PLTR.OnlineBandsEDF
import PLTR.OnlineBandBound
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace PLTR.Online

inductive SlackBand
  | loose
  | middle (index : ℕ)
  | tight
  deriving DecidableEq

def bandThreshold (i : ℕ) : ℕ := 8 ^ (2 ^ i)

def middleIndex (j : Task) : ℕ :=
  let width := j.deadline - j.release
  let slack := width - j.demand
  Nat.log 2 (Nat.log 8 (width / slack))

/-- Classify once from the job fields and the permanent pool's capacity. -/
def slackBand (m : ℕ) (j : Task) : SlackBand :=
  let width := j.deadline - j.release
  let slack := width - j.demand
  if 8 * j.demand ≤ 7 * width then .loose
  else if (12 * m) * slack ≤ width then .tight
  else .middle (middleIndex j)

theorem bandThreshold_ge_eight (i : ℕ) : 8 ≤ bandThreshold i := by
  unfold bandThreshold
  have h : 1 ≤ (2 : ℕ)^i := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  simpa using Nat.pow_le_pow_right (n := 8) (by decide) h

theorem slackBand_loose {m : ℕ} {j : Task} (h : slackBand m j = .loose) :
    8 * j.demand ≤ 7 * (j.deadline - j.release) := by
  dsimp only [slackBand] at h
  split at h
  · assumption
  · split at h <;> contradiction

theorem slackBand_tight {m : ℕ} {j : Task} (h : slackBand m j = .tight) :
    (12*m) * (j.deadline - j.release - j.demand) ≤ j.deadline - j.release := by
  dsimp only [slackBand] at h
  split at h
  · contradiction
  · split at h
    · assumption
    · contradiction

private theorem middle_conditions {m i : ℕ} {j : Task}
    (h : slackBand m j = .middle i) :
    ¬ 8 * j.demand ≤ 7 * (j.deadline - j.release) ∧
      ¬ (12*m) * (j.deadline - j.release - j.demand) ≤ j.deadline - j.release ∧
      i = middleIndex j := by
  dsimp only [slackBand] at h
  split at h
  · contradiction
  · rename_i loose
    split at h
    · contradiction
    · rename_i tight
      exact ⟨loose, tight, (SlackBand.middle.inj h).symm⟩

theorem slackBand_middle {m i : ℕ} {j : Task} (valid : j.release + j.demand ≤ j.deadline)
    (member : slackBand m j = .middle i) :
    j.deadline-j.release ≤ (bandThreshold i)^2*(j.deadline-j.release-j.demand) ∧
      (bandThreshold i)*(j.deadline-j.release-j.demand) ≤ j.deadline-j.release := by
  obtain ⟨nloose, ntight, iEq⟩ := middle_conditions member
  let w := j.deadline-j.release
  let s := w-j.demand
  let r := w / s
  let ell := Nat.log 8 r
  have sum : w = j.demand + s := by omega
  have tight : w < (12*m)*s := lt_of_not_ge ntight
  have pos : 0 < s := by
    by_contra! h
    have eq : s = 0 := by omega
    simp [eq] at tight
  have loose : 8*s < w := by
    change ¬ 8 * j.demand ≤ 7*w at nloose
    omega
  have r8 : 8 ≤ r := (Nat.le_div_iff_mul_le pos).mpr loose.le
  have ellPos : 0 < ell := Nat.log_pos (by decide) r8
  have lLow : (2 : ℕ)^i ≤ ell := by
    rw [iEq]
    exact Nat.pow_log_le_self 2 ellPos.ne'
  have lHi : ell + 1 ≤ (2 : ℕ)^(i+1) := by
    rw [iEq]
    exact Nat.lt_pow_succ_log_self (by decide) ell
  have rLow : bandThreshold i ≤ r :=
    (Nat.pow_le_pow_right (by decide) lLow).trans
      (Nat.pow_log_le_self 8 (Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : 0 < 8) r8)).ne')
  have rHi : r < (bandThreshold i)^2 := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 8) r).trans_le
      (Nat.pow_le_pow_right (by decide) lHi)
    unfold bandThreshold
    rw [← pow_mul, ← pow_succ 2 i]
    exact h
  exact ⟨((Nat.div_lt_iff_lt_mul pos).mp rHi).le, (Nat.le_div_iff_mul_le pos).mp rLow⟩

/-- The number of middle indices that can occur at this demand and capacity.
Taking logarithms twice tracks the doubly exponential slack thresholds. -/
def middleBandCount (m pMax : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 8 (12 * (min m pMax + 1))) + 1

theorem middleBandCount_mono {m m' p p' : ℕ} (mm : m ≤ m') (pp : p ≤ p') :
    middleBandCount m p ≤ middleBandCount m' p' :=
  Nat.succ_le_succ (Nat.log_mono_right (Nat.log_mono_right
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (min_le_min mm pp)))))

/-- Comparison with a base-two logarithm of a logarithm of the smaller
parameter, including the rounding factor from the unknown-capacity pools. -/
theorem middleBandCount_le_loglog (m p : ℕ) :
    middleBandCount (2*m) p ≤ Nat.log 2 (Nat.log 2 (2 + min m p)) + 4 := by
  have logPow (x : ℕ) (hx : x ≠ 0) (i : ℕ) :
      Nat.log 2 (x * 2^i) = Nat.log 2 x + i := by
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Nat.mul_assoc,
        Nat.log_mul_base (by decide) (Nat.mul_ne_zero hx (pow_ne_zero _ (by decide))), ih,
        Nat.add_assoc]
  let x := 2 + min m p
  have x2 : 2 ≤ x := by omega
  have xPos : x ≠ 0 := by omega
  have mini : min (2*m) p ≤ 2 * min m p := by
    rcases le_total m p with h | h
    · rw [min_eq_left h]
      exact min_le_left _ _
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by omega)
  have scale : 12 * (min (2*m) p + 1) ≤ x * 2^5 := by
    change 12 * (min (2*m) p + 1) ≤ x * 32
    omega
  have inner : Nat.log 8 (12 * (min (2*m) p + 1)) ≤ Nat.log 2 x + 5 := by
    rw [← logPow x xPos 5]
    exact (Nat.log_mono_right scale).trans (Nat.log_anti_left (by decide) (by decide))
  have lPos := Nat.log_pos (by decide : 1 < 2) x2
  have scaled : Nat.log 8 (12 * (min (2*m) p + 1)) ≤ Nat.log 2 x * 2^3 := by
    change _ ≤ Nat.log 2 x * 8
    omega
  have outer := Nat.log_mono_right (b := 2) scaled
  rw [logPow _ lPos.ne' 3] at outer
  unfold middleBandCount
  change _ ≤ Nat.log 2 (Nat.log 2 x) + 4
  omega

theorem slackBand_middle_index_lt {m i pMax : ℕ} {j : Task} (demand : j.demand ≤ pMax)
    (valid : j.release + j.demand ≤ j.deadline) (member : slackBand m j = .middle i) :
    i < middleBandCount m pMax := by
  obtain ⟨_, ntight, ie⟩ := middle_conditions member
  let w := j.deadline - j.release
  let s := w - j.demand
  have wEq : w = j.demand+s := by omega
  have tight : w < (12*m)*s := lt_of_not_ge ntight
  have pos : 0 < s := by
    by_contra! h
    have eq : s = 0 := by omega
    simp [eq] at tight
  have upperM : w/s ≤ 12*m := ((Nat.div_lt_iff_lt_mul pos).mpr tight).le
  have upperP : w/s ≤ pMax+1 := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_add, Nat.mul_one]
    have hm : pMax ≤ s*pMax := by
      simpa using Nat.mul_le_mul_right pMax pos
    omega
  have both : w/s ≤ 12 * (min m pMax + 1) := by
    rcases le_total m pMax with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  rw [ie]
  exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.log_mono_right both))

def bandJobs (m : ℕ) (J : Input) (c : SlackBand) : Input :=
  J.filter fun j => slackBand m j = c

def usedBands (m : ℕ) (J : Input) : Finset SlackBand :=
  J.image (slackBand m)

def bandAction (tight : ℕ → Policy Input) (m : ℕ) : SlackBand → Policy Input
  | .loose => edf (64*m)
  | .middle _ => sjf (41*m)
  | .tight => tight m

def bandPolicy (tight : ℕ → Policy Input) (m : ℕ) : Policy Input := fun t J =>
  (usedBands m J).biUnion fun c => bandAction tight m c t (bandJobs m J c)

/-- The very-tight component can be supplied independently of the other bands. -/
def TightCapacityPolicy (tight : ℕ → Policy Input) (quota : ℕ) : Prop :=
  ∀ m J H, 0 < m → Valid J → EndsBy J H → HasCapacity J m →
    (∀ j ∈ J, (12*m) * (j.deadline-j.release-j.demand) ≤ j.deadline-j.release) →
    Serves J H (execute (tight m) J) ∧ Fits H (quota*m) (execute (tight m) J)

def bandQuota (tight : ℕ) (m : ℕ) : SlackBand → ℕ
  | .loose => 64*m
  | .middle _ => 41*m
  | .tight => tight*m

private theorem band_plan {tight : ℕ → Policy Input} {quota : ℕ}
    (known : TightCapacityPolicy tight quota) {m H : ℕ} (positive : 0 < m)
    {J : Input} (valid : Valid J) (ends : EndsBy J H) (cap : HasCapacity J m) (c : SlackBand) :
    Serves (bandJobs m J c) H (execute (bandAction tight m c) (bandJobs m J c)) ∧
      Fits H (bandQuota quota m c) (execute (bandAction tight m c) (bandJobs m J c)) := by
  let jobs := bandJobs m J c
  have sub : jobs ⊆ J := Finset.filter_subset _ _
  have v := valid.subset sub
  have horizon := ends.subset sub
  have capacity := cap.subset sub
  have classified (j : Task) (hj : j ∈ jobs) : slackBand m j = c := (Finset.mem_filter.mp hj).2
  obtain ⟨s,hs,fit⟩ := capacity H horizon
  cases c with
  | loose =>
    exact ⟨edf_serves_loose v horizon hs fit positive (fun j hj => slackBand_loose (classified j hj)),
      by simpa [bandAction, bandQuota, edf, execute_priorityPolicy] using
        prioritySchedule_fits Task.deadline (64*m) jobs H⟩
  | middle i =>
    exact ⟨sjf_band_serves positive (bandThreshold_ge_eight i) v horizon hs fit
      (fun j hj => (slackBand_middle (v j hj).2 (classified j hj)).1)
      (fun j hj => (slackBand_middle (v j hj).2 (classified j hj)).2),
      by simpa [bandAction, bandQuota, sjf, execute_priorityPolicy] using
        prioritySchedule_fits Task.demand (41*m) jobs H⟩
  | tight =>
    exact known m jobs H positive v horizon capacity (fun j hj => slackBand_tight (classified j hj))


private theorem band_visible (m : ℕ) (J : Input) (t : ℕ) (c : SlackBand) :
    bandJobs m (visible J t) c = visible (bandJobs m J c) t := by
  ext j
  simp only [bandJobs, visible, Finset.mem_filter]
  tauto

private theorem execute_bandPolicy_eq {tight : ℕ → Policy Input} {quota : ℕ}
    (known : TightCapacityPolicy tight quota) {m H t : ℕ}
    (positive : 0 < m) {J : Input} (valid : Valid J) (ends : EndsBy J H)
    (cap : HasCapacity J m) (ht : t < H) :
    execute (bandPolicy tight m) J t =
      (usedBands m J).biUnion fun c => execute (bandAction tight m c) (bandJobs m J c) t := by
  ext j
  change j ∈ (usedBands m (visible J t)).biUnion _ ↔ _
  rw [Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨c,hc,hj⟩
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp hc
    refine ⟨c,Finset.mem_image.mpr ⟨k,(Finset.mem_filter.mp hk).1,eq⟩,?_⟩
    change j ∈ bandAction tight m c t (visible (bandJobs m J c) t)
    rwa [← band_visible]
  · rintro ⟨c,hc,hj⟩
    have e := (band_plan known positive valid ends cap c).1.eligible t ht j hj
    obtain ⟨hjJ, hc'⟩ := Finset.mem_filter.mp e.1
    have seen : j ∈ visible J t := Finset.mem_filter.mpr ⟨hjJ,e.2.1⟩
    refine ⟨c,Finset.mem_image.mpr ⟨j,seen,hc'⟩,?_⟩
    rwa [band_visible]

def maxDemand (J : Input) : ℕ := J.sup Task.demand

theorem maxDemand_mono : Monotone maxDemand := by
  intro A B sub
  exact Finset.sup_mono sub

/-- Only actual represented bands are used. This is a simple upper bound
for their summed quotas, including the two endpoint bands. -/
def bandLimit (quota m : ℕ) (J : Input) : ℕ :=
  (64 + quota + 41 * middleBandCount m (maxDemand J)) * m

theorem bandQuota_sum_le (quota m : ℕ) {J : Input} (v : Valid J) :
    (∑ c ∈ usedBands m J, bandQuota quota m c) ≤ bandLimit quota m J := by
  let mid := (Finset.range (middleBandCount m (maxDemand J))).image SlackBand.middle
  let all := insert SlackBand.loose (insert SlackBand.tight mid)
  have hL : SlackBand.loose ∉ mid := by simp [mid]
  have hT : SlackBand.tight ∉ mid := by simp [mid]
  have subset : usedBands m J ⊆ all := by
    intro c hc
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hc
    cases c with
    | loose => exact Finset.mem_insert_self ..
    | tight => exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    | middle i =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
        (slackBand_middle_index_lt (Finset.le_sup hj) (v j hj).2 eq), rfl⟩
  have injective : Function.Injective SlackBand.middle := fun _ _ => SlackBand.middle.inj
  have card : mid.card = middleBandCount m (maxDemand J) := by
    simp [mid, Finset.card_image_of_injective _ injective]
  have midSum : (∑ c ∈ mid, bandQuota quota m c) =
      middleBandCount m (maxDemand J) * (41*m) := by
    rw [← card]
    apply Finset.sum_const_nat
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    rfl
  refine (Finset.sum_le_sum_of_subset subset).trans ?_
  change (∑ c ∈ insert SlackBand.loose (insert SlackBand.tight mid), bandQuota quota m c) ≤ _
  rw [Finset.sum_insert (by simp [hL]), Finset.sum_insert hT, midSum]
  change 64*m + (quota*m + middleBandCount m (maxDemand J)*(41*m)) ≤
    (64 + quota + 41*middleBandCount m (maxDemand J))*m
  apply Nat.le_of_eq
  rw [add_mul, add_mul]
  ac_rfl

theorem bandPolicy_known {tight : ℕ → Policy Input} {quota : ℕ}
    (known : TightCapacityPolicy tight quota) :
    KnownCapacityPolicy (bandPolicy tight) (bandLimit quota) := by
  constructor
  · intro m J H positive valid ends cap
    constructor
    · intro t ht j hj
      rw [execute_bandPolicy_eq known positive valid ends cap ht] at hj
      obtain ⟨c,_,exec⟩ := Finset.mem_biUnion.mp hj
      have out := (band_plan known positive valid ends cap c).1.eligible t ht j exec
      exact ⟨(Finset.mem_filter.mp out.1).1,out.2⟩
    · intro j hj
      let c := slackBand m j
      have hc : c ∈ usedBands m J := Finset.mem_image_of_mem _ hj
      have member : j ∈ bandJobs m J c := Finset.mem_filter.mpr ⟨hj,rfl⟩
      rw [← (band_plan known positive valid ends cap c).1.volume j member]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      apply and_congr_right
      intro ht
      rw [execute_bandPolicy_eq known positive valid ends cap ht, Finset.mem_biUnion]
      constructor
      · rintro ⟨d,_,hd⟩
        have own := (band_plan known positive valid ends cap d).1.eligible t ht j hd
        have eq : c = d := (Finset.mem_filter.mp own.1).2
        simpa only [eq] using hd
      · exact fun h => ⟨c,hc,h⟩
  · intro m J H positive valid ends cap t ht
    rw [execute_bandPolicy_eq known positive valid ends cap ht]
    exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ =>
      (band_plan known positive valid ends cap c).2 t ht)).trans (bandQuota_sum_le quota m valid)

/-- The explicit two-parameter machine ratio after unknown-capacity doubling. -/
def bandMachineRate (quota m p : ℕ) : ℕ :=
  4 * (64 + quota + 41 * middleBandCount (2*m) p)

theorem bandMachineRate_mono {q m m' p p' : ℕ} (hm : m ≤ m') (hp : p ≤ p') :
    bandMachineRate q m p ≤ bandMachineRate q m' p' := by
  have h := middleBandCount_mono (Nat.mul_le_mul_left 2 hm) hp
  unfold bandMachineRate
  omega

theorem bandMachineRate_le_loglog (quota m p : ℕ) :
    bandMachineRate quota m p ≤
      4 * (64 + quota + 41 * (Nat.log 2 (Nat.log 2 (2 + min m p)) + 4)) := by
  have h := middleBandCount_le_loglog m p
  unfold bandMachineRate
  omega

noncomputable def unknownBandPolicy (tight : ℕ → Policy Input) : Policy Input :=
  doublingPolicy (bandPolicy tight)

theorem unknownBandPolicy_serves {tight : ℕ → Policy Input} {quota : ℕ}
    (known : TightCapacityPolicy tight quota) {J : Input} {H : ℕ}
    (v : Valid J) (e : EndsBy J H) :
    Serves J H (execute (unknownBandPolicy tight) J) :=
  doubling_serves (bandPolicy_known known) v e

theorem unknownBandPolicy_bound {tight : ℕ → Policy Input} {quota : ℕ}
    (known : TightCapacityPolicy tight quota) {J : Input} {H m t : ℕ}
    (v : Valid J) (e : EndsBy J H) {s : Assignment} (hs : Serves J H s)
    (hf : Fits H m s) (ht : t < H) :
    (execute (unknownBandPolicy tight) J t).card ≤ bandMachineRate quota m (maxDemand J) * m := by
  by_cases any : J.Nonempty
  · have capacity := hs.hasCapacity hf
    have positive := capacity.pos_of_nonempty v any
    apply doubling_card_adaptive (bandPolicy_known known) v e ht positive capacity
    intro i hi
    have two : (2 : ℕ)^i ≤ 2*m :=
      (Nat.pow_le_pow_right (by decide) (usedPools_le_clog capacity hi)).trans
        (pow_clog_two_le_twice positive)
    have demand : maxDemand (poolJobs J i) ≤ maxDemand J :=
      maxDemand_mono (fun _ hj => (mem_poolJobs.mp hj).1)
    unfold bandLimit
    apply Nat.mul_le_mul_right
    have h := middleBandCount_mono two demand
    omega
  · have empty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp any
    subst J
    simp [unknownBandPolicy, doublingPolicy, execute, visible, usedPools]

/-- A one-parameter specialization for the machine guarantee interface.
The sharper maximum-demand dependence is retained in the previous theorem. -/
theorem unknownBandPolicy_machineGuarantee {tight : ℕ → Policy Input} {quota : ℕ}
    (known : TightCapacityPolicy tight quota) :
    MachineGuarantee (fun m => (bandMachineRate quota m (2*m) : ℝ))
      (unknownBandPolicy tight) := by
  refine ⟨fun _ _ => unknownBandPolicy_serves known, ?_⟩
  intro J H v ends m s hs hf t ht
  have bound := unknownBandPolicy_bound known v ends hs hf ht
  have same : middleBandCount (2*m) (maxDemand J) ≤ middleBandCount (2*m) (2*m) := by
    unfold middleBandCount
    simp only [min_self]
    exact Nat.succ_le_succ (Nat.log_mono_right (Nat.log_mono_right
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (min_le_left _ _)))))
  have rate : bandMachineRate quota m (maxDemand J) ≤ bandMachineRate quota m (2*m) := by
    unfold bandMachineRate
    omega
  exact_mod_cast bound.trans (Nat.mul_le_mul_right m rate)

end PLTR.Online

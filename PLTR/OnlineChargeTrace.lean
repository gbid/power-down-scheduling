import PLTR.OnlineCharge
import PLTR.OnlineModel

open scoped BigOperators

namespace PLTR.Online

/-- A wake is indexed by its slot and its row in the prefix realization of a
powered-count trace. Each upward difference is a set of newly powered rows. -/
def wakeEvents (H : ℕ) (on : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range H).biUnion fun t => (Finset.Ico (previous on t) (on t)).image (fun row => (t, row))

@[simp] theorem mem_wakeEvents {H : ℕ} {on : ℕ → ℕ} {r : ℕ × ℕ} :
    r ∈ wakeEvents H on ↔ r.1 < H ∧ previous on r.1 ≤ r.2 ∧ r.2 < on r.1 := by
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨row, hrow, rfl⟩ := Finset.mem_image.mp h
    exact ⟨Finset.mem_range.mp ht, Finset.mem_Ico.mp hrow⟩
  · rintro ⟨ht, hl, hu⟩
    exact Finset.mem_biUnion.mpr ⟨r.1, Finset.mem_range.mpr ht,
      Finset.mem_image.mpr ⟨r.2, Finset.mem_Ico.mpr ⟨hl, hu⟩, rfl⟩⟩

@[simp] theorem card_wakeEvents (H : ℕ) (on : ℕ → ℕ) :
    (wakeEvents H on).card = wakes H on := by
  unfold wakeEvents wakes
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro t _
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Nat.card_Ico]
  · intro t _ u _ ne
    apply Finset.disjoint_left.mpr
    intro x ht hu
    obtain ⟨a, _, ea⟩ := Finset.mem_image.mp ht
    obtain ⟨b, _, eb⟩ := Finset.mem_image.mp hu
    exact ne (congrArg Prod.fst (ea.trans eb.symm))

private def IsStop (H : ℕ) (on : ℕ → ℕ) (r : ℕ × ℕ) (t : ℕ) : Prop :=
  r.1 < t ∧ (t = H ∨ on t ≤ r.2)

private instance (H : ℕ) (on : ℕ → ℕ) (r : ℕ × ℕ) : DecidablePred (IsStop H on r) :=
  fun _ => by unfold IsStop; infer_instance

private theorem stop_exists {H : ℕ} {on : ℕ → ℕ} {r : ℕ × ℕ}
    (hr : r ∈ wakeEvents H on) : ∃ t, IsStop H on r t :=
  ⟨H, (mem_wakeEvents.mp hr).1, Or.inl rfl⟩

/-- The actual maximal run beginning at a wake, with the horizon as its
exclusive end if the row remains powered. The dummy branch is never counted. -/
noncomputable def prefixRunSpan (H : ℕ) (on : ℕ → ℕ) (r : ℕ × ℕ) : ChargedRun := by
  classical
  exact if hr : r ∈ wakeEvents H on then
    ⟨r.1, Nat.find (stop_exists hr), (Nat.find_spec (stop_exists hr)).1⟩
  else ⟨0, 1, by decide⟩

private theorem span_eq {H : ℕ} {on : ℕ → ℕ} {r : ℕ × ℕ} (hr : r ∈ wakeEvents H on) :
    prefixRunSpan H on r =
      ⟨r.1, Nat.find (stop_exists hr), (Nat.find_spec (stop_exists hr)).1⟩ := by
  classical
  simp [prefixRunSpan, hr]

theorem prefixRunSpan_start {H : ℕ} {on : ℕ → ℕ} {r : ℕ × ℕ}
    (hr : r ∈ wakeEvents H on) : (prefixRunSpan H on r).start = r.1 := by rw [span_eq hr]

theorem prefixRunSpan_endsBy {H : ℕ} {on : ℕ → ℕ} {r : ℕ × ℕ}
    (hr : r ∈ wakeEvents H on) : (prefixRunSpan H on r).stop ≤ H := by
  rw [span_eq hr]
  exact Nat.find_min' (stop_exists hr) ⟨(mem_wakeEvents.mp hr).1, Or.inl rfl⟩

theorem prefixRunSpan_powered {H : ℕ} {on : ℕ → ℕ} {r : ℕ × ℕ}
    (hr : r ∈ wakeEvents H on) {t : ℕ} (ht : (prefixRunSpan H on r).contains t) :
    r.2 < on t := by
  rw [span_eq hr] at ht
  obtain ⟨hstart, hstop⟩ := ht
  rcases hstart.lt_or_eq with later | first
  · by_contra! off
    exact (Nat.find_min (stop_exists hr) hstop) ⟨later, Or.inr off⟩
  · rw [← first]
    exact (mem_wakeEvents.mp hr).2.2

theorem exists_prefixRunSpan {H : ℕ} {on : ℕ → ℕ} {t row : ℕ} (inside : t < H)
    (powered : row < on t) :
    ∃ r ∈ wakeEvents H on, r.2 = row ∧ (prefixRunSpan H on r).contains t := by
  classical
  let good (a : ℕ) := a ≤ t ∧ ∀ v ∈ Finset.Icc a t, row < on v
  have goodT : good t := ⟨le_rfl, fun v hv => by simpa using
    (show v = t from le_antisymm (Finset.mem_Icc.mp hv).2 (Finset.mem_Icc.mp hv).1) ▸ powered⟩
  let a := Nat.find (show ∃ a, good a from ⟨t, goodT⟩)
  have ha : good a := Nat.find_spec _
  have off : previous on a ≤ row := by
    cases eq : a with
    | zero => simp [previous]
    | succ u =>
      rw [previous]
      by_contra! onBefore
      have lt : u < a := by omega
      apply Nat.find_min (show ∃ a, good a from ⟨t, goodT⟩) lt
      refine ⟨lt.le.trans ha.1, fun v hv => ?_⟩
      obtain ⟨uv, vt⟩ := Finset.mem_Icc.mp hv
      rcases uv.lt_or_eq with uv | rfl
      · exact ha.2 v (Finset.mem_Icc.mpr ⟨by omega, vt⟩)
      · exact onBefore
  let r := (a, row)
  have member : r ∈ wakeEvents H on :=
    mem_wakeEvents.mpr ⟨ha.1.trans_lt inside, off, ha.2 a (Finset.mem_Icc.mpr ⟨le_rfl, ha.1⟩)⟩
  refine ⟨r, member, rfl, ?_⟩
  rw [span_eq member]
  refine ⟨ha.1, ?_⟩
  change t < Nat.find (stop_exists member)
  by_contra! stopped
  obtain ⟨beyond, eq | low⟩ := Nat.find_spec (stop_exists member)
  · rw [eq] at stopped
    exact (not_le_of_gt inside) stopped
  · have high := ha.2 _ (Finset.mem_Icc.mpr ⟨beyond.le, stopped⟩)
    exact (not_le_of_gt high) low

private theorem prefixRunSpan_unique {H : ℕ} {on : ℕ → ℕ} {r s : ℕ × ℕ}
    (hr : r ∈ wakeEvents H on) (hs : s ∈ wakeEvents H on)
    {t : ℕ} (rt : (prefixRunSpan H on r).contains t) (st : (prefixRunSpan H on s).contains t)
    (rowEq : r.2 = s.2) : r = s := by
  have earlierImpossible {a b : ℕ × ℕ}
      (ha : a ∈ wakeEvents H on) (hb : b ∈ wakeEvents H on)
      (at' : (prefixRunSpan H on a).contains t) (bt' : (prefixRunSpan H on b).contains t)
      (sameRow : a.2 = b.2) (lt : a.1 < b.1) : False := by
    have before : (prefixRunSpan H on a).start ≤ b.1 - 1 := by
      rw [prefixRunSpan_start ha]
      omega
    have endAfter : b.1 - 1 < (prefixRunSpan H on a).stop := by
      have bstart : b.1 ≤ t := (prefixRunSpan_start hb) ▸ bt'.1
      exact ((Nat.sub_le _ _).trans bstart).trans_lt at'.2
    have old := prefixRunSpan_powered ha ⟨before, endAfter⟩
    have prior := (mem_wakeEvents.mp hb).2.1
    have previousEq : previous on b.1 = on (b.1 - 1) := by
      cases h : b.1 with
      | zero => omega
      | succ n => simp [previous]
    rw [previousEq, ← sameRow] at prior
    omega
  have timeEq : r.1 = s.1 := by
    rcases lt_trichotomy r.1 s.1 with lt | equal | gt
    · exact (earlierImpossible hr hs rt st rowEq lt).elim
    · exact equal
    · exact (earlierImpossible hs hr st rt rowEq.symm gt).elim
  exact Prod.ext timeEq rowEq

/-- The maximal-run decomposition realizes exactly the original powered count
in every slot. -/
theorem poweredCount_prefixRunSpan {H : ℕ} {on : ℕ → ℕ} {t : ℕ} (inside : t < H) :
    poweredCount (wakeEvents H on) (prefixRunSpan H on) t = on t := by
  let runs := (wakeEvents H on).filter fun r => (prefixRunSpan H on r).contains t
  have image : runs.image Prod.snd = Finset.range (on t) := by
    ext row
    constructor
    · intro member
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨wake, cover⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_range.mpr (prefixRunSpan_powered wake cover)
    · intro member
      obtain ⟨r, wake, eq, cover⟩ := exists_prefixRunSpan inside (Finset.mem_range.mp member)
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨wake, cover⟩, eq⟩
  have inject : Set.InjOn Prod.snd (runs : Set (ℕ × ℕ)) := by
    intro r hr s hs eq
    obtain ⟨wr, rt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    obtain ⟨ws, st⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
    exact prefixRunSpan_unique wr ws rt st eq
  change runs.card = on t
  rw [← Finset.card_image_of_injOn inject, image, Finset.card_range]

/-- Summing maximal run lengths gives the original trace's powered time. -/
theorem sum_prefixRunSpan_length (H : ℕ) (on : ℕ → ℕ) :
    (∑ r ∈ wakeEvents H on, (prefixRunSpan H on r).length) = poweredTime H on := by
  have interval (r : ℕ × ℕ) (hr : r ∈ wakeEvents H on) :
      (prefixRunSpan H on r).length =
        ((Finset.range H).filter fun t => (prefixRunSpan H on r).contains t).card := by
    let span := prefixRunSpan H on r
    have eq : (Finset.range H).filter (span.contains) = Finset.Ico span.start span.stop := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, ChargedRun.contains]
      exact ⟨And.right, fun h => ⟨h.2.trans_le (prefixRunSpan_endsBy hr), h⟩⟩
    rw [eq, Nat.card_Ico]
    rfl
  calc
    _ = ∑ r ∈ wakeEvents H on, ((Finset.range H).filter fun t => (prefixRunSpan H on r).contains t).card :=
      Finset.sum_congr rfl interval
    _ = ∑ t ∈ Finset.range H, poweredCount (wakeEvents H on) (prefixRunSpan H on) t := by
      simp only [poweredCount, Finset.card_filter]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun _ h => poweredCount_prefixRunSpan (Finset.mem_range.mp h)

/-- Charge the short-job group peaks directly to the comparator trace,
without an external run decomposition hypothesis. -/
theorem prefix_group_peaks_charge (H : ℕ) (on : ℕ → ℕ) (groups : Finset ℕ)
    (peak : ℕ → ℕ) {B : ℕ} (hB : 0 < B)
    (witness : ∀ i ∈ groups, 0 < peak i → ∃ t < H, i * B ≤ t ∧
      t < (i + 2) * B ∧ peak i ≤ on t) :
    (∑ i ∈ groups, peak i) * B ≤ poweredTime H on + 3 * B * wakes H on := by
  have charge := group_peaks_charge (wakeEvents H on) (prefixRunSpan H on) groups peak hB
    (fun i hi hp => by
      obtain ⟨t, ht, hfirst, hlast, bound⟩ := witness i hi hp
      exact ⟨t, hfirst, hlast, (poweredCount_prefixRunSpan ht).symm ▸ bound⟩)
  simpa only [sum_prefixRunSpan_length, card_wakeEvents] using charge

/-- Maximum comparator occupancy within one actual two-block group horizon. -/
def localPoweredPeak (H : ℕ) (on : ℕ → ℕ) (B i : ℕ) : ℕ :=
  ((Finset.range H).filter fun t => i * B ≤ t ∧ t < (i + 2) * B).sup on

theorem le_localPoweredPeak (H : ℕ) (on : ℕ → ℕ) {B i t : ℕ}
    (inside : t < H) (first : i * B ≤ t) (last : t < (i + 2) * B) :
    on t ≤ localPoweredPeak H on B i :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inside, first, last⟩)

/-- The sum of the actual local comparator peaks is charged by the same
run-incidence bound as the local minimum processor counts. -/
theorem localPoweredPeak_charge (H : ℕ) (on : ℕ → ℕ) (groups : Finset ℕ)
    {B : ℕ} (hB : 0 < B) :
    (∑ i ∈ groups, localPoweredPeak H on B i) * B ≤ poweredTime H on + 3 * B * wakes H on := by
  apply prefix_group_peaks_charge H on groups _ hB
  intro i _ positive
  let slots := (Finset.range H).filter fun t => i * B ≤ t ∧ t < (i + 2) * B
  have nonempty : slots.Nonempty := by
    by_contra! empty
    change 0 < slots.sup on at positive
    simp [empty] at positive
  obtain ⟨t, ht, peak⟩ := slots.sup_mem_of_nonempty (f := on) nonempty
  obtain ⟨horizon, first, last⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
  exact ⟨t, Finset.mem_range.mp horizon, first, last, peak.ge⟩

/-- A served positive-demand job executes at a powered slot of any compatible
comparison trace. -/
theorem Serves.exists_powered_execution {J : Input} {H : ℕ} {s : Assignment}
    {on : ℕ → ℕ} (serves : Serves J H s) (compatible : Compatible H s on)
    {j : Task} (member : j ∈ J) (positive : 0 < j.demand) :
    ∃ t < H, j.release ≤ t ∧ t < j.deadline ∧ 0 < on t := by
  have nonempty : ((Finset.range H).filter fun t => j ∈ s t).Nonempty := by
    apply Finset.card_pos.mp
    rwa [serves.volume j member]
  obtain ⟨t, ht⟩ := nonempty
  obtain ⟨htH, executes⟩ := Finset.mem_filter.mp ht
  have inside := Finset.mem_range.mp htH
  have window := (serves.eligible t inside j executes).2
  exact ⟨t, inside, window.1, window.2,
    (Finset.card_pos.mpr ⟨j, executes⟩).trans_le (compatible t inside)⟩

/-- Charge a set of actual batch witness jobs to the compatible comparison
trace. Each witness needs positive demand and disjoint eligible block indices. -/
theorem prefix_batch_jobs_charge {J : Input} {H : ℕ} {s : Assignment} {on : ℕ → ℕ}
    (serves : Serves J H s) (compatible : Compatible H s on) (valid : Valid J)
    (witnesses : Input) (included : witnesses ⊆ J) {B : ℕ} (hB : 0 < B)
    (existsFull : ∀ j ∈ witnesses, ∃ i, eligibleBlock B j.release j.deadline i)
    (disjoint : ∀ j ∈ witnesses, ∀ k ∈ witnesses, j ≠ k → ∀ i,
      eligibleBlock B j.release j.deadline i → ¬ eligibleBlock B k.release k.deadline i) :
    witnesses.card * B ≤ poweredTime H on + 4 * B * wakes H on := by
  have charge := window_batch_witnesses_charge (wakeEvents H on) (prefixRunSpan H on)
    witnesses Task.release Task.deadline hB (fun j hj => by
      have member := included hj
      obtain ⟨t, ht, release, deadline, powered⟩ :=
        serves.exists_powered_execution compatible member (valid j member).1
      obtain ⟨run, hr, _, covers⟩ := exists_prefixRunSpan ht powered
      exact ⟨run, hr, t, covers, release, deadline⟩) existsFull disjoint
  simpa only [sum_prefixRunSpan_length, card_wakeEvents] using charge

end PLTR.Online

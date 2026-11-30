import PLTR.Feasibility
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Pi

open scoped BigOperators

namespace PLTR

namespace Greedy

/-- The unrestricted bounds in Algorithm 1. -/
def initialBounds (I : Instance) : Bounds I where
  lower := fun _ => 0
  upper := fun _ => I.processors
  ordered := fun _ => Nat.zero_le _
  withinProcessors := fun _ => le_rfl

/-- Algorithm 1's two preferences for processor number `k`, numbered from one. -/
inductive Phase where
  | idle
  | busy

def Phase.other : Phase → Phase
  | .idle => .busy
  | .busy => .idle

def Phase.allows (phase : Phase) (k load : ℕ) : Prop :=
  match phase with
  | .idle => load < k
  | .busy => k ≤ load

instance (phase : Phase) (k load : ℕ) : Decidable (phase.allows k load) := by
  cases phase <;> unfold Phase.allows <;> infer_instance

theorem Phase.allows_other (phase : Phase) {k load : ℕ}
    (h : ¬ phase.allows k load) : phase.other.allows k load := by
  cases phase <;> simp only [Phase.allows, Phase.other] at * <;> omega

abbrev Possible {I : Instance} (b : Bounds I) := ∃ s, Feasible I b s

def Supports {I : Instance} (b : Bounds I) (phase : Phase) (k : ℕ)
    (t : Slot I) : Prop :=
  ∃ s, Feasible I b s ∧ phase.allows k (busy I s t)

instance {I : Instance} (b : Bounds I) (s : Schedule I) : Decidable (Feasible I b s) := by
  let P := (∀ t k j, s t k = some j → I.eligible j t) ∧
    (∀ j t, assigned I s j t ≤ 1) ∧
    (∀ j, (∑ t, assigned I s j t) = I.volume j) ∧
    (∀ t, b.lower t ≤ busy I s t ∧ busy I s t ≤ b.upper t)
  have h : P ↔ Feasible I b s := ⟨
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.inWindow, h.noParallelJob, h.meetsVolume, h.withinBounds⟩⟩
  letI : Decidable P := by
    unfold P Instance.eligible
    infer_instance
  exact decidable_of_iff P h

/-- The exact feasibility test enumerates the finite schedule type. -/
instance {I : Instance} (b : Bounds I) (phase : Phase) (k : ℕ) (t : Slot I) :
    Decidable (Supports b phase k t) := by
  unfold Supports
  infer_instance

def lowerAfter {I : Instance} (b : Bounds I) (phase : Phase) (k : ℕ)
    (t u : Slot I) : ℕ :=
  if u = t then
    match phase with
    | .idle => b.lower u
    | .busy => max k (b.lower u)
  else b.lower u

/-- The minimum makes the update a refinement on arbitrary bounds. In
Algorithm 1 the prior passes only set upper bounds to `k' - 1` for
processors `k' > k`, and each slot appears once in the current pass.
Thus at its visit the old upper bound is at least `k` and the minimum
is precisely the paper's assignment `k - 1`. -/
def upperAfter {I : Instance} (b : Bounds I) (phase : Phase) (k : ℕ)
    (t u : Slot I) : ℕ :=
  if u = t then
    match phase with
    | .idle => min (k - 1) (b.upper u)
    | .busy => b.upper u
  else b.upper u

theorem after_bounds {I : Instance} {b : Bounds I} {phase : Phase} {k : ℕ}
    {t : Slot I} {s : Schedule I} (hk : 0 < k) (hs : Feasible I b s)
    (hp : phase.allows k (busy I s t)) (u : Slot I) :
    lowerAfter b phase k t u ≤ busy I s u ∧ busy I s u ≤ upperAfter b phase k t u := by
  by_cases he : u = t
  · subst u
    cases phase <;> simp [lowerAfter, upperAfter, Phase.allows] at *
    · exact ⟨(hs.withinBounds t).1, by omega, (hs.withinBounds t).2⟩
    · exact ⟨⟨hp, (hs.withinBounds t).1⟩, (hs.withinBounds t).2⟩
  · simpa [lowerAfter, upperAfter, he] using hs.withinBounds u

/-- Tighten one slot. Feasibility of the requested cut also establishes that the
new lower and upper bounds are ordered. -/
def cut {I : Instance} (b : Bounds I) (phase : Phase) (k : ℕ) (t : Slot I)
    (hk : 0 < k) (h : Supports b phase k t) : Bounds I where
  lower := lowerAfter b phase k t
  upper := upperAfter b phase k t
  ordered := by
    intro u
    obtain ⟨s, hs, hp⟩ := h
    exact (after_bounds hk hs hp u).1.trans (after_bounds hk hs hp u).2
  withinProcessors := by
    intro u
    by_cases he : u = t
    · subst u
      cases phase
      · simpa [upperAfter] using (Nat.min_le_right (k - 1) (b.upper t)).trans
          (b.withinProcessors t)
      · simpa [upperAfter] using b.withinProcessors t
    · simpa [upperAfter, he] using b.withinProcessors u

/-- A refinement only raises lower bounds and lowers upper bounds. -/
def Refines {I : Instance} (b' b : Bounds I) : Prop :=
  ∀ t, b.lower t ≤ b'.lower t ∧ b'.upper t ≤ b.upper t

theorem Refines.refl {I : Instance} (b : Bounds I) : Refines b b :=
  fun _ => ⟨le_rfl, le_rfl⟩

theorem Refines.trans {I : Instance} {b'' b' b : Bounds I}
    (h₁ : Refines b'' b') (h₂ : Refines b' b) : Refines b'' b :=
  fun t => ⟨(h₂ t).1.trans (h₁ t).1, (h₁ t).2.trans (h₂ t).2⟩

theorem Refines.feasible {I : Instance} {b' b : Bounds I} {s : Schedule I}
    (href : Refines b' b) (h : Feasible I b' s) : Feasible I b s where
  inWindow := h.inWindow
  noParallelJob := h.noParallelJob
  meetsVolume := h.meetsVolume
  withinBounds u := ⟨(href u).1.trans (h.withinBounds u).1,
    (h.withinBounds u).2.trans (href u).2⟩

theorem cut_refines {I : Instance} {b : Bounds I} {phase : Phase} {k : ℕ}
    {t : Slot I} (hk : 0 < k) (h : Supports b phase k t) :
    Refines (cut b phase k t hk h) b := by
  intro u
  by_cases he : u = t
  · subst u
    cases phase <;> simp [cut, lowerAfter, upperAfter]
  · simp [cut, lowerAfter, upperAfter, he]

/-- The bound update retains exactly those feasible schedules making this
slot's requested decision. Repeated same-phase cuts therefore test the
whole contiguous prefix, and failure excludes every longer prefix. -/
theorem feasible_cut_iff {I : Instance} {b : Bounds I} {phase : Phase} {k : ℕ}
    {t : Slot I} {s : Schedule I} (hk : 0 < k) (h : Supports b phase k t) :
    Feasible I (cut b phase k t hk h) s ↔ Feasible I b s ∧ phase.allows k (busy I s t) := by
  constructor
  · intro hs
    refine ⟨(cut_refines hk h).feasible hs, ?_⟩
    have bounds := hs.withinBounds t
    cases phase <;> simp [cut, lowerAfter, upperAfter, Phase.allows] at bounds ⊢
    · omega
    · exact bounds.1.1
  · rintro ⟨hs, hp⟩
    exact ⟨hs.inWindow, hs.noParallelJob, hs.meetsVolume, after_bounds hk hs hp⟩

theorem cut_possible {I : Instance} {b : Bounds I} {phase : Phase} {k : ℕ}
    {t : Slot I} (hk : 0 < k) (h : Supports b phase k t) :
    Possible (cut b phase k t hk h) := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s, hs.inWindow, hs.noParallelJob, hs.meetsVolume, after_bounds hk hs hp⟩

theorem supports_other {I : Instance} {b : Bounds I} {phase : Phase} {k : ℕ}
    {t : Slot I} (h : Possible b) (hn : ¬ Supports b phase k t) :
    Supports b phase.other k t := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, hs, phase.allows_other fun hp => hn ⟨s, hs, hp⟩⟩

abbrev State (I : Instance) := { b : Bounds I // Possible b }

/-- Scan the remaining slots for one processor. If the current preference
fails, every feasible schedule already forces the opposite state at that
slot. Switching phase and recording that forced slot thus matches the start
of the next phase of Algorithm 1. Because each accepted cut retains exactly
the feasible schedules satisfying that slot's restriction, the first
rejection proves the preceding same-phase run is maximal. Each step consumes
one slot, and the empty list represents the exclusive horizon. A rejection
at the first slot permits the initial idle phase to be empty. -/
def scan {I : Instance} (k : ℕ) (hk : 0 < k) :
    List (Slot I) → Phase → State I → State I
  | [], _, state => state
  | t :: ts, phase, state =>
    if h : Supports state.val phase k t then
      scan k hk ts phase ⟨cut state.val phase k t hk h, cut_possible hk h⟩
    else
      let h' := supports_other state.property h
      scan k hk ts phase.other ⟨cut state.val phase.other k t hk h', cut_possible hk h'⟩

/-- Each phase accepts a contiguous prefix. Its updated bounds describe
exactly the schedules satisfying the phase on that prefix, and either the
horizon has been reached or extending the prefix by one slot is infeasible.
Resuming the scan there with the updated bounds yields the same result. -/
theorem scan_maximal_prefix {I : Instance} (k : ℕ) (hk : 0 < k)
    (slots : List (Slot I)) (phase : Phase) (state : State I) :
    ∃ (accepted rest : List (Slot I)) (state' : State I),
      slots = accepted ++ rest ∧
      (∀ s : Schedule I, Feasible I state'.val s ↔
        Feasible I state.val s ∧ ∀ t ∈ accepted, phase.allows k (busy I s t)) ∧
      (∀ t tail, rest = t :: tail → ¬ Supports state'.val phase k t) ∧
      scan k hk slots phase state = scan k hk rest phase state' := by
  induction slots generalizing state with
  | nil =>
    refine ⟨[], [], state, rfl, ?_, ?_, rfl⟩
    · intro s
      simp
    · simp
  | cons t ts ih =>
    by_cases hs : Supports state.val phase k t
    · let updated : State I := ⟨cut state.val phase k t hk hs, cut_possible hk hs⟩
      obtain ⟨accepted, rest, state', hpart, hsem, hstop, hscan⟩ := ih updated
      refine ⟨t :: accepted, rest, state', congrArg (t :: ·) hpart, ?_, hstop, ?_⟩
      · intro s
        rw [hsem s]
        change (Feasible I (cut state.val phase k t hk hs) s ∧ _) ↔ _
        rw [feasible_cut_iff hk hs]
        simp only [List.mem_cons, forall_eq_or_imp, and_assoc]
      · simpa [scan, hs, updated] using hscan
    · refine ⟨[], t :: ts, state, rfl, ?_, ?_, rfl⟩
      · intro s
        simp
      · intro u tail he
        have hu := (List.cons.inj he).1
        simpa [hu] using hs

theorem scan_refines {I : Instance} (k : ℕ) (hk : 0 < k)
    (slots : List (Slot I)) (phase : Phase) (state : State I) :
    Refines (scan k hk slots phase state).val state.val := by
  induction slots generalizing phase state with
  | nil => exact Refines.refl _
  | cons t ts ih =>
    rw [scan]
    split
    · rename_i hs
      exact (ih _ _).trans (cut_refines hk hs)
    · rename_i hn
      exact (ih _ _).trans (cut_refines hk (supports_other state.property hn))

/-- The bounds determine whether processor `k` is busy in a stair schedule
at slot `t`. -/
def Determines {I : Instance} (b : Bounds I) (k : ℕ) (t : Slot I) : Prop :=
  b.upper t < k ∨ k ≤ b.lower t

theorem Refines.determines {I : Instance} {b' b : Bounds I} {k : ℕ} {t : Slot I}
    (h : Refines b' b) (hd : Determines b k t) : Determines b' k t :=
  hd.elim (fun hu => Or.inl ((h t).2.trans_lt hu))
    (fun hl => Or.inr (hl.trans (h t).1))

theorem cut_determines {I : Instance} {b : Bounds I} {phase : Phase} {k : ℕ}
    {t : Slot I} (hk : 0 < k) (h : Supports b phase k t) :
    Determines (cut b phase k t hk h) k t := by
  cases phase
  · left
    have hle : (cut b .idle k t hk h).upper t ≤ k - 1 := by simp [cut, upperAfter]
    omega
  · right
    simp [cut, lowerAfter]

theorem scan_determines {I : Instance} (k : ℕ) (hk : 0 < k)
    (slots : List (Slot I)) (phase : Phase) (state : State I) {u : Slot I}
    (hu : u ∈ slots) : Determines (scan k hk slots phase state).val k u := by
  induction slots generalizing phase state with
  | nil => simp at hu
  | cons t ts ih =>
    rw [scan]
    rcases List.mem_cons.mp hu with rfl | hu
    · split
      · rename_i hs
        exact (scan_refines _ _ _ _ _).determines (cut_determines hk hs)
      · rename_i hn
        exact (scan_refines _ _ _ _ _).determines
          (cut_determines hk (supports_other state.property hn))
    · split <;> exact ih _ _ hu

/-- Scan processors from `remaining` down to one, resetting to the idle
preference at the first slot on each pass. -/
def scanProcessors {I : Instance} : ℕ → State I → State I
  | 0, state => state
  | k + 1, state =>
    scanProcessors k (scan (k + 1) (Nat.succ_pos k) (List.finRange (I.lastSlot + 1))
      .idle state)

theorem scanProcessors_refines {I : Instance} (remaining : ℕ) (state : State I) :
    Refines (scanProcessors remaining state).val state.val := by
  induction remaining generalizing state with
  | zero => exact Refines.refl _
  | succ k ih => exact (ih _).trans (scan_refines _ _ _ _ _)

theorem scanProcessors_determines {I : Instance} (remaining : ℕ) (state : State I)
    {k : ℕ} (hk : 0 < k) (hrem : k ≤ remaining) (u : Slot I) :
    Determines (scanProcessors remaining state).val k u := by
  induction remaining generalizing state with
  | zero => omega
  | succ r ih =>
    rw [scanProcessors]
    by_cases he : k = r + 1
    · subst k
      exact (scanProcessors_refines _ _).determines
        (scan_determines _ _ _ _ _ (by simp))
    · exact ih _ (by omega)

/-- Bounds returned by Algorithm 1. -/
def run {I : Instance} (h : Possible (initialBounds I)) : Bounds I :=
  (scanProcessors I.processors ⟨initialBounds I, h⟩).val

/-- PLTR determines the exact load at every slot. -/
theorem run_tight {I : Instance} (h : Possible (initialBounds I)) (t : Slot I) :
    (run h).lower t = (run h).upper t := by
  have hle := (run h).ordered t
  by_contra hne
  have hk : (run h).lower t + 1 ≤ I.processors :=
    (show (run h).lower t + 1 ≤ (run h).upper t by omega).trans
      ((run h).withinProcessors t)
  have hd := scanProcessors_determines I.processors ⟨initialBounds I, h⟩
    (Nat.succ_pos ((run h).lower t)) hk t
  change (run h).upper t < (run h).lower t + 1 ∨
    (run h).lower t + 1 ≤ (run h).lower t at hd
  omega

/-- Theorem 4: starting from a feasible instance, PLTR returns feasible bounds. -/
theorem feasibility {I : Instance} (h : Possible (initialBounds I)) :
    Possible (run h) :=
  (scanProcessors I.processors ⟨initialBounds I, h⟩).property

/-- Enumerate functions on a finite index with an explicit list of values per index. -/
private def enumerateFunctions {n : ℕ} {α : Type} (xs : Fin n → List α) :
    List (Fin n → α) :=
  ((List.finRange n).pi xs).map fun f i => f i (List.mem_finRange i)

private theorem mem_enumerateFunctions {n : ℕ} {α : Type} {xs : Fin n → List α}
    {f : Fin n → α} (h : ∀ i, f i ∈ xs i) : f ∈ enumerateFunctions xs := by
  unfold enumerateFunctions
  exact List.mem_map.mpr ⟨fun i _ => f i, (List.mem_pi _ _).mpr (fun i _ => h i), rfl⟩

private def schedules (I : Instance) : List (Schedule I) :=
  enumerateFunctions fun _ => enumerateFunctions fun _ =>
    none :: (List.finRange I.jobs).map some

private theorem mem_schedules {I : Instance} (s : Schedule I) : s ∈ schedules I := by
  apply mem_enumerateFunctions
  intro t
  apply mem_enumerateFunctions
  intro k
  cases s t k <;> simp

private instance {I : Instance} (s : Schedule I) : Decidable (Stair s) := by
  unfold Stair
  infer_instance

private def findStairSchedule {I : Instance} (b : Bounds I) : Option (Schedule I) :=
  (schedules I).find? fun s => decide (Feasible I b s ∧ Stair s)

private theorem findStairSchedule_isSome {I : Instance} (h : Possible (initialBounds I)) :
    (findStairSchedule (run h)).isSome = true := by
  obtain ⟨guard, f, full⟩ := (lemmaThree I (run h)).mp (feasibility h)
  obtain ⟨s, hs, hstair⟩ := f.exists_stairSchedule guard full
  rw [findStairSchedule, List.isSome_find?, List.any_eq_true]
  exact ⟨s, mem_schedules s, decide_eq_true ⟨hs, hstair⟩⟩

/-- Recover a stair schedule from Algorithm 1's final bounds by finite search. -/
def schedule {I : Instance} (h : Possible (initialBounds I)) : Schedule I :=
  (findStairSchedule (run h)).get (findStairSchedule_isSome h)

/-- The executable recovery satisfies both the final bounds and the stair convention. -/
theorem schedule_correct {I : Instance} (h : Possible (initialBounds I)) :
    Feasible I (run h) (schedule h) ∧ Stair (schedule h) := by
  have hf := Option.some_get (findStairSchedule_isSome h)
  change some (schedule h) = findStairSchedule (run h) at hf
  exact of_decide_eq_true
    (List.find?_some (p := fun s => decide (Feasible I (run h) s ∧ Stair s)) hf.symm)

theorem schedule_feasible {I : Instance} (h : Possible (initialBounds I)) :
    Feasible I (run h) (schedule h) := by
  exact (schedule_correct h).1

theorem schedule_feasible_initial {I : Instance} (h : Possible (initialBounds I)) :
    Feasible I (initialBounds I) (schedule h) :=
  (scanProcessors_refines I.processors ⟨initialBounds I, h⟩).feasible (schedule_feasible h)

end Greedy

end PLTR

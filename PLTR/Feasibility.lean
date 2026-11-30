import PLTR.ScheduleToFlow
import PLTR.FlowToSchedule

open scoped BigOperators

namespace PLTR

/-- Lemma 3 of arXiv:2307.00949v1, including the lower-bound feasibility check. -/
theorem lemmaThree (I : Instance) (b : Bounds I) : LemmaThree I b := by
  constructor
  · rintro ⟨s, hs⟩
    exact hs.exists_fullFlow
  · rintro ⟨h, f, hf⟩
    obtain ⟨s, hs, _⟩ := f.exists_stairSchedule h hf
    exact ⟨s, hs⟩

/-- The maximum integral flow in Figure 1 has value P, in the paper's wording. -/
theorem feasible_iff_maximum_flow (I : Instance) (b : Bounds I) :
    (∃ s, Feasible I b s) ↔ (∑ t, b.lower t) ≤ I.totalVolume ∧
      IsGreatest (Set.range (Flow.value (I := I) (b := b))) I.totalVolume := by
  rw [show (∃ s, Feasible I b s) ↔ _ from lemmaThree I b]
  exact and_congr_right fun _ => ⟨fun hf => ⟨hf, fun _ ⟨f, h⟩ => h ▸ f.value_le_totalVolume⟩,
    fun h => h.1⟩

end PLTR

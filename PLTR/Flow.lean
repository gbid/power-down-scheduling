import PLTR.Model

open scoped BigOperators

namespace PLTR

/-- Integral flow on the five edge families in Figure 1. -/
structure Flow (I : Instance) (b : Bounds I) where
  sourceJob : Job I → ℕ
  jobSlot : Job I → Slot I → ℕ
  slotSink : Slot I → ℕ
  slotAux : Slot I → ℕ
  auxSink : ℕ
  sourceCap : ∀ j, sourceJob j ≤ I.volume j
  unitCap : ∀ j t, jobSlot j t ≤ 1
  windowCap : ∀ j t, ¬ I.eligible j t → jobSlot j t = 0
  directCap : ∀ t, slotSink t ≤ b.lower t
  extraCap : ∀ t, slotAux t ≤ b.upper t - b.lower t
  auxCap : auxSink ≤ I.totalVolume - ∑ t, b.lower t
  jobBalance : ∀ j, sourceJob j = ∑ t, jobSlot j t
  slotBalance : ∀ t, (∑ j, jobSlot j t) = slotSink t + slotAux t
  auxBalance : (∑ t, slotAux t) = auxSink

def Flow.value {I : Instance} {b : Bounds I} (f : Flow I b) : ℕ := ∑ j, f.sourceJob j

theorem Flow.value_le_totalVolume {I : Instance} {b : Bounds I} (f : Flow I b) :
    f.value ≤ I.totalVolume :=
  Finset.sum_le_sum fun j _ => f.sourceCap j

/-- ArXiv Lemma 3, statement. The guard rejects negative capacity on the
auxiliary-to-sink edge before natural-number subtraction. -/
def LemmaThree (I : Instance) (b : Bounds I) : Prop :=
  (∃ s, Feasible I b s) ↔
    ((∑ t, b.lower t) ≤ I.totalVolume ∧ ∃ f : Flow I b, f.value = I.totalVolume)

end PLTR

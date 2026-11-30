import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators

namespace PLTR

/-- Time is indexed from zero through the last deadline, inclusive. -/
structure Instance where
  jobs : ℕ
  lastSlot : ℕ
  processors : ℕ
  processors_pos : 0 < processors
  release : Fin jobs → Fin (lastSlot + 1)
  deadline : Fin jobs → Fin (lastSlot + 1)
  volume : Fin jobs → ℕ

abbrev Job (I : Instance) := Fin I.jobs
abbrev Slot (I : Instance) := Fin (I.lastSlot + 1)
abbrev Processor (I : Instance) := Fin I.processors

def Instance.eligible (I : Instance) (j : Job I) (t : Slot I) : Prop :=
  I.release j ≤ t ∧ t ≤ I.deadline j

def Instance.totalVolume (I : Instance) : ℕ := ∑ j, I.volume j

structure Bounds (I : Instance) where
  lower : Slot I → ℕ
  upper : Slot I → ℕ
  ordered : ∀ t, lower t ≤ upper t
  withinProcessors : ∀ t, upper t ≤ I.processors

/-- Each processor executes at most one job in a slot. -/
abbrev Schedule (I : Instance) := Slot I → Processor I → Option (Job I)

def assigned (I : Instance) (s : Schedule I) (j : Job I) (t : Slot I) : ℕ :=
  (Finset.univ.filter fun k => s t k = some j).card

def busy (I : Instance) (s : Schedule I) (t : Slot I) : ℕ :=
  (Finset.univ.filter fun k => (s t k).isSome = true).card

structure Feasible (I : Instance) (b : Bounds I) (s : Schedule I) : Prop where
  inWindow : ∀ t k j, s t k = some j → I.eligible j t
  noParallelJob : ∀ j t, assigned I s j t ≤ 1
  meetsVolume : ∀ j, (∑ t, assigned I s j t) = I.volume j
  withinBounds : ∀ t, b.lower t ≤ busy I s t ∧ busy I s t ≤ b.upper t

end PLTR

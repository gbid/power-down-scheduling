import PLTR.Flow
import PlanarFlow.Flow.Network

namespace PLTR.FigureOne

abbrev Vertex (I : Instance) := Unit ⊕ Job I ⊕ Slot I ⊕ Bool
abbrev Arc (I : Instance) := Job I ⊕ (Job I × Slot I) ⊕ Slot I ⊕ Slot I ⊕ Unit

variable {I : Instance}

def src : Vertex I := .inl ()
def job (j : Job I) : Vertex I := .inr (.inl j)
def slot (t : Slot I) : Vertex I := .inr (.inr (.inl t))
def aux : Vertex I := .inr (.inr (.inr false))
def sink : Vertex I := .inr (.inr (.inr true))

def sourceJob (j : Job I) : Arc I := .inl j
def jobSlot (j : Job I) (t : Slot I) : Arc I := .inr (.inl (j, t))
def slotSink (t : Slot I) : Arc I := .inr (.inr (.inl t))
def slotAux (t : Slot I) : Arc I := .inr (.inr (.inr (.inl t)))
def auxSink : Arc I := .inr (.inr (.inr (.inr ())))

/-- The directed network drawn in Figure 1 of the paper, with integer capacities. -/
def network (I : Instance) (b : Bounds I) : PlanarFlow.Network (Vertex I) (Arc I) where
  tail := Sum.elim (fun _ => src) (Sum.elim (fun p => job p.1) (Sum.elim slot (Sum.elim slot (fun _ => aux))))
  head := Sum.elim job (Sum.elim (fun p => slot p.2) (Sum.elim (fun _ => sink) (Sum.elim (fun _ => aux) (fun _ => sink))))
  cap := Sum.elim (fun j => (I.volume j : ℤ)) (Sum.elim
    (fun p => if I.release p.1 ≤ p.2 ∧ p.2 ≤ I.deadline p.1 then 1 else 0)
    (Sum.elim (fun t => (b.lower t : ℤ)) (Sum.elim
    (fun t => ((b.upper t - b.lower t : ℕ) : ℤ))
    (fun _ => ((I.totalVolume - ∑ t, b.lower t : ℕ) : ℤ)))))

end PLTR.FigureOne

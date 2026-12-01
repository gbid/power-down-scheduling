import Mathlib.Order.Interval.Finset.Nat

namespace PLTR.Online.SlotHalo

open Finset

private def queue (arrivals : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => queue arrivals t + arrivals t - 1

private def arrivals (S : Finset ℕ) (t : ℕ) : ℕ :=
  if t ∈ S then 2 else 0

private abbrev forward (S : Finset ℕ) (t : ℕ) : Prop :=
  0 < queue (arrivals S) t + arrivals S t

private def backwardQueue (H : ℕ) (S : Finset ℕ) (t : ℕ) : ℕ :=
  queue (fun i => arrivals S (H - 1 - i)) (H - t)

private abbrev backward (H : ℕ) (S : Finset ℕ) (t : ℕ) : Prop :=
  0 < backwardQueue H S (t + 1) + arrivals S t

private theorem forward_step (S : Finset ℕ) (t : ℕ) :
    (queue (arrivals S) (t + 1) : ℤ) -
      (queue (arrivals S) t : ℤ) =
        2 * (if t ∈ S then 1 else 0) - (if forward S t then 1 else 0) := by
  rw [queue]
  unfold forward
  by_cases hs : t ∈ S <;> simp only [arrivals, hs, ite_true, ite_false] <;> split <;> omega

private theorem backward_step (H : ℕ) (S : Finset ℕ) (t : ℕ) (ht : t < H) :
    -(backwardQueue H S (t + 1) : ℤ) -
      -(backwardQueue H S t : ℤ) =
        2 * (if t ∈ S then 1 else 0) - (if backward H S t then 1 else 0) := by
  have e : H - t = H - (t + 1) + 1 := by omega
  have e' : H - 1 - (H - (t + 1)) = t := by omega
  unfold backward backwardQueue
  conv_lhs => rw [e, queue, e']
  by_cases hs : t ∈ S <;> simp only [arrivals, hs, ite_true, ite_false] <;> split <;> omega

private def count (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) : ℕ :=
  ((Ico a b).filter P).card

private theorem interval_balance (H : ℕ) (S : Finset ℕ)
    (q : ℕ → ℤ) (busy : ℕ → Prop) [DecidablePred busy]
    (step : ∀ t < H, q (t + 1) - q t =
      2 * (if t ∈ S then 1 else 0) - (if busy t then 1 else 0))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ H) :
    q b - q a = 2 * (count (· ∈ S) a b : ℤ) - count busy a b := by
  induction b, hab using Nat.le_induction with
  | base => simp [count]
  | succ b hab ih =>
    have h := step b (by omega)
    specialize ih (by omega)
    have count_succ (P : ℕ → Prop) [DecidablePred P] :
        count P a (b + 1) = count P a b + if P b then 1 else 0 := by
      have hn : b ∉ Ico a b := by simp
      rw [count, Nat.Ico_succ_right_eq_insert_Ico hab, filter_insert]
      split
      next hp =>
        rw [card_insert_of_notMem (fun hm => hn (mem_filter.mp hm).1)]
        rfl
      next hp =>
        rw [Nat.add_zero]
        rfl
    rw [count_succ, count_succ]
    by_cases hs : b ∈ S <;> by_cases hbusy : busy b <;>
      simp only [hs, hbusy, ite_true, ite_false] at h ⊢ <;> omega

private theorem eq_filter (a b : ℕ) (E : Finset ℕ) :
    (Ico a b).filter (· ∈ E) = E ∩ Ico a b := by ext; simp [and_comm]

/-- Two opposite single-server queues enlarge a set of slots within the same horizon.
Every interval receives at least twice its original occupancy, capped by its length. -/
theorem exists_slot_halo (H : ℕ) (S : Finset ℕ) (hS : S ⊆ range H) :
    ∃ E : Finset ℕ, S ⊆ E ∧ E ⊆ range H ∧ E.card ≤ 3 * S.card ∧
      ∀ a b : ℕ, b ≤ H →
        min (b - a) (2 * (S ∩ Ico a b).card) ≤ (E ∩ Ico a b).card := by
  classical
  let F := (range H).filter (forward S)
  let B := (range H).filter (backward H S)
  let E := F ∪ B
  have hE : E ⊆ range H := by
    intro t ht
    rcases mem_union.mp ht with hf | hb
    · exact (mem_filter.mp hf).1
    · exact (mem_filter.mp hb).1
  have f_balance := interval_balance H S (fun t => (queue (arrivals S) t : ℤ))
    (forward S) (fun t _ => forward_step S t)
  have b_balance := interval_balance H S (fun t => -(backwardQueue H S t : ℤ))
    (backward H S) (backward_step H S)
  have hS_count : count (· ∈ S) 0 H = S.card := by
    rw [count, eq_filter, Nat.Ico_zero_eq_range, inter_eq_left.mpr hS]
  have hF : F.card ≤ 2 * S.card := by
    have h := f_balance 0 H (Nat.zero_le _) le_rfl
    rw [hS_count] at h
    rw [show queue (arrivals S) 0 = 0 by rfl] at h
    rw [show count (forward S) 0 H = F.card by
      rw [count, Nat.Ico_zero_eq_range]] at h
    omega
  have hB : B.card ≤ 2 * S.card := by
    have h := b_balance 0 H (Nat.zero_le _) le_rfl
    rw [hS_count] at h
    have he : backwardQueue H S H = 0 := by simp [backwardQueue, queue]
    rw [he] at h
    rw [show count (backward H S) 0 H = B.card by
      rw [count, Nat.Ico_zero_eq_range]] at h
    omega
  have hsFB : S ⊆ F ∩ B := by
    intro t ht
    have htr := hS ht
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨htr, by simp [forward, arrivals, ht]⟩,
      mem_filter.mpr ⟨htr, by simp [backward, arrivals, ht]⟩⟩
  have hsE : S ⊆ E := fun _ ht => mem_union_left _ (mem_inter.mp (hsFB ht)).1
  refine ⟨E, hsE, hE, ?_, ?_⟩
  · have h := card_union_add_card_inter F B
    change E.card + (F ∩ B).card = F.card + B.card at h
    have := card_le_card hsFB
    omega
  intro a b hb
  by_cases hall : Ico a b ⊆ E
  · rw [inter_eq_right.mpr hall, Nat.card_Ico]
    exact min_le_left ..
  obtain ⟨t, ht, hnt⟩ := not_subset.mp hall
  have ⟨hat, htb⟩ := mem_Ico.mp ht
  have htr : t ∈ range H := mem_range.mpr (by omega)
  have hft : ¬ forward S t := fun hf => hnt (mem_union_left _ (mem_filter.mpr ⟨htr, hf⟩))
  have hbt : ¬ backward H S t := fun hf => hnt (mem_union_right _ (mem_filter.mpr ⟨htr, hf⟩))
  have hqf : queue (arrivals S) t = 0 := by unfold forward at hft; omega
  have hqb : backwardQueue H S (t + 1) = 0 := by unfold backward at hbt; omega
  have hst : t ∉ S := by
    unfold forward at hft
    intro hs
    simp [arrivals, hs] at hft
  have hf := f_balance a t hat (by omega)
  have hb' := b_balance (t + 1) b (by omega) hb
  rw [hqf] at hf
  rw [hqb] at hb'
  have hl : 2 * count (· ∈ S) a t ≤ count (forward S) a t := by omega
  have hr : 2 * count (· ∈ S) (t + 1) b ≤ count (backward H S) (t + 1) b := by omega
  let L := (Ico a t).filter (forward S)
  let R := (Ico (t + 1) b).filter (backward H S)
  have hLR : Disjoint L R := by
    apply disjoint_left.mpr
    intro x hxl hxr
    have hxl := mem_Ico.mp (mem_filter.mp hxl).1
    have hxr := mem_Ico.mp (mem_filter.mp hxr).1
    omega
  have hsub : L ∪ R ⊆ E ∩ Ico a b := by
    intro x hx
    apply mem_inter.mpr
    rcases mem_union.mp hx with hx | hx
    · have ⟨hxa, hxt⟩ := mem_Ico.mp (mem_filter.mp hx).1
      exact ⟨mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hx).2⟩),
        mem_Ico.mpr ⟨hxa, by omega⟩⟩
    · have ⟨hxt, hxb⟩ := mem_Ico.mp (mem_filter.mp hx).1
      exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hx).2⟩),
        mem_Ico.mpr ⟨by omega, hxb⟩⟩
  have hsplit : (S ∩ Ico a b).card = count (· ∈ S) a t + count (· ∈ S) (t + 1) b := by
    let SL := (Ico a t).filter (· ∈ S)
    let SR := (Ico (t + 1) b).filter (· ∈ S)
    have hdisj : Disjoint SL SR := by
      apply disjoint_left.mpr
      intro x hxl hxr
      have hxl := mem_Ico.mp (mem_filter.mp hxl).1
      have hxr := mem_Ico.mp (mem_filter.mp hxr).1
      omega
    have heq : S ∩ Ico a b = SL ∪ SR := by
      ext x
      simp only [SL, SR, mem_inter, mem_union, mem_filter, mem_Ico]
      by_cases hxs : x ∈ S
      · have hne : x ≠ t := by rintro rfl; exact hst hxs
        simp only [hxs, true_and, and_true]
        omega
      · simp [hxs]
    rw [heq, card_union_of_disjoint hdisj]
    rfl
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hLR] at hcard
  change count (forward S) a t + count (backward H S) (t + 1) b ≤ _ at hcard
  apply le_trans (min_le_right _ _)
  omega

end PLTR.Online.SlotHalo

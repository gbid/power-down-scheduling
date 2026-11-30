import PLTR.Packing

open scoped BigOperators

namespace PLTR

/-- A processor index and a half-open slot interval relative to a block. -/
structure BlockSegment where
  processor : ℕ
  first : ℕ
  stop : ℕ

def BlockSegment.Covers (s : BlockSegment) (row t : ℕ) : Prop :=
  s.processor = row ∧ s.first ≤ t ∧ t < s.stop

/-- Split one consecutive job allocation at the processor boundary, if needed. -/
def compactPiece (L start count : ℕ) : List BlockSegment :=
  let row := start / L
  let first := start % L
  if count = 0 then [] else
  if first + count ≤ L then [⟨row, first, first + count⟩]
  else [⟨row, first, L⟩, ⟨row + 1, 0, first + count - L⟩]

theorem compactPiece_length (L start count : ℕ) :
    (compactPiece L start count).length ≤ if count = 0 then 0 else 2 := by
  unfold compactPiece
  split <;> simp_all
  split <;> simp_all

theorem compactPiece_segments_in_block {L start count : ℕ} (hL : 0 < L)
    (cap : count ≤ L) {s : BlockSegment} (hs : s ∈ compactPiece L start count) :
    s.first < s.stop ∧ s.stop ≤ L := by
  have rLt := Nat.mod_lt start hL
  unfold compactPiece at hs
  by_cases zero : count = 0
  · simp [zero] at hs
  · by_cases single : start % L + count ≤ L
    · have he : s = ⟨start / L, start % L, start % L + count⟩ := by simpa [zero, single] using hs
      subst s
      exact ⟨by change start % L < start % L + count; omega, single⟩
    · simp only [zero, ite_false, single, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨rLt, le_rfl⟩
      · constructor
        · change 0 < start % L + count - L
          omega
        · change start % L + count - L ≤ L
          omega

theorem compactPiece_total_length {L start count : ℕ} (hL : 0 < L) :
    ((compactPiece L start count).map fun s => s.stop - s.first).sum = count := by
  have rLt := Nat.mod_lt start hL
  by_cases zero : count = 0
  · simp [compactPiece, zero]
  · by_cases single : start % L + count ≤ L
    · simp [compactPiece, zero, single]
    · simp [compactPiece, zero, single]
      omega

/-- The compact piece is exactly its consecutive cell interval in
processor-major order. The cap allows crossing at most one row boundary. -/
theorem compactPiece_covers_iff {L start count row t : ℕ} (hL : 0 < L)
    (cap : count ≤ L) (ht : t < L) :
    (∃ s ∈ compactPiece L start count, s.Covers row t) ↔
      start ≤ row * L + t ∧ row * L + t < start + count := by
  have rLt := Nat.mod_lt start hL
  have hStart := Nat.mod_add_div' start L
  have rowNext : (start / L + 1) * L = start / L * L + L := by
    rw [Nat.add_mul, Nat.one_mul]
  by_cases zero : count = 0
  · simp [compactPiece, zero]
  by_cases single : start % L + count ≤ L
  · simp only [compactPiece, zero, ite_false, single, ite_true, List.mem_singleton, exists_eq_left,
      BlockSegment.Covers]
    constructor
    · rintro ⟨rfl, hleft, hright⟩
      omega
    · intro bounds
      have rowEq : start / L = row := by
        rcases lt_trichotomy row (start / L) with lt | eq | gt
        · have hl := Nat.mul_le_mul_right L (Nat.succ_le_of_lt lt)
          rw [Nat.succ_mul] at hl
          omega
        · exact eq.symm
        · have hl := Nat.mul_le_mul_right L (Nat.succ_le_of_lt gt)
          rw [Nat.succ_mul] at hl
          omega
      subst row
      exact ⟨rfl, by omega, by omega⟩
  · simp only [compactPiece, zero, ite_false, single, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨s, rfl | rfl, hs⟩
      · obtain ⟨rfl, hlo, hhi⟩ := hs
        change start % L ≤ t at hlo
        change start ≤ start / L * L + t ∧ start / L * L + t < start + count
        omega
      · obtain ⟨rfl, _, hhi⟩ := hs
        change t < start % L + count - L at hhi
        change start ≤ (start / L + 1) * L + t ∧
          (start / L + 1) * L + t < start + count
        rw [rowNext]
        omega
    · intro bounds
      have loRow : start / L ≤ row := by
        by_contra! smaller
        have hl := Nat.mul_le_mul_right L (Nat.succ_le_of_lt smaller)
        rw [Nat.succ_mul] at hl
        omega
      have hiRow : row ≤ start / L + 1 := by
        by_contra! larger
        have hl := Nat.mul_le_mul_right L (Nat.succ_le_of_lt larger)
        rw [Nat.succ_mul, rowNext] at hl
        omega
      have rowCase : row = start / L ∨ row = start / L + 1 := by omega
      rcases rowCase with rfl | rfl
      · exact ⟨_, Or.inl rfl, rfl, by change start % L ≤ t; omega, ht⟩
      · rw [rowNext] at bounds
        exact ⟨_, Or.inr rfl, rfl, Nat.zero_le _, by
          change t < start % L + count - L
          omega⟩

/-- Processor-major wrapping allocates a job at most once at each time. -/
theorem compactPiece_no_parallel {L start count row row' t : ℕ} (hL : 0 < L)
    (cap : count ≤ L) (ht : t < L)
    (ha : ∃ s ∈ compactPiece L start count, s.Covers row t)
    (hb : ∃ s ∈ compactPiece L start count, s.Covers row' t) : row = row' := by
  have aa := (compactPiece_covers_iff hL cap ht).mp ha
  have bb := (compactPiece_covers_iff hL cap ht).mp hb
  rcases lt_trichotomy row row' with lt | eq | gt
  · have hl := Nat.mul_le_mul_right L (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at hl
    omega
  · exact eq
  · have hl := Nat.mul_le_mul_right L (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at hl
    omega


/-- A single pass over the job pieces with a running linear offset. -/
def compactBlockFrom {J : Type*} (L start : ℕ) : List (J × ℕ) → List (J × BlockSegment)
  | [] => []
  | (j, n) :: tail => (compactPiece L start n).map (j, ·) ++ compactBlockFrom L (start + n) tail

def compactBlock {J : Type*} (L : ℕ) (pieces : List (J × ℕ)) : List (J × BlockSegment) :=
  compactBlockFrom L 0 pieces

theorem compactBlockFrom_length {J : Type*} (L start : ℕ) (pieces : List (J × ℕ)) :
    (compactBlockFrom L start pieces).length ≤
      2 * (pieces.filter fun p => p.2 != 0).length := by
  induction pieces generalizing start with
  | nil => simp [compactBlockFrom]
  | cons p rest ih =>
    obtain ⟨j, n⟩ := p
    have head := compactPiece_length L start n
    have tail := ih (start + n)
    by_cases hn : n = 0
    · simpa [compactBlockFrom, compactPiece, hn] using tail
    · have keep : ((j, n) : J × ℕ).2 != 0 := by simpa using hn
      rw [List.filter_cons_of_pos (p := fun q : J × ℕ => q.2 != 0) keep]
      simp only [compactBlockFrom, List.length_append, List.length_map, List.length_cons]
      simp only [hn, ite_false] at head
      omega

theorem compactBlock_length {J : Type*} (L : ℕ) (pieces : List (J × ℕ)) :
    (compactBlock L pieces).length ≤ 2 * (pieces.filter fun p => p.2 != 0).length :=
  compactBlockFrom_length L 0 pieces

/-- Which job owns a cell in the concatenation, before converting linear
cell indices to processor and slot coordinates. -/
def LinearBlockAssignment {J : Type*} (j : J) (cell start : ℕ) : List (J × ℕ) → Prop
  | [] => False
  | (k, n) :: tail =>
    (j = k ∧ start ≤ cell ∧ cell < start + n) ∨
      LinearBlockAssignment j cell (start + n) tail

theorem compactBlockFrom_covers_iff {J : Type*} {L start row t : ℕ}
    (pieces : List (J × ℕ)) (hL : 0 < L) (ht : t < L)
    (cap : ∀ j n, (j, n) ∈ pieces → n ≤ L) (j : J) :
    (∃ s, (j, s) ∈ compactBlockFrom L start pieces ∧ s.Covers row t) ↔
      LinearBlockAssignment j (row * L + t) start pieces := by
  induction pieces generalizing start with
  | nil => simp [compactBlockFrom, LinearBlockAssignment]
  | cons p tail ih =>
    obtain ⟨k, n⟩ := p
    have hn := cap k n (List.mem_cons_self ..)
    have htail := ih (start := start + n)
      (fun a b hm => cap a b (List.mem_cons_of_mem _ hm))
    simp only [compactBlockFrom, LinearBlockAssignment]
    constructor
    · rintro ⟨s, hm, hs⟩
      rcases List.mem_append.mp hm with head | tailMem
      · obtain ⟨z, hz, he⟩ := List.mem_map.mp head
        have heJob : k = j := congrArg Prod.fst he
        have heSeg : z = s := congrArg Prod.snd he
        exact Or.inl ⟨heJob.symm, (compactPiece_covers_iff hL hn ht).mp ⟨z, hz, heSeg.symm ▸ hs⟩⟩
      · exact Or.inr (htail.mp ⟨s, tailMem, hs⟩)
    · rintro (⟨rfl, hstart, hstop⟩ | rest)
      · obtain ⟨s, hm, hs⟩ := (compactPiece_covers_iff hL hn ht).mpr ⟨hstart, hstop⟩
        exact ⟨s, List.mem_append_left _ (List.mem_map.mpr ⟨s, hm, rfl⟩), hs⟩
      · obtain ⟨s, hm, hs⟩ := htail.mpr rest
        exact ⟨s, List.mem_append_right _ hm, hs⟩

theorem LinearBlockAssignment.in_range {J : Type*} {j : J} {cell start : ℕ}
    {pieces : List (J × ℕ)} (h : LinearBlockAssignment j cell start pieces) :
    start ≤ cell ∧ cell < start + (pieces.map Prod.snd).sum := by
  induction pieces generalizing start with
  | nil => simp [LinearBlockAssignment] at h
  | cons p rest ih =>
    obtain ⟨k, n⟩ := p
    rcases h with ⟨_, h1, h2⟩ | hs
    · simp only [List.map_cons, List.sum_cons]
      omega
    · have hs := ih hs
      simp only [List.map_cons, List.sum_cons]
      omega

theorem exists_linearBlockAssignment_iff {J : Type*} (pieces : List (J × ℕ)) (cell start : ℕ) :
    (∃ j, LinearBlockAssignment j cell start pieces) ↔
      start ≤ cell ∧ cell < start + (pieces.map Prod.snd).sum := by
  constructor
  · rintro ⟨j, h⟩
    exact h.in_range
  · intro h
    induction pieces generalizing start with
    | nil => simp at h; omega
    | cons p rest ih =>
      obtain ⟨j, n⟩ := p
      by_cases head : cell < start + n
      · exact ⟨j, Or.inl ⟨rfl, h.1, head⟩⟩
      · obtain ⟨k, hk⟩ := ih (start + n) (by
          simp only [List.map_cons, List.sum_cons] at h
          omega)
        exact ⟨k, Or.inr hk⟩

theorem compactBlock_has_job_iff {J : Type*} {L row t : ℕ} (pieces : List (J × ℕ))
    (hL : 0 < L) (ht : t < L) (cap : ∀ j n, (j, n) ∈ pieces → n ≤ L) :
    (∃ j s, (j, s) ∈ compactBlock L pieces ∧ s.Covers row t) ↔
      row * L + t < (pieces.map Prod.snd).sum := by
  simp only [compactBlock, compactBlockFrom_covers_iff pieces hL ht cap]
  rw [exists_linearBlockAssignment_iff]
  simp

theorem LinearBlockAssignment.unique_job {J : Type*} {a b : J} {cell start : ℕ}
    {pieces : List (J × ℕ)} (ha : LinearBlockAssignment a cell start pieces)
    (hb : LinearBlockAssignment b cell start pieces) : a = b := by
  induction pieces generalizing start with
  | nil => simp [LinearBlockAssignment] at ha
  | cons p tail ih =>
    obtain ⟨j, n⟩ := p
    rcases ha with ⟨ea, _, stopA⟩ | restA <;> rcases hb with ⟨eb, _, stopB⟩ | restB
    · exact ea.trans eb.symm
    · exact (not_lt_of_ge restB.in_range.1 stopA).elim
    · exact (not_lt_of_ge restA.in_range.1 stopB).elim
    · exact ih restA restB

theorem compactBlock_no_job_conflict {J : Type*} {L row t : ℕ} (pieces : List (J × ℕ))
    (hL : 0 < L) (ht : t < L) (cap : ∀ j n, (j, n) ∈ pieces → n ≤ L)
    {a b : J} (ha : ∃ s, (a, s) ∈ compactBlock L pieces ∧ s.Covers row t)
    (hb : ∃ s, (b, s) ∈ compactBlock L pieces ∧ s.Covers row t) : a = b :=
  ((compactBlockFrom_covers_iff pieces hL ht cap a).mp ha).unique_job
    ((compactBlockFrom_covers_iff pieces hL ht cap b).mp hb)


private theorem LinearBlockAssignment.job_mem {J : Type*} {j : J} {cell start : ℕ}
    {pieces : List (J × ℕ)} (ha : LinearBlockAssignment j cell start pieces) :
    j ∈ pieces.map Prod.fst := by
  induction pieces generalizing start with
  | nil => simp [LinearBlockAssignment] at ha
  | cons p tail ih =>
    obtain ⟨k, n⟩ := p
    rcases ha with ⟨rfl, _, _⟩ | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem compactBlockFrom_no_parallel {J : Type*} {L start row row' t : ℕ}
    (pieces : List (J × ℕ)) (hL : 0 < L) (ht : t < L)
    (cap : ∀ j n, (j, n) ∈ pieces → n ≤ L) (distinct : (pieces.map Prod.fst).Nodup)
    {j : J} (ha : ∃ s, (j, s) ∈ compactBlockFrom L start pieces ∧ s.Covers row t)
    (hb : ∃ s, (j, s) ∈ compactBlockFrom L start pieces ∧ s.Covers row' t) :
    row = row' := by
  have aa := (compactBlockFrom_covers_iff pieces hL ht cap j).mp ha
  have bb := (compactBlockFrom_covers_iff pieces hL ht cap j).mp hb
  clear ha hb
  induction pieces generalizing start with
  | nil => simp [LinearBlockAssignment] at aa
  | cons p tail ih =>
    obtain ⟨k, n⟩ := p
    have hn := cap k n (List.mem_cons_self ..)
    obtain ⟨notMem, tailNoDup⟩ := List.nodup_cons.mp distinct
    rcases aa with ⟨ea, h1a, h2a⟩ | restA <;> rcases bb with ⟨eb, h1b, h2b⟩ | restB
    · exact compactPiece_no_parallel hL hn ht
        ((compactPiece_covers_iff hL hn ht).mpr ⟨h1a, h2a⟩)
        ((compactPiece_covers_iff hL hn ht).mpr ⟨h1b, h2b⟩)
    · exact (notMem (ea ▸ restB.job_mem)).elim
    · exact (notMem (eb ▸ restA.job_mem)).elim
    · exact ih (fun a b hm => cap a b (List.mem_cons_of_mem _ hm)) tailNoDup restA restB

theorem compactBlock_no_parallel {J : Type*} {L row row' t : ℕ}
    (pieces : List (J × ℕ)) (hL : 0 < L) (ht : t < L)
    (cap : ∀ j n, (j, n) ∈ pieces → n ≤ L) (distinct : (pieces.map Prod.fst).Nodup)
    {j : J} (ha : ∃ s, (j, s) ∈ compactBlock L pieces ∧ s.Covers row t)
    (hb : ∃ s, (j, s) ∈ compactBlock L pieces ∧ s.Covers row' t) :
    row = row' :=
  compactBlockFrom_no_parallel pieces hL ht cap distinct ha hb

/-- Each job's output segments have exactly its aggregate input length. -/
theorem compactBlockFrom_job_volume {J : Type*} [DecidableEq J] {L start : ℕ}
    (pieces : List (J × ℕ)) (hL : 0 < L) (j : J) :
    ((compactBlockFrom L start pieces).map fun p =>
      if p.1 = j then p.2.stop - p.2.first else 0).sum =
      (pieces.map fun p => if p.1 = j then p.2 else 0).sum := by
  induction pieces generalizing start with
  | nil => simp [compactBlockFrom]
  | cons p tail ih =>
    obtain ⟨k, n⟩ := p
    simp only [compactBlockFrom, List.map_append, List.map_map, List.sum_append,
      List.map_cons, List.sum_cons, ih]
    by_cases eq : k = j
    · simp [eq, Function.comp_def, compactPiece_total_length hL]
    · simp [eq, Function.comp_def]

noncomputable def compactBlockRows {J : Type*} (m L : ℕ) (pieces : List (J × ℕ))
    (t : ℕ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun r => ∃ j s, (j, s) ∈ compactBlock L pieces ∧ s.Covers r.val t

/-- The first floor-average rows are full, and at most one additional row is
partly filled. Aggregate bounds therefore hold at every slot. -/
theorem compactBlock_load_bounds {J : Type*} {m L t lower upper : ℕ}
    (pieces : List (J × ℕ)) (hL : 0 < L) (ht : t < L)
    (cap : ∀ j n, (j, n) ∈ pieces → n ≤ L)
    (hlo : L * lower ≤ (pieces.map Prod.snd).sum)
    (hhi : (pieces.map Prod.snd).sum ≤ L * upper)
    (hlm : lower ≤ m) (hum : upper ≤ m) :
    lower ≤ (compactBlockRows m L pieces t).card ∧
      (compactBlockRows m L pieces t).card ≤ upper := by
  let R := compactBlockRows m L pieces t
  have actual (r : Fin m) : r ∈ R ↔ r.val * L + t < (pieces.map Prod.snd).sum := by
    classical
    simp [R, compactBlockRows, compactBlock_has_job_iff pieces hL ht cap]
  have left : (Finset.univ.filter fun r : Fin m => r.val < lower) ⊆ R := by
    intro r hr
    apply (actual r).mpr
    have hlt := (Finset.mem_filter.mp hr).2
    have bound := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at bound
    rw [Nat.mul_comm L lower] at hlo
    omega
  have right : R ⊆ Finset.univ.filter fun r : Fin m => r.val < upper := by
    intro r hr
    have lt := (actual r).mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra! h
    have bound := Nat.mul_le_mul_right L h
    rw [Nat.mul_comm L upper] at hhi
    omega
  have h1 := Finset.card_le_card left
  have h2 := Finset.card_le_card right
  rw [card_initial hlm] at h1
  exact ⟨h1, (card_initial hum) ▸ h2⟩


theorem compactBlockFrom_segments_valid {J : Type*} {L start : ℕ}
    (pieces : List (J × ℕ)) (hL : 0 < L)
    (cap : ∀ j n, (j, n) ∈ pieces → n ≤ L)
    {j : J} {s : BlockSegment} (hs : (j, s) ∈ compactBlockFrom L start pieces) :
    s.first < s.stop ∧ s.stop ≤ L ∧ ∃ n, 0 < n ∧ (j, n) ∈ pieces := by
  induction pieces generalizing start with
  | nil => simp [compactBlockFrom] at hs
  | cons p tail ih =>
    obtain ⟨k, n⟩ := p
    simp only [compactBlockFrom, List.mem_append] at hs
    rcases hs with head | rest
    · obtain ⟨seg, hseg, he⟩ := List.mem_map.mp head
      have hj : k = j := congrArg Prod.fst he
      have he' : seg = s := congrArg Prod.snd he
      subst j
      subst s
      obtain ⟨lt, le⟩ := compactPiece_segments_in_block hL (cap k n (List.mem_cons_self ..)) hseg
      have pos : 0 < n := by
        by_contra! hn
        simp [compactPiece, Nat.eq_zero_of_le_zero hn] at hseg
      exact ⟨lt, le, n, pos, List.mem_cons_self ..⟩
    · obtain ⟨lt, le, a, pos, hm⟩ :=
        ih (fun j n hm => cap j n (List.mem_cons_of_mem _ hm)) rest
      exact ⟨lt, le, a, pos, List.mem_cons_of_mem _ hm⟩

end PLTR

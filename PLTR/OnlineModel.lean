import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Discrete online scheduling with unbounded identical processors. Job names
distinguish copies having the same release, deadline and processing demand.
A strategy is applied to the released prefix at each slot. It receives neither
the global horizon nor the eventual number of jobs. -/

namespace PLTR.Online

structure Task where
  name : ℕ
  release : ℕ
  deadline : ℕ
  demand : ℕ
  deriving DecidableEq

abbrev Input := Finset Task
abbrev Assignment := ℕ → Finset Task
abbrev Policy (α : Type) := ℕ → Input → α

def visible (J : Input) (t : ℕ) : Input := J.filter (fun j => j.release ≤ t)

def execute {α : Type} (A : Policy α) (J : Input) (t : ℕ) : α :=
  A t (visible J t)

theorem execute_causal {α : Type} (A : Policy α) {J K : Input} {t : ℕ}
    (h : visible J t = visible K t) : execute A J t = execute A K t := by
  simp [execute, h]

def Valid (J : Input) : Prop :=
  ∀ j ∈ J, 0 < j.demand ∧ j.release + j.demand ≤ j.deadline

def EndsBy (J : Input) (H : ℕ) : Prop := ∀ j ∈ J, j.deadline ≤ H

structure Serves (J : Input) (H : ℕ) (s : Assignment) : Prop where
  eligible : ∀ t < H, ∀ j ∈ s t, j ∈ J ∧ j.release ≤ t ∧ t < j.deadline
  volume : ∀ j ∈ J, ((Finset.range H).filter fun t => j ∈ s t).card = j.demand

def Fits (H m : ℕ) (s : Assignment) : Prop := ∀ t < H, (s t).card ≤ m

/-- All processors are interchangeable. At each slot the busy jobs can be
placed on the first available powered processors. -/
structure PoweredAction where
  jobs : Finset Task
  on : ℕ

def poweredTime (H : ℕ) (on : ℕ → ℕ) : ℕ := ∑ t ∈ Finset.range H, on t

def previous (on : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => on t

def wakes (H : ℕ) (on : ℕ → ℕ) : ℕ :=
  ∑ t ∈ Finset.range H, (on t - previous on t)

noncomputable def cost (q : ℝ) (H : ℕ) (on : ℕ → ℕ) : ℝ :=
  poweredTime H on + q * wakes H on

def Compatible (H : ℕ) (s : Assignment) (on : ℕ → ℕ) : Prop :=
  ∀ t < H, (s t).card ≤ on t

/-- Compare with every feasible offline schedule. This avoids a choice of an
optimizer and covers the empty input. -/
structure EnergyGuarantee (C : ℝ) (A : ℝ → Policy PoweredAction) : Prop where
  serves : ∀ q ≥ 0, ∀ J H, Valid J → EndsBy J H →
    Serves J H (fun t => (execute (A q) J t).jobs)
  compatible : ∀ q ≥ 0, ∀ J H, Valid J → EndsBy J H →
    Compatible H (fun t => (execute (A q) J t).jobs) (fun t => (execute (A q) J t).on)
  bound : ∀ q ≥ 0, ∀ J H, Valid J → EndsBy J H → ∀ s on,
    Serves J H s → Compatible H s on →
    cost q H (fun t => (execute (A q) J t).on) ≤ C * cost q H on

structure MachineGuarantee (ρ : ℕ → ℝ) (A : Policy (Finset Task)) : Prop where
  serves : ∀ J H, Valid J → EndsBy J H → Serves J H (execute A J)
  bound : ∀ J H, Valid J → EndsBy J H → ∀ m s, Serves J H s → Fits H m s →
    ∀ t < H, ((execute A J t).card : ℝ) ≤ ρ m * m

theorem wakes_succ (on : ℕ → ℕ) (H : ℕ) :
    wakes (H+1) on = wakes H on + (on H - previous on H) := by
  simp [wakes, Finset.sum_range_succ]

theorem previous_le_wakes (on : ℕ → ℕ) (H : ℕ) : previous on H ≤ wakes H on := by
  induction H with
  | zero => simp [previous, wakes]
  | succ H ih =>
    rw [wakes_succ]
    change on H ≤ _
    omega

theorem on_le_wakes (on : ℕ → ℕ) {t H : ℕ} (ht : t < H) : on t ≤ wakes H on := by
  calc
    on t ≤ wakes (t+1) on := previous_le_wakes on (t+1)
    _ ≤ wakes H on := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono ht) (by intros; exact Nat.zero_le _)

theorem wakes_constant_succ (m H : ℕ) :
    wakes (H+1) (fun _ => m) = m := by
  induction H with
  | zero => simp [wakes, previous]
  | succ H ih => rw [wakes_succ, ih]; simp [previous]

theorem cost_constant_le (q : ℝ) (hq : 0 ≤ q) (H m : ℕ) :
    cost q H (fun _ => m) ≤ (q + H) * m := by
  have hw : wakes H (fun _ => m) ≤ m := by
    cases H with
    | zero => simp [wakes]
    | succ k => exact (wakes_constant_succ m k).le
  unfold cost
  simp only [poweredTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
  have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hw) hq
  rw [add_mul]
  push_cast
  linarith

end PLTR.Online

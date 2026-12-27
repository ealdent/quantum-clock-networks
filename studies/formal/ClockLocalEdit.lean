import Formal.ClockOrderLink
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Changing only the accessible registers of an already prepared state.
The inaccessible register E can include both detectors and their joint archive.
Any subsequent contact from the accessible registers to E lies outside this test.
-/
noncomputable section
namespace ClockNetwork.LocalEdit
open scoped ComplexConjugate Classical
open Finset OrderLink

variable {A B J E : Type*} [Fintype A] [Fintype B] [Fintype J]

abbrev Table (I : Type*) := I → I → ℂ

/-- K j is a Kraus matrix with input A and output B. The identity is
the complex conjugate of the usual completeness relation. -/
def Complete (K : J → B → A → ℂ) : Prop :=
  ∀ a a', (∑ b, ∑ j, K j b a * conj (K j b a')) = if a = a' then 1 else 0

/-- Apply the operation on A, summing every outcome. The output B may
include a classical outcome register, a new memory, or a discarded system. -/
def act (K : J → B → A → ℂ) (ρ : Table (A × E)) : Table (B × E) :=
  fun x y => ∑ a, ∑ a', (∑ j, K j x.1 a * conj (K j y.1 a')) * ρ (a,x.2) (a',y.2)

def reduced (ρ : Table (A × E)) : Table E :=
  fun x y => ∑ a, ρ (a,x) (a,y)

/-- The full remote density matrix is unchanged, including its coherences.
This linear identity holds for arbitrary input matrices. -/
theorem no_signal {K : J → B → A → ℂ} (h : Complete K) (ρ : Table (A × E)) :
    reduced (act K ρ) = reduced ρ := by
  funext x y
  unfold reduced act
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  unfold Complete at h
  simp [← sum_mul, h, ite_mul]

variable [Fintype E]

/-- For a density matrix and a remote effect F this is its probability. -/
def event (ρ : Table (A × E)) (F : Table E) : ℝ :=
  (∑ x, ∑ y, reduced ρ x y * F y x).re

theorem unchanged {K : J → B → A → ℂ} (h : Complete K)
    (ρ : Table (A × E)) (F : Table E) :
    event (act K ρ) F = event ρ F := by
  simp only [event, no_signal h]

/-- Compare both remote bits at x₁=x₂=0, y=1 and z=0. Neither
the observer's decision nor the tick is made a condition of this event. -/
def agreement (v : ℝ) : ℝ :=
  (game v (7/25) (24/25)).h true false false false +
  (game v (7/25) (24/25)).h true false true true

theorem law (v : ℝ) : agreement v = 1/2 + 12*v/25 := by
  norm_num [agreement, h_law, OrderEcho.sign]
  ring

theorem contrast : agreement (1/2) = 37/50 ∧ agreement 1 = 49/50 ∧
    agreement 1 - agreement (1/2) = 6/25 := by
  norm_num [law]

/-- If ordinary model mismatch accounts for at most ε per probability,
the remaining variation of the two remote events is at least 6/25 - 2ε. -/
theorem robust {p q ε : ℝ} (lo : |p - agreement (1/2)| ≤ ε)
    (hi : |q - agreement 1| ≤ ε) : 6/25 - 2*ε ≤ q-p := by
  linarith only [(abs_le.mp lo).2, (abs_le.mp hi).1, contrast.2.2]

/-- Two different complete local edits, a common prepared state and
one fixed detector. No restricted state space or dynamics is assumed. -/
theorem imitation {B' J' : Type*} [Fintype B'] [Fintype J']
    {K : J → B → A → ℂ} {L : J' → B' → A → ℂ}
    (hk : Complete K) (hl : Complete L) (ρ : Table (A × E)) (F : Table E) :
    3/25 ≤ max |event (act K ρ) F - agreement (1/2)|
                |event (act L ρ) F - agreement 1| := by
  rw [unchanged hk, unchanged hl]
  have m := robust (le_max_left |event ρ F - agreement (1/2)| |event ρ F - agreement 1|)
    (le_max_right _ _)
  linarith only [m]

/-- The scalar minimax bound for this single event cannot be improved. -/
theorem midpoint : max |43/50 - agreement (1/2)| |43/50 - agreement 1| = 3/25 := by
  norm_num [law]

/-- An outcome of a private fair instrument has effect I/2 on the whole
accessible input space, a stronger condition than a fair observed frequency. -/
def Half (K : J → B → A → ℂ) : Prop :=
  ∀ a a', (∑ b, ∑ j, K j b a * conj (K j b a')) = if a = a' then 1/2 else 0

theorem fresh (K : J → B → A → ℂ) (h : Half K) (ρ : Table (A × E)) (F : Table E) :
    event (act K ρ) F = event ρ F / 2 := by
  have eq (x y : E) : reduced (act K ρ) x y = (1/2:ℂ) * reduced ρ x y := by
    unfold reduced act
    rw [sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    unfold Half at h
    simp [← sum_mul, h, ite_mul]
  simp only [event, eq, mul_assoc, ← Finset.mul_sum]
  simp [div_eq_mul_inv, mul_comm]

/-- A fair command predicts agreement for q=1, disagreement for q=0.
No later communication and a fixed remote event give exactly chance,
even with entanglement before the command. -/
theorem chance (K : Bool → J → B → A → ℂ) (h : ∀ q, Half (K q))
    (ρ : Table (A × E)) (F : Table E) :
    1/2 - event (act (K false) ρ) F + event (act (K true) ρ) F = 1/2 := by
  rw [fresh _ (h false), fresh _ (h true)]
  ring

end ClockNetwork.LocalEdit

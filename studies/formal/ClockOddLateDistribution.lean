import Formal.ClockOddLateKernel

/-!
Convert the signed dependence at squared radii into a positive distribution on signed levels. Normalization rescales each odd moment by the same positive number.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First)
open UnitaryClock (Model)
open Filter Topology
variable {X : Type} [Fintype X] {p q f g c r : X → ℝ}
variable {d m k n j : ℕ} {t a b : ℝ}

def square (r : X → ℝ) (i : X) := (r i)^2
def level (c r : X → ℝ) (i : X) := if c i < 0 then -r i else r i
def factor (c r : X → ℝ) := ∑ i, |c i|/r i
def weights (c r : X → ℝ) (i : X) := |c i|/r i/factor c r

omit [Fintype X] in
theorem squared (c r : X → ℝ) (i : X) : level c r i ^ 2 = square r i := by
  unfold level square
  split <;> simp

omit [Fintype X] in
theorem nodes (b : ∀ i, 0 < r i) (w : Function.Injective r) : Function.Injective (square r) := by
  intro i j e
  apply w
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with l|l
  · exact l
  linarith [b i,b j]

theorem total [Nonempty X] (b : ∀ i, 0 < r i) (h : ∀ i, c i ≠ 0) : 0 < factor c r :=
  sum_pos (fun i _ => div_pos (abs_pos.mpr (h i)) (b i)) univ_nonempty

theorem positive [Nonempty X] (b : ∀ i, 0 < r i) (h : ∀ i, c i ≠ 0) (i : X) :
    0 < weights c r i := div_pos (div_pos (abs_pos.mpr (h i)) (b i)) (total b h)

theorem normalized [Nonempty X] (b : ∀ i, 0 < r i) (h : ∀ i, c i ≠ 0) :
    ∑ i, weights c r i = 1 := by
  unfold weights
  rw [← sum_div]
  exact div_self (total b h).ne'

theorem signed (b : ∀ i, 0 < r i) (c : X → ℝ) (i : X) :
    weights c r i * level c r i = c i/factor c r := by
  rw [weights,div_mul_eq_mul_div]
  unfold level
  split
  next h => rw [abs_of_neg h,mul_neg,div_mul_cancel₀ _ (b i).ne',neg_neg]
  next h => rw [abs_of_nonneg (not_lt.mp h),div_mul_cancel₀ _ (b i).ne']

theorem odd (b : ∀ i, 0 < r i) (c : X → ℝ) (n : ℕ) :
    OddLag.moment (weights c r) (level c r) (2*n+1) =
      OddLag.moment c (square r) n / factor c r := by
  rw [OddLag.reduce]
  simp only [OddLag.moment,signed b,squared,sum_div,div_mul_eq_mul_div]

end ClockNetwork.OddLate

import Formal.ClockMonitorDiagonal

/-!
Elementary norm inequalities on the finite function
space. The last bound converts a weak estimate against
arbitrary vectors into a squared operator bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {K : Type} [Fintype K] (u v : K → ℂ)
theorem subtraction :
    weight (u-v) = weight u + weight v - 2*(dot v u).re := by
  simpa only [map_one,one_mul,mul_one] using Readout.difference u v 1

theorem add_radii {c r t : ℝ} (g : 0 ≤ c) (a : 0 ≤ r) (b : 0 ≤ t)
    (p : weight u ≤ r^2*c) (q : weight v ≤ t^2*c) :
    weight (u-v) ≤ (r+t)^2*c := by
  have e := (Apparatus.re_sq v u).trans
    (mul_le_mul q p (weight_nn _) (by positivity))
  have j : -(dot v u).re ≤ r*t*c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq]
    exact e.trans_eq (by ring)
  rw [subtraction]
  linear_combination p + q + 2*j

theorem young (d : ℝ) (c : ℝ) (g : 0 ≤ c) (h : weight u ≤ d^2*c) :
    2*(dot u v).re ≤ c + d^2*weight v := by
  have t := (Apparatus.re_sq u v).trans (mul_le_mul_of_nonneg_right h (weight_nn _))
  apply le_of_sq_le_sq _ (by have := weight_nn v;positivity)
  linear_combination 4*t + sq_nonneg (c-d^2*weight v)

theorem young_neg (d c : ℝ) (h : weight v ≤ d^2*c) :
    -2*(dot u v).re ≤ weight u + d^2*c := by
  have w := weight_nn u
  have t := (Apparatus.re_sq u v).trans (mul_le_mul_of_nonneg_left h w)
  apply le_of_sq_le_sq _ (add_nonneg w ((weight_nn _).trans h))
  linear_combination 4*t + sq_nonneg (weight u-d^2*c)

theorem weak_bound (T : Operator K) (b : ℝ)
    (g : ∀ x y, 2*(dot x (T y)).re ≤ weight x + b*weight y) :
    Witness.BoundedBy T b := by
  intro x
  have k := g (T x) x
  rw [dot_self,Complex.ofReal_re] at k
  linarith only [k]

end ClockNetwork.Monitor

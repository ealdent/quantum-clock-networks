import Formal.ClockPhaseCircleComparison

/-!
The remaining nonnegative term at the diagonal controls the effective number of phases. Pair weights need not be products.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}


def residual (w a : I → ℝ) (u : ℝ) (m : ℕ) :=
  ∑ i, w i * (kernel (cos (2*a i)) m / (u - cos (2*a i)))

def atom (w a : I → ℝ) :=
  ∑ i, if sin (a i) = 0 then w i else 0

theorem double (x : ℝ) : cos (2*x) = 1-2*sin x^2 := by
  rw [cos_two_mul']
  linarith only [sin_sq_add_cos_sq x]

theorem diagonal (h : 1 < u) (q : ∀ i, 0 ≤ w i) (m : ℕ) :
    atom w a * ((m:ℝ)^2 / (u-1)) ≤ residual w a u m := by
  rw [atom,sum_mul]
  refine sum_le_sum fun i _ => ?_
  split
  · next e => rw [double,e];norm_num [peak]
  next =>
    rw [zero_mul]
    exact mul_nonneg (q i) (div_nonneg (nonnegative _ _)
      (sub_nonneg.mpr ((cos_le_one _).trans h.le)))

theorem all (h : 1 < u) (q : ∀ i, 0 ≤ w i) (m : ℕ) :
    residual w a u m ≤ average w a m / (u-1) := by
  rw [average,sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (q i) (nonnegative _ _))
    (sub_pos.mpr h) (sub_le_sub_left (cos_le_one _) _)

theorem tail (h : 1 < u) (c : ∑ i, w i = ∑ j, v j)
    (q : ∀ i, 0 ≤ w i) (r : ∀ j, 0 ≤ v j)
    (d : ∑ i, w i ≤ (m:ℝ)*atom w a)
    (e : ∀ k, 0 < k → k < m → moment v b k = 0) :
    residual v b u m ≤ residual w a u m := by
  refine (all h r m).trans (le_trans ?_ (diagonal h q m))
  rw [exact_mean e le_rfl,← c,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr h.le)
  exact (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg m)).trans_eq (by ring)

end ClockNetwork.PhaseCircle

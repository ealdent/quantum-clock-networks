import Formal.ClockCircleStabilityScale

/-!
Integrate the derivative comparison by subtracting a cubic. The resulting bound is uniform in the number of terms and depends polynomially on the number of ticks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}


def remainder (m : ℕ) (w a : I → ℝ) (v b : J → ℝ) (t : ℝ) :=
  15*(m:ℝ)^2*deficit w a v b t - 2*excess m w a*t^3

theorem derivative (m : ℕ) (w a : I → ℝ) (v b : J → ℝ) (t : ℝ) :
    HasDerivAt (remainder m w a v b)
      (15*(m:ℝ)^2*(curve v b t-curve w a t)-6*t^2*excess m w a) t := by
  have z := (((slope v b t).sub (slope w a t)).const_mul (15*(m:ℝ)^2)).sub
    ((hasDerivAt_pow 3 t).const_mul (2*excess m w a))
  convert z using 1
  norm_num
  ring

theorem integral (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) :
    2*excess m w a*(1/(2*(m:ℝ)))^3 ≤ 15*(m:ℝ)^2 * (PhaseCircle.score v b * (π/2) - PhaseCircle.score w a * (π/2)) := by
  let d := 1/(2*(m:ℝ))
  have t : 0 ≤ d := by unfold d;positivity
  have y : MonotoneOn (remainder m w a v b) (Set.Icc 0 d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (derivative m w a v b x).continuousAt.continuousWithinAt)
      (fun x _ => (derivative m w a v b x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    linarith only [small p g e c hx.1 hx.2.le]
  have z := y (Set.left_mem_Icc.mpr t) (Set.right_mem_Icc.mpr t) t
  rw [show remainder m w a v b 0 = 0 by simp [remainder,deficit,PhaseCircle.at_zero],remainder] at z
  exact (sub_nonneg.mp z).trans (mul_le_mul_of_nonneg_left (sandwich p g e c t).2 (by positivity))

theorem stability (p : 0 < m) (g : Admissible m w a) :
    excess m w a ≤ 30*π*(m:ℝ)^5 * ((∑ i, w i)*PhaseCircle.constant m - PhaseCircle.score w a) := by
  have v := integral p g (regular m (sum_nonneg fun i _ => g.weights i)) (PhaseCircle.total p _).symm
  rw [polygon p] at v
  field_simp at v
  linarith only [v]

end ClockNetwork.CircleStability

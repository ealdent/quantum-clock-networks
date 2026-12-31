import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TorusGravitonEdgeGlobal
import SliceWaveSharpCorrelation

/-! # A quantitative two-frequency estimate -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open ADM.Slice.WaveSharp (phase phase_norm phase_add)
open scoped Real
namespace Spectrum
variable {x y d M : ℝ}

/-- Each frequency bounds the distance from a half-cycle count. -/
theorem phase_fraction (x : ℝ) :
    2 * |x - (round x : ℝ)| ≤ ‖phase (x * π) - 1‖ := by
  have hp : |(x-(round x:ℝ))*π| ≤ π/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round x) Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hp
  rw [abs_mul,abs_of_pos Real.pi_pos,sub_mul, Real.sin_sub_int_mul_pi,abs_mul,
    ←Real.norm_eq_abs ((-1:ℝ) ^ round x),norm_zpow,norm_neg,norm_one,one_zpow,one_mul] at hs
  have hi : (phase (x*π) - 1).im = Real.sin (x*π) := by
    rw [phase,Complex.sub_im,Complex.one_im,sub_zero,Complex.exp_ofReal_mul_I_im]
  have he := Complex.abs_im_le_norm (phase (x*π) - 1)
  rw [hi] at he
  exact (show 2 * |x - (round x:ℝ)| = 2 / π * (|x - (round x:ℝ)| * π)
    by field_simp).trans_le (hs.trans he)

theorem square_error (x : ℝ) {D : ℝ} (hd : 2 * |x - (round x : ℝ)| ≤ D) :
    |x^2 - (round x : ℝ)^2| ≤ D * (|x| + 1/4) := by
  have hl : |x + (round x : ℝ)| ≤ 2 * |x| + 1/2 := by
    rw [show x + (round x:ℝ) = 2 * x - (x - (round x:ℝ)) by ring]
    exact (abs_sub _ _).trans <| add_le_add (by rw [abs_mul,abs_of_pos two_pos]) (abs_sub_round _)
  rw [sq_sub_sq,abs_mul]
  have h := mul_le_mul hl (show |x - (round x:ℝ)| ≤ D/2 by linarith)
    (abs_nonneg _) (by positivity)
  refine h.trans_eq ?_
  ring

theorem det_floor (m n : ℤ) (hm : m ≠ 0) :
    1 ≤ |(n:ℝ)^2 - 2*(m:ℝ)^2| := by
  have he : n^2 - 2*m^2 ≠ 0 := fun h =>
    hm (Pair.Edge.sq_twice_sq (sub_eq_zero.mp h))
  have he' : (1:ℤ) ≤ |n^2 - 2*m^2| := Int.add_one_le_of_lt (abs_pos.mpr he)
  exact_mod_cast he'

#print axioms phase_fraction
#print axioms square_error
#print axioms det_floor

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical

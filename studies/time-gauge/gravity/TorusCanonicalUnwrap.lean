import TorusCanonicalFractions

/-! # Ruling out simultaneous aliasing with an explicit bound -/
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

/-- A nonzero nearest half-cycle at the fundamental forces an observable
phase error, including near repeated cycles at large times. -/
theorem away (hm : round x ≠ 0)
    (h₁ : ‖phase (x*π) - 1‖ ≤ d)
    (h₂ : ‖phase (Real.sqrt 2*x*π) - 1‖ ≤ d) : 1 ≤ d * (4 * |x| + 1) := by
  let y := Real.sqrt 2*x
  have hzero := (norm_nonneg _).trans h₁
  have hs : y^2 = 2*x^2 := by unfold y; rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have hy : |y| ≤ 2 * |x| := by
    unfold y
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (abs_nonneg _)
  have he : |(round y:ℝ)^2 - 2*(round x:ℝ)^2| ≤
      |y^2-(round y:ℝ)^2| + 2*|x^2-(round x:ℝ)^2| := by
    have hw := abs_sub (2*(x^2-(round x:ℝ)^2)) (y^2-(round y:ℝ)^2)
    rw [hs,show 2*(x^2-(round x:ℝ)^2)-(2*x^2-(round y:ℝ)^2) =
      (round y:ℝ)^2-2*(round x:ℝ)^2 by ring,add_comm] at hw
    simpa only [hs,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] using hw
  have h₃ := (det_floor _ (round y) hm).trans he
  have h₄ := square_error x ((phase_fraction _).trans h₁)
  have h₅ := (square_error y ((phase_fraction _).trans h₂)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hy le_rfl) hzero)
  linarith only [h₃,h₄,h₅,hzero]

theorem phase_error (hx : |x| ≤ M)
    (h₁ : ‖phase (x*π) - 1‖ ≤ d)
    (h₂ : ‖phase (Real.sqrt 2*x*π) - 1‖ ≤ d) :
    |x| ≤ (1 + M*(4*M+1)) * d := by
  have hd := (norm_nonneg _).trans h₁
  have hM := (abs_nonneg _).trans hx
  by_cases hm : round x = 0
  · have he := (phase_fraction _).trans h₁
    rw [hm,Int.cast_zero,sub_zero] at he
    exact (by linarith : |x| ≤ d).trans (le_mul_of_one_le_left hd (le_add_of_nonneg_right (by positivity)))
  have h₃ := (away hm h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (show 4 * |x| + 1 ≤ 4*M+1 by linarith) hd)
  have h₄ := mul_le_mul_of_nonneg_left h₃ hM
  linarith only [hx,h₄,hd]

#print axioms away
#print axioms phase_error

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical

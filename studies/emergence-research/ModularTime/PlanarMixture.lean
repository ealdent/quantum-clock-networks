import ModularTime.PlanarScore
import ModularTime.MismatchFilter

noncomputable section
namespace ModularTime.Undated
open Real

open MeasureTheory SpectrumTest

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

def corr (t : ℝ) := ∫ x, cos (x*t) ∂μ

def test (a b d : ℝ) : ℝ := edge (corr μ (a-b)) (corr μ (a-d)) (corr μ (b-d))

theorem planar_int (a b d : ℝ) :
    Integrable (fun x => planar (x*a) (x*b) (x*d)) μ := by
  simp only [planar, edge, ← mul_sub]
  exact ((integrable_const _).sub' ((integrable_cos _ _).const_mul _)).sub
    (((integrable_cos _ _).sub' (integrable_cos _ _)).const_mul _)

theorem test_eq (a b d : ℝ) :
    (∫ x, planar (x*a) (x*b) (x*d) ∂μ) = test μ a b d := by
  simp only [planar, test, edge, corr, ← mul_sub]
  rw [integral_sub ((integrable_const _).sub' ((integrable_cos _ _).const_mul _))
    (((integrable_cos _ _).sub' (integrable_cos _ _)).const_mul _),
    integral_sub (integrable_const _) ((integrable_cos _ _).const_mul _),
    integral_const_mul, integral_const_mul, integral_sub (integrable_cos _ _) (integrable_cos _ _)]
  simp

theorem six (a b c d e f : ℝ) :
    bound ≤ test μ a b d + test μ a c e + test μ b c f := by
  have h1 : Integrable (fun x => planar (x*a) (x*b) (x*d) +
      planar (x*a) (x*c) (x*e)) μ := (planar_int _ _ _ _).add (planar_int _ _ _ _)
  rw [← test_eq, ← test_eq, ← test_eq,
    ← integral_add (planar_int _ _ _ _) (planar_int _ _ _ _),
    ← integral_add h1 (planar_int _ _ _ _)]
  simpa using integral_mono (integrable_const bound)
    (h1.add (planar_int μ b c f))
    (fun x => score (x*a) (x*b) (x*c) (x*d) (x*e) (x*f))

end ModularTime.Undated


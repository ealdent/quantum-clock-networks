import ModularTime.SineSlope

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


/-- Rescale physical times by T and energies by 1/T, so the randomized
delay has density 2(1-u) on the unit interval. -/
def weight (t : ℝ) := 2*(1-t)
def draw : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsFiniteMeasure draw := by unfold draw; infer_instance

def avg (f : ℝ → ℝ) := ∫ u, weight u * f u ∂draw

theorem in_draw : ∀ᵐ t ∂draw, 0 < t ∧ t ≤ 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem weight_nonneg : ∀ᵐ t ∂draw, 0 ≤ weight t := by
  filter_upwards [in_draw] with t h
  unfold weight
  linarith [h.2]

theorem weight_bound : ∀ᵐ t ∂draw, ‖weight t‖ ≤ 2 := by
  filter_upwards [in_draw,weight_nonneg] with t h v
  rw [norm_of_nonneg v,weight]
  linarith [h.1]

theorem avg_const (x : ℝ) : avg (fun _ => x) = x := by
  unfold avg draw
  rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  have h (u : ℝ) (_ : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => (2*t-t^2)*x) (weight u*x) u := by
    have v := hasDerivAt_id' u
    convert ((v.const_mul 2).sub (v.pow 2)).mul_const x using 1
    unfold weight
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (by
    apply Continuous.intervalIntegrable
    unfold weight
    fun_prop)]
  ring

theorem avg_sin (x : ℝ) : avg (fun u => sin (x*u)) = sine x := by
  by_cases d : x = 0
  · simp [avg,d,sine]
  unfold avg draw
  rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  have h (u : ℝ) (_ : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => -2*(x*(1-t)*cos (x*t)+sin (x*t))/x^2)
        (weight u * sin (x*u)) u := by
    have v := hasDerivAt_id' u
    have z := v.const_mul x
    convert ((((((v.const_sub 1).const_mul x).mul z.cos).add z.sin).const_mul (-2)).div_const
      (x^2)) using 1
    unfold weight
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (by
    apply Continuous.intervalIntegrable
    unfold weight
    fun_prop)]
  simp only [mul_one,sub_self,mul_zero,cos_zero,sin_zero,sine]
  ring


end ModularTime.SpectrumTest


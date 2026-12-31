import SliceHarmonicWeightBoundary
import Mathlib.Analysis.Complex.RealDeriv

/-! # Exact normal derivative of the symmetric interval weight -/
noncomputable section
namespace ADM.Slice.Confidence.Harmonic
open Set Filter Complex
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000

variable {a b t : ℝ} {z : ℂ}

theorem W_origin (ha : 0 < a) (hab : a < b) :
    HasDerivAt (W a b) ((2/Real.pi*(1/a-1/b):ℝ):ℂ) 0 := by
  have hd := W_hasDeriv (z := 0) (by simp) (regular_zero ha hab)
  convert hd using 1
  push_cast
  simp only [zero_add,zero_sub,div_neg,one_div,mul_inv_rev,inv_I]
  symm
  calc
    _ = -(I*I) * ((2:ℂ)/Real.pi * ((a:ℂ)⁻¹-(b:ℂ)⁻¹)) := by ring
    _ = _ := by rw [I_mul_I,neg_neg,one_mul]

theorem W_deriv (ha : 0 < a) (hab : a < b) :
    HasDerivAt (fun x : ℝ => (W a b x).re) (2/Real.pi*(1/a-1/b)) 0 := by
  have hd : HasDerivAt (W a b) ((2/Real.pi*(1/a-1/b):ℝ):ℂ) ((0:ℝ):ℂ) := by
    rw [ofReal_zero]
    exact W_origin ha hab
  simpa only [ofReal_re] using hd.real_of_complex

theorem W_ratio_limit (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x : ℝ => (W a b x).re / x) (𝓝[>] 0) (𝓝 (2/Real.pi*(1/a-1/b))) := by
  simpa only [W_zero ha hab,ofReal_zero,zero_re,zero_add,sub_zero,smul_eq_mul,inv_mul_eq_div]
    using (W_deriv ha hab).tendsto_slope_zero_right

#print axioms W_origin
#print axioms W_deriv
#print axioms W_ratio_limit
end ADM.Slice.Confidence.Harmonic

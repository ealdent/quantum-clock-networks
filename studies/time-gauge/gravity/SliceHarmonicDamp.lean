import SliceConfidenceHalf

/-! # Removing boundary singularities by analytic contractions -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence.Harmonic
open Complex
variable {a b L E C τ : ℝ} {z : ℂ} {F : ℂ → ℂ}

/-- A contractive factor with a single zero on the boundary. -/
def damp (τ : ℝ) (z : ℂ) := z / (z + τ)

theorem damp_ne (h : 0 < τ) (hz : 0 ≤ z.re) : z + τ ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp only [add_re,ofReal_re,zero_re] at this
  linarith

theorem damp_diff (h : 0 < τ) (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ (damp τ) z :=
  differentiableAt_id.div (differentiableAt_id.add_const _) (damp_ne h hz)

theorem damp_norm (h : 0 < τ) (hz : 0 ≤ z.re) : ‖damp τ z‖ ≤ 1 := by
  rw [damp,norm_div,div_le_one (norm_pos_iff.mpr (damp_ne h hz)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [add_re,ofReal_re,add_im,ofReal_im,add_zero]
  nlinarith [mul_nonneg h.le hz]

theorem damp_limit (hz : z ≠ 0) :
    Tendsto (fun τ : ℝ => damp τ z) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun τ : ℝ => damp τ z) 0 :=
    continuousAt_const.div (continuousAt_const.add continuous_ofReal.continuousAt)
      (by simpa using hz)
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa only [damp,ofReal_zero,add_zero,div_self hz] using ht

#print axioms damp_ne
#print axioms damp_diff
#print axioms damp_norm
#print axioms damp_limit

end Confidence.Harmonic

end ADM.Slice

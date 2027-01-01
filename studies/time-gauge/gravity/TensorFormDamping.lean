import TensorFormWave

/-! # Exact sign and kernel of the quadratic vacuum damping on smooth perturbations -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

open HJ.Flow HJ.RadialTT

theorem log_norm (c s : ℝ) (v : Fields J) :
    Real.log ‖amplitudeRatio c s v‖ =
      -(response (point c (Real.exp (s/2))) v v).re / (4*(hubble c)^2) := by
  rw [amplitudeRatio,Complex.norm_exp,Real.log_exp,total,phaseTerm,remainder,
    ← show ((2*(hubble c)^2:ℝ):ℂ) = 2*(hubble c:ℂ)^2 by push_cast; rfl]
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.add_re,
    Complex.div_ofReal_re,Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im]
  ring

theorem damped_iff {c : ℝ} (hc : c ≠ 0) (s : ℝ) (v : Fields J) :
    ‖amplitudeRatio c s v‖ < 1 ↔ ¬Invisible v := by
  have hp : 0 < ‖amplitudeRatio c s v‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hh : hubble c ≠ 0 := Complex.ofReal_ne_zero.mp (rate_ne hc)
  rw [← Real.log_lt_log_iff hp one_pos,Real.log_one,log_norm,
    div_lt_iff₀ (by positivity),zero_mul,neg_lt_zero,definite v (imag_point _ _).ge]

theorem helicity_norm {p : Lattice} {A : Tensor ℝ} (hp : p ≠ 0) (ha : TT p A)
    (c s r : ℝ) {e : ℝ} (he : e^2 = 1) :
    Real.log ‖amplitudeRatio c s (helicity p A r e)‖ =
      -(symbol (point c (Real.exp (s/2))) (freq p)).re * pair A A / (4*(hubble c)^2) := by
  rw [log_norm,helical (imag_point _ _).ge hp ha,helical_norm hp ha _ he,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

#print axioms log_norm
#print axioms damped_iff
#print axioms helicity_norm

end ADM.Quantum.TensorForm

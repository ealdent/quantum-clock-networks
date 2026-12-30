import TensorCubicDilation
import TensorCubicPhase

/-! # The endpoint amplitudes have different leading magnitudes at every pair of times -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable (T : Triple) {c : ℝ} {z : ℂ}

def envelope (c t : ℝ) := T.slope / |hubble c|^3 / size c t

theorem envelope_pos (hc : c ≠ 0) (t : ℝ) : 0 < envelope T c t :=
  div_pos (div_pos T.slope_pos (pow_pos (abs_pos.mpr (Complex.ofReal_ne_zero.mp (rate_ne hc))) _))
    (size_pos c t)

theorem envelope_injective (hc : c ≠ 0) : Function.Injective (envelope T c) := by
  intro s t he
  have h := Complex.ofReal_ne_zero.mp (rate_ne hc)
  have k : T.slope / |hubble c|^3 ≠ 0 := div_ne_zero T.slope_pos.ne'
    (pow_ne_zero _ (abs_ne_zero.mpr h))
  rw [envelope,envelope,div_eq_mul_inv,div_eq_mul_inv _ (size c t)] at he
  have r := inv_injective (mul_left_cancel₀ k he)
  rw [size,size,Real.exp_eq_exp] at r
  exact mul_left_cancel₀ h r

theorem weight_scaled (hc : c ≠ 0) (n : ℕ) (t : ℝ) :
    ‖weight (T.dilate n) c t‖ / N n^2 =
      ‖numerator (T.dilate n) (path c t) / (N n:ℂ)^2‖ / |hubble c|^2 := by
  rw [weight,integral,← conformal hc,norm_div,norm_neg,norm_mul,Complex.norm_exp_ofReal_mul_I,
    mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (N_pos _)]
  ring

theorem weight_limit (hc : c ≠ 0) (t : ℝ) :
    Tendsto (fun n => ‖weight (T.dilate n) c t‖ / N n^2) atTop (𝓝 (envelope T c t)) := by
  simp_rw [weight_scaled T hc]
  convert (numerator_limit T (path c t)).norm.div_const (|hubble c|^2) using 2
  simp only [path,point,envelope,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos T.slope_pos,abs_of_pos (size_pos c t)]
  ring

#print axioms envelope_pos
#print axioms envelope_injective
#print axioms weight_scaled
#print axioms weight_limit

end ADM.Quantum.HJ.TensorCubic

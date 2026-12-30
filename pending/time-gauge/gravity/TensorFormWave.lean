import TensorFormPhase
import HJCoMoving

/-! # The normalized mode wave and the scale error of the assembled tensor amplitude -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

open HJ.Flow HJ.RadialTT
variable {c : ℝ} {p : Lattice} {A : Tensor ℝ}

theorem local_phase (c s : ℝ) (v w : Fields J) :
    phaseTerm c s v w = Complex.I *
      (pairing (HJ.hessianAt (HJ.rescale s HJ.background) (HJ.correction c 0)
        (HJ.stretch s v)) (HJ.stretch s w):ℂ) := by
  rw [phaseTerm,HJ.first_correction,map_smul,LinearMap.smul_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul]

def amplitudeRatio (c s : ℝ) (v : Fields J) := Complex.exp (total c s v v / 2)

theorem scale (c s r : ℝ) (v : Fields J) :
    total c s (r • v) (r • v) = (r:ℂ)^2 * total c s v v := by
  rw [total,total,phaseTerm,phaseTerm,remainder,remainder,mul_left,symmetric_response,
    mul_left,Complex.real_smul,Complex.real_smul]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem matches_wave (hc : c ≠ 0) (hp : p ≠ 0) (h : TT p A) (hu : pair A A = 2)
    (t r x : ℝ) :
    tensorWave c (freq p) (datum c) t x = tensorWave c (freq p) (datum c) t 0 *
      amplitudeRatio c (logScale c t) (x • mode p A r) := by
  rw [amplitudeRatio,scale,lorentzian hc hp h,normalized hp hu,size_eq]
  simp only [tensorWave,HJ.Gaussian.psi,HJ.Gaussian.exponent,width,Complex.ofReal_zero,
    Complex.ofReal_one,mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem rate_bound (c s : ℝ) (v w : Fields J) :
    ‖total c s v w - phaseTerm c s v w - remainder c 0 v w‖ ≤
      (‖point c (Real.exp (s/2))‖ * ((control v + control w)/2)) / ‖2*(hubble c:ℂ)^2‖ := by
  have e := lipschitz v w ((imag_point c (Real.exp (s/2))).ge) (show 0 ≤ (0:ℂ).re from le_rfl)
  rw [sub_zero] at e
  rw [total,add_sub_cancel_left,remainder,remainder,← sub_div,neg_sub_neg,
    norm_div,norm_sub_rev]
  exact div_le_div_of_nonneg_right e (norm_nonneg _)

#print axioms local_phase
#print axioms matches_wave
#print axioms rate_bound

end ADM.Quantum.TensorForm

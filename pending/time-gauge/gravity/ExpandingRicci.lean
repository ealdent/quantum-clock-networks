import ExpandingVolume

/-! # The finite curvature counterterm and its remaining rates -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def ricciDrift (r : R) := br (gravity r) (mult Conformal.curvature)
def ricciPair (r : R) := br (ricciDrift r) (mult Conformal.curvature)

def feedback (a : ℝ) (r : R) := ((Complex.I*(a:ℂ))^2/2) • ricciPair r
def spatialChange (a : ℝ) (r : R) :=
  mult (gradTerm r) + (Complex.I * (a:ℂ)) • ricciDrift r

variable (a c κ b d : ℝ) (r : R) (t : ℝ)

theorem ricci_on_carrier :
    br (carrier κ c r) (mult Conformal.curvature) =
      (Complex.I * (c:ℂ) * (-1/4)) • mult (curve r) := by
  rw [carrier,left_add,core_preserves κ r ricci_geom,zero_add,
    drift,left_smul,trace_curvature,smul_smul]

theorem ricci_on_remainder :
    br (remnant d r) (mult Conformal.curvature) = ricciDrift r := by
  rw [remnant,left_add,fourth,commute_coeff,add_zero]
  rfl

theorem ricci_cross (h : a*c = -4) :
    waveNumber a (2/3*t) * (Complex.I * (c:ℂ) * (-1/4)) = -ex (2/3*t) := by
  have e : (a:ℂ) * c = -4 := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
      using congrArg Complex.ofReal h
  rw [waveNumber,show Complex.I * (a:ℂ) * ex (2/3*t) * (Complex.I * c * (-1/4)) =
    Complex.I^2 * ((a:ℂ) * c) * (-1/4) * ex (2/3*t) by ring,Complex.I_sq,e]
  ring

theorem ricci_linear :
    waveNumber a (2/3*t) * ex (-2*t) = ex (-4/3*t) * (Complex.I * a) := by
  rw [waveNumber,mul_assoc,product_ex,show (2/3:ℝ) + -2 = -4/3 by norm_num,mul_comm]

theorem ricci_quadratic :
    (waveNumber a (2/3*t)^2/2) * ex (-2*t) = ex (-2/3*t) * ((Complex.I * a)^2/2) := by
  rw [show waveNumber a (2/3*t)^2 / 2 * ex (-2*t) =
    (ex (2/3*t) * ex (2/3*t) * ex (-2*t)) * ((Complex.I * a)^2/2) by unfold waveNumber; ring,
    product_ex,product_ex,show (2/3:ℝ) + 2/3 + -2 = -2/3 by norm_num]

theorem ricci_cancel (h : a*c = -4) :
    ricciTilt a t (carrier κ c r) =
      carrier κ c r - ex (2/3*t) • mult (curve r) := by
  rw [ricciTilt,tilt,ricci_on_carrier,left_smul,br_mult,smul_zero,smul_zero,add_zero,
    smul_smul,ricci_cross a c t h,neg_smul (ex (2/3*t)) (mult (curve r))]
  abel

theorem ricci_rest :
    ricciTilt a t (ex (-2*t) • remnant d r) =
      ex (-2*t) • remnant d r +
        ex (-4/3*t) • (Complex.I*(a:ℂ)) • ricciDrift r +
        ex (-2/3*t) • feedback a r := by
  rw [ricciTilt,tilt,left_smul,ricci_on_remainder,left_smul,
    smul_smul (waveNumber a (2/3*t)),smul_smul (waveNumber a (2/3*t)^2/2),
    ricci_linear,ricci_quadratic,feedback,ricciPair,smul_smul,smul_smul]

#print axioms ricci_cross
#print axioms ricci_linear
#print axioms ricci_quadratic
#print axioms ricci_cancel
#print axioms ricci_rest

end ADM.Quantum.Response

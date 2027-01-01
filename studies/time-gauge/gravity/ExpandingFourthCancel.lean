import ExpandingFourthTrace

/-! # The fourth-order trace coboundary on polynomial waves -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

theorem pair_mult (r : R) :
    ricciPair r = (-2:ℂ) • mult (Half.lapse r * density) := by
  rw [ricciPair,ricciDrift,gravity_comm A₀ ricci_geom,Half.halfK_double,Half.halfGamma_eq]
  rfl

theorem trace_density (r : R) :
    br (traceDrift r) (mult density) = (1/8:ℂ) • ricciPair r := by
  have e : mult (Half.halfGamma r metric.v density) =
      mult ((1/8:ℝ) • Half.halfGamma r A₀ A₀) := by
    apply mult_by_value
    apply (ofLabel_eq _ _).mp
    rw [map_smul,trace_half]
  rw [traceDrift,gravity_comm metric.v volume_geom,Half.halfK_double,e,ricciPair,
    ricciDrift,gravity_comm A₀ ricci_geom,Half.halfK_double,coeff_mult,coeffOp,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,smul_comm (-2:ℂ)]

theorem carrier_density (κ c : ℝ) (r : R) :
    br (carrier κ c r) (mult density) =
      (Complex.I * (c:ℂ) * (1/8)) • ricciPair r := by
  rw [carrier,drift,left_add,core_preserves κ r metric_density,zero_add,
    left_smul,trace_density,smul_smul]

theorem pair_commutes (r : R) (f : L) : br (ricciPair r) (mult f) = 0 := by
  rw [pair_mult,left_smul,br_mult,smul_zero]

/-- Cubing the curvature coefficient is exact when its product with
the volume coefficient is -4. -/
theorem cancellation {a c : ℝ} (h : a*c = -4) (κ : ℝ) (r : R) :
    (Complex.I * (a:ℂ)^3) • br (carrier κ c r) (mult density) =
      -feedback a r := by
  have e : (a:ℂ) * c = -4 := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
      using congrArg Complex.ofReal h
  rw [carrier_density,smul_smul,feedback,← neg_smul _ (ricciPair r)]
  congr 1
  linear_combination ((Complex.I * (a:ℂ))^2/8) * e

def phase (a t : ℝ) := tilt (waveNumber (a^3) (-2/3*t)) density

theorem phase_carrier {a c : ℝ} (h : a*c = -4) (κ : ℝ) (r : R) (t : ℝ) :
    phase a t (carrier κ c r) =
      carrier κ c r - ex (-2/3*t) • feedback a r := by
  have e : br (br (carrier κ c r) (mult density)) (mult density) = 0 := by
    rw [carrier_density,left_smul,pair_commutes,smul_zero]
  rw [phase,tilt,e,smul_zero,add_zero,waveNumber,Complex.ofReal_pow,
    mul_comm _ (ex _),← smul_smul,cancellation h,
    smul_neg (ex _) (feedback a r)]
  abel

theorem phase_feedback (a t : ℝ) (r : R) :
    phase a t (feedback a r) = feedback a r := by
  apply tilt_fix
  rw [feedback,left_smul,pair_commutes,smul_zero]

#print axioms pair_mult
#print axioms trace_density
#print axioms carrier_density
#print axioms cancellation
#print axioms phase_carrier
#print axioms phase_feedback
end ADM.Quantum.Response.Fourth

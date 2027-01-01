import ExpandingFourthCancel

/-! # Finite terms produced by the fourth-order phase -/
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

def sixth (a : ℝ) (r : R) :=
  (Complex.I * (a:ℂ)^3) • br (spatialChange a r) (mult density)
def nextDrift (a d : ℝ) (r : R) :=
  (Complex.I * (a:ℂ)^3) • br (remnant d r) (mult density)
def nextPair (a d : ℝ) (r : R) :=
  ((Complex.I * (a:ℂ)^3)^2/2) • br (br (remnant d r) (mult density)) (mult density)

theorem sixth_eq (a : ℝ) (r : R) :
    sixth a r = (2*(a:ℂ)^4) • mult (Half.halfGamma r A₀ density) := by
  rw [sixth,spatialChange,left_add,br_mult,zero_add,left_smul,ricciDrift,
    gravity_comm A₀ ricci_geom,Half.halfK_double,smul_smul,smul_smul]
  congr 1
  linear_combination -2 * (a:ℂ)^4 * Complex.I_sq

theorem nextPair_eq (a d : ℝ) (r : R) :
    nextPair a d r = (a:ℂ)^6 • mult (Half.halfGamma r density density) := by
  rw [nextPair,remnant,left_add,fourth,commute_coeff,add_zero,gravity_comm density metric_density,
    Half.halfK_double,smul_smul]
  congr 1
  linear_combination -(a:ℂ)^6 * Complex.I_sq

variable (a t b d : ℝ) (r : R)

theorem phase_spatial :
    phase a t (ex (-4/3*t) • spatialChange a r) =
      ex (-4/3*t) • spatialChange a r + ex (-2*t) • sixth a r := by
  have e : br (br (spatialChange a r) (mult density)) (mult density) = 0 := by
    rw [spatialChange,left_add,br_mult,zero_add,left_smul,left_smul,ricciDrift,
      gravity_comm A₀ ricci_geom,Half.halfK_double,left_smul,br_mult,smul_zero,smul_zero]
  rw [phase,tilt,left_smul,left_smul,e,smul_zero,smul_zero,add_zero,
    waveNumber,Complex.ofReal_pow,sixth,smul_smul,smul_smul,
    mul_assoc,product_ex,show (-2/3:ℝ) + -4/3 = -2 by norm_num,mul_comm _ (ex (-2*t))]

theorem phase_remainder :
    phase a t (ex (-2*t) • remnant d r) =
      ex (-2*t) • remnant d r +
        ex (-8/3*t) • nextDrift a d r + ex (-10/3*t) • nextPair a d r := by
  have e : waveNumber (a^3) (-2/3*t) * ex (-2*t) =
      ex (-8/3*t) * (Complex.I * (a:ℂ)^3) := by
    rw [waveNumber,Complex.ofReal_pow,mul_assoc,product_ex,
      show (-2/3:ℝ) + -2 = -8/3 by norm_num,mul_comm]
  have k : (waveNumber (a^3) (-2/3*t)^2/2) * ex (-2*t) =
      ex (-10/3*t) * ((Complex.I * (a:ℂ)^3)^2/2) := by
    rw [waveNumber,Complex.ofReal_pow]
    calc
      _ = (ex (-2/3*t) * ex (-2/3*t) * ex (-2*t)) * ((Complex.I * (a:ℂ)^3)^2/2) := by ring
      _ = _ := by rw [product_ex,product_ex,show (-2/3:ℝ) + -2/3 + -2 = -10/3 by norm_num]
  rw [phase,tilt,left_smul,left_smul,smul_smul,smul_smul,e,k,nextDrift,nextPair,
    smul_smul,smul_smul]

#print axioms sixth_eq
#print axioms nextPair_eq
#print axioms phase_spatial
#print axioms phase_remainder
end ADM.Quantum.Response.Fourth

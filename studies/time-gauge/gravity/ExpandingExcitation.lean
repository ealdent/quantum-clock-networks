import ExpandingVacuum
import ConformalLie

/-! # Vacuum conjugation fixes the sign and the shifted mass of the first excitation -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

theorem probe_dilation (r f : R) :
    br (scalarDrift r) (mult (probe f)) = (-2:ℂ) • position (times r (region.constant f)) := by
  have e : mult ((dilation r).S (field (region.constant f))) =
      mult ((2:ℝ) • field (times r (region.constant f))) := by
    apply mult_by_value
    intro z
    rw [dilation,vertical_rate,(basic_const f).field_velocity]
    apply congrArg avg
    rw [times,field,map_smul,map_mul,map_mul,map_ofNat,read_scalar,map_mul,map_mul,map_mul]
    change region.read z (region.constant f) * sigma z *
      (2 * region.read z (Half.lapse r) * phi z) =
      (2:ℝ) • (region.read z (Half.lapse r) * region.read z (region.constant f) *
        sigma z * phi z)
    rw [two_smul]
    ring
  rw [← position_probe,position,scalar_differentiates,e,coeff_mult,coeffOp,smul_smul,
    Complex.ofReal_ofNat,neg_one_mul]
  rfl

theorem probe_trace (r f : R) :
    br (traceDrift r) (mult (probe f)) = (3/8:ℂ) • position (times r (region.constant f)) := by
  have h : (3:L) * half L = algebraMap ℝ L (3/2) := by
    rw [half,show (3/2:ℝ) = 3 * (1/2) by ring,map_mul,map_ofNat]
  have e : Conformal.Z (Half.lapse r) (probe f) =
      (3/2:ℝ) • field (times r (region.constant f)) := by
    rw [probe,Weight.smearedHalf,Conformal.Z_mul,Conformal.Z_mul,Conformal.Z_fixed,
      Conformal.Z_scalar,Conformal.Z_half,field,times,Algebra.smul_def,h]
    ring
  rw [trace_action,e,coeff_mult,coeffOp,smul_smul,position]
  congr 1
  push_cast
  ring

def down (g : L) := (-Complex.I) • momentum g

theorem excitation (c m : ℝ) (r f : R) :
    br (limitNormal c m r) (mult (probe f)) =
      down (times r (region.constant f)) + (m:ℂ) • position (times r (region.constant f)) := by
  have e : br (kinetic r) (mult (probe f)) = down (times r (region.constant f)) := by
    rw [down,← kinetic_position (basic_const f),smul_smul,neg_mul,Complex.I_mul_I,
      neg_neg,one_smul,position_probe]
  rw [limitNormal,drift,left_add,left_add,left_smul,left_smul,e,probe_trace,probe_dilation,
    exponentH,rateH]
  push_cast
  module

theorem down_seed (f : L) : down f seed = 0 := by
  rw [down,momentum,LinearMap.smul_apply,translation_seed,smul_zero]

theorem down_probe (g : L) (f : R) :
    br (down g) (mult (probe f)) = (-1:ℂ) • mult (region.constant f * g) := by
  rw [down,left_smul,← position_probe,skew,canonical (basic_const f),
    ← neg_smul Complex.I (mult _),smul_smul,neg_mul_neg,Complex.I_mul_I]

#print axioms probe_dilation
#print axioms probe_trace
#print axioms excitation
#print axioms down_seed
#print axioms down_probe

end ADM.Quantum.Response

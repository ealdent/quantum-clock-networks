import ExpandingVacuum
import ConformalLie

/-! # Local half-volume is a translating clock for the limiting constraint -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def reading (f : R) : Op := mult (Weight.smearedHalf f)

theorem Geometry.clock (f : R) : Geometry (Weight.smearedHalf f) := by
  intro z p
  apply congrArg avg
  rw [Weight.smearedHalf,map_mul,map_mul,Region.read_const,Region.read_const]
  exact congrArg (f * ·) (fixed_sigma z p)

theorem Geometry.dilation_commute {a : L} (ha : Geometry a) (r : R) :
    br (scalarDrift r) (mult a) = 0 := by
  have e := ha.vertical_null (2 * Half.lapse r * scalar)
  rw [← show Complex.I • scalarDrift r = Calculus.D (vertical (2 * Half.lapse r * scalar))
        from scalarDrift_eq r,left_smul] at e
  exact (smul_eq_zero.mp e).resolve_left Complex.I_ne_zero

theorem clock_action (c m : ℝ) (r : R) {a : L} (ha : Geometry a) :
    br (limitNormal c m r) (mult a) =
      (Complex.I * (c:ℂ) / 4) • mult (Conformal.Z (Half.lapse r) a) := by
  rw [limitNormal,drift,left_add,left_add,left_smul,left_smul,ha.scalar_null,ha.dilation_commute,
    trace_action,zero_add,smul_zero,add_zero,smul_smul]
  congr 1
  ring

theorem Z_reading (r f : R) : Conformal.Z (Half.lapse r) (Weight.smearedHalf f) =
    (3/2:ℝ) • region.constant (r*f) := by
  have h : (3:L) * half L = algebraMap ℝ L (3/2) := by
    rw [half,show (3/2:ℝ) = 3 * (1/2) by ring,map_mul,map_ofNat]
  rw [Weight.smearedHalf,Conformal.Z_mul,Conformal.Z_fixed,zero_mul,zero_add,
    Conformal.Z_half,h,Algebra.smul_def,Half.lapse,map_mul]
  calc
    _ = algebraMap ℝ L (3/2) * (region.constant r * region.constant f) *
        (Half.factor * halfDensity) := by ring
    _ = _ := by rw [Half.factor_half,mul_one]

theorem constant_op (f : R) : mult (region.constant f) = (avg f:ℂ) • (1:Op) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  rw [mult_apply,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul]
  exact congrArg (fun x : ℝ => (x:ℂ) * p.val z) (congrArg avg (region.read_const z f))

theorem translates (c m : ℝ) (r f : R) :
    br (limitNormal c m r) (reading f) =
      (-Complex.I * rateH c * (avg (r*f):ℂ)) • (1:Op) := by
  rw [reading,clock_action _ _ _ (Geometry.clock f),Z_reading,coeff_mult,coeffOp,
    constant_op,smul_smul,smul_smul,rateH]
  congr 1
  push_cast
  ring

#print axioms Geometry.clock
#print axioms clock_action
#print axioms Z_reading
#print axioms constant_op
#print axioms translates

end ADM.Quantum.Response

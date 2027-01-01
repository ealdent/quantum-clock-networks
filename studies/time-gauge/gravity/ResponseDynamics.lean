import ResponseProbe
import ResponseLimits

/-! # Canonical oscillator from normal commutators -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

variable {f g : L}

theorem basic_const (f : R) : Basic (region.constant f) :=
  fun z v => region.velocity_const z (vert v) f

theorem field_eq (f : L) (r : R) :
    field (times r f) = region.constant r * f * scalar := by
  rw [field,times,Half.lapse]
  calc
    _ = region.constant r * f * scalar * (Half.factor * halfDensity) := by ring
    _ = _ := by rw [Half.factor_half,mul_one]

theorem quadratic_velocity (f : L) (r : R) (z : Q) :
    region.velocity z (monomial r 2) (vert (region.read z (f*Half.factor))) =
      region.read z ((2:ℝ) • field (times r f)) := by
  have e := (basic_const r).mul basic_half
  rw [monomial,Weight.smearedHalf,Region.velocity_mul,e z _,zero_mul,zero_add,pow_two,
    Region.velocity_mul,vert_phi,field_eq]
  simp only [map_mul,map_smul,Region.read_const,read_scalar]
  change r * sigma z * (region.read z f * nu z * phi z +
    phi z * (region.read z f * nu z)) = (2:ℝ) • (r * region.read z f * phi z)
  rw [two_smul]
  calc
    _ = (r * region.read z f * phi z + r * region.read z f * phi z) * (nu z * sigma z) := by ring
    _ = _ := by rw [nu_sigma,mul_one]

theorem quadratic_shift (r : R) (f : L) :
    mult ((vertical (f * Half.factor)).S (monomial r 2)) =
    (2:ℂ) • position (times r f) := by
  have h : mult ((vertical (f * Half.factor)).S (monomial r 2)) =
      mult ((2:ℝ) • field (times r f)) := by
    refine mult_by_value fun z => ?_
    rw [vertical_rate,quadratic_velocity]
    rfl
  rw [h,coeff_mult,coeffOp,Complex.ofReal_ofNat]
  rfl

theorem core_position (κ : ℝ) (r : R) (hf : Basic f) :
    act (core κ r) (position f) = momentum (times r f) := by
  rw [act,core,mass,left_add,position,commute_coeff,add_zero]
  exact kinetic_position hf r

theorem core_momentum (κ : ℝ) (r : R) (hf : Basic f) :
    act (core κ r) (momentum f) = (-(κ:ℂ)) • position (times r f) := by
  rw [act,core,mass,coeffOp,momentum,left_add,skew (kinetic r),
    translation_comm (hf.mul basic_factor),show -(0:Op) = 0 by abel,zero_add,
    left_smul,skew,HJ.Oscillation.shift_mult,quadratic_shift]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  simp only [LinearMap.smul_apply,LinearMap.neg_apply,Submodule.coe_neg,
    Submodule.coe_smul_of_tower,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination ((κ:ℂ) * (position (times r f) p).val z) * Complex.I_sq

theorem core_second (κ : ℝ) (r s : R) (hf : Basic f) :
    word (core κ) (position f) [s,r] =
      (-(κ:ℂ)) • position (times s (times r f)) := by
  rw [word,word,word,core_position κ r hf,core_momentum κ s (hf.times r)]

#print axioms field_eq
#print axioms quadratic_shift
#print axioms core_position
#print axioms core_momentum
#print axioms core_second

end ADM.Quantum.Response

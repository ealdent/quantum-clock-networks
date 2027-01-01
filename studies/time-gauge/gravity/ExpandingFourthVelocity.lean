import ExpandingFourthExtract

/-! # Unit-lapse recovery of the change of scalar derivative -/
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

def velocityTest (f : R) : L := 2 * (coefficient 1 * region.constant f)

theorem velocity_value (z : Q) (f : R) :
    region.read z (velocityTest f) = 2 * (region.read z (coefficient 1) * f) := by
  rw [velocityTest,map_mul,map_ofNat,map_mul,Region.read_const]

theorem velocity_one (z : Q) :
    region.read z (velocityTest (sigma z ^ 3)) = 1 := by
  rw [velocity_value,coefficient_read,← nu_sq]
  change 2 * (1 * nu z * half R * nu z ^ 2 * sigma z ^ 3) = 1
  calc
    _ = 2 * half R * (nu z * sigma z)^3 := by ring
    _ = 1 := by rw [nu_sigma,two_half,one_pow,one_mul]

theorem velocity_pair (a : L) (f : R) :
    mult ((vertical (velocityTest f)).S a) =
      (2:ℂ) • mult (Half.halfGamma 1 (NormalField.fieldTest f) a) := by
  rw [← Complex.ofReal_ofNat 2]
  change _ = coeffOp 2 _
  rw [← coeff_mult]
  apply mult_by_value
  intro z
  rw [vertical_rate,region.euler,vert_pair,velocity_value,HJ.value_smul,mixed_value,
    NormalField.scalar_mom,gravPair,unpack_pack,zero_pair,mul_zero,zero_add,matterPair]
  change avg (region.mom z a none * (2*(region.read z (coefficient 1)*f))) =
    2 * avg (f * (region.read z (coefficient 1) * region.mom z a none))
  rw [two_mul (avg _)]
  rw [← map_add]
  congr 1
  ring

theorem velocity_double (a : L) (f : R) :
    br (br (kinetic 1) (mult a)) (mult (NormalField.fieldTest f)) =
      (-1:ℂ) • mult ((vertical (velocityTest f)).S a) := by
  have e := scalar_direction 1 (NormalField.fieldTest f) (velocityTest f) (by
    intro z
    rw [velocity_value,NormalField.scalar_mom]
    rfl)
  have h := congrArg (fun A => Complex.I • br A (mult a)) e
  dsimp only at h
  rw [left_smul,smul_smul,Complex.I_mul_I,translation_mult] at h
  rw [swap_right _ _ _ (br_mult _ _),← h,smul_smul,neg_one_mul,neg_neg,one_smul]

theorem velocity_gravity (a : L) (f : R) :
    br (br (gravity 1) (mult a)) (mult (NormalField.fieldTest f)) = 0 := by
  rw [gravity,left_sub,left_sub,velocity_double,velocity_pair,smul_smul,
    swap_right _ (mult a) _ (br_mult _ _),Half.halfK_double,neg_one_mul]
  abel

theorem velocity_specialize (a : L) (z : Q) :
    v₀ z ((vertical (velocityTest (sigma z ^ 3))).S a) =
      v₀ z ((NormalField.slide 1).S a) := by
  rw [(vertical _).value,(NormalField.slide _).value,vert_at,velocity_one,NormalField.slide_X]
  rfl

theorem projected_kinetic (a : L) :
    projectScalar (br (kinetic 1) (mult a)) = br translateScalar (mult a) := by
  apply project_of_read
  intro p z
  rw [translate_mult,extraction,testAt,velocity_double,LinearMap.smul_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,neg_one_mul,neg_neg,
    mult_seed,atom_apply,velocity_specialize,mult_apply]

theorem projected_gravity (a : L) : projectScalar (br (gravity 1) (mult a)) = 0 := by
  apply project_of_zero
  intro z
  rw [testAt,velocity_gravity,LinearMap.zero_apply]
  rfl

#print axioms velocity_one
#print axioms velocity_pair
#print axioms velocity_double
#print axioms projected_kinetic
#print axioms projected_gravity

end ADM.Quantum.Response.Fourth

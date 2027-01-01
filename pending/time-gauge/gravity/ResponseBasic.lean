import ResponseVertical
import NormalWaveMomentum

/-! # Metric coefficients of scalar position and momentum -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

/-- Constant under all vertical displacements, pointwise in space. -/
def Basic (a : L) := ∀ z f, region.velocity z a (vert f) = 0

variable {a b : L}

theorem Basic.mul (ha : Basic a) (hb : Basic b) : Basic (a*b) := by
  intro z f
  rw [Region.velocity_mul,ha z f,hb z f,mul_zero,zero_mul,add_zero]

theorem basic_half : Basic halfDensity := by
  intro z f
  rw [velocity_halfDensity,vert,NormalField.vertical_v,mul_zero]

theorem basic_factor : Basic Half.factor := by
  exact (show Basic metric.w from NormalField.vertical_w).mul basic_half

theorem basic_lapse (r : R) : Basic (Half.lapse r) :=
  (show Basic (region.constant r) from fun z f => region.velocity_const z (vert f) r).mul
    basic_factor

theorem basic_coefficient (r : R) : Basic (coefficient r) :=
  ((basic_lapse r).mul (show Basic (half L) from fun z f =>
    region.velocity_real z (vert f) (1/2))).mul NormalField.vertical_w

theorem vert_phi (z : Q) (v : R) : region.velocity z scalar (vert v) = v := by
  rw [vert,velocity_scalar,project_pack _ (fun _ _ => rfl),unpack_pack]

theorem Basic.derivative (ha : Basic a) (z : Q) (v : R) :
    (vertical a).dX z (vert v) = 0 := by
  funext j
  cases j
  · exact ha z v
  · exact zero_velocity _ _

theorem vertical_rate (a b : L) (z : Q) :
    region.calculus.value z ((vertical a).S b) =
      avg (region.velocity z b (vert (region.read z a))) := by
  rw [(vertical a).value,vert_at,region.euler]
  rfl

theorem mult_by_value {a b : L}
    (h : ∀ z, region.calculus.value z a = region.calculus.value z b) :
    mult a = mult b := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  rw [mult_apply,mult_apply,h]

theorem Geometry.vertical_null (ha : Geometry a) (b : L) :
    br (Calculus.D (vertical b)) (mult a) = 0 := by
  have e : mult ((vertical b).S a) = mult 0 := by
    apply mult_by_value
    intro z
    rw [vertical_rate,region.euler,vert_pair,ha.no_scalar,zero_mul,map_zero,value_zero]
  rw [HJ.Oscillation.shift_mult,e,mult_zero,smul_zero]

#print axioms Basic.mul
#print axioms basic_factor
#print axioms basic_coefficient
#print axioms Basic.derivative
#print axioms vertical_rate
#print axioms Geometry.vertical_null

end ADM.Quantum.Response

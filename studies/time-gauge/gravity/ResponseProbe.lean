import ResponseTranslation
import ResponseFiltered

/-! # Heisenberg position, momentum and the scalar canonical relation -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def field (f : L) := f * halfDensity * scalar
def position (f : L) : Op := mult (field f)
def momentum (f : L) : Op := Calculus.D (vertical (f * Half.factor))
def times (r : R) (f : L) : L := Half.lapse r * f

variable {f g : L}

theorem position_probe (f : R) : position (region.constant f) = mult (probe f) := rfl

theorem position_degree (f : L) : Degree 0 (position f) := Degree.multiplier _

theorem momentum_degree (f : L) : Degree 0 (momentum f) :=
  fun _ ha => ha.vertical_null _

theorem Basic.times (hf : Basic f) (r : R) : Basic (Response.times r f) :=
  (basic_lapse r).mul hf

theorem Basic.field_velocity (hf : Basic f) (z : Q) (x : R) :
    region.velocity z (field f) (vert x) = region.read z f * sigma z * x := by
  rw [field,Region.velocity_mul,(hf.mul basic_half) z x,zero_mul,zero_add,map_mul,vert_phi]
  rfl

theorem Basic.field_mom (hf : Basic f) (z : Q) :
    region.mom z (field f) none = region.read z f * sigma z := by
  have e (x : R) : avg (region.mom z (field f) none * x) =
      avg (region.read z f * sigma z * x) := by
    rw [← vert_pair,← region.euler,hf.field_velocity]
  apply sub_eq_zero.mp
  apply avg_square
  rw [sub_mul,map_sub,e,sub_self]

theorem field_symbol (hf : Basic f) (z : Q) (r : R) :
    region.read z (times r f * Half.factor) =
      2 * (region.read z (coefficient r) * region.mom z (field f) none) := by
  rw [times,map_mul,map_mul,Half.read_lapse,hf.field_mom,coefficient_read,← nu_sq]
  have hn : region.read z Half.factor = nu z := rfl
  rw [hn]
  have e : 2 * half R = 1 := two_half
  calc
    _ = (r * nu z * region.read z f * nu z) * (2 * half R) * (nu z * sigma z) := by
      rw [e,nu_sigma,mul_one,mul_one]
    _ = _ := by ring

theorem kinetic_position (hf : Basic f) (r : R) :
    Complex.I • br (kinetic r) (position f) = momentum (times r f) :=
  scalar_direction _ _ _ (fun z => field_symbol hf z r)

theorem canonical (hf : Basic f) (g : L) :
    br (position f) (momentum g) = Complex.I • mult (f*g) := by
  have e : mult ((vertical (g * Half.factor)).S (field f)) = mult (f*g) := by
    apply mult_by_value
    intro z
    rw [vertical_rate,hf.field_velocity,map_mul (region.read z)]
    change avg (region.read z f * sigma z * (region.read z g * nu z)) =
      avg (region.read z (f*g))
    rw [map_mul (region.read z),show region.read z f * sigma z * (region.read z g * nu z) =
        region.read z f * region.read z g * (nu z * sigma z) by ring,
      nu_sigma,mul_one]
  rw [position,momentum,skew,HJ.Oscillation.shift_mult,e,neg_smul Complex.I (mult (f*g))]
  abel

#print axioms position_probe
#print axioms position_degree
#print axioms momentum_degree
#print axioms Basic.field_mom
#print axioms kinetic_position
#print axioms canonical

end ADM.Quantum.Response

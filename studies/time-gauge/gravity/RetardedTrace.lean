import RetardedExtract

/-! # Scalar information in the first and second normal responses

All normal smears and the multiplier in the commutator are fixed
to the unit profile. Only the input atom is varied here.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def contact : L := Half.factor * (1 - constR L (3/16) * (scalar * scalar))
def scale (z : Q) (x : Point) := eval x (region.read z Half.factor)
def field (z : Q) (x : Point) := eval x (phi z)
def level (d t : ℝ) := d * (1 - 3/16 * t^2)
def slope (d t : ℝ) := -(3/16) * d^3 * t * (1 + 3/16 * t^2)
def size (d t : ℝ) := d^3 * (1 + t^2 / 8)

theorem scale_pos (z : Q) (x : Point) : 0 < scale z x := Half.factor_pos z x

theorem scale_sq (z : Q) (x : Point) : scale z x ^ 2 = eval x (g z).w := by
  rw [scale,← map_pow,← map_pow,Half.factor_sq,read_w]

theorem read_sub (z : Q) (a b : L) :
    region.read z (a-b) = region.read z a - region.read z b := map_sub (region.read z) a b
theorem read_neg (z : Q) (a : L) :
    region.read z (-a) = -region.read z a := map_neg (region.read z) a

theorem contact_at (z : Q) (x : Point) :
    eval x (region.read z contact) = level (scale z x) (field z x) := by
  simp only [contact,level,scale,field,read_scalar,map_mul,read_sub,map_sub,map_one,constR,AlgHom.commutes]
  rw [show algebraMap ℝ ℝ (3/16) = 3/16 from rfl]
  ring

theorem V_probe (f : R) : V 1 (probe f) = c f * contact := by
  change V 1 (c f * halfDensity * scalar) = _
  rw [V_mul,V_mul,V_c,V_half,V_scalar,contact,Half.factor,psi,chi,c_one,weight]
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  simp only [map_mul,map_add,map_zero,map_one,read_sub,map_sub,map_ofNat,constR,AlgHom.commutes]
  rw [show algebraMap ℝ ℝ (3/16) = 3/16 from rfl,show algebraMap ℝ ℝ (-1/8) = -1/8 from rfl,
      show eval x (region.read z (half L)) = 1/2 from rfl]
  ring

theorem V_factor_one : V 1 Half.factor = -(3 * half L * weight * Half.factor) := by
  simpa only [Half.lapse,map_one,one_mul,chi,c_one] using V_lapse 1 1

theorem contact_velocity (z : Q) (x : Point) :
    eval x (region.read z (V 1 contact)) = slope (scale z x) (field z x) := by
  have sub (a b : L) : V 1 (a-b) = V 1 a - V 1 b := map_sub (V 1) a b
  rw [contact,V_mul,V_factor_one,sub,Derivation.map_one_eq_zero,V_mul,V_const,V_mul,
    V_scalar,psi,c_one,weight]
  simp only [map_mul,map_add,map_zero,map_one,read_sub,map_sub,map_ofNat,read_neg,map_neg,constR,
    AlgHom.commutes,read_scalar,read_w,← scale_sq z x]
  rw [show algebraMap ℝ ℝ (3/16) = 3/16 from rfl,show algebraMap ℝ ℝ (-1/8) = -1/8 from rfl,
      show eval x (region.read z (half L)) = 1/2 from rfl]
  unfold slope scale field
  ring

def first (u : Interaction) (Λ : ℝ) (f : R) : Wave :=
  response u Λ 1 1 (atom (probe f))

def second (u : Interaction) (Λ : ℝ) (f : R) : Wave :=
  response u Λ 1 1 (first u Λ f)

theorem first_eq (u : Interaction) (Λ : ℝ) (f : R) :
    first u Λ f = atom (c f * contact) := by
  rw [first,response_atom,one_mul,V_probe]

theorem second_eq (u : Interaction) (Λ : ℝ) (f : R) :
    second u Λ f = atom (c f * V 1 contact) := by
  rw [second,first_eq,response_atom,one_mul,V_mul,V_c,zero_mul,zero_add]

theorem detect_field {a b : R} (h : ∀ f : R, avg (f*a) = avg (f*b)) : a=b := by
  apply sub_eq_zero.mp
  apply avg_square
  rw [mul_sub,map_sub,h,sub_self]

theorem localize {p q : L} {z t : Q}
    (h : ∀ f, (atom (c f*p)).val z = (atom (c f*q)).val t) :
    region.read z p = region.read t q := by
  apply detect_field
  intro f
  have e := h f
  rw [atom_apply,atom_apply,Complex.ofReal_inj] at e
  change avg (region.read z (c f * p)) = avg (region.read t (c f * q)) at e
  rwa [map_mul (region.read z),map_mul (region.read t),read_c,read_c] at e

theorem first_detects {u : Interaction} {Λ : ℝ} {z t : Q}
    (h : ∀ f, (first u Λ f).val z = (first u Λ f).val t) (x : Point) :
    level (scale z x) (field z x) = level (scale t x) (field t x) := by
  simp only [first_eq] at h
  rw [← contact_at,← contact_at,localize h]

theorem second_detects {u : Interaction} {Λ : ℝ} {z t : Q}
    (h : ∀ f, (second u Λ f).val z = (second u Λ f).val t) (x : Point) :
    slope (scale z x) (field z x) = slope (scale t x) (field t x) := by
  simp only [second_eq] at h
  rw [← contact_velocity,← contact_velocity,localize h]

#print axioms contact_at
#print axioms contact_velocity
#print axioms first_detects
#print axioms second_detects
end ADM.Quantum.Retarded

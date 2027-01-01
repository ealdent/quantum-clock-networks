import ExpandingBranch

/-! # Local quadratic scalar exponent and the two trace variations -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def square : L := metric.v * scalar^2
def dilation (r : R) := vertical (2 * Half.lapse r * scalar)
def scalarDrift (r : R) := br (kinetic r) (mult square)

theorem square_velocity (z : Q) (v : R) :
    region.velocity z square (vert v) = 2 * (g z).v * phi z * v := by
  rw [square,pow_two,Region.velocity_mul,vert,NormalField.vertical_v,
    zero_mul,zero_add,Region.velocity_mul,read_scalar,read_v]
  change (g z).v * (region.velocity z scalar (vert v) * phi z +
    phi z * region.velocity z scalar (vert v)) = _
  rw [vert_phi]
  ring

theorem square_mom (z : Q) :
    region.mom z square none = 2 * (g z).v * phi z := by
  have e (x : R) : avg (region.mom z square none * x) =
      avg (2 * (g z).v * phi z * x) := by
    rw [← vert_pair,← region.euler,square_velocity]
  apply sub_eq_zero.mp
  apply avg_square
  rw [sub_mul,map_sub,e,sub_self]

theorem square_symbol (r : R) (z : Q) :
    region.read z (2 * Half.lapse r * scalar) =
      2 * (region.read z (coefficient r) * region.mom z square none) := by
  rw [square_mom,coefficient_read,map_mul,map_mul,map_ofNat,Half.read_lapse,read_scalar]
  have h : 2 * half R = 1 := two_half
  calc
    _ = 2 * (r * region.read z Half.factor) * phi z * (2 * half R) * ((g z).v * (g z).w) := by
      rw [h,(g z).volume,mul_one,mul_one]
    _ = _ := by ring

theorem scalarDrift_eq (r : R) :
    Complex.I • scalarDrift r = Calculus.D (dilation r) :=
  scalar_direction r _ _ (square_symbol r)

theorem scalar_differentiates (r : R) (a : L) :
    br (scalarDrift r) (mult a) = (-1:ℂ) • mult ((dilation r).S a) := by
  have h := congrArg (fun A => Complex.I • br A (mult a)) (scalarDrift_eq r)
  dsimp only at h
  rw [left_smul,smul_smul,Complex.I_mul_I,dilation,translation_mult] at h
  rw [dilation,← h,smul_smul,neg_one_mul,neg_neg,one_smul]

theorem scalar_quadratic (r : R) :
    br (scalarDrift r) (mult square) = (-4:ℂ) • mult (monomial r 2) := by
  have h : mult ((dilation r).S square) = mult ((4:ℝ) • monomial r 2) := by
    apply mult_by_value
    intro z
    rw [dilation,vertical_rate,square_velocity]
    change avg _ = avg (region.read z ((4:ℝ) • monomial r 2))
    congr 1
    apply eval_ext
    intro x
    simp only [map_smul,smul_eq_mul,map_mul,map_ofNat,Half.read_lapse,read_scalar,
      monomial_at,← sigma_sq,← show ∀ z, nu z = region.read z Half.factor from fun _ => rfl,
      map_pow]
    have e := congrArg (eval x) (nu_sigma z)
    rw [map_mul,map_one] at e
    linear_combination (4 * eval x r * eval x (sigma z) * eval x (phi z)^2) * e
  rw [scalar_differentiates,h,coeff_mult,coeffOp,Complex.ofReal_ofNat,smul_smul]
  congr 1
  ring

theorem trace_quadratic (r : R) :
    br (traceDrift r) (mult square) = (3/4:ℂ) • mult (monomial r 2) := by
  have h : Conformal.Z (Half.lapse r) square = (3:ℝ) • monomial r 2 := by
    rw [square,pow_two,Conformal.Z_mul,Conformal.Z_v,Conformal.Z_mul,
      Conformal.Z_scalar,zero_mul,mul_zero,zero_add,mul_zero,add_zero,
      monomial,Weight.smearedHalf,Half.lapse,← Half.factor_volume,Algebra.smul_def,map_ofNat]
    ring
  rw [trace_action,h,coeff_mult,coeffOp,Complex.ofReal_ofNat,smul_smul]
  congr 1
  ring

#print axioms square_mom
#print axioms square_symbol
#print axioms scalarDrift_eq
#print axioms scalar_differentiates
#print axioms scalar_quadratic
#print axioms trace_quadratic

end ADM.Quantum.Response

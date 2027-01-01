import ResponsePotential
import ResponseSpatial

/-! # Normal form for the potential and kinetic operators -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def coeffOp (x : ℝ) (a : L) : Op := (x:ℂ) • mult a

theorem coeff_mult (x : ℝ) (a : L) : mult (x • a) = coeffOp x a := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  simp only [coeffOp,mult_apply,HJ.value_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

theorem ex_add (x y : ℝ) : ex x * ex y = ex (x+y) := by
  rw [ex,ex,ex,Real.exp_add,Complex.ofReal_mul]

theorem ex_zero : ex 0 = 1 := by rw [ex,Real.exp_zero,Complex.ofReal_one]

theorem normalize_kinetic (r : R) (t : ℝ) :
    ex t • conj t (Half.halfK r) = kinetic r + ex (-2*t) • gravity r := by
  rw [kinetic_conj,smul_add,smul_smul,smul_smul,ex_add,ex_add,add_neg_cancel,ex_zero,one_smul,
    show t + -3*t = -2*t by ring]

theorem normalize_mono (r : R) (n : ℕ) (x t : ℝ) :
    ex t • conj t (mult (x • monomial r n)) =
    ex ((2-n:ℝ)*t) • coeffOp x (monomial r n) := by
  have h : conj t (mult (monomial r n)) = ex ((1-n:ℝ)*t) • mult (monomial r n) := by
    rw [conj_mult]
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext z
    simp only [mult_apply,pull_value,monomial_path,ex,LinearMap.smul_apply,
      Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc]
  rw [coeff_mult,coeffOp,conj_smul,h,smul_comm (x:ℂ),smul_smul,ex_add,
    show t + (1-n:ℝ)*t = (2-n:ℝ)*t by ring]

def mass (κ : ℝ) (r : R) : Op := coeffOp (κ/2) (monomial r 2)
def cubic (b : ℝ) (r : R) : Op := coeffOp (b/6) (monomial r 3)
def fourth (d : ℝ) (r : R) : Op := coeffOp (d/24) (monomial r 4)

theorem normalize_interaction (κ b d : ℝ) (r : R) (t : ℝ) :
    ex t • conj t (mult (Half.generator (Half.effective (potential κ b d) 0) r)) =
    mass κ r + ex (-t) • cubic b r + ex (-2*t) • fourth d r := by
  rw [potential_split,mult_add,mult_add,conj_add,conj_add,smul_add,smul_add,
    normalize_mono,normalize_mono,normalize_mono,
    show (2-((2:ℕ):ℝ))*t = 0 by norm_num,ex_zero,one_smul,
    show (2-((3:ℕ):ℝ))*t = -t by push_cast; ring,
    show (2-((4:ℕ):ℝ))*t = -2*t by push_cast; ring]
  rfl

#print axioms coeff_mult
#print axioms normalize_kinetic
#print axioms normalize_mono
#print axioms normalize_interaction

end ADM.Quantum.Response

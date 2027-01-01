import ProfileEuler
import HalfVarianceLift

/-! # Variance and a corrected metric momentum lifted to ADM tests -/
noncomputable section
namespace ADM.Quantum.ProfileScale
open TorusSpace Wheeler HJ Weight Polynomial
open HalfFock (P)
open HalfFock.Variance (poly poly_eval moment)
open HalfFock.Dilation (euler corrected)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 252000
set_option maxHeartbeats 1170000

variable {G : L → Prop} (g : Graded G) (S : ↥(domain G) →ₗ[ℂ] P)

variable (ι : P →ₗ[ℂ] ↥(domain G))

def reading (S : ↥(domain G) →ₗ[ℂ] P) := poly.comp S

def variance := ι.comp (HalfFock.Variance.liftVar.comp S)

theorem variance_eq (hι : ∀ p, S (ι p) = p) (p : domain G) :
    reading S (variance S ι p) = X * reading S p := by
  rw [reading,variance,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    hι,HalfFock.Variance.poly_liftVar,LinearMap.comp_apply]

def coefficient : ℂ := ((3/2:ℝ):ℂ) * (-Complex.I)

private def correction {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P V : Module.End ℂ E) : Module.End ℂ E :=
  P + (coefficient * (1/2:ℂ)) • (LinearMap.id - V)

def generator : Module.End ℂ (domain G) :=
  correction (E := ↥(domain G)) (momentum g) (variance S ι)

theorem raw (hS : Projected S) (p : domain G) :
    reading S (momentum g p) = coefficient • euler (reading S p) :=
  momentum_euler g S hS p

theorem lift_eq (hS : Projected S) (hι : ∀ p, S (ι p) = p) (p : domain G) :
    reading S (generator g S ι p) = coefficient • corrected (reading S p) := by
  have e : generator g S ι p =
      momentum g p + (coefficient * (1/2:ℂ)) • (p - variance S ι p) := rfl
  erw [e,map_add,map_smul,map_sub (reading S),variance_eq S ι hι,raw g S hS,
    HalfFock.Dilation.corrected_apply,sub_mul,one_mul]
  rw [smul_add coefficient (euler _),smul_smul]

theorem corrected_mul (q : ℂ[X]) :
    corrected (X*q) = X*q + X * corrected q := by
  rw [HalfFock.Dilation.corrected_apply,HalfFock.Dilation.corrected_apply,
    HalfFock.Dilation.euler_apply,HalfFock.Dilation.euler_apply,derivative_mul,
    derivative_X,one_mul,mul_add,mul_add,mul_smul_comm]
  rw [mul_left_comm X (1-X),add_assoc]

theorem commutator (hS : Projected S) (hι : ∀ p, S (ι p) = p) (p : domain G) :
    reading S (generator g S ι (variance S ι p) - variance S ι (generator g S ι p)) =
      coefficient • reading S (variance S ι p) := by
  erw [map_sub (reading S),lift_eq g S ι hS hι,variance_eq S ι hι,variance_eq S ι hι,
    lift_eq g S ι hS hι,corrected_mul,mul_smul_comm,smul_add,add_sub_cancel_right]

#print axioms variance_eq
#print axioms raw
#print axioms lift_eq
#print axioms corrected_mul
#print axioms commutator
end ADM.Quantum.ProfileScale

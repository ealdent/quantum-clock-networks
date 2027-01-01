import GowdyBackAngular

/-! # A separating polynomial matrix element

The test takes the real part of the difference between evaluation at
all ones and at the origin, after application to the constant polynomial.
It annihilates scalar operators. It is not a quantum expectation value.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

namespace Polynomial
open MvPolynomial
variable {ι : Type*}

def onOne : Op ι →ₗ[ℝ] Domain ι :=
  (LinearMap.applyₗ (R := ℂ) (M₂ := Domain ι) (1 : Domain ι)).restrictScalars ℝ

def sample (r : ℂ) : Op ι →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp
    ((((aeval (fun _ : ι => r)).toLinearMap).restrictScalars ℝ).comp onOne)

def contrast : Op ι →ₗ[ℝ] ℝ := sample 1 - sample 0

theorem sample_apply (r : ℂ) (A : Op ι) :
    sample r A = (aeval (fun _ : ι => r) (A 1)).re := rfl

theorem annihilates {A : Op ι} {c : ℂ} (h : A 1 = c • (1 : Domain ι)) :
    contrast A = 0 := by
  rw [contrast,LinearMap.sub_apply,sample_apply,sample_apply,h]
  simp

theorem square_apply (a b : ℝ) (i : ι) :
    ((a • q i + b • p i) * (a • q i + b • p i)) 1 =
      a • (a • (X i * X i : Domain ι) + b • ((-Complex.I) • (1 : Domain ι))) := by
  have h (z : Domain ι) : (a • q i + b • p i) z =
      a • (X i * z) + b • ((-Complex.I) • pderiv i z) := rfl
  rw [Module.End.mul_apply,h 1,pderiv_one,smul_zero,smul_zero,add_zero,mul_one,
    LinearMap.map_smul_of_tower,h,pderiv_X_self]

theorem contrast_sq (a b : ℝ) (i : ι) :
    contrast ((a • q i + b • p i) * (a • q i + b • p i)) = a^2 := by
  rw [contrast,LinearMap.sub_apply,sample_apply,sample_apply,square_apply]
  simp [AlgHom.map_smul_of_tower, Complex.real_smul]
  ring

theorem contrast_scaled (k a b : ℝ) (i : ι) :
    contrast ((k • (a • q i + b • p i)) * (k • (a • q i + b • p i))) = k^2*a^2 := by
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,contrast_sq,smul_eq_mul,smul_eq_mul]
  ring

#print axioms sample_apply
#print axioms contrast_sq
#print axioms contrast_scaled
end Polynomial
end ADM.Gowdy.Back

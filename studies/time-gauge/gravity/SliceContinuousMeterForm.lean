import SliceContinuousMeterBase

/-! # Symmetric real forms of continuous meter coefficients -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

namespace Readout
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

def form (g : C(Ω,ℝ)) (x y : E) : ℝ := (⟪x,D.avg g y⟫_ℂ).re

theorem form_add (f g : C(Ω,ℝ)) (x y : E) :
    D.form (f+g) x y = D.form f x y + D.form g x y := by
  rw [form,map_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  rfl

theorem form_sub (f g : C(Ω,ℝ)) (x y : E) :
    D.form (f-g) x y = D.form f x y - D.form g x y := by
  rw [form,map_sub,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  rfl

theorem form_smul (r : ℝ) (f : C(Ω,ℝ)) (x y : E) :
    D.form (r • f) x y = r * D.form f x y := by
  rw [form,map_smul,ContinuousLinearMap.smul_apply,inner_smul_right_eq_smul,
    Complex.smul_re,smul_eq_mul]
  rfl

theorem form_symm (f : C(Ω,ℝ)) (x y : E) : D.form f x y = D.form f y x := by
  have he : ⟪D.avg f x,y⟫_ℂ = ⟪x,D.avg f y⟫_ℂ := (D.self f).isSymmetric _ _
  rw [form,← he,← inner_conj_symm,Complex.conj_re]
  rfl

theorem form_add_left (f : C(Ω,ℝ)) (x y z : E) :
    D.form f (x+y) z = D.form f x z + D.form f y z := by
  rw [form,inner_add_left,Complex.add_re]
  rfl

theorem form_add_right (f : C(Ω,ℝ)) (x y z : E) :
    D.form f x (y+z) = D.form f x y + D.form f x z := by
  rw [form,map_add,inner_add_right,Complex.add_re]
  rfl

theorem form_smul_left (f : C(Ω,ℝ)) (r : ℝ) (x y : E) :
    D.form f (r • x) y = r * D.form f x y := by
  rw [form,inner_smul_left_eq_smul,Complex.smul_re,smul_eq_mul]
  rfl

theorem form_smul_right (f : C(Ω,ℝ)) (r : ℝ) (x y : E) :
    D.form f x (r • y) = r * D.form f x y := by
  rw [form_symm,form_smul_left,form_symm _ _ y x]

/-- The integrated square of the formal expression f x - y, with scalar weight g. -/
def variance (f g : C(Ω,ℝ)) (x y : E) :=
  D.form (g*f*f) x x - 2 * D.form (g*f) x y + D.form g y y

#print axioms form_symm
#print axioms form_smul
#print axioms variance

end Readout
end ADM.Slice.ContinuousMeter

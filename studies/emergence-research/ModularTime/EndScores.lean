import ModularTime.CliffRepeat

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

/-- The input can be an unnormalized branch from any prefix. -/
def mean (R : Op H) (x : H) := ‖yes R x‖^2 - ‖yes (-R) x‖^2

def signed (A : Op H) (f : H → ℝ) (x : H) := f (yes A x) - f (yes (-A) x)
def ignored (A : Op H) (f : H → ℝ) (x : H) := f (yes A x) + f (yes (-A) x)
def quadratic (A : Op H) (x : H) := (⟪x,A x⟫_ℂ).re

theorem observable (r : Bit R) : mean R = quadratic R := by
  funext x
  have t : ⟪x,R x⟫_ℂ = ⟪x,yes R x⟫_ℂ - ⟪x,yes (-R) x⟫_ℂ := by
    rw [← inner_sub_right,yes_apply,yes_apply,LinearMap.neg_apply]
    congr 1
    module
  rw [r.square,r.neg.square] at t
  simp only [mean,quadratic,t,Complex.sub_re,Complex.ofReal_re]

theorem signed_form (A B : Op H) (x : H) :
    signed A (quadratic B) x = ((⟪A x,B x⟫_ℂ).re + (⟪x,B (A x)⟫_ℂ).re)/2 := by
  simp only [signed,quadratic,yes_apply,LinearMap.neg_apply,map_smul,map_add,map_neg,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    inner_neg_left,inner_neg_right,map_div₀,map_one,map_ofNat]
  norm_num
  ring

theorem ignored_form (A B : Op H) (x : H) :
    ignored A (quadratic B) x = (quadratic B x + quadratic B (A x))/2 := by
  simp only [ignored,quadratic,yes_apply,LinearMap.neg_apply,map_smul,map_add,map_neg,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    inner_neg_left,inner_neg_right,map_div₀,map_one,map_ofNat]
  norm_num
  ring

theorem signed_sym (A : Op H) (sym : ∀ x y, ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ) (x : H) :
    signed A (quadratic B) x = (⟪A x,B x⟫_ℂ).re := by
  rw [signed_form,← sym x (A x),← inner_conj_symm (B x) (A x)]
  simp only [Complex.conj_re]
  ring

theorem pair (A : Op H) (b : Bit B) (x : H) :
    signed A (mean B) x = (⟪A x,B x⟫_ℂ).re := by rw [observable b,signed_sym A b.sym]

end ModularTime.Endpoints


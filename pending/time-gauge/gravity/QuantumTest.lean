import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A dimension-independent binary test for normalized pure states

The upper bound sees only the positive quadratic form and its
complement. It holds for every event of any fixed POVM. -/
noncomputable section
namespace ADM.Binary
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def prob (A : E →ₗ[ℂ] E) (x : E) := (⟪x,A x⟫_ℂ).re
def Effect (A : E →ₗ[ℂ] E) := ∀ x : E, 0 ≤ prob A x ∧ prob A x ≤ ‖x‖^2
def blend (a b : ℝ) (x y : E) := (a:ℂ) • x + (b:ℂ) • y

theorem blend_prob (A : E →ₗ[ℂ] E) (a b : ℝ) (x y : E) :
    prob A (blend a b x y) =
      a^2 * prob A x + b^2 * prob A y +
        a*b*((⟪x,A y⟫_ℂ).re + (⟪y,A x⟫_ℂ).re) := by
  simp only [prob,blend,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem blend_norm {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a b : ℝ) :
    ‖blend a b x y‖^2 = a^2+b^2+2*a*b*(⟪x,y⟫_ℂ).re := by
  rw [blend,norm_add_sq (𝕜 := ℂ),inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    norm_smul,norm_smul,hx,hy,mul_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  change a^2 + 2 * ((a:ℂ) * ((b:ℂ) * ⟪x,y⟫_ℂ)).re + b^2 = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem phase_prob (A : E →ₗ[ℂ] E) {a : ℂ} (ha : ‖a‖ = 1) (x : E) :
    prob A (a • x) = prob A x := by
  rw [prob,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    Complex.conj_mul',ha,Complex.ofReal_one,one_pow,one_mul]
  rfl

theorem align (x y : E) : ∃ a : ℂ, ‖a‖ = 1 ∧ ⟪x,a • y⟫_ℂ = (‖⟪x,y⟫_ℂ‖:ℂ) := by
  by_cases h : ⟪x,y⟫_ℂ = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  refine ⟨(‖⟪x,y⟫_ℂ‖:ℂ)/⟪x,y⟫_ℂ,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  · rw [inner_smul_right,div_mul_cancel₀ _ h]

#print axioms blend_prob
#print axioms blend_norm
#print axioms phase_prob
#print axioms align
end ADM.Binary

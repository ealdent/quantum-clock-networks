import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! All deviations use one stationary target. The norm may in particular
be the trace norm, scaled by a half. The real plane is represented by ℂ. -/
namespace ModularTime.Grids
open Real
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem middle (x y z : V) (u v : ℝ)
    (h₂ : ‖(2:ℝ)⁻¹ • (x + z)‖ ≤ u)
    (h₃ : ‖(3:ℝ)⁻¹ • (x + y + z)‖ ≤ v) :
    ‖y‖ ≤ 2*u + 3*v := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)] at h₂
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (3:ℝ)⁻¹)] at h₃
  have h := norm_sub_le (x+y+z) (x+z)
  rw [show x+y+z - (x+z) = y by rw [add_right_comm, add_sub_cancel_left]] at h
  linarith

theorem consecutive {x y z : V} (u : ℝ) (same : ‖x‖ = ‖y‖) (next : ‖z‖ = ‖y‖)
    (h₂ : ‖(2:ℝ)⁻¹ • (x + z)‖ ≤ u)
    (h₃ : ‖(3:ℝ)⁻¹ • (x + y + z)‖ ≤ u) :
    ‖x‖ ≤ 5*u ∧ ‖y‖ ≤ 5*u ∧ ‖z‖ ≤ 5*u := by
  have a := middle x y z u u h₂ h₃
  rw [same, next]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- An actual constant phase step realizes the coefficient 5 on one
complex off-diagonal. A common positive rescaling embeds this example
into density matrices of any prescribed positive diagonal. -/
theorem sharp : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(2:ℝ)⁻¹ • ((5:ℂ) + 5*z^2)‖ = 1 ∧
    ‖(3:ℝ)⁻¹ • ((5:ℂ) + 5*z + 5*z^2)‖ = 1 ∧ ‖5*z‖ = 5 := by
  let z : ℂ := ⟨-1/5, 2*√6/5⟩
  have w := sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have nz : ‖z‖ = 1 := by
    have e : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (-1/5:ℝ)*(-1/5) + (2*√6/5)*(2*√6/5) = 1
      linarith
    nlinarith [norm_nonneg z]
  have eq : (5:ℂ) + 5*z^2 = -2*z := by
    apply Complex.ext <;> simp [z, sq, Complex.mul_re, Complex.mul_im] <;> linarith
  refine ⟨z,nz,?_,?_,?_⟩
  · rw [eq, norm_smul]
    norm_num [norm_mul,nz]
  · rw [show (5:ℂ) + 5*z + 5*z^2 = 3*z by linear_combination eq, norm_smul]
    norm_num [norm_mul,nz]
  · norm_num [norm_mul,nz]

end
end ModularTime.Grids

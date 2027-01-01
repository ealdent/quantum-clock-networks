import NormalSqueeze

/-! # A single vector tested at arbitrary resolution by an algebraic inverse -/
noncomputable section
namespace ADM.Quantum.NormalField.Resolution
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {B P Q T : Op D} {x z w : D} {a b : ℝ}

def Solves (T : Op D) (x z : D) := z + T (T z) = x

def signal (j : D →ₗ[ℂ] E) (x z : D) := (⟪j x, j z⟫_ℂ).re

theorem re_swap (x y : E) : (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := by
  rw [← inner_conj_symm (𝕜 := ℂ) y x,Complex.conj_re]

theorem real_bound (x y : E) : (⟪x,y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem im_bound (x y : E) : |(⟪x,y⟫_ℂ).im| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)

theorem signal_formula (h : Solves T x z) (t : Sym j T) :
    signal j x z = ‖j z‖^2 + ‖j (T z)‖^2 := by
  rw [signal,← h,map_add,inner_add_left,t (T z) z,Complex.add_re,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]

theorem unit_bounds (h : Solves T x z) (t : Sym j T) (hx : ‖j x‖ = 1) :
    ‖j z‖ ≤ 1 ∧ ‖j (T z)‖ ≤ 1 := by
  have u : signal j x z ≤ ‖j x‖ * ‖j z‖ := real_bound _ _
  rw [hx,one_mul,signal_formula h t] at u
  have r : ‖j z‖ ≤ 1 := by nlinarith [sq_nonneg ‖j (T z)‖]
  exact ⟨r,by nlinarith [sq_nonneg ‖j z‖]⟩

theorem lost (h : Solves T x z) (t : Sym j T) (hx : ‖j x‖ = 1) :
    1 - signal j x z ≤ ‖j (T x)‖ := by
  have e : ⟪j x,j x⟫_ℂ = ⟪j x,j z⟫_ℂ + ⟪j (T x),j (T z)⟫_ℂ := by
    conv => lhs; rhs; rw [← h,map_add]
    rw [inner_add_right,t]
  have d := congrArg Complex.re e
  rw [inner_self_eq_norm_sq_to_K,Complex.add_re,hx] at d
  simp only [one_pow,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_one,Complex.one_re] at d
  unfold signal
  have k := (real_bound (j (T x)) (j (T z))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (unit_bounds h t hx).2)
  linarith

theorem response (h : Solves T x z) (t : Sym j T) (s : Sym j B)
    (rate : move B T = (a:ℂ) • T) :
    (⟪j (B x),j z⟫_ℂ).im = a * ‖j (T z)‖^2 := by
  have e : T (B z) = B (T z) + Complex.I • ((a:ℂ) • T z) := by
    have r := recover (show move B T z = (a:ℂ) • (T z) by rw [rate]; rfl)
    rw [r,sub_add_cancel]
  have r : (⟪j z,j (B z)⟫_ℂ).im = 0 := by rw [← s,symmetric_expectation s]
  have u : (⟪j (T z),j (B (T z))⟫_ℂ).im = 0 := by rw [← s,symmetric_expectation s]
  rw [s,← h,map_add,inner_add_left,t,e,map_add,map_smul,map_smul,inner_add_right,
    inner_smul_right,inner_smul_right,Complex.add_im,Complex.add_im,r,u,zero_add,zero_add,
    Complex.I_mul_im,inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
#print axioms re_swap
#print axioms real_bound
#print axioms im_bound
#print axioms signal_formula
#print axioms unit_bounds
#print axioms lost
#print axioms response
end ADM.Quantum.NormalField.Resolution

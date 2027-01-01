import NormalResolventShift

/-! # Comparing two resolutions by a matrix element of the same scale generator -/
noncomputable section
namespace ADM.Quantum.NormalField.Resolution
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {B P Q T : Op D} {x z w : D} {a b : ℝ}

/-- Subtracting two equations for the same right-hand side gives an exact balance. -/
theorem balance (t : Sym j T) {r : ℝ} (h : Solves T x z)
    (g : Solves ((r:ℂ) • T) x w) :
    r * (signal j x z - signal j x w) =
      (r^2-1) * (⟪j (((r:ℂ) • T : Op D) w), j (T z)⟫_ℂ).re := by
  have u : ⟪j x,j z⟫_ℂ = ⟪j w,j z⟫_ℂ +
      (r:ℂ)*⟪j (((r:ℂ) • T : Op D) w),j (T z)⟫_ℂ := by
    conv => lhs; lhs; rw [← g,map_add]
    rw [inner_add_left,LinearMap.smul_apply,map_smul,inner_smul_left,Complex.conj_ofReal,t]
  have v : (r:ℂ)*⟪j w,j x⟫_ℂ = (r:ℂ)*⟪j w,j z⟫_ℂ +
      ⟪j (((r:ℂ) • T : Op D) w),j (T z)⟫_ℂ := by
    rw [← h,map_add,inner_add_right,mul_add,LinearMap.smul_apply,map_smul,inner_smul_left,
      Complex.conj_ofReal,t]
  have e := congrArg Complex.re u
  have d := congrArg Complex.re v
  simp only [Complex.add_re,Complex.re_ofReal_mul] at e d
  rw [signal,signal,re_swap _ (j w)]
  linear_combination r * e - d

theorem step (t : Sym j T) (s : Sym j B) (rate : move B T = (a:ℂ) • T)
    (ha : 0 < a) (hx : ‖j x‖ = 1) {r : ℝ} (hr : 1 ≤ r)
    (h : Solves T x z) (g : Solves ((r:ℂ) • T) x w) :
    signal j x z - signal j x w ≤ r * (‖j (B x)‖/a) := by
  have rt : move B ((r:ℂ) • T) = (a:ℂ) • ((r:ℂ) • T) := by
    rw [move_smul,rate,smul_comm]
  have u := shell h t hx s rate ha
  have v := shell g (t.scale _ (Complex.conj_ofReal _)) hx s rt ha
  have m : (⟪j (((r:ℂ) • T : Op D) w), j (T z)⟫_ℂ).re ≤ ‖j (B x)‖/a := by
    refine (real_bound _ _).trans ?_
    nlinarith [sq_nonneg (‖j (((r:ℂ) • T : Op D) w)‖ - ‖j (T z)‖)]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hr)
  rw [balance t h g,← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left m (by nlinarith)).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))
#print axioms balance
#print axioms step
end ADM.Quantum.NormalField.Resolution

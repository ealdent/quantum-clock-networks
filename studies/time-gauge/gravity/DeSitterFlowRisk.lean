import DeSitterFlowOverlap

/-! # Lower bound for discrimination on one copy

For a binary effect on the whole completed sector the sum of the
conditional error probabilities is at least 1 - √(1 - |⟨ψ,φ⟩|²).
This follows directly from quadratic-form positivity and symmetry. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

open scoped InnerProductSpace

/-- A yes effect specified by 0 ≤ A ≤ 1 in quadratic forms. -/
structure Test (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  A : E →ₗ[ℂ] E
  symm : A.IsSymmetric
  law : ∀ x, 0 ≤ RCLike.re ⟪x,A x⟫_ℂ ∧ RCLike.re ⟪x,A x⟫_ℂ ≤ ‖x‖^2

namespace Test
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : Test E)

def probability (x : E) := RCLike.re ⟪x,T.A x⟫_ℂ

theorem probability_unit {x : E} (h : ‖x‖ = 1) :
    0 ≤ T.probability x ∧ T.probability x ≤ 1 := by
  simpa only [probability,h,one_pow] using T.law x

theorem contract (x : E) : ‖T.A x + T.A x - x‖ ≤ ‖x‖ := by
  have a := (T.law (x-T.A x)).1
  rw [map_sub T.A,inner_sub_left,inner_sub_right,inner_sub_right,← T.symm x (T.A x),
    map_sub,map_sub,map_sub,inner_self_eq_norm_sq] at a
  have b := (T.law (T.A x)).2
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),inner_add_left,map_add,
    inner_self_eq_norm_sq,T.symm x x]
  linarith

private theorem difference {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    T.probability x - T.probability y ≤ √(1 - (RCLike.re ⟪x,y⟫_ℂ)^2) := by
  have r : 2*(T.probability x - T.probability y) =
      RCLike.re ⟪x+y,T.A (x-y)+T.A (x-y)-(x-y)⟫_ℂ := by
    simp only [probability,map_sub,inner_sub_right,inner_add_right,inner_add_left,map_add,
      inner_self_eq_norm_sq,hx,hy]
    rw [← T.symm x y,inner_re_symm (T.A x) y,inner_re_symm y x]
    ring
  have b := (Complex.re_le_norm ⟪x+y,T.A (x-y)+T.A (x-y)-(x-y)⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (T.contract (x-y)) (norm_nonneg _)))
  change RCLike.re ⟪x+y,T.A (x-y)+T.A (x-y)-(x-y)⟫_ℂ ≤ _ at b
  have g : (‖x+y‖*‖x-y‖/2)^2 = 1-(RCLike.re ⟪x,y⟫_ℂ)^2 := by
    rw [div_pow,mul_pow,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),hx,hy]
    ring
  rw [← g,sqrt_sq (by positivity)]
  linarith

theorem error_bound {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : 0 < ‖⟪x,y⟫_ℂ‖) :
    1 - √(1 - ‖⟪x,y⟫_ℂ‖^2) ≤ 1 - T.probability x + T.probability y := by
  let a := ⟪x,y⟫_ℂ
  let z := (starRingEnd ℂ) a / (‖a‖ : ℂ)
  have ha : 0 < ‖a‖ := ho
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha,div_self ha.ne']
  have h₁ : ‖z • y‖ = 1 := by rw [norm_smul,hz,hy,one_mul]
  have h₂ : T.probability (z • y) = T.probability y := by
    rw [probability,probability,map_smul,inner_smul_left,inner_smul_right,
      ← mul_assoc,Complex.conj_mul',hz,Complex.ofReal_one,one_pow,one_mul]
  have h₃ : RCLike.re ⟪x,z • y⟫_ℂ = ‖⟪x,y⟫_ℂ‖ := by
    rw [inner_smul_right,RCLike.re_eq_complex_re]
    change (((starRingEnd ℂ) a / (‖a‖:ℂ))*a).re = ‖a‖
    rw [div_mul_eq_mul_div,Complex.conj_mul',sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ha.ne'),Complex.ofReal_re]
  have h := T.difference hx h₁
  rw [h₂,h₃] at h
  linarith

theorem clock_error (M : Test Sector) (e : Enumeration) (c s d t : ℝ) :
    0 < 1 - √(1 - Real.exp (-loss e c s d t)^2) ∧
    1 - √(1 - Real.exp (-loss e c s d t)^2) ≤
      1 - M.probability (vacuum e c s) + M.probability (vacuum e d t) := by
  rw [← overlap]
  have h := overlap_positive e c s d t
  refine ⟨sub_pos.mpr ?_,M.error_bound (unit _ _ _) (unit _ _ _) h⟩
  rw [Real.sqrt_lt' zero_lt_one]
  nlinarith

#print axioms contract
#print axioms error_bound
#print axioms clock_error
end Test

end ADM.Quantum.HJ.Flow.DeSitter

import SliceContinuousWeightedCauchy

/-! # A product estimate for the nonmultiplicative part of a readout -/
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

theorem avg_norm (f : C(Ω,ℝ)) : ‖D.avg f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have h (w : Ω) : 0 ≤ (‖f‖^2 • (1 : C(Ω,ℝ)) - f*f) w := by
    change 0 ≤ ‖f‖^2 * 1 - f w * f w
    rw [mul_one,← sq,sub_nonneg,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (f.norm_coe_le_norm w) _
  have he := D.pos _ h x
  rw [map_sub,map_smul,D.one,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_sub_right,Complex.sub_re,inner_smul_right_eq_smul,
    Complex.smul_re,smul_eq_mul,show (⟪x,x⟫_ℂ).re = ‖x‖^2 from
      inner_self_eq_norm_sq (𝕜:=ℂ) x,sub_nonneg,← mul_pow] at he
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    ((D.kadison f x).trans he)

/-- Centering at the measured mean minimizes the unweighted square. -/
theorem center_min (f : C(Ω,ℝ)) (x z : E) :
    (⟪x,D.defect f f x⟫_ℂ).re ≤ D.variance f 1 x z := by
  have h : D.form f x z = (⟪D.avg f x,z⟫_ℂ).re := by
    rw [form]
    exact congrArg Complex.re (show ⟪x,D.avg f z⟫_ℂ =
      ⟪D.avg f x,z⟫_ℂ from ((D.self f).isSymmetric _ _).symm)
  have he : D.form 1 z z = ‖z‖^2 := by
    rw [form,D.one,ContinuousLinearMap.one_apply]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) z
  rw [defect_diag,variance_one,variance,one_mul,h,he]
  have hp := sq_nonneg ‖D.avg f x - z‖
  rw [norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex] at hp
  linarith only [hp]

/-- Apply the parallelogram identity to f(g x - y) and (f y - z).
The subtracted square is nonnegative by the two-reading lemma. -/
theorem variance_product (f g : C(Ω,ℝ)) (x y z : E) :
    D.variance (f*g) 1 x z ≤
      2 * (D.variance g (f*f) x y + D.variance f 1 y z) := by
  have h := D.pairVariance_nonneg (f*g) f 1 (fun _ => zero_le_one) x
    ((-2:ℝ) • y) ((-1:ℝ) • z)
  have h₁ : f*g*(f*g) = f*f*g*g := by ring
  have h₂ : f*(f*g) = f*f*g := by ring
  simp only [pairVariance,variance,one_mul,form_smul_left,form_smul_right,h₁,h₂] at h ⊢
  linarith only [h]

theorem variance_factor (f g : C(Ω,ℝ)) (x : E) :
    D.variance g (f*f) x (D.avg g x) ≤
      ‖f‖^2 * (‖D.defect g g‖ * ‖x‖^2) := by
  have hh (w : Ω) : (f*f) w ≤ ‖f‖^2 := by
    change f w * f w ≤ _
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (f.norm_coe_le_norm w) _
  rw [← weighted_form]
  exact (D.weighted_cap g _ hh x).trans
    (mul_le_mul_of_nonneg_left (D.defect_le g x) (sq_nonneg _))

theorem product_inner (f g : C(Ω,ℝ)) (x : E) :
    (⟪x,D.defect (f*g) (f*g) x⟫_ℂ).re ≤
      2 * (‖f‖^2 * ‖D.defect g g‖ + ‖g‖^2 * ‖D.defect f f‖) * ‖x‖^2 := by
  refine (D.center_min (f*g) x (D.avg f (D.avg g x))).trans ?_
  refine (D.variance_product f g x (D.avg g x) (D.avg f (D.avg g x))).trans ?_
  have hg := ((D.avg g).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (D.avg_norm g) (norm_nonneg x))
  have hh := (D.defect_le f (D.avg g x)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hg 2) (norm_nonneg _))
  rw [defect_diag] at hh
  exact (mul_le_mul_of_nonneg_left (add_le_add (D.variance_factor f g x) hh)
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)

#print axioms avg_norm
#print axioms variance_product
#print axioms product_inner
end Readout
end ADM.Slice.ContinuousMeter

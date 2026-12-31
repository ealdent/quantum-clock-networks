import SliceContinuousMeterVariance
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Kadison inequality and a quantitative mixed variance estimate -/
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

theorem variance_one (f : C(Ω,ℝ)) (x : E) :
    D.variance f 1 x (D.avg f x) = D.form (f*f) x x - ‖D.avg f x‖^2 := by
  have ha : D.form f x (D.avg f x) = ‖D.avg f x‖^2 := by
    rw [form_symm,form]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have hb : D.form 1 (D.avg f x) (D.avg f x) = ‖D.avg f x‖^2 := by
    rw [form,D.one,ContinuousLinearMap.one_apply]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [variance,one_mul,ha,hb]
  ring

theorem kadison (f : C(Ω,ℝ)) (x : E) :
    ‖D.avg f x‖^2 ≤ (⟪x,D.avg (f*f) x⟫_ℂ).re := by
  have hp := D.variance_nonneg f 1 (fun _ => zero_le_one) x (D.avg f x)
  rw [variance_one,sub_nonneg] at hp
  exact hp

/-- The order of the two operator factors matters. -/
def defect (f g : C(Ω,ℝ)) : Op E := D.avg (f*g) - D.avg f * D.avg g

theorem defect_form (f g : C(Ω,ℝ)) (x y : E) :
    (⟪x,D.defect f g y⟫_ℂ).re = D.form (f*g) x y - D.form g (D.avg f x) y := by
  have hh : ⟪D.avg f x,D.avg g y⟫_ℂ = ⟪x,D.avg f (D.avg g y)⟫_ℂ :=
    (D.self f).isSymmetric _ _
  rw [defect,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    inner_sub_right,Complex.sub_re,← hh]
  rfl

theorem defect_diag (f : C(Ω,ℝ)) (x : E) :
    (⟪x,D.defect f f x⟫_ℂ).re = D.variance f 1 x (D.avg f x) := by
  rw [defect_form,variance_one]
  exact congrArg (fun r => D.form (f*f) x x - r)
    (show (⟪D.avg f x,D.avg f x⟫_ℂ).re = ‖D.avg f x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _)

/-- Opposite perturbations under the two weights ‖g‖±g isolate the mixed defect. -/
theorem defect_inner (f g : C(Ω,ℝ)) (x y : E) :
    (⟪x,D.defect f g y⟫_ℂ).re^2 ≤
      ‖g‖^2 * (⟪x,D.defect f f x⟫_ℂ).re * ‖y‖^2 := by
  let R := ‖g‖
  have hp (w : Ω) : 0 ≤ (R • (1 : C(Ω,ℝ)) + g) w := by
    change 0 ≤ R * 1 + g w
    rw [mul_one]
    exact by change 0 ≤ ‖g‖ + g w; linarith [g.neg_norm_le_apply w]
  have hm (w : Ω) : 0 ≤ (R • (1 : C(Ω,ℝ)) - g) w := by
    change 0 ≤ R * 1 - g w
    rw [mul_one]
    exact sub_nonneg.mpr (g.apply_le_norm w)
  have hh (t : ℝ) : 0 ≤ (R*‖y‖^2)*(t*t) + (-2*(⟪x,D.defect f g y⟫_ℂ).re)*t +
      R*(⟪x,D.defect f f x⟫_ℂ).re := by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
    refine (add_nonneg (D.variance_nonneg f _ hp x (D.avg f x + t • y))
      (D.variance_nonneg f _ hm x (D.avg f x + (-t) • y))).trans_eq ?_
    have hy : D.form 1 y y = ‖y‖^2 := by
      rw [form,D.one,ContinuousLinearMap.one_apply]
      exact inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [defect_diag,defect_form,mul_comm f g]
    simp only [variance,add_mul,sub_mul,smul_mul_assoc,one_mul,form_add,form_sub,form_smul,
      form_add_left,form_add_right,form_smul_left,form_smul_right,hy,D.form_symm g y (D.avg f x)]
    ring
  have h := discrim_le_zero hh
  rw [discrim] at h
  change _ ≤ R^2 * _ * _
  linarith only [h]

#print axioms kadison
#print axioms defect_inner
end Readout
end ADM.Slice.ContinuousMeter

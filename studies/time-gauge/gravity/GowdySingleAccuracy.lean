import GowdySingleCayley

/-! # Optimal elementary amplitude estimate for the binary instrument -/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] InnerProductSpace.complexToReal

def amplitude (t : ℝ) : Bool → ℝ
  | true => 2*t/(1+t^2)
  | false => (1-t^2)/(1+t^2)

theorem amplitude_unit (t : ℝ) : ∑ b, amplitude t b ^ 2 = 1 := by
  rw [Fintype.sum_bool]
  simp only [amplitude]
  field_simp
  ring

theorem amplitude_cont (b : Bool) : Continuous (fun t => amplitude t b) := by
  cases b <;> simp only [amplitude] <;> fun_prop (disch := intro t; positivity)

theorem amplitude_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h₁ : x ≤ 1/2) (h₂ : y ≤ 1/2)
    (he : amplitude x true ^ 2 = amplitude y true ^ 2) : x = y := by
  simp only [amplitude] at he
  have h := (sq_eq_sq₀ (by positivity) (by positivity)).mp he
  field_simp at h
  have hp : 0 < 1 - x*y := by
    nlinarith only [mul_le_mul h₁ h₂ hy.le (by norm_num)]
  apply mul_right_cancel₀ hp.ne'
  linarith only [h]

namespace Dial

variable (D : Dial E)

theorem resolvent_error (x : E) (t : ℝ) :
    ⟪D.B x - t • x,D.res (D.B x - t • x)⟫_ℝ =
      ‖x‖^2 + (t^2 - 1) * ⟪D.res x,x⟫_ℝ - 2*t*⟪D.B (D.res x),x⟫_ℝ := by
  have h : D.B (D.B (D.res x)) = x - D.res x := by
    have e := D.den_res x
    rw [D.den_apply] at e
    exact eq_sub_of_add_eq' e
  rw [map_sub,ContinuousLinearMap.map_smul_of_tower,D.res_B,inner_sub_left,
    inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_symm,real_symm,h,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm (D.res x) x,real_inner_comm (D.B (D.res x)) x]
  ring

theorem error_eq (x : E) (t : ℝ) :
    ∑ b, ‖D.kraus b x - amplitude t b • x‖^2 =
      4 * ⟪D.B x - t • x,D.res (D.B x - t • x)⟫_ℝ / (1+t^2) := by
  have ha := amplitude_unit t
  have hk := D.kraus_unit x
  rw [Fintype.sum_bool] at ha hk ⊢
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs]
  rw [D.resolvent_error]
  have h : ⟪D.kraus true x,x⟫_ℝ = 2 * ⟪D.B (D.res x),x⟫_ℝ := by
    rw [kraus_true,real_inner_smul_left]
  have g : ⟪D.kraus false x,x⟫_ℝ = 2 * ⟪D.res x,x⟫_ℝ - ‖x‖^2 := by
    rw [kraus_false,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [h,g,show ‖D.kraus false x‖^2 = ‖x‖^2 - ‖D.kraus true x‖^2 by linarith only [hk],
    show amplitude t false ^ 2 = 1 - amplitude t true ^ 2 by linarith only [ha]]
  simp only [amplitude]
  field_simp
  ring

theorem error (x : E) (t : ℝ) :
    ∑ b, ‖D.kraus b x - amplitude t b • x‖^2 ≤ 4 * ‖D.B x - t • x‖^2 := by
  rw [D.error_eq]
  let v := D.B x - t • x
  have h : ⟪v,D.res v⟫_ℝ ≤ ‖v‖^2 := by
    rw [sq]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (D.res_norm _) (norm_nonneg _)))
  apply (div_le_iff₀ (by positivity : 0 < 1+t^2)).mpr
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans
    (le_mul_of_one_le_right (by positivity) (by linarith only [sq_nonneg t]))

end Dial

#print axioms Dial.error_eq
#print axioms Dial.error

end ADM.Gowdy.Single

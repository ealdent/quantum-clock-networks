import GowdySingleInput

/-! # The orbit-averaged interference response and a calibrated monotone branch -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Real (cos)
open Beam (circumference circumference_pos)

def micro (x θ : ℝ) := cos (x * cos θ) / 2

def response (x : ℝ) : ℝ := (∫ θ in (0:ℝ)..circumference, micro x θ) / circumference

theorem micro_cont (x : ℝ) : Continuous (micro x) := by unfold micro; fun_prop

theorem response_cont : Continuous response := by
  have hc : Continuous (fun p : ℝ × ℝ => micro p.1 p.2) := by unfold micro; fun_prop
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := micro) hc 0 circumference).div_const _

theorem response_bound (x : ℝ) : |response x| ≤ 1/2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=circumference) (f:=micro x) (C:=1/2) (fun θ _ => by
      rw [Real.norm_eq_abs,micro,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by norm_num))
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos circumference_pos] at h
  rw [response,abs_div,abs_of_pos circumference_pos]
  exact (div_le_iff₀ circumference_pos).mpr h

theorem response_pos {x : ℝ} (hx : |x| < Real.pi/2) : 0 < response x := by
  have h (θ : ℝ) : 0 < micro x θ := by
    have hθ : |x * cos θ| < Real.pi/2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans_lt hx
    exact half_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))
  apply div_pos _ circumference_pos
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    circumference_pos (continuousOn_const (c:=(0:ℝ))) (micro_cont x).continuousOn
    (fun θ _ => (h θ).le) ⟨0,⟨le_rfl,circumference_pos.le⟩,h 0⟩

theorem response_lt {x y : ℝ} (h : |x| < |y|) (hy : |y| < Real.pi / 2) :
    response y < response x := by
  have hπ : |y| ≤ Real.pi := hy.le.trans (half_le_self Real.pi_pos.le)
  apply div_lt_div_of_pos_right _ circumference_pos
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    circumference_pos (micro_cont y).continuousOn (micro_cont x).continuousOn ?_ ?_
  · intro θ _
    unfold micro
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [←Real.cos_abs, ← Real.cos_abs (x * cos θ)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hπ
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
  · refine ⟨0,⟨le_rfl,circumference_pos.le⟩,?_⟩
    simp only [micro,Real.cos_zero,mul_one]
    rw [←Real.cos_abs, ←Real.cos_abs x]
    exact div_lt_div_of_pos_right (Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ h)
      (by norm_num)

theorem response_sq {c x y : ℝ} (hc : 0 < c) (hx : |c*x| < Real.pi/2)
    (hy : |c*y| < Real.pi/2) (h : response (c*x) = response (c*y)) :
    x^2 = y^2 := by
  have ha : |c*x| = |c*y| := by
    rcases lt_trichotomy |c*x| |c*y| with e|e|e
    · exact ((response_lt e hy).ne h.symm).elim
    · exact e
    exact ((response_lt e hx).ne h).elim
  rw [abs_mul,abs_mul] at ha
  have e : |x| = |y| := mul_left_cancel₀ (abs_pos.mpr hc.ne').ne' ha
  rw [← sq_abs x, ← sq_abs y, e]

#print axioms response_cont
#print axioms response_sq

end ADM.Gowdy.Single

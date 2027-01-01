import ModularTime.AreaBandStability

/-! One accepted mark. The two endpoint tradeoffs and the full
excitation variance at the minimum mean are evaluated in radians. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Read Angles

def single : ℝ := π/√3

theorem single_pos : 0 < single := by unfold single; positivity

theorem single_sq : single^2=π^2/3 := by
  rw [single,div_pow,sq_sqrt (by norm_num)]

theorem one_law {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Fin 1 → E) (hv : ∑ i, ‖v i‖^2=1) : law v=circle := by
  simp only [Fin.sum_univ_one] at hv
  have hh : wave v=fun _ => 1 := by
    funext t
    simp [wave,series,harmonic_zero,hv]
  rw [law,hh]
  exact withDensity_one

theorem smallest_mean : price (2*single) single = 4*π/√3 := by
  have hp := single_pos
  unfold price
  rw [show 4*π/√3=4*single by unfold single; ring]
  field_simp
  ring

theorem edge_at_min_mean : price (2*single) π = 8*π/√3 := by
  have hp := single_pos
  rw [show 8*π/√3=8*single by unfold single; ring]
  unfold price
  field_simp
  linarith only [single_sq]

theorem mean_at_min_edge : price (2*π) single = 8*π/3 := by
  unfold price
  rw [single_sq]
  field_simp
  ring

theorem forced_formula (t : ℝ) :
    price (2*single) t = 2*single*(1+3*(|t|/π)^2) := by
  have hp := single_pos
  unfold price
  rw [div_pow,sq_abs]
  field_simp
  linarith only [congrArg (fun z : ℝ => t^2*z) single_sq]

theorem fourth : (∫ t, t^4 ∂circle)=π^4/5 := by
  rw [circle_mean (g := fun t => t^5/5) (by fun_prop) (fun t => by
    convert (hasDerivAt_pow 5 t).div_const 5 using 1
    norm_num),smul_eq_mul]
  field_simp
  ring

theorem centered_sq (t : ℝ) :
    (price (2*single) t-4*single)^2=(12/π^2)*t^4-8*t^2+4*π^2/3 := by
  have hp := single_pos
  unfold price
  field_simp
  linear_combination (48*single^2*π^2-144*t^4)*single_sq

theorem variance :
    (∫ t, (price (2*single) t-4*single)^2 ∂circle)=16*π^2/15 := by
  have h₁ := circle_int (by fun_prop : Continuous fun t : ℝ => (12/π^2)*t^4)
  have h₂ := circle_int (by fun_prop : Continuous fun t : ℝ => 8*t^2)
  have hs := circle_int (by fun_prop : Continuous fun t : ℝ => (12/π^2)*t^4-8*t^2)
  simp_rw [centered_sq]
  rw [integral_add hs (integrable_const _),integral_sub h₁ h₂,
    integral_const_mul,integral_const_mul,fourth,circle_variance,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  field_simp
  ring

end ModularTime.Gowdy.HistoryReader.Spectral

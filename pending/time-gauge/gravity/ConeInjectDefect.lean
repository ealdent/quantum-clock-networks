import ConeInjectScale

/-! # Exact failure of the smoothed field to solve the equation -/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

def defect (v : ℝ) (U : ℝ × ℝ → ℝ) (h : ℝ) (f : Field) (p : ℝ × ℝ) :=
  S h (dt (dt f)) p - (v:ℂ)^2 * S h (dx (dx f)) p + (U p:ℂ)*S h f p

private theorem avg_row (hf : Continuous f) (h : ℝ) (p : ℝ × ℝ) :
    Continuous (fun r : ℝ => (W r:ℂ)*f (p.1,p.2+h*r)) :=
  (Complex.continuous_ofReal.comp W_cont).mul
    (hf.comp (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))))

theorem defect_eq (hf : Solves v U f) (h : ℝ) (p : ℝ × ℝ) :
    defect v U h f p = ∫ r in (0:ℝ)..1,
      (W r:ℂ) * ((U p:ℂ)-U (p.1,p.2+h*r)) * f (p.1,p.2+h*r) := by
  have h₁ := avg_row (dtt_cont hf.smooth) h p
  have h₂ := (continuous_const (y := (v:ℂ)^2)).mul (avg_row (dxx_cont hf.smooth) h p)
  have h₃ := (continuous_const (y := (U p:ℂ))).mul (avg_row hf.smooth.continuous h p)
  unfold defect S avg
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((h₁.sub h₂).intervalIntegrable _ _) (h₃.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [hf.eqn]
  ring

theorem defect_size (hf : Solves v U f) (h : ℝ) (p : ℝ × ℝ) {B : ℝ}
    (hd : ∀ r ∈ Icc (0:ℝ) 1, |U p-U (p.1,p.2+h*r)| ≤ B) :
    ‖defect v U h f p‖ ≤ (500*B) * size h f p := by
  have hc : Continuous (fun r : ℝ => ‖f (p.1,p.2+h*r)‖) :=
    (hf.smooth.continuous.comp (continuous_const.prodMk
      (continuous_const.add (continuous_const.mul continuous_id)))).norm
  rw [defect_eq hf, size, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    ((continuous_const.mul hc).intervalIntegrable _ _)
  refine ae_of_all _ fun r hr => ?_
  have hr' := Ioc_subset_Icc_self hr
  rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (W_bound r hr') (hd r hr')
    (abs_nonneg _) (by norm_num)) (norm_nonneg _)

theorem dtt_size (hf : Solves v U f) (hh : 0 < h) (p : ℝ × ℝ) {B L : ℝ}
    (hd : ∀ r ∈ Icc (0:ℝ) 1, |U p-U (p.1,p.2+h*r)| ≤ B) (hl : |U p| ≤ L) :
    ‖S h (dt (dt f)) p‖ ≤ (500*B + v^2*(500 / h^2) + L*500) * size h f p := by
  have e : S h (dt (dt f)) p = defect v U h f p + (v:ℂ)^2 * S h (dx (dx f)) p -
      (U p:ℂ)*S h f p := by unfold defect; ring
  rw [e]
  apply (norm_sub_le _ _).trans
  apply (add_le_add_right (norm_add_le _ _) _).trans
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.norm_real, Real.norm_eq_abs]
  have h₁ := defect_size hf h p hd
  have h₂ := mul_le_mul_of_nonneg_left (S_dxx_size hf.smooth hh p) (sq_nonneg v)
  have h₃ := mul_le_mul hl (S_size hf.smooth.continuous h p) (norm_nonneg _)
    ((abs_nonneg _).trans hl)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

#print axioms defect_eq
#print axioms defect_size
#print axioms dtt_size
end ADM.Cone.KG.Observe.Smooth

import TorusSharpPosition

/-! # Translation and tail limits of the single-coordinate Gaussian average -/
noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory Filter Set
open scoped Topology Real NNReal
set_option maxHeartbeats 620000

variable {f : ℝ → ℝ} {C d : ℝ}

namespace Peak

theorem positive (x t : ℝ) : 0 < kernel x t := by unfold kernel; positivity

theorem integrable (t : ℝ) : Integrable (fun x => kernel x t) := by
  apply Integrable.of_integral_ne_zero
  rw [kernel_integral]
  exact one_ne_zero

theorem weighted (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (t : ℝ) :
    Integrable (fun x => kernel x t * f x) := by
  refine ((integrable t).mul_const C).mono' ((integrable t).1.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (positive x t)]
  exact mul_le_mul_of_nonneg_left (hC x) (positive x t).le

end Peak

theorem smear_translate (f : ℝ → ℝ) (t : ℝ) :
    smear f t = ∫ x : ℝ, kernel x 0 * f (x+t/2) := by
  rw [smear,← integral_add_right_eq_self _ (t/2)]
  simp only [kernel,add_sub_cancel_right,zero_div,sub_zero]

/-- Convergence of translates on each fixed x implies convergence of the Gaussian
average, with a uniform integrable majorant independent of t. -/
theorem smear_limit {L : Filter ℝ} [L.IsCountablyGenerated] {g : ℝ → ℝ}
    (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hl : ∀ x, Tendsto (fun t => f (x+t/2)) L (𝓝 (g x))) :
    Tendsto (smear f) L (𝓝 (∫ x, kernel x 0 * g x)) := by
  have he : smear f = fun t => ∫ x : ℝ, kernel x 0 * f (x+t/2) :=
    funext (smear_translate f)
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => kernel x 0 * C)
    (Eventually.of_forall fun t => (Peak.integrable 0).1.mul
      (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable) ?_
    ((Peak.integrable 0).mul_const C) (ae_of_all _ fun x => (hl x).const_mul _)
  refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Peak.positive x 0)]
  exact mul_le_mul_of_nonneg_left (hC _) (Peak.positive x 0).le

theorem smear_continuous (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) :
    Continuous (smear f) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rw [ContinuousAt,smear_translate]
  exact smear_limit (g:=fun x => f (x+t/2)) hf hC fun x =>
    (hf.comp (continuous_const.add (continuous_id.div_const 2))).continuousAt

theorem smear_atTop (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hp : Tendsto f atTop (𝓝 d)) : Tendsto (smear f) atTop (𝓝 d) := by
  have h := smear_limit (L:=atTop) (g:=fun _ => d) hf hC (fun x =>
    hp.comp (show Tendsto (fun t : ℝ => x+t/2) atTop atTop from
      tendsto_atTop.2 fun y => (eventually_ge_atTop (2*(y-x))).mono fun t ht => by linarith))
  rwa [integral_mul_const,kernel_integral,one_mul] at h

theorem smear_atBot (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hn : Tendsto f atBot (𝓝 d)) : Tendsto (smear f) atBot (𝓝 d) := by
  have h := smear_limit (L:=atBot) (g:=fun _ => d) hf hC (fun x =>
    hn.comp (show Tendsto (fun t : ℝ => x+t/2) atBot atBot from
      tendsto_atBot.2 fun y => (eventually_le_atBot (2*(y-x))).mono fun t ht => by linarith))
  rwa [integral_mul_const,kernel_integral,one_mul] at h

theorem smear_dist {K : ℝ≥0} (hf : LipschitzWith K f) (hC : ∀ x, |f x| ≤ C) (t u : ℝ) :
    dist (smear f t) (smear f u) ≤ K * dist t u / 2 := by
  have hi (a : ℝ) : Integrable (fun x => kernel x 0 * f (x+a/2)) :=
    Peak.weighted (f:=fun x => f (x+a/2)) (hf.continuous.comp
      (continuous_id.add continuous_const)) (fun x => hC _) 0
  rw [dist_eq_norm,smear_translate,smear_translate,← integral_sub (hi t) (hi u)]
  refine le_trans (norm_integral_le_of_norm_le
    ((Peak.integrable 0).mul_const (K * dist t u / 2)) ?_) ?_
  · refine ae_of_all _ fun x => ?_
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos (Peak.positive x 0)]
    apply mul_le_mul_of_nonneg_left _ (Peak.positive x 0).le
    rw [← dist_eq_norm]
    refine (hf.dist_le_mul _ _).trans_eq ?_
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos
      (by norm_num : (0:ℝ) < 2),mul_div_assoc]
  · rw [integral_mul_const,kernel_integral,one_mul]

theorem smear_lipschitz_half {K : ℝ≥0} (hf : LipschitzWith K f) (hC : ∀ x, |f x| ≤ C) :
    LipschitzWith (K/2) (smear f) := by
  refine LipschitzWith.of_dist_le_mul fun t u => (smear_dist hf hC t u).trans_eq ?_
  push_cast
  ring

theorem smear_lipschitz {K : ℝ≥0} (hf : LipschitzWith K f) (hC : ∀ x, |f x| ≤ C) :
    LipschitzWith K (smear f) := by
  refine LipschitzWith.of_dist_le_mul fun t u => (smear_dist hf hC t u).trans ?_
  exact half_le_self (by positivity)

#print axioms smear_translate
#print axioms smear_continuous
#print axioms smear_atTop
#print axioms smear_atBot
#print axioms smear_dist
#print axioms smear_lipschitz_half
#print axioms smear_lipschitz
end ADM.Quantum.Sharp

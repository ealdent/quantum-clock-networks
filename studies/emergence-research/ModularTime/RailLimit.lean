import ModularTime.RailDisk
import ModularTime.ChainTone

noncomputable section
namespace ModularTime.Transport
open Filter Topology

theorem twice {f : ℝ → ℝ} {c : ℝ} (h : HasDerivAt f c 0) :
    HasDerivAt (fun t => f (2*t)) (2*c) 0 := by
  have d : HasDerivAt (fun t : ℝ => 2*t) 2 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul 2
  rw [mul_comm 2 c]
  exact h.comp_of_eq 0 d (by simp)

theorem zero_ratio {f g : ℝ → ℝ} {d : ℝ} (a : HasDerivAt f 0 0)
    (b : HasDerivAt g d 0) (z : f 0=0) (y : g 0=0) (ne : d≠0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≠ 0 ∧ |f t/g t| < 1/2 := by
  have p := a.tendsto_slope_zero_right
  have q := b.tendsto_slope_zero_right
  simp only [zero_add,z,y,sub_zero,smul_eq_mul] at p q
  have r := p.div q ne
  rw [zero_div] at r
  filter_upwards [q.eventually_ne ne,Metric.tendsto_nhds.mp r (1/2) (by norm_num)] with t v e
  simp only [Pi.div_apply,Real.dist_eq,sub_zero] at e
  have t0 : t⁻¹≠0 := left_ne_zero_of_mul v
  rw [mul_div_mul_left _ _ t0] at e
  exact ⟨right_ne_zero_of_mul v,e⟩

theorem real_part {K : ℝ → ℂ} {c : ℂ} (h : HasDerivAt K c 0) :
    HasDerivAt (fun t => (K t).re) c.re 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_def,Complex.smul_re,Complex.sub_re] using
    (Complex.continuous_re.tendsto c).comp h.tendsto_slope_zero

theorem imag_part {K : ℝ → ℂ} {c : ℂ} (h : HasDerivAt K c 0) :
    HasDerivAt (fun t => (K t).im) c.im 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_def,Complex.smul_im,Complex.sub_im] using
    (Complex.continuous_im.tendsto c).comp h.tendsto_slope_zero

end ModularTime.Transport


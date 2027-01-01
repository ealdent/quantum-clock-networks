import ConeSignGap

/-! # A signed time test on a profile with real nonnegative initial data

For a real potential the imaginary part sees the initial velocity.
When the potential at positive time dominates its reflected value,
the real part also distinguishes the two directions in modulus. -/
noncomputable section
namespace ADM.Cone.KG
open Set
set_option maxHeartbeats 1100000

variable {g : ℝ → ℂ} {v s κ B : ℝ} {U : ℝ × ℝ → ℝ}

namespace Sign

theorem positive_ofReal {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Positive (fun x => (f x : ℂ)) := by
  intro x
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf x)]

theorem coefficient_real (v : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coefficient v U p = ((U (back v p) / (4*v^2) : ℝ) : ℂ) := by
  simp only [coefficient, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow]

theorem im_order (v : ℝ) (U : ℝ × ℝ → ℝ) : Aligned Complex.imCLM (coefficient v U) := by
  refine ⟨Complex.abs_im_le_norm, fun x y _ => ?_⟩
  simp only [coefficient_real, Complex.imCLM_apply, Complex.sub_im, Complex.ofReal_im,
    sub_zero, le_refl]

theorem neg_im_order (v : ℝ) (U : ℝ × ℝ → ℝ) :
    Aligned (-Complex.imCLM) (coefficient v U) := by
  refine ⟨fun z => ?_, fun x y _ => ?_⟩
  · simpa only [ContinuousLinearMap.neg_apply, abs_neg] using Complex.abs_im_le_norm z
  · simp only [coefficient_real, ContinuousLinearMap.neg_apply, Complex.imCLM_apply,
      Complex.sub_im, Complex.ofReal_im, sub_zero, neg_zero, le_refl]

theorem real_order (hv : 0 < v) (hm : ∀ t x : ℝ, 0 ≤ t → U (-t,x) ≤ U (t,x)) :
    Aligned Complex.reCLM (coefficient v U) := by
  refine ⟨Complex.abs_re_le_norm, fun x y hy => ?_⟩
  have he : back v (y,x) = (-((x-y)/(2*v)),(x+y)/2) := by
    ext <;> simp only [back] <;> ring
  simp only [coefficient_real, Complex.reCLM_apply, Complex.sub_re, Complex.ofReal_re, he,
    sub_nonneg]
  exact div_le_div_of_nonneg_right
    (hm _ _ (div_nonneg (sub_nonneg.mpr hy) (by positivity))) (by positivity)

theorem forward_eq (v κ : ℝ) (U : ℝ × ℝ → ℝ) (g : ℝ → ℂ) (s a : ℝ) :
    evolve v U κ g (s,a+v*s) =
      wave v (Complex.I*(κ:ℂ)-1/2) (coefficient v U) g (a+2*(v*s),a) := by
  rw [evolve, evolution, Function.comp_apply,
    show null v (s,a+v*s) = (a+2*(v*s),a) by ext <;> simp only [null] <;> ring]
  rfl

theorem backward_eq (v κ : ℝ) (U : ℝ × ℝ → ℝ) (g : ℝ → ℂ) (s a : ℝ) :
    evolve v U κ g (-s,a+v*s) =
      wave v (Complex.I*(κ:ℂ)-1/2) (coefficient v U) g (a,a+2*(v*s)) := by
  rw [evolve, evolution, Function.comp_apply,
    show null v (-s,a+v*s) = (a,a+2*(v*s)) by ext <;> simp only [null] <;> ring]
  rfl

end Sign

theorem evolve_no_ray (hv : 0 < v) (hu : ContDiff ℝ 1 U) (hk : κ ≠ 0)
    (hg : ContDiff ℝ 2 g) (he : RightEdge g B) (hpos : Sign.Positive g)
    (hs : 0 < s) (z : ℂ) :
    ¬ ∀ x, evolve v U κ g (s,x) = z * evolve v U κ g (-s,x) := by
  have hR : 0 < 2*(v*s) := by positivity
  have h : ∃ L : ℂ →L[ℝ] ℝ, Sign.Aligned L (coefficient v U) ∧
      0 < L (-((Complex.I*(κ:ℂ)-1/2)/(v:ℂ))) := by
    rcases lt_or_gt_of_ne hk with hneg|hpos'
    · refine ⟨Complex.imCLM, Sign.im_order v U, ?_⟩
      simpa using neg_pos.mpr (div_neg_of_neg_of_pos hneg hv)
    · refine ⟨-Complex.imCLM, Sign.neg_im_order v U, ?_⟩
      simpa using div_pos hpos' hv
  obtain ⟨L,hL,hc⟩ := h
  intro hz
  apply Sign.no_multiple hv (coefficient_c1 v hu) hg he hR hpos hL hc z
  intro a
  simpa only [Sign.forward_eq, Sign.backward_eq] using hz (a+v*s)

theorem evolve_no_norm_multiple (hv : 0 < v) (hu : ContDiff ℝ 1 U)
    (hm : ∀ t x : ℝ, 0 ≤ t → U (-t,x) ≤ U (t,x)) (κ : ℝ)
    (hg : ContDiff ℝ 2 g) (he : RightEdge g B) (hpos : Sign.Positive g)
    (hs : 0 < s) (z : ℝ) :
    ¬ ∀ x, ‖evolve v U κ g (s,x)‖ = z * ‖evolve v U κ g (-s,x)‖ := by
  have hR : 0 < 2*(v*s) := by positivity
  have hc : 0 < (-((Complex.I*(κ:ℂ)-1/2)/(v:ℂ))).re := by
    simpa using neg_pos.mpr (div_neg_of_neg_of_pos (show -(1/2:ℝ) < 0 by norm_num) hv)
  intro hz
  apply Sign.no_norm_multiple hv (coefficient_c1 v hu) hg he hR hpos (Sign.real_order hv hm) hc z
  intro a
  simpa only [Sign.forward_eq, Sign.backward_eq] using hz (a+v*s)

#print axioms Sign.im_order
#print axioms Sign.neg_im_order
#print axioms Sign.real_order
#print axioms evolve_no_ray
#print axioms evolve_no_norm_multiple
end ADM.Cone.KG

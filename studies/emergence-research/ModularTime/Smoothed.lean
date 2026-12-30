import ModularTime.Hankel

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open ContinuousLinearMap MeasureTheory
variable {f : ℝ → ℂ} {g : ℝ → ℝ}

def kernel (g : ℝ → ℝ) (f : ℝ → ℂ) (h : ℝ) := ∫ x, g x • f (x+h)

theorem smooth (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ ∞ g)
    (s : HasCompactSupport g) : ContDiff ℝ ∞ (kernel g f) := by
  have u : HasCompactSupport (fun x => g (-x)) := s.comp_homeomorph (Homeomorph.neg ℝ)
  have v : ContDiff ℝ ∞ (fun x => g (-x)) := hg.comp contDiff_id.neg
  have e : kernel g f = convolution (fun x => g (-x)) f (lsmul (E := ℂ) ℝ ℝ) volume := by
    funext x
    rw [kernel,← integral_neg_eq_self]
    simp [convolution,sub_eq_add_neg,add_comm]
  rw [e]
  exact u.contDiff_convolution_left (lsmul (E := ℂ) ℝ ℝ) v hf

theorem test (hf : LocallyIntegrable f volume) (n : ¬ ∀ᵐ x ∂line, f x = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Ioi 0 ∧ kernel g f 0 ≠ 0 := by
  by_contra! p
  apply n
  rw [ae_restrict_iff' measurableSet_Ioi]
  apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn _)
  intro g h1 h2 h3
  simpa [kernel] using p g h1 h2 h3

theorem test_mul (u : tsupport g ⊆ Ioi 0) {h : ℝ} {z : ℂ}
    (k : ∀ᵐ x ∂line, f (x+h) = z * f x) :
    kernel g f h = z * kernel g f 0 := by
  rw [kernel,kernel,← integral_const_mul]
  rw [ae_restrict_iff' measurableSet_Ioi] at k
  apply integral_congr_ae
  filter_upwards [k] with x r
  by_cases v : g x = 0
  · simp [v]
  rw [add_zero,r (u (subset_closure v)),mul_smul_comm]

theorem character (hf : LocallyIntegrable f volume) (p : hankel f)
    (n : ¬ ∀ᵐ x ∂line, f x = 0) :
    ∃ c : ℝ → ℂ, Differentiable ℝ c ∧ c 0 = 1 ∧
      ∀ h, 0 ≤ h → ∀ᵐ x ∂line, f (x+h) = c h * f x := by
  obtain ⟨g,sm,cp,u,b⟩ := test hf n
  refine ⟨fun h => kernel g f h / kernel g f 0,
    ((smooth hf sm cp).differentiable (by simp)).div_const _,div_self b,?_⟩
  intro h hh
  obtain ⟨z,m⟩ := dependent p n hh
  dsimp only
  rw [test_mul u m,mul_div_cancel_right₀ _ b]
  exact m

end ModularTime.RayModel
end

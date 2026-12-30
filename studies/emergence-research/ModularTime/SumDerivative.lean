import ModularTime.TotalYes

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable {w : ℝ → ℂ}
def plus (w : ℝ → ℂ) := ∀ᵐ x ∂line, ∀ᵐ y ∂line, w (x+y) = w x + w y

theorem shift_integral (l : LocallyIntegrable w volume)
    {g : ℝ → ℝ} (s : Continuous g) (d : HasCompactSupport g) (k : tsupport g ⊆ Ioi 0)
    {x : ℝ} (h : ∀ᵐ y ∂line, w (x+y) = w x + w y) :
    kernel g w x = w x * kernel g (fun _ => 1) 0 + kernel g w 0 := by
  have t : Integrable (fun u => g u • (1:ℂ)) volume :=
    (continuous_const (y := (1:ℂ))).locallyIntegrable.integrable_smul_left_of_hasCompactSupport s d
  simp only [kernel,add_zero]
  rw [← integral_const_mul,← integral_add (t.const_mul _)
    (l.integrable_smul_left_of_hasCompactSupport s d)]
  rw [ae_restrict_iff' measurableSet_Ioi] at h
  apply integral_congr_ae
  filter_upwards [h] with y q
  by_cases b : g y = 0
  · simp [b]
  rw [add_comm,q (k (subset_closure b)),smul_add,mul_smul_comm,mul_one]

theorem smooth_version (l : LocallyIntegrable w volume) (h : plus w) :
    ∃ c : ℝ → ℂ, Differentiable ℝ c ∧ w =ᵐ[line] c := by
  have b : ¬ ∀ᵐ _ ∂line, (1:ℂ) = 0 := by
    intro e
    obtain ⟨_,_,k⟩ := large 0 _ e
    exact one_ne_zero k
  obtain ⟨g,s,d,k,u⟩ := test (f := fun _ => 1) continuous_const.locallyIntegrable b
  refine ⟨fun x => (kernel g w x - kernel g w 0)/kernel g (fun _ => 1) 0,
    (((smooth l s d).differentiable (by simp)).sub_const _).div_const _,?_⟩
  filter_upwards [h] with x q
  rw [shift_integral l s.continuous d k q,add_sub_cancel_right,mul_div_cancel_right₀ _ u]

theorem joint (h : plus w) {c : ℝ → ℂ} (m : w =ᵐ[line] c) : plus c := by
  filter_upwards [h,m,shifted m] with x l q v
  filter_upwards [l,m,v] with y d z e
  rw [← q,← z,← e,d]

end ModularTime.RayModel
end

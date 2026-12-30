import ModularTime.RightSlope

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable {f : ℝ → ℂ}

theorem scale {c : ℝ → ℂ} (n : ¬ ∀ᵐ x ∂line, f x = 0)
    (hf : Measurable f) (hc : Measurable c) (nz : ∀ x, c x ≠ 0)
    (g : ∀ h, 0 ≤ h → ∀ᵐ x ∂line, f (x+h) = c h * f x) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ᵐ x ∂line, f x = A * c x := by
  have k : ∀ᵐ x ∂line, ∀ᵐ y ∂line, f (y+x) = c x * f y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h
    exact g _ (le_of_lt h)
  have v : ∀ᵐ y ∂line, ∀ᵐ x ∂line, f (y+x) = c x * f y := by
    apply (Measure.ae_ae_comm (p := fun x y => f (y+x) = c x * f y) _).mp k
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  by_contra u
  apply n
  filter_upwards [k,v] with x p q
  by_contra m
  apply u
  refine ⟨f x / c x,div_ne_zero m (nz _),?_⟩
  filter_upwards [p,q] with y l r
  apply mul_left_cancel₀ (nz x)
  rw [← mul_assoc,mul_div_cancel₀ _ (nz _),← l,add_comm,r,mul_comm]

/-- Rank-one functions of a sum on the half-line are exponentials,
including measurable representatives with the identity only a.e. -/
theorem exponential (hf : Measurable f) (hl : LocallyIntegrable f volume)
    (p : hankel f) (n : ¬ ∀ᵐ x ∂line, f x = 0) :
    ∃ A z : ℂ, A ≠ 0 ∧ ∀ᵐ x ∂line, f x = A * Complex.exp (z*x) := by
  obtain ⟨c,d,o,g⟩ := character hl p n
  have r (h : ℝ) (a : 0 ≤ h) :
      ∀ᵐ x ∂line, f (x+h) = Complex.exp (deriv c 0 * h) * f x := by
    rw [← basic_exp d (fun _ _ u v => semigroup n g u v) o a]
    exact g h a
  obtain ⟨A,m,v⟩ := scale n hf (c := fun h => Complex.exp (deriv c 0 * h))
    (by fun_prop) (fun _ => Complex.exp_ne_zero _) r
  exact ⟨A,_,m,v⟩

end ModularTime.RayModel
end

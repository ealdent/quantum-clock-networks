import ModularTime.ReadingLine

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

/-- A candidate product vector has a ground amplitude and a
continuum component. The known symmetric leg normalization is
absorbed in b. D is the weight in the graph subspace. -/
def product_yes (D : ℝ → ℝ) (b : ℂ) (f : ℝ → ℂ) : Prop :=
  lift f (fun s => b * D s * f s)

theorem large (B : ℝ) (P : ℝ → Prop) (h : ∀ᵐ x ∂line, P x) :
    ∃ x, B < x ∧ P x := by
  let c := max 0 B
  obtain ⟨x,w,k⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioi c) ≠ 0 by rw [Real.volume_Ioi];simp)
    (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (le_max_left 0 B)) h)
  exact ⟨x,lt_of_le_of_lt (le_max_right _ _) w,k⟩

/-- The only product ray which certainly passes is the stationary
one. No Hamiltonian, state or time labels are needed to find it. -/
theorem ground {D : ℝ → ℝ} {f : ℝ → ℂ} {b : ℂ} {M : ℝ}
    (bd : ∀ s, 0 < s → |D s| ≤ M)
    (hf : Measurable f) (hl : LocallyIntegrable f volume)
    (u : product_yes D b f) : ∀ᵐ x ∂line, f x = 0 := by
  by_contra n
  have h : hankel f := ⟨fun t => b * D t * f t / Real.sqrt t,u⟩
  obtain ⟨A,z,k,p⟩ := exponential hf hl h n
  have pos := norm_pos_iff.mpr k
  obtain ⟨x,m,e,w⟩ := large ((‖b‖ * M / ‖A‖)^2) _ ((collapse u p).and p)
  have xp : 0 < x := lt_of_le_of_lt (sq_nonneg _) m
  have l : f x ≠ 0 := by rw [w];exact mul_ne_zero k (Complex.exp_ne_zero _)
  have s := congrArg norm (mul_right_cancel₀ l e)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at s
  have j : ‖b‖ * M / ‖A‖ < Real.sqrt x :=
    lt_of_le_of_lt (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) m)
  rw [div_lt_iff₀ pos,mul_comm (Real.sqrt _),← s] at j
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (bd x xp) (norm_nonneg _))) j

end ModularTime.RayModel
end

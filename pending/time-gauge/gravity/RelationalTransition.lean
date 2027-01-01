import Relational

/- Calibration from transition probabilities. The distance between two
   physical rank-one projections can be measured by preparing one ray
   and testing the other. No completeness or dimension assumption. -/
noncomputable section
namespace Relational
open scoped InnerProductSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {u v : K}

def project (u : K) : K →L[ℂ] K := (Submodule.span ℂ {u}).starProjection

theorem project_at (u x : K) : project u x = (⟪u, x⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u :=
  Submodule.starProjection_singleton ℂ x

theorem project_self (u : K) : project u u = u :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton u))

theorem project_scale {z : ℂ} (hz : z ≠ 0) (u : K) : project (z • u) = project u := by
  simp only [project, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hz)]

theorem project_inner (u x y : K) : ⟪x - project u x, project u y⟫_ℂ = 0 :=
  Submodule.starProjection_inner_eq_zero x _ (Submodule.starProjection_apply_mem _ y)

theorem project_norm (u x : K) : ‖project u x‖ ^ 2 = ‖⟪x, u⟫_ℂ‖ ^ 2 / ‖u‖ ^ 2 := by
  by_cases h : u = 0
  · simp [h, project_at]
  rw [project_at, norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), norm_inner_symm]
  have n := norm_ne_zero_iff.mpr h
  field_simp

theorem project_born (x u : K) : ‖project u x‖ ^ 2 / ‖x‖ ^ 2 = ray x u := by
  rw [project_norm, ray, div_div, mul_pow, mul_comm (‖u‖ ^ 2)]

theorem ray_swap (u v : K) : ray u v = ray v u := by
  rw [ray, ray, norm_inner_symm, mul_comm]

theorem ray_scale {z : ℂ} (hz : z ≠ 0) (u v : K) : ray (z • u) v = ray u v := by
  rw [ray_swap, ← project_born, project_scale hz, project_born, ray_swap]

theorem ray_embed {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (j : K →ₗᵢ[ℂ] L) (u v : K) : ray (j u) (j v) = ray u v := by
  rw [ray, ray, j.norm_map, j.norm_map, j.inner_map_map]

theorem project_split (u x : K) : ‖x‖ ^ 2 = ‖x - project u x‖ ^ 2 + ‖project u x‖ ^ 2 := by
  simpa only [sub_add_cancel, pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (project_inner u x x)

theorem residue (u v : K) : ‖u - project v u‖ ^ 2 = (1 - ray u v) * ‖u‖ ^ 2 := by
  by_cases h : u = 0
  · simp [h]
  rw [← project_born, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))]
  linarith [project_split v u]

theorem ray_range (u v : K) : 0 ≤ ray u v ∧ ray u v ≤ 1 := by
  refine ⟨by unfold ray; positivity, ?_⟩
  by_cases h : u = 0
  · simp [h, ray]
  rw [← project_born, div_le_one (by positivity)]
  linarith [project_split v u, sq_nonneg ‖u - project v u‖]

private theorem first_half (u v x : K) :
    ‖project u x - project v (project u x)‖ ^ 2 = (1 - ray u v) * ‖project u x‖ ^ 2 := by
  obtain ⟨c, e⟩ : ∃ c : ℂ, project u x = c • u := ⟨_, project_at _ _⟩
  rw [e, map_smul, ← smul_sub, norm_smul, norm_smul, mul_pow, mul_pow, residue]
  ring

private theorem second_half (u v x : K) (hv : v ≠ 0) :
    ‖project v (x - project u x)‖ ^ 2 ≤ (1 - ray u v) * ‖x - project u x‖ ^ 2 := by
  have e : ⟪x - project u x, v⟫_ℂ = ⟪x - project u x, v - project u v⟫_ℂ := by
    rw [inner_sub_right, project_inner, sub_zero]
  rw [project_norm, e, div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans (le_of_eq ?_)
  rw [mul_pow, residue v u, ray_swap v u]
  ring

private theorem upper (u v x : K) (hv : v ≠ 0) :
    ‖(project u - project v) x‖ ^ 2 ≤ (1 - ray u v) * ‖x‖ ^ 2 := by
  have e : (project u - project v) x =
      (project u x - project v (project u x)) + -(project v (x - project u x)) := by
    rw [ContinuousLinearMap.sub_apply, map_sub]
    abel
  have orth : ⟪project u x - project v (project u x), -(project v (x - project u x))⟫_ℂ = 0 := by
    rw [inner_neg_right, project_inner, neg_zero]
  have orth_sq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  simp only [← sq] at orth_sq
  rw [e, orth_sq, norm_neg, first_half,
    project_split u x, mul_add, add_comm ((1 - ray u v) * ‖x - project u x‖ ^ 2)]
  exact add_le_add (le_refl _) (second_half _ _ _ hv)

/-- The entire operator distance is accessible through a single binary experiment. -/
theorem transition (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖project u - project v‖ = Real.sqrt (1 - ray u v) := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_) ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (ray_range _ _).2)]
    exact upper _ _ _ hv
  · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu)).mp
    refine le_trans (le_of_eq ?_) ((project u - project v).le_opNorm u)
    refine (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (ray_range _ _).2),
      ContinuousLinearMap.sub_apply, project_self, residue]

#print axioms project_born
#print axioms ray_range
#print axioms transition
end Relational

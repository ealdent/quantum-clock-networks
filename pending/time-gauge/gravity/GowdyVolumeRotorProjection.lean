import GowdyVolumeRotorMinor

/-! # Passing quantitative witnesses through arbitrary fibre scalars

To compare with a product, project the filtered wave onto the
product's constant line. The resulting error never exceeds the
original one when fibre norms shrink. This only uses pointwise
scalar relations between L² vectors.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier
open scoped InnerProductSpace Topology
set_option maxHeartbeats 950000
set_option maxRecDepth 2600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def project (x : E) : E →L[ℂ] E := (innerSL ℂ x).smulRight ((⟪x,x⟫_ℂ)⁻¹ • x)

theorem project_eq (x y : E) : project x y = (⟪x,y⟫_ℂ / ⟪x,x⟫_ℂ) • x := by
  change ⟪x,y⟫_ℂ • ((⟪x,x⟫_ℂ)⁻¹ • x) = _
  rw [smul_smul,div_eq_mul_inv]

theorem project_sq (x y : E) (z : ℂ) :
    ‖y - z • x‖ ^ 2 = ‖y - project x y‖ ^ 2 + ‖project x y - z • x‖ ^ 2 := by
  have h : ⟪y - project x y,project x y - z • x⟫_ℂ = 0 := by
    by_cases hx : x = 0
    · simp [hx,project_eq]
    rw [project_eq]
    change ⟪reject x y,_⟫_ℂ = 0
    rw [inner_sub_right,inner_smul_right,inner_smul_right,reject_left hx]
    ring
  have ht := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [sub_add_sub_cancel] at ht
  simpa only [sq] using ht

theorem project_bound (x y : E) : ‖project x y‖ ≤ ‖y‖ := by
  have h := project_sq x y 0
  rw [zero_smul,sub_zero,sub_zero] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq h.symm)

theorem project_best (x y : E) (z : ℂ) :
    ‖y - project x y‖ ≤ ‖y - z • x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [project_sq x y z]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem project_product (x : E) (Y : Kin E) : Product ((project x).compLp Y) := by
  apply (product_iff_line _).mpr
  refine ⟨x,?_⟩
  filter_upwards [(project x).coeFn_compLp' Y] with k hk
  exact ⟨_,hk.trans (project_eq x (Y k))⟩

theorem project_norm (x : E) (Y : Kin E) : ‖(project x).compLp Y‖ ≤ ‖Y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(project x).coeFn_compLp' Y] with k hk
  rw [hk]
  exact project_bound x (Y k)

theorem product_filter {X Y Z : Kin E} (hY : Product Y)
    (h : ∀ᵐ k : ℝ ∂volume, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ Z k = z • X k) :
    ∃ W : Kin E, Product W ∧ ‖W‖ ≤ ‖Z‖ ∧ ‖Z - W‖ ≤ ‖X - Y‖ := by
  obtain ⟨v,hv⟩ := (product_iff_line Y).mp hY
  refine ⟨(project v).compLp Z,project_product v Z,project_norm v Z,?_⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h,hv,(project v).coeFn_compLp' Z,Lp.coeFn_sub Z ((project v).compLp Z),
    Lp.coeFn_sub X Y] with k hk hy hz h₁ h₂
  obtain ⟨z,hn,he⟩ := hk
  obtain ⟨w,hw⟩ := hy
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,hz]
  refine (project_best v (Z k) (z*w)).trans ?_
  rw [he,← smul_smul,← hw,← smul_sub,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hn


#print axioms project
#print axioms project_eq
#print axioms project_sq
#print axioms project_bound
#print axioms project_best
#print axioms project_product
#print axioms project_norm
#print axioms product_filter
end ADM.Gowdy.VolumeRotor

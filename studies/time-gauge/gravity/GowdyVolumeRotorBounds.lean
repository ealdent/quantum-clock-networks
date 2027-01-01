import GowdyVolumeRotorProjection
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Norm estimates for the two by two product test -/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1050000
set_option maxRecDepth 2600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem initial_lower {u : ℝ → E} {a : ℝ} {v : E}
    (hd : HasDerivAt u v a) (h₀ : u a = 0) (hn : v ≠ 0) :
    ∀ᶠ t in 𝓝[≠] a, (‖v‖ / 2) * |t-a| ≤ ‖u t‖ := by
  have hp := norm_pos_iff.mpr hn
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).norm.eventually
    (lt_mem_nhds (half_lt_self hp))
  filter_upwards [h,self_mem_nhdsWithin] with t ht ht'
  change ‖v‖ / 2 < ‖slope u a t‖ at ht
  rw [slope_def_module,h₀,sub_zero,norm_smul,norm_inv,Real.norm_eq_abs,
    inv_mul_eq_div] at ht
  exact ((lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ht'))).mp ht).le

theorem initial_square {u : ℝ → E} {a : ℝ} {v : E} (hd : HasDerivAt u v a)
    (h₀ : u a = 0) :
    Tendsto (fun t => ‖u t‖ ^ 2 / (t-a) ^ 2) (𝓝[≠] a) (𝓝 (‖v‖ ^ 2)) := by
  simpa only [slope_def_module,h₀,sub_zero,norm_smul,norm_inv,Real.norm_eq_abs,
    inv_mul_eq_div,div_pow,sq_abs] using (hasDerivAt_iff_tendsto_slope.mp hd).norm.pow 2

private theorem pair_change (p q X Y : E) (hn : ‖Y‖ ≤ ‖X‖) :
    ‖⟪p,X⟫_ℂ * ⟪q,X⟫_ℂ - ⟪p,Y⟫_ℂ * ⟪q,Y⟫_ℂ‖ ≤
      2 * ‖p‖ * ‖q‖ * ‖X‖ * ‖X-Y‖ := by
  have he : ⟪p,X⟫_ℂ * ⟪q,X⟫_ℂ - ⟪p,Y⟫_ℂ * ⟪q,Y⟫_ℂ =
      ⟪p,X-Y⟫_ℂ * ⟪q,X⟫_ℂ + ⟪p,Y⟫_ℂ * ⟪q,X-Y⟫_ℂ := by
    rw [inner_sub_right,inner_sub_right]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hy : ‖⟪p,Y⟫_ℂ‖ ≤ ‖p‖ * ‖X‖ := (norm_inner_le_norm p Y).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  refine (add_le_add
      (mul_le_mul (norm_inner_le_norm p (X-Y)) (norm_inner_le_norm q X)
        (norm_nonneg _) (by positivity))
      (mul_le_mul hy (norm_inner_le_norm q (X-Y)) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem minor_bound (f g : Weyl.H) (x y : E) {X Y : Kin E}
    (h : Product Y) (hn : ‖Y‖ ≤ ‖X‖) :
    ‖minor f g x y X‖ ≤ (4 * ‖f‖ * ‖g‖ * ‖x‖ * ‖y‖ * ‖X‖) * ‖X - Y‖ := by
  have h₁ := pair_change (tensor f x) (tensor g y) X Y hn
  have h₂ := pair_change (tensor f y) (tensor g x) X Y hn
  rw [← sub_zero (minor f g x y X),← h.minor_zero f g x y]
  unfold minor
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  simp only [tensor_norm]
  ring

theorem minor_filtered (f g : Weyl.H) (x y : E) {X Y Z : Kin E} (hY : Product Y)
    (h : ∀ᵐ k : ℝ ∂volume, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ Z k = z • X k) :
    ‖minor f g x y Z‖ ≤ (4 * ‖f‖ * ‖g‖ * ‖x‖ * ‖y‖ * ‖Z‖) * ‖X - Y‖ := by
  obtain ⟨W,hW,hn,he⟩ := product_filter hY h
  exact (minor_bound f g x y hW hn).trans (mul_le_mul_of_nonneg_left he (by positivity))

#print axioms initial_lower
#print axioms initial_square
#print axioms minor_bound
#print axioms minor_filtered
end ADM.Gowdy.VolumeRotor

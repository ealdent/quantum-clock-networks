import GowdyChargeKernelBase

/-! # Radial overlaps are positive integer powers of the neutral kernel -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

private theorem ray_series (z w : Labels) :
    ⟪VolumeUV.ray z, VolumeUV.ray w⟫_ℂ =
    conj z.val.1⁻¹ * w.val.1⁻¹ *
      (1 - conj (z.val.2 / z.val.1) * (w.val.2 / w.val.1))⁻¹ := by
  have hr : ‖conj (z.val.2 / z.val.1) * (w.val.2 / w.val.1)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_lt z).le).trans_lt (ratio_lt w)
  exact (squeezed_inner_hasSum z.property w.property).unique
    ((hasSum_geometric_of_norm_lt_one hr).mul_left _)

theorem state_inner (d : ℕ) (z w : Labels) :
    ⟪state d z, state d w⟫_ℂ = ⟪VolumeUV.ray z, VolumeUV.ray w⟫_ℂ ^ (d+1) := by
  have hr : ‖conj (z.val.2 / z.val.1) * (w.val.2 / w.val.1)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_lt z).le).trans_lt (ratio_lt w)
  have ht := (hasSum_choose_mul_geometric_of_norm_lt_one d hr).mul_left
    ((conj (z.val.1⁻¹) * w.val.1⁻¹) ^ (d+1))
  rw [one_div, ← inv_pow, ← mul_pow, ← ray_series z w] at ht
  refine (lp.hasSum_inner (𝕜 := ℂ) (state d z) (state d w)).unique (ht.congr_fun ?_)
  intro j
  have hc : conj (coeff d j) = coeff d j := Complex.conj_ofReal _
  have hc' : coeff d j * coeff d j = ((j+d).choose d : ℂ) := Mode.root_sq _
  rw [RCLike.inner_apply, state_apply, state_apply, amp, amp, map_mul, map_mul,
    map_pow, map_pow, hc, mul_pow, mul_pow, ← hc']
  ring

theorem state_norm (d : ℕ) (z : Labels) : ‖state d z‖ = 1 := by
  have hs := state_inner d z z
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ray_norm, RCLike.ofReal_one,
    one_pow, one_pow, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_one]
    at hs
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    ((Complex.ofReal_injective hs).trans (one_pow 2).symm)

theorem state_continuous (d : ℕ) : Continuous (state d) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc : Continuous (fun w => ‖state d w - state d z‖ ^ 2) := by
    simp only [norm_sub_sq (𝕜 := ℂ), state_norm, state_inner]
    exact (continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp ((ray_continuous.inner (𝕜 := ℂ)
        (continuous_const (y := VolumeUV.ray z))).pow _)))).add continuous_const
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _)] using (hc.tendsto z).sqrt

#print axioms state_inner
#print axioms state_norm
#print axioms state_continuous

end ADM.Gowdy.VolumeUV.Charged

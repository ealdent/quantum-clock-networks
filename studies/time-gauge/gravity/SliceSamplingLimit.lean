import SliceSamplingBase
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong convergence of dominated sampled packets on the full history line -/
noncomputable section
namespace ADM.Slice.Sample
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

open Shift

private theorem norm_sq_integral (v : H) : ‖v‖^2 = ∫ r : ℝ, ‖v r‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    dsimp only
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v r)

/-- The samples may change both the labels and the partition with n.
The limit concerns the L² classes, with no choice of representatives
presumed common to all n. -/
theorem packet_limit {x : ℕ → H} {y : H} (ψ : H) {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ}
    (hx : ∀ n, ⇑(x n) =ᵐ[volume] fun r => F n r * ψ r)
    (hy : ⇑y =ᵐ[volume] fun r => G r * ψ r)
    (hc : ∀ᵐ r ∂volume, Tendsto (fun n => F n r) atTop (𝓝 (G r)))
    {C : ℝ} (hb : ∀ n r, ‖F n r‖ ≤ C) (hg : ∀ r, ‖G r‖ ≤ C) :
    Tendsto x atTop (𝓝 y) := by
  have he (n : ℕ) : ∀ᵐ r ∂volume, (x n - y) r = (F n r - G r) * ψ r := by
    filter_upwards [Lp.coeFn_sub (x n) y,hx n,hy] with r hr h₁ h₂
    rw [hr,Pi.sub_apply,h₁,h₂,sub_mul]
  have hl : Tendsto (fun n => ∫ r : ℝ, ‖(x n - y) r‖^2) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun r => (C+C)^2 * ‖ψ r‖^2)
      (fun n => ((Lp.memLp (x n - y)).norm.integrable_sq).aestronglyMeasurable)
      (((Lp.memLp ψ).norm.integrable_sq).const_mul _) ?_ ?_
    · intro n
      filter_upwards [he n] with r hr
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hr,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hb n r) (hg r))) 2) (sq_nonneg _)
    filter_upwards [hc,ae_all_iff.mpr he] with r hr h
    simp_rw [h]
    simpa only [sub_self,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      (((hr.sub_const (G r)).mul_const (ψ r)).norm.pow 2)
  have hs := hl.sqrt
  simp only [← norm_sq_integral,Real.sqrt_sq (norm_nonneg _),integral_zero,Real.sqrt_zero] at hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm] using hs

#print axioms packet_limit
end ADM.Slice.Sample

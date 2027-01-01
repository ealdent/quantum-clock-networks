import ConeHilbertOperator
import ConeEnergyComparison

/-! # Strong continuity on smooth compact data

Compact support is uniform on every bounded time interval. A short time
window therefore reduces the L² difference to a fixed finite interval.
-/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 850000
variable {κ v : ℝ} {U : ℝ × ℝ → ℝ}

theorem H_norm_sq (w : H) : ‖w‖ ^ 2 = ∫ x : ℝ, ‖w x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm.trans ?_
  rw [L2.inner_def, ← self_integral (fun x => w x)]
  exact integral_congr_ae (ae_of_all _ fun x => RCLike.inner_apply' _ _)

theorem position_sub_norm_sq (t s : ℝ) (f : State v U κ) :
    ‖position t f - position s f‖ ^ 2 = ∫ x : ℝ, ‖f.1 (t,x) - f.1 (s,x)‖ ^ 2 := by
  rw [H_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (position t f) (position s f),
    position_ae t f, position_ae s f] with x hx ht hs
  simp only [hx, Pi.sub_apply, ht, hs]

theorem position_continuous (f : State v U κ) :
    Continuous (fun t => position t f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨R,hR⟩ := window f.2.1.support s
  have hs : |s| < |s| + 1 := by linarith
  let W := fun p : ℝ × ℝ => ‖f.1 p - f.1 (s,p.2)‖ ^ 2
  have hf := f.2.1.smooth.continuous
  have hc : Continuous W := (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm.pow 2
  have hi : Continuous (fun t => ∫ x in -R..R, W (t,x)) :=
    Energy.moving_cont hc continuous_const continuous_const
  have ha : (fun t => ∫ x in -R..R, W (t,x)) =ᶠ[𝓝 s]
      fun t => ‖position t f - position s f‖ ^ 2 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hs)] with t ht
    rw [position_sub_norm_sq]
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have h : |x| < R := by
      by_contra! h
      apply hx
      simp [W, (hR t x ht h).1, (hR s x hs h).1]
    exact ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have hd : ContinuousAt (fun t => ‖position t f - position s f‖ ^ 2) s :=
    hi.continuousAt.congr ha
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), Real.sqrt_zero] using hd.tendsto.sqrt

#print axioms H_norm_sq
#print axioms position_sub_norm_sq
#print axioms position_continuous
end ADM.Cone.KG.Observe

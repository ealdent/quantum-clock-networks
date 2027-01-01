import Mathlib.Analysis.InnerProductSpace.Calculus
import HalfDilationBound

/-! # The norm derivative and symmetric generator of log-variance evolution -/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

theorem norm_square (v : H) : ‖v‖^2 = ∫ x : ℝ, ‖v x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) v).symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (v x)

private theorem error_norm (p : ℂ[X]) (s : ℝ) :
    ‖s⁻¹ • (U s (J p)-J p) - J (corrected p)‖^2 = ∫ x : ℝ, ‖diff p s x‖^2 := by
  rw [norm_square]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (s⁻¹ • (U s (J p)-J p)) (J (corrected p)),
    Lp.coeFn_smul (s⁻¹) (U s (J p)-J p),Lp.coeFn_sub (U s (J p)) (J p),
    U_J s p,J_ae p,J_ae (corrected p)] with x h k e hu hp hq
  simp only [h,Pi.sub_apply,k,Pi.smul_apply,e,hu,hp,hq,diff]

private theorem error_limit (p : ℂ[X]) :
    Tendsto (fun s => ∫ x : ℝ, ‖diff p s x‖^2) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨G,hG,he⟩ := diff_majorant p
  have e : (0:ℝ) = ∫ _x : ℝ, (0:ℝ) := by simp
  conv_rhs => rw [e]
  refine tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall fun s => ?_) ?_ hG (Eventually.of_forall fun x => ?_)
  · have hc : Continuous (diff p s) :=
      (continuous_const.smul (((raw_continuous p).comp (continuous_id.add continuous_const)).sub
        (raw_continuous p))).sub (raw_continuous _)
    exact (hc.norm.pow 2).aestronglyMeasurable
  · filter_upwards [he] with s hs
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hs x
  · simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using (diff_limit p x).norm.pow 2

theorem U_generator (p : ℂ[X]) :
    HasDerivAt (fun s : ℝ => U s (J p)) (J (corrected p)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (error_limit p).sqrt
  simp only [← error_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at h
  simpa only [dist_eq_norm,zero_add,U_zero] using h

theorem U_deriv (p : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun s : ℝ => U s (J p)) (U t (J (corrected p))) t := by
  have k := (hasDerivAt_id' t).sub_const t
  have h := (U_generator p).scomp_of_eq t k (sub_self t).symm
  rw [one_smul] at h
  have e := ((U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  apply e.congr_of_eventuallyEq
  refine Eventually.of_forall fun s => ?_
  change U s (J p) = U t (U (s-t) (J p))
  rw [U_add,add_sub_cancel]

theorem symmetric (p q : ℂ[X]) :
    ⟪(-Complex.I) • J (corrected p),J q⟫_ℂ =
      ⟪J p,(-Complex.I) • J (corrected q)⟫_ℂ := by
  have e := (U_generator p).inner ℂ (U_generator q)
  simp only [LinearIsometryEquiv.inner_map_map,U_zero] at e
  have h := e.unique (hasDerivAt_const (0:ℝ) ⟪J p,J q⟫_ℂ)
  rw [inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg]
  linear_combination Complex.I * h

#print axioms U_generator
#print axioms U_deriv
#print axioms symmetric
end ADM.Quantum.HalfFock.Dilation

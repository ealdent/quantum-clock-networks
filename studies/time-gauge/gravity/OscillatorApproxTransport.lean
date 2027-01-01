import OscillatorApproxPatch

/-! # Differentiate an approximate solution in the moving frame -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


private theorem unitary_derivative (U : ℝ → Unitary) {F : ℝ → Space} {p q : Space}
    (h : HasDerivAt F p 0) (a : ∀ v, ContinuousAt (fun t => U t v) 0)
    (b : HasDerivAt (fun t => U t (F 0)) q 0) :
    HasDerivAt (fun t => U t (F t)) (q + U 0 p) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h b ⊢
  simp only [zero_add] at h b ⊢
  have u : Tendsto (fun t : ℝ => U t (t⁻¹ • (F t - F 0))) (𝓝[≠] 0) (𝓝 (U 0 p)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have e := (tendsto_iff_dist_tendsto_zero.mp h).add
      (tendsto_iff_dist_tendsto_zero.mp (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0}:Set ℝ)ᶜ) (a p).tendsto))
    rw [zero_add] at e
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ e
    filter_upwards with t
    apply (dist_triangle _ (U t p) _).trans
    rw [(U t).isometry.dist_eq]
  refine (b.add u).congr' (Eventually.of_forall fun t => ?_)
  simp only [←Complex.coe_smul,map_smul,map_sub]
  module

theorem Section.has_deriv {F : R → P} (h : Section F) (σ r : R) :
    HasDerivAt (fun t : ℝ => embed (F (σ + t • r))) (derivative F σ r) 0 := by
  obtain ⟨q,d⟩ := h.differentiable σ r
  rw [derivative,d.deriv]
  exact d

private theorem reverse_state (m c : ℝ) (σ τ : R) :
    state m c σ τ = evolve m (elapsed c τ σ) := by
  rw [state,elapsed_reverse c τ σ,neg_neg]

/-- In the backward frame the only change is the transported residual.
This requires neither a particle cutoff nor a bound on the generator. -/
theorem moving_derivative {F : R → P} (h : Section F) (m : ℝ) {c : ℝ} (hc : c ≠ 0)
    {σ : R} (hσ : Profile.Positive σ) (τ r : R) :
    HasDerivAt (fun t : ℝ => state m c (σ + t • r) τ (embed (F (σ + t • r))))
      ((Complex.I / (c:ℂ)) • state m c σ τ (residual m c F σ r)) 0 := by
  let U (t : ℝ) := evolve m (elapsed c τ (σ + t • r))
  have v := variation_clock c τ (Variation.line σ r) (by simpa using hσ)
  have b := evolve_variation m v (F (σ + (0:ℝ) • r))
  have d := unitary_derivative U (h.has_deriv σ r) (evolve_strong m v) b
  have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have k : Complex.I / (c:ℂ) * (-Complex.I * c) = 1 := by
    field_simp
    simp
  simp only [U,zero_smul,add_zero,generator_smul,map_smul,
    Complex.ofReal_inv,smul_smul,←div_eq_mul_inv] at d
  simp only [reverse_state,residual,map_add,map_smul,smul_add,smul_smul,k,one_smul]
  rwa [add_comm]

#print axioms Section.has_deriv
#print axioms moving_derivative
end ADM.Quantum.HalfFock.Oscillator.Approx

import ModularTime.AreaSpectralMeasure

/-! Pass from the derivative of a state to the derivatives of the
square roots of measurement probabilities. The derivative can be zero
at an empty bin; no divisions by output probabilities occur. -/
noncomputable section
namespace ModularTime.Gowdy.Transfer
open Real Set MeasureTheory Filter Finset Topology
set_option maxHeartbeats 1200000

variable {I J G H : Type*} [Fintype J] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : I → ℝ} {w : J → ℝ}
    {a b t : ℝ} {M : J → G →L[ℝ] H}

theorem norm_speed {f : ℝ → H} {v : H} {q : ℝ} (hf : HasDerivAt f v t)
    (hg : HasDerivAt (fun r => ‖f r‖) q t) : |q| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hg).norm
    (hasDerivAt_iff_tendsto_slope.mp hf).norm
  refine Eventually.of_forall fun x => ?_
  simp only [slope_def_module, norm_smul]
  exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _)
    (norm_nonneg _)

/-- The summed weight is the spectral form of the velocity. -/
structure Velocity (M : J → G →L[ℝ] H) (l : I → ℝ) (w : J → ℝ)
    (a b : ℝ) (ψ : G) (v : I → G) : Prop where
  decomposition : HasSum v ψ
  energy : HasSum (fun i => l i ^ a * ‖v i‖^2) b
  plain : ∀ s : Finset I, ∀ f : I → ℝ, ∑ j, ‖M j (∑ i ∈ s, f i • v i)‖^2 ≤
    ∑ i ∈ s, f i^2*‖v i‖^2
  weighted : ∀ s : Finset I, ∀ f : I → ℝ, ∑ j, w j * ‖M j (∑ i ∈ s, f i • v i)‖^2 ≤
    ∑ i ∈ s, l i*f i^2*‖v i‖^2

theorem integrated_measurement {φ : ℝ → G} {d : ℝ → J → ℝ} {cost : ℝ → ℝ} {μ : Measure ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hl : ∀ i, 0 ≤ l i) (hw : ∀ j, 0 ≤ w j)
    (hc : Integrable cost μ)
    (hd : AEStronglyMeasurable (fun t => ∑ j, w j ^ a * (d t j)^2) μ)
    (hp : ∀ᵐ t ∂μ, ∃ ψ v, HasDerivAt φ ψ t ∧ Velocity M l w a (cost t) ψ v ∧
        ∀ j, HasDerivAt (fun r => ‖M j (φ r)‖) (d t j) t) :
    Integrable (fun t => ∑ j, w j ^ a * (d t j)^2) μ ∧
    (∫ t, ∑ j, w j ^ a * (d t j)^2 ∂μ) ≤ ∫ t, cost t ∂μ := by
  have hh : ∀ᵐ t ∂μ, ∑ j, w j ^ a * (d t j)^2 ≤ cost t := by
    filter_upwards [hp] with t h
    obtain ⟨ψ,v,hφ,hψ,hv⟩ := h
    refine le_trans ?_ (measurement ha hl hw hψ.decomposition hψ.energy hψ.plain hψ.weighted)
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (hw j) a)
    have hb := norm_speed ((M j).hasFDerivAt.comp_hasDerivAt t hφ) (hv j)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hi := hc.mono' hd (by
    filter_upwards [hh] with t h
    have hn : 0 ≤ ∑ j, w j ^ a * (d t j)^2 :=
      sum_nonneg fun j _ => mul_nonneg (rpow_nonneg (hw j) _) (sq_nonneg _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using h)
  exact ⟨hi, integral_mono_ae hi hc hh⟩

end ModularTime.Gowdy.Transfer

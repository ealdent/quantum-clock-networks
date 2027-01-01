import SliceMollifyDomain

/-! # Normalized Gaussian approximation in the graph of the energy -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set MeasureTheory Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E}

variable {x : ↥(domain U)}

theorem mollify_norm_tendsto (hu : GroupLaw U) {v : E} (hv : ‖v‖ = 1) :
    Tendsto (fun σ => ‖mollify U v σ‖) (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi)) := by
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),hv,mul_one] using (hu.mollify_tendsto v).norm

theorem mollify_norm_pos (hu : GroupLaw U) {v : E} (hv : ‖v‖ = 1) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < ‖mollify U v σ‖ :=
  (hu.mollify_norm_tendsto hv).eventually (lt_mem_nhds (Real.sqrt_pos.mpr Real.pi_pos))

theorem normalizedSmooth_unit (hu : GroupLaw U) (hx : ‖x.val‖ = 1) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ‖(hu.normalizedSmooth x σ).val‖ = 1 := by
  filter_upwards [hu.mollify_norm_pos hx] with σ hσ
  rw [normalizedSmooth_val,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,inv_mul_cancel₀ hσ.ne']

/-- The normalizer may be obtained from the state while the Gaussian
average is applied to an independent vector, for instance its energy. -/
theorem mollify_scaled_tendsto (hu : GroupLaw U) {v : E} (hv : ‖v‖ = 1) (y : E) :
    Tendsto (fun σ => (‖mollify U v σ‖:ℂ)⁻¹ • mollify U y σ) (𝓝[>] 0) (𝓝 y) := by
  have h : (Real.sqrt Real.pi:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he := ((hu.mollify_norm_tendsto hv).ofReal.inv₀ h).smul (hu.mollify_tendsto y)
  rwa [smul_smul,inv_mul_cancel₀ h,one_smul] at he

theorem normalizedSmooth_tendsto (hu : GroupLaw U) (hx : ‖x.val‖ = 1) :
    Tendsto (fun σ => (hu.normalizedSmooth x σ).val) (𝓝[>] 0) (𝓝 x.val) :=
  hu.mollify_scaled_tendsto hx x.val

theorem energy_normalizedSmooth_tendsto (hu : GroupLaw U) (hx : ‖x.val‖ = 1) :
    Tendsto (fun σ => energy U (hu.normalizedSmooth x σ)) (𝓝[>] 0) (𝓝 (energy U x)) := by
  simp_rw [hu.energy_normalizedSmooth]
  exact hu.mollify_scaled_tendsto hx (energy U x)

theorem normalizedSmooth_graph (hu : GroupLaw U) (hx : ‖x.val‖ = 1) :
    Tendsto (fun σ => ((hu.normalizedSmooth x σ).val,energy U (hu.normalizedSmooth x σ)))
      (𝓝[>] 0) (𝓝 (x.val,energy U x)) :=
  (hu.normalizedSmooth_tendsto hx).prodMk_nhds (hu.energy_normalizedSmooth_tendsto hx)

theorem normalizedSmooth_mean (hu : GroupLaw U) (hx : ‖x.val‖ = 1) :
    Tendsto (fun σ => (⟪(hu.normalizedSmooth x σ).val,energy U (hu.normalizedSmooth x σ)⟫_ℂ).re)
      (𝓝[>] 0) (𝓝 (⟪x.val,energy U x⟫_ℂ).re) :=
  (Complex.continuous_re.tendsto _).comp
    ((hu.normalizedSmooth_tendsto hx).inner (𝕜 := ℂ) (hu.energy_normalizedSmooth_tendsto hx))

theorem normalizedSmooth_spread (hu : GroupLaw U) (hx : ‖x.val‖ = 1) :
    Tendsto (fun σ => let y := hu.normalizedSmooth x σ
      ‖energy U y - ((⟪y.val,energy U y⟫_ℂ).re:ℂ) • y.val‖)
      (𝓝[>] 0) (𝓝 ‖energy U x - ((⟪x.val,energy U x⟫_ℂ).re:ℂ) • x.val‖) :=
  ((hu.energy_normalizedSmooth_tendsto hx).sub
    ((hu.normalizedSmooth_mean hx).ofReal.smul (hu.normalizedSmooth_tendsto hx))).norm

#print axioms normalizedSmooth_unit
#print axioms normalizedSmooth_tendsto
#print axioms energy_normalizedSmooth_tendsto
#print axioms normalizedSmooth_graph
#print axioms normalizedSmooth_mean
#print axioms normalizedSmooth_spread
end ADM.Slice.GroupLaw

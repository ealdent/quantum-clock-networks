import SliceCyclicControl

/-! # Uniform decay on any open boundary interval forces interior decay -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cyclic
open Complex
variable {m d r τ L : ℝ} {z : ℂ}

theorem band (hd : 0 < d) (hr : 0 < r) {F : ℝ → ℂ → ℂ}
    (ha : ∀ σ : ℝ, 0 < σ → DiffContOnCl ℂ (F σ) {z | 0 < z.re})
    (hb : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ ⦃z : ℂ⦄, 0 ≤ z.re → ‖F σ z‖ ≤ 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t-m| < d → ‖F σ (t*I)‖ ≤ ε) :
    Tendsto (fun σ => F σ r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨τ,hτ,hgap⟩ := choose_lens m hd hr
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L := (|Real.log ε|+1)/((lens m τ r).re-τ^2/d^2)
  have hg := sub_pos.mpr hgap
  have hL : 0 ≤ L := div_nonneg (by positivity) hg.le
  filter_upwards [hb,ht _ (Real.exp_pos (-L)),self_mem_nhdsWithin] with σ hσ hsmall hp
  rw [dist_zero_right]
  refine lt_of_le_of_lt (inside hτ hd hL (ha σ hp) hσ hsmall (z := r) hr.le) ?_
  rw [← Real.lt_log_iff_exp_lt hε]
  have he : L*((lens m τ r).re-τ^2/d^2) = |Real.log ε|+1 := div_mul_cancel₀ _ hg.ne'
  linarith only [he,neg_le_abs (Real.log ε)]

#print axioms band

end Cyclic

end ADM.Slice

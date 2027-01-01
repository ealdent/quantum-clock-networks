import SliceCyclicApprox

/-! # Returning from the interior to an arbitrary unsmoothed vector -/
noncomputable section
namespace ADM.Slice.Cyclic
open Filter Set Pair GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {x y : E} {c σ τ m d r : ℝ} {z : ℂ}

def cap (x y : E) : ℝ := ‖y‖ * ‖x‖ + 1

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
theorem cap_pos (x y : E) : 0 < cap x y := by unfold cap; positivity

/-- A fixed denominator, independent of the smoothing parameter. -/
def probe (U : ℝ → Op E) (c : ℝ) (x y : E) (σ : ℝ) (z : ℂ) : ℂ :=
  entry U c x y σ z / (cap x y : ℂ)

omit [CompleteSpace E] in
theorem probe_diff (hu : GroupLaw U) (c : ℝ) (x y : E) (σ : ℝ) (hσ : 0 < σ) :
    DiffContOnCl ℂ (probe U c x y σ) {z | 0 < z.re} :=
  ((entry_diff hu c x y hσ).div_const _).diffContOnCl

theorem probe_bound (hu : GroupLaw U) (hl : Lower U c) (x y : E) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ ⦃z : ℂ⦄, 0 ≤ z.re → ‖probe U c x y σ z‖ ≤ 1 := by
  have hn : ‖y‖ * ‖x‖ < cap x y := lt_add_one _
  have ht := ((heatOrbit_limit hu x).norm.const_mul ‖y‖).eventually (gt_mem_nhds hn)
  filter_upwards [self_mem_nhdsWithin,ht] with σ hσ h z hz
  rw [probe,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cap_pos x y),
    div_le_one (cap_pos x y)]
  exact (entry_bound hu hl x y hσ hz).trans (le_of_lt h)

theorem probe_boundary (hu : GroupLaw U) (c : ℝ)
    (hz : ∀ t : ℝ, |t-m| < d → ⟪y,U t x⟫_ℂ = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t-m| < d →
      ‖probe U c x y σ (t*Complex.I)‖ ≤ ε := by
  intro ε hε
  have ht := ((((heatOrbit_limit hu x).sub_const x).norm).const_mul ‖y‖).div_const (cap x y)
  rw [sub_self,norm_zero,mul_zero,zero_div] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hε)] with σ hσ h t ht'
  rw [probe,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cap_pos x y)]
  exact (div_le_div_of_nonneg_right (entry_boundary hu c hσ (hz t ht'))
    (cap_pos x y).le).trans (le_of_lt h)

/-- Once the scaled coefficient vanishes in the interior, every fixed
approximation there is controlled by its error at the origin. -/
theorem interior_error (hu : GroupLaw U) (hl : Lower U c) (hτ : 0 < τ)
    (hr : 0 < r) (hv : Tendsto (fun σ => probe U c x y σ r) (𝓝[>] 0) (𝓝 0)) :
    ‖entry U c x y τ r‖ ≤ ‖y‖ * ‖heatOrbit U x τ 0 - x‖ := by
  have hq : Tendsto (fun σ => entry U c x y σ r) (𝓝[>] 0) (𝓝 0) := by
    have hh := hv.mul_const (cap x y : ℂ)
    rw [zero_mul] at hh
    refine hh.congr' (Eventually.of_forall fun σ => ?_)
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (cap_pos x y).ne')
  have hl' := (hq.const_sub (entry U c x y τ r)).norm
  rw [sub_zero] at hl'
  have hr' := ((heatOrbit_limit hu x).const_sub (heatOrbit U x τ 0)).norm.const_mul ‖y‖
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact entry_sub hu hl x y hτ hσ (show 0 ≤ (r:ℂ).re by simpa using hr.le)

/-- First take the interior point to zero at fixed τ. Only then remove
the smoothing. No domain or quadratic-form hypothesis is made on x or y. -/
theorem rigid_of_interior (hu : GroupLaw U) (hl : Lower U c)
    (hv : ∀ r : ℝ, 0 < r → Tendsto (fun σ => probe U c x y σ r) (𝓝[>] 0) (𝓝 0)) :
    ⟪y,x⟫_ℂ = 0 := by
  have hb (τ : ℝ) (hτ : 0 < τ) :
      ‖entry U c x y τ 0‖ ≤ ‖y‖ * ‖heatOrbit U x τ 0 - x‖ := by
    have ht := (((entry_diff hu c x y hτ).continuous.comp Complex.continuous_ofReal).norm.tendsto
      (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [Function.comp_apply,Complex.ofReal_zero] at ht
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact interior_error hu hl hτ hr (hv r hr)
  have hn := ((heatOrbit_limit hu x).sub_const x).norm.const_mul ‖y‖
  rw [sub_self,norm_zero,mul_zero] at hn
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto (entry_limit hu c x y).norm hn
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact hb τ hτ

#print axioms probe_diff
#print axioms probe_bound
#print axioms probe_boundary
#print axioms interior_error
#print axioms rigid_of_interior
end ADM.Slice.Cyclic

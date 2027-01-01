import ModularTime.AreaClipPropagation

/-! A gap from finitely many correlations. This works directly for arbitrary
probability measures, including atomic and singular measures. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Cutoff
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {z : Ω → ℂ} {u : Ω → ℝ} {ε : ℝ} {k : ℕ}

private def term (z : Ω → ℂ) (l j : ℕ) (x : Ω) : ℂ :=
   (1-z x)^l * z x^j

private theorem two {v : ℂ} (h : ‖v‖ = 1) : ‖1-v‖ ≤ 2 := by
  simpa [h,one_add_one_eq_two] using norm_sub_le 1 v

theorem moment_gap (hz : Measurable z) (hv : ∀ᵐ x ∂μ, ‖z x‖=1)
    (hu : Integrable u μ) (hn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hs : ∀ᵐ x ∂μ, ‖1-z x‖ ≤ 1/4 ∨ 1 ≤ u x)
    (he : 0 ≤ ε)
    (hf : ∀ j : ℕ, k ≤ j → j ≤ 2*k → ‖∫ x, z x^j ∂μ‖ ≤ ε) :
    3/4 ≤ 9^k*((∫ x, u x ∂μ)+ε) := by
  let w (l j : ℕ) := ∫ x, term z l j x ∂μ
  have hi (l j) : Integrable (term z l j) μ := by
    refine Integrable.of_bound (by unfold term; fun_prop) (2^l) ?_
    filter_upwards [hv] with x hx
    rw [term,norm_mul,norm_pow,norm_pow,hx,one_pow,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (two hx) _
  have hl (l j) : w (l+1) j = w l j-w l (j+1) := by
    unfold w
    rw [← integral_sub (hi _ _) (hi _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold term
    ring
  have ha (l j) : ‖w l j‖ ≤ ‖w (l+1) j‖+‖w l (j+1)‖ := by
    simpa only [hl,sub_add_cancel] using norm_add_le (w (l+1) j) (w l (j+1))
  have hr (l j) : ‖w (l+1) j‖ ≤ ‖w l j‖+‖w l (j+1)‖ := by
    rw [hl]
    exact norm_sub_le _ _
  have hb (l j) : ‖w l j‖ ≤ (1/4)^l+2^l*(∫ x, u x ∂μ) := by
    apply le_trans (b := ∫ x, (1/4)^l+2^l*u x ∂μ)
    · apply norm_integral_le_of_norm_le ((integrable_const _).add (hu.const_mul _))
      filter_upwards [hv,hs,hn] with x hx hsx hnx
      change ‖term z l j x‖ ≤ (1/4)^l+2^l*u x
      rw [term,norm_mul,norm_pow,norm_pow,hx,one_pow,mul_one]
      rcases hsx with h|h
      · exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans (le_add_of_nonneg_right (by positivity))
      exact (pow_le_pow_left₀ (norm_nonneg _) (two hx) _).trans
        ((le_mul_of_one_le_right (by positivity) h).trans (le_add_of_nonneg_left (by positivity)))
    rw [integral_add (integrable_const _) (hu.const_mul _),integral_const,integral_const_mul]
    simp
  have hf' (j) (hj : k ≤ j) (hj' : j ≤ 2*k) : ‖w 0 j‖ ≤ ε := by
    simpa [w,term] using hf j hj hj'
  have h := propagate (v := fun l j => ‖w l j‖) (integral_nonneg_of_ae hn) he ha hr hf' hb
  have h₀ : w 0 0 = 1 := by simp [w,term]
  dsimp only at h
  rw [h₀,norm_one] at h
  linarith only [h]

end ModularTime.Gowdy.HistoryReader.Cutoff

import SliceHardyBudgetDisplacement

/-! # A strict two-edge bound on the variance of a band-limited state -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable (x : ↥(GroupLaw.domain flow)) {a b : ℝ}

/-- Equality would require all Fourier mass to sit at the two endpoints,
which have zero Lebesgue measure. -/
theorem band_variance (hn : ‖x.val‖ = 1)
    (hp : Shift.Supported (Icc a b) (fourier (embed x.val))) :
    energySpread x ^ 2 < (energyMean x - a) * (b - energyMean x) := by
  let f : ℝ → ℝ := fun r => ‖fourier (embed x.val) r‖^2
  let g : ℝ → ℝ := fun r => (r-a) * (b-r) * f r
  have hpoly : g = (fun r : ℝ => (a+b) * (r * f r)) -
      (fun r : ℝ => r^2 * f r) - (fun r : ℝ => (a*b) * f r) := by
    ext r
    simp only [Pi.sub_apply,g]
    ring
  obtain ⟨h₀,m₀⟩ := fourier_mass x.val
  obtain ⟨h₁,m₁⟩ := mean_energy x
  obtain ⟨h₂,m₂⟩ := second_moment x
  rw [hn,one_pow] at m₀
  have hi : Integrable g volume := by
    rw [hpoly]
    exact (((h₁.const_mul (a+b)).sub h₂).sub (h₀.const_mul (a*b)))
  have hh : 0 ≤ᵐ[volume] g := by
    filter_upwards [hp] with r hr
    change 0 ≤ (r-a) * (b-r) * ‖fourier (embed x.val) r‖^2
    by_cases he : r ∈ Icc a b
    · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr he.2)) (sq_nonneg _)
    rw [hr he,norm_zero]; simp
  have hz : 0 < ∫ r, g r := by
    refine (integral_nonneg_of_ae hh).lt_of_ne fun he => ?_
    have hg := (integral_eq_zero_iff_of_nonneg_ae hh hi).mp he.symm
    have hne (u : ℝ) : ∀ᵐ r : ℝ ∂volume, r ≠ u := by rw [ae_iff]; simp
    have hzero : fourier (embed x.val) = 0 := by
      apply Lp.ext
      filter_upwards [hg,hne a,hne b,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
        with r h ha hb hz
      have hd : (r-a) * (b-r) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb.symm)
      change (r-a) * (b-r) * ‖fourier (embed x.val) r‖^2 = 0 at h
      exact (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hd))).trans hz.symm
    have hw := congrArg norm hzero
    rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,hn,norm_zero] at hw
    exact one_ne_zero hw
  rw [hpoly,integral_sub' ((h₁.const_mul (a+b)).sub h₂) (h₀.const_mul (a*b)),
    integral_sub' (h₁.const_mul (a+b)) h₂,integral_const_mul,integral_const_mul,
    m₀,← m₁,m₂] at hz
  rw [energySpread_sq x hn,energyMean]
  linarith only [hz]

theorem band_spread (hn : ‖x.val‖ = 1)
    (hp : Shift.Supported (Icc a b) (fourier (embed x.val))) :
    energySpread x < (b-a)/2 := by
  have hz := band_variance x hn hp
  have h := strict_band x hn hp
  have hw : 0 < (b-a)/2 := half_pos (sub_pos.mpr (h.1.trans h.2))
  by_contra! he
  linarith only [hz,pow_le_pow_left₀ hw.le he 2,sq_nonneg (energyMean x - (a+b)/2)]

#print axioms band_variance
#print axioms band_spread

end ADM.Slice.Hardy

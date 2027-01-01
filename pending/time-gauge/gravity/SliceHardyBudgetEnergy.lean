import SliceHardyBudgetDomain

/-! # Strict spectral energy bounds and invariant finite bands -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {x : Space} {a b : ℝ}

/-- In the convention U(t) = exp(-itH) the expectation is the first moment. -/
theorem mean_energy (y : ↥(GroupLaw.domain flow)) :
    Integrable (fun r : ℝ => r * ‖fourier (embed y.val) r‖^2) volume ∧
    (⟪y.val,energy flow y⟫_ℂ).re = ∫ r : ℝ, r * ‖fourier (embed y.val) r‖^2 := by
  have hd : HasDerivAt (fun s => flow s y.val) (GroupLaw.velocity flow y) 0 :=
    domain_deriv y
  obtain ⟨hi,he⟩ := energy_formula (velocity_embed hd)
  refine ⟨hi,?_⟩
  rw [← he,embed.inner_map_map,energy_eq,inner_smul_right,Complex.mul_re,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]

private theorem gap_positive (hn : ‖x‖ = 1) {g : ℝ → ℝ} (hg : Integrable g volume)
    (hp : 0 ≤ᵐ[volume] g)
    (hs : ∀ᵐ r ∂volume, g r = 0 → fourier (embed x) r = 0) :
    0 < ∫ r, g r := by
  refine (integral_nonneg_of_ae hp).lt_of_ne fun hz => ?_
  have he := (integral_eq_zero_iff_of_nonneg_ae hp hg).mp hz.symm
  have hx : fourier (embed x) = 0 := by
    apply Lp.ext
    filter_upwards [hs,he,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr h hzero
    exact (hr h).trans hzero.symm
  have hw := congrArg norm hx
  rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,hn,norm_zero] at hw
  exact one_ne_zero hw

theorem strict_band (y : ↥(GroupLaw.domain flow)) (hn : ‖y.val‖ = 1)
    (hp : Shift.Supported (Icc a b) (fourier (embed y.val))) :
    (⟪y.val,energy flow y⟫_ℂ).re ∈ Ioo a b := by
  obtain ⟨hi,he⟩ := mean_energy y
  obtain ⟨hm,hv⟩ := fourier_mass y.val
  rw [hn,one_pow] at hv
  have hz (d : ℝ) : ∀ᵐ r : ℝ ∂volume, r ≠ d := by rw [ae_iff]; simp
  rw [he]
  constructor
  · have h := gap_positive hn (hi.sub (hm.const_mul a))
    suffices hh : 0 < ∫ r : ℝ, r * ‖fourier (embed y.val) r‖^2 -
        a * ‖fourier (embed y.val) r‖^2 by
      rw [integral_sub hi (hm.const_mul a),integral_const_mul,hv,mul_one] at hh
      exact sub_pos.mp hh
    apply h
    · filter_upwards [hp] with r hr
      simp only [Pi.zero_apply,Pi.sub_apply]
      by_cases hh : r ∈ Icc a b
      · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hh.1 (sq_nonneg _))
      rw [hr hh]
      simp
    filter_upwards [hz a] with r hr h0
    rw [Pi.sub_apply,← sub_mul] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hr)))
  · have h := gap_positive hn ((hm.const_mul b).sub hi)
    suffices hh : 0 < ∫ r : ℝ, b * ‖fourier (embed y.val) r‖^2 -
        r * ‖fourier (embed y.val) r‖^2 by
      rw [integral_sub (hm.const_mul b) hi,integral_const_mul,hv,mul_one] at hh
      exact sub_pos.mp hh
    apply h
    · filter_upwards [hp] with r hr
      simp only [Pi.zero_apply,Pi.sub_apply]
      by_cases hh : r ∈ Icc a b
      · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hh.2 (sq_nonneg _))
      rw [hr hh]
      simp
    filter_upwards [hz b] with r hr h0
    rw [Pi.sub_apply,← sub_mul] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hr.symm)))

theorem InBand.expectation {N : ℕ} (h : InBand N x) (hn : ‖x‖ = 1) :
    (⟪x,energy Hardy.flow ⟨x,h.mem_domain⟩⟫_ℂ).re ∈ Ioo 1 (2*(N:ℝ)+1) :=
  strict_band _ hn h

/-- The band is invariant under the generator itself. -/
theorem band_energy (y : ↥(GroupLaw.domain flow))
    (hp : Shift.Supported (Icc a b) (fourier (embed y.val))) :
    Shift.Supported (Icc a b) (fourier (embed (energy flow y))) := by
  filter_upwards [energy_fourier y,hp] with r he hr hm
  rw [he,hr hm,mul_zero]

theorem band_norm (y : ↥(GroupLaw.domain flow)) (ha : 0 ≤ a)
    (hp : Shift.Supported (Icc a b) (fourier (embed y.val))) :
    ‖energy flow y‖ ≤ b * ‖y.val‖ := by
  rw [← embed.norm_map (energy flow y),← embed.norm_map y.val,
    ← fourier.norm_map (embed (energy flow y)),← fourier.norm_map (embed y.val)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [energy_fourier y,hp] with r he hr
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : r ∈ Icc a b
  · rw [abs_of_nonneg (ha.trans h.1)]
    exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
  rw [hr h,norm_zero,mul_zero,mul_zero]

#print axioms mean_energy
#print axioms strict_band
#print axioms InBand.expectation
#print axioms band_energy
#print axioms band_norm

end ADM.Slice.Hardy

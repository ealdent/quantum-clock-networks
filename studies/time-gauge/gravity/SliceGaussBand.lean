import SliceGaussCarrier

/-! # Time windows with fixed finite positive spectrum and prescribed mean -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {R δ a E : ℝ}

/-- For any strictly positive lower edge and mean above it, the width
parameter is exactly the time half-width times the spectral half-width. -/
theorem gauss_energy (ha : 0 < a) (hE : a < E) (hδ : 0 < δ) :
    ∃ (x : ↥(GroupLaw.domain flow)) (ξ : H), ‖x.val‖ = 1 ∧ ‖ξ‖ = 1 ∧
      (⟪x.val,energy flow x⟫_ℂ).re = E ∧ ‖energy flow x‖ ≤ 2*E-a ∧
      ∀ t : ℝ, Shift.Supported (Icc a (2*E-a)) (fourier (embed (flow t x.val))) ∧
        Shift.Supported (Icc (t-δ) (t+δ)) (Shift.U t ξ) ∧
        ‖embed (flow t x.val) - Shift.U t ξ‖ ≤ 2 * Real.exp (-((E-a)*δ)/2) := by
  let R := Real.sqrt ((E-a)*δ)
  have hp : 0 < (E-a)*δ := mul_pos (sub_pos.mpr hE) hδ
  have hR : 0 < R := Real.sqrt_pos.mpr hp
  have hs : R^2 = (E-a)*δ := Real.sq_sqrt hp.le
  let T := δ/R
  have hT : 0 < T := div_pos hδ hR
  have ht : R*T = δ := mul_div_cancel₀ _ hR.ne'
  have hr : R = (E-a)*T := by
    apply mul_right_cancel₀ hR.ne'
    rw [mul_assoc,mul_comm T,ht,← sq,hs]
  have hb : R < E*T := by
    rw [hr]
    exact mul_lt_mul_of_pos_right (sub_lt_self _ ha) hT
  obtain ⟨v,z,hv,hz,hz',hb',hm,he⟩ := Gaussian.carrier hR hb
  let x := rescaled hT v
  have hx : ‖x.val‖ = 1 := ((resize hT).norm_map v.val).trans hv
  have hf : Shift.Supported (Icc a (2*E-a)) (fourier (embed x.val)) := by
    have h₁ : (E*T-R)/T = a := (div_eq_iff hT.ne').mpr (by rw [hr]; ring)
    have h₂ : (E*T+R)/T = 2*E-a := (div_eq_iff hT.ne').mpr (by rw [hr]; ring)
    have h := resize_band hT hb'
    rw [h₁,h₂] at h
    exact h
  refine ⟨x,dilate hT z,hx,((dilate hT).norm_map z).trans hz,?_,?_,?_⟩
  · exact (rescaled_mean hT v).trans (by rw [hm,mul_div_cancel_right₀ _ hT.ne'])
  · exact (band_norm x ha.le hf).trans_eq (by rw [hx,mul_one])
  intro t
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hf,fourier_flow t x.val] with r hr' hw h
    rw [hw,hr' h,mul_zero]
  · have h := Shift.U_supported (dilate_support hT hz') t
    rwa [neg_mul,ht,neg_add_eq_sub,add_comm δ t] at h
  rw [intertwine,← map_sub,LinearIsometryEquiv.norm_map]
  change ‖dilate hT (embed v.val) - dilate hT z‖ ≤ _
  rwa [← map_sub,LinearIsometryEquiv.norm_map,← hs]

/-- Pick a lower spectral edge of one inverse time resolution. -/
theorem gauss_band (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (x : ↥(GroupLaw.domain flow)) (ξ : H), ‖x.val‖ = 1 ∧ ‖ξ‖ = 1 ∧
      (⟪x.val,energy flow x⟫_ℂ).re = (1+R^2)/δ ∧
      ‖energy flow x‖ ≤ (1+2*R^2)/δ ∧
      ∀ t : ℝ,
        Shift.Supported (Icc (1/δ) ((1+2*R^2)/δ)) (fourier (embed (flow t x.val))) ∧
        Shift.Supported (Icc (t-δ) (t+δ)) (Shift.U t ξ) ∧
        ‖embed (flow t x.val) - Shift.U t ξ‖ ≤ 2 * Real.exp (-(R^2)/2) := by
  have hE : 1/δ < (1+R^2)/δ :=
    div_lt_div_of_pos_right (lt_add_of_pos_right _ (sq_pos_of_pos hR)) hδ
  have h := gauss_energy (one_div_pos.mpr hδ) hE hδ
  rwa [show 2*((1+R^2)/δ)-1/δ = (1+2*R^2)/δ by ring,
    show ((1+R^2)/δ - 1/δ)*δ = R^2 by field_simp; ring] at h

#print axioms gauss_energy
#print axioms gauss_band
end ADM.Slice.Hardy

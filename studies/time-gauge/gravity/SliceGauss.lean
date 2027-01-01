import SliceGaussTrack

/-! # Logarithmic confidence overhead for the positive-energy clock -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

/-- Sufficient dimensionless mean energy for relative rate loss η.
The Lipschitz factor depends only on the fixed terminal cutoff profile. -/
def gaussPrice (η : ℝ) : ℝ := 1 + 4*Real.log (4*(1+rateFactor)/η)

/-- One spectral packet up to dilation works on every Einstein launch.
The spectral cap is twice the calibrated mean minus the lower band edge.
The miss probability estimate is uniform along the whole orbit. -/
theorem gauss_budget {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) :
    ∃ v : ↥(GroupLaw.domain flow), ‖v.val‖ = 1 ∧
      ∀ (T : ℝ) (hT : 0 < T), let x := rescaled hT v
        ‖x.val‖ = 1 ∧ Tracks η T x.val ∧
        (⟪x.val,energy flow x⟫_ℂ).re = gaussPrice η / T ∧
        ‖energy flow x‖ ≤ (2*gaussPrice η-1)/T ∧
        ∀ t : ℝ, Shift.Supported (Icc (1/T) ((2*gaussPrice η-1)/T))
          (fourier (embed (flow t x.val))) ∧
          (∫ r in (Icc (t-T/4) (t+T/4))ᶜ, ‖embed (flow t x.val) r‖^2) ≤
            η / (1 + rateFactor) := by
  let ε := η / (1+rateFactor)
  have hf := rateFactor_pos
  have hd : 0 < 1 + rateFactor := by positivity
  have hε : 0 < ε := div_pos hη hd
  have hε' : ε ≤ 1 := (div_le_one hd).mpr (by linarith only [h1,hf])
  obtain ⟨v,ξ,hv,_,hm,hc,hh⟩ :=
    gauss_confidence zero_lt_one hε hε' (by norm_num : (0:ℝ) < 1/4)
  have heq : 4/ε = 4*(1+rateFactor)/η := by unfold ε; rw [div_div_eq_mul_div]
  have he : 1+Real.log (4/ε)/(1/4) = gaussPrice η := by
    unfold gaussPrice
    rw [heq]
    ring
  have he' : 1+2*Real.log (4/ε)/(1/4) = 2*gaussPrice η-1 := by
    rw [← he]
    ring
  rw [he] at hm
  rw [he'] at hc hh
  obtain ⟨hb,hs,ha,_⟩ := hh 0
  simp only [group.zero,ContinuousLinearMap.one_apply,Shift.U_zero,zero_sub,zero_add] at hb hs ha
  refine ⟨v,hv,?_⟩
  intro T hT x
  have hx : ‖x.val‖ = 1 := ((resize hT).norm_map v.val).trans hv
  have hp : Shift.Supported (Icc (1/T) ((2*gaussPrice η-1)/T)) (fourier (embed x.val)) :=
    resize_band hT hb
  have hs' : Shift.Supported (Icc (-(T/4)) (T/4)) (dilate hT ξ) := by
    have hh' := dilate_support hT hs
    rwa [neg_mul,show (1:ℝ)/4*T = T/4 by ring] at hh'
  have ha' : ‖embed x.val - dilate hT ξ‖ ≤ Real.sqrt ε := by
    change ‖dilate hT (embed v.val) - dilate hT ξ‖ ≤ _
    rwa [← map_sub,LinearIsometryEquiv.norm_map]
  refine ⟨hx,?_,(rescaled_mean hT v).trans (by rw [hm]),
    (rescaled_norm hT v).le.trans (div_le_div_of_nonneg_right hc hT.le),?_⟩
  · apply tracks_of_leakage hx
    exact (mul_le_mul_of_nonneg_left ((leakage measurableSet_Icc hs' ha').trans_eq
      (Real.sq_sqrt hε.le)) hd.le).trans_eq (mul_div_cancel₀ _ hd.ne')
  intro t
  refine ⟨?_,?_⟩
  · filter_upwards [hp,fourier_flow t x.val] with r hr hw h
    rw [hw,hr h,mul_zero]
  have ht := Shift.U_supported hs' t
  rw [neg_add_eq_sub,add_comm (T/4) t] at ht
  have ht' : ‖embed (flow t x.val) - Shift.U t (dilate hT ξ)‖ ≤ Real.sqrt ε := by
    rwa [intertwine,← map_sub,LinearIsometryEquiv.norm_map]
  exact (leakage measurableSet_Icc ht ht').trans_eq (Real.sq_sqrt hε.le)

#print axioms gauss_budget
end ADM.Slice.Hardy

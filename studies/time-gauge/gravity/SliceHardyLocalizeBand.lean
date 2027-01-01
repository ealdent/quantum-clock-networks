import SliceHardyLocalizeWindow

/-! # A finite positive band approximating a packet in a prescribed time window -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {α δ : ℝ}

/-- A sufficient explicit dimensionless upper frequency. -/
def localBand (α : ℝ) : ℝ := 5 + 8/α

theorem localBand_pos (hα : 0 < α) : 0 < localBand α := by
  unfold localBand
  positivity

theorem localize_template (hα : 0 < α) :
    ∃ (x : ↥(GroupLaw.domain flow)) (ξ : H),
      ‖x.val‖ = 1 ∧ ‖ξ‖ = 1 ∧ Shift.Supported (Icc (-1) 1) ξ ∧
      ‖embed x.val - ξ‖ < α ∧
      Shift.Supported (Icc 1 (localBand α)) (fourier (embed x.val)) := by
  obtain ⟨y,z,hy,hz,hz',hb,he⟩ := Tent.approximate hα
  let a := 3 + 4/α
  let u := W 0 a y
  have hs : Shift.Supported (Icc 1 (localBand α)) (fourier u) := by
    unfold u
    rw [fourier_W,neg_zero]
    filter_upwards [W_ae a 0 (fourier y),
      (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hb] with r hw hr h
    have hn : r - a ∉ Icc (-(2+4/α)) (2+4/α) := by
      intro hi
      apply h
      unfold a at hi
      unfold localBand
      exact ⟨by linarith only [hi.1],by linarith only [hi.2,show 8/α = 2*(4/α) by ring]⟩
    rw [hw,action,hr hn,mul_zero]
  have hu : u ∈ positive := by
    rw [mem_iff]
    filter_upwards [hs] with r hr hn
    exact hr (fun h => (hn.trans zero_lt_one).not_ge h.1)
  let ψ : Space := ⟨u,hu⟩
  refine ⟨⟨ψ,band_domain (x := ψ) hs⟩,W 0 a z,((W 0 a).norm_map y).trans hy,
    ((W 0 a).norm_map z).trans hz,?_,?_,hs⟩
  · filter_upwards [W_ae 0 a z,hz'] with r hr hh hn
    rw [hr,action,sub_zero,hh hn,mul_zero]
  change ‖W 0 a y - W 0 a z‖ < α
  rwa [← map_sub,LinearIsometryEquiv.norm_map]

/-- One fixed comparison orbit works simultaneously at every time. -/
theorem localize_band (hα : 0 < α) (hδ : 0 < δ) :
    ∃ (x : ↥(GroupLaw.domain flow)) (ξ : H), ‖x.val‖ = 1 ∧ ‖ξ‖ = 1 ∧
      (⟪x.val,energy flow x⟫_ℂ).re ∈ Ioo (1/δ) (localBand α/δ) ∧
      ‖energy flow x‖ ≤ localBand α/δ ∧
      ∀ t : ℝ, Shift.Supported (Icc (1/δ) (localBand α/δ)) (fourier (embed (flow t x.val))) ∧
        Shift.Supported (Icc (t-δ) (t+δ)) (Shift.U t ξ) ∧
        ‖embed (flow t x.val) - Shift.U t ξ‖ < α := by
  obtain ⟨v,z,hv,hz,hs,he,hb⟩ := localize_template hα
  let x := rescaled hδ v
  have hx : ‖x.val‖ = 1 := ((resize hδ).norm_map v.val).trans hv
  have hp : Shift.Supported (Icc (1/δ) (localBand α/δ)) (fourier (embed x.val)) :=
    resize_band hδ hb
  refine ⟨x,dilate hδ z,hx,((dilate hδ).norm_map z).trans hz,strict_band x hx hp,?_,?_⟩
  · exact (band_norm x (one_div_pos.mpr hδ).le hp).trans_eq (by rw [hx,mul_one])
  intro t
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hp,fourier_flow t x.val] with r hr hw h
    rw [hw,hr h,mul_zero]
  · have ht := Shift.U_supported (dilate_support hδ hs) t
    rwa [neg_one_mul,one_mul,neg_add_eq_sub,add_comm δ t] at ht
  rw [intertwine,← map_sub,LinearIsometryEquiv.norm_map]
  change ‖dilate hδ (embed v.val) - dilate hδ z‖ < α
  rwa [← map_sub,LinearIsometryEquiv.norm_map]

#print axioms localBand_pos
#print axioms localize_template
#print axioms localize_band

end ADM.Slice.Hardy

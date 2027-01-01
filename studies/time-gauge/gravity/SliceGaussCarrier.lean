import SliceGaussNormalize

/-! # A positive-frequency carrier with exactly calibrated mean energy -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

namespace Gaussian

variable {R b : ℝ}

private theorem odd_moment (R : ℝ) : (∫ r : ℝ, r * ‖window R r‖^2) = 0 := by
  let f := fun r : ℝ => r * ‖window R r‖^2
  have h : (∫ r, f r) = -(∫ r, f r) := by
    calc
      _ = ∫ r, f (-r) := (integral_neg_eq_self f volume).symm
      _ = ∫ r, -f r := by
        apply integral_congr_ae
        filter_upwards [even R] with r hr
        unfold f
        rw [hr,neg_mul]
      _ = _ := integral_neg f
  change (∫ r, f r) = 0
  linarith only [h]

theorem carrier_mean (x : ↥(GroupLaw.domain flow)) (hn : ‖x.val‖ = 1)
    (hf : fourier (embed x.val) = W b 0 (window R)) :
    (⟪x.val,energy flow x⟫_ℂ).re = b := by
  have hm : (∫ r : ℝ, b * ‖fourier (embed x.val) r‖^2) = b := by
    rw [integral_const_mul,(fourier_mass x.val).2,hn,one_pow,mul_one]
  apply sub_eq_zero.mp
  rw [(mean_energy x).2,← hm,← integral_sub (mean_energy x).1
    ((fourier_mass x.val).1.const_mul b)]
  calc
    _ = ∫ r : ℝ, (r-b) * ‖window R (r-b)‖^2 := by
      rw [hf]
      apply integral_congr_ae
      filter_upwards [W_ae b 0 (window R)] with r hr
      rw [hr,action,zero_mul,phase_zero,one_mul,sub_mul]
    _ = 0 := (integral_sub_right_eq_self (fun r => r * ‖window R r‖^2) b).trans (odd_moment R)

/-- Boost the inverse Fourier transform of the truncated Gaussian and a compact
time comparison by the same carrier. -/
theorem carrier (hR : 0 < R) (hb : R < b) :
    ∃ (v : ↥(GroupLaw.domain flow)) (ξ : H), ‖v.val‖ = 1 ∧ ‖ξ‖ = 1 ∧
      Shift.Supported (Icc (-R) R) ξ ∧
      Shift.Supported (Icc (b-R) (b+R)) (fourier (embed v.val)) ∧
      (⟪v.val,energy flow v⟫_ℂ).re = b ∧
      ‖embed v.val - ξ‖ ≤ 2 * Real.exp (-(R^2)/2) := by
  let y := fourier.symm (window R)
  let u := W 0 b y
  have hu : ‖u‖ = 1 := by
    unfold u y
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,unit hR]
  have hf : fourier u = W b 0 (window R) := by
    unfold u y
    rw [fourier_W,neg_zero,LinearIsometryEquiv.apply_symm_apply]
  have hs : Shift.Supported (Icc (b-R) (b+R)) (fourier u) := by
    rw [hf]
    filter_upwards [W_ae b 0 (window R),
      (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae (supported R)]
      with r hw hr h
    have hn : r - b ∉ Icc (-R) R := by
      intro hi
      exact h ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
    rw [hw,action,hr hn,mul_zero]
  have hp : u ∈ positive := by
    rw [mem_iff]
    filter_upwards [hs] with r hr hn
    exact hr (fun h => (hn.trans (sub_pos.mpr hb)).not_ge h.1)
  let ψ : Space := ⟨u,hp⟩
  let v : ↥(GroupLaw.domain flow) := ⟨ψ,band_domain (x := ψ) hs⟩
  refine ⟨v,W 0 b (window R),hu,((W 0 b).norm_map (window R)).trans (unit hR),
    ?_,hs,carrier_mean v hu hf,?_⟩
  · filter_upwards [W_ae 0 b (window R),supported R] with r hr hh hn
    rw [hr,action,sub_zero,hh hn,mul_zero]
  change ‖W 0 b y - W 0 b (window R)‖ ≤ _
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact window_error hR

end Gaussian

#print axioms Gaussian.carrier_mean
#print axioms Gaussian.carrier
end ADM.Slice.Hardy

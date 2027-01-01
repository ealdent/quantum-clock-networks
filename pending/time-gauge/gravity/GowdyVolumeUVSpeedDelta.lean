import GowdyVolumeUVSpeedLaw

/-! # The signed h log(1/|h|) term and its coefficient -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def logCoeff (A : ℝ) := Real.exp (-A)/(32*Real.pi)

theorem logCoeff_pos (A : ℝ) : 0 < logCoeff A := by
  unfold logCoeff
  positivity

theorem delta_rate (A : ℝ) :
    Tendsto (fun h : ℝ => delta A (A+h) / h) (𝓝[≠] 0) (𝓝 (logCoeff A)) := by
  have hd : HasDerivAt (delta A) (logCoeff A) A := by
    refine ((((hasDerivAt_id' A).neg.exp).const_sub (Real.exp (-A))).div_const
      (32*Real.pi)).congr_deriv ?_
    simp only [Pi.neg_apply,logCoeff]
    ring
  have he : delta A A = 0 := by simp [delta]
  simpa only [he,sub_zero,smul_eq_mul,div_eq_inv_mul] using hd.tendsto_slope_zero

theorem displacement_limit (A : ℝ) :
    Tendsto (fun h : ℝ => displacement A h / (h * scaleLog h))
      (𝓝[≠] 0) (𝓝 (logCoeff A)) := by
  have he := (delta_rate A).mul partial_scaleLog
  simp only [mul_one] at he
  refine he.congr fun h => ?_
  rw [div_mul_div_comm,displacement,drift]

theorem displacement_zero (A : ℝ) :
    Tendsto (displacement A) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hh : ∀ᶠ h : ℝ in 𝓝[≠] 0, h * scaleLog h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,scaleLog_top.eventually (eventually_gt_atTop 0)]
      with h hn hp
    exact mul_ne_zero hn hp.ne'
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have he := (displacement_limit A).mul h_scaleLog
    rw [mul_zero] at he
    exact he.congr' (hh.mono fun h hn => div_mul_cancel₀ _ hn)
  · filter_upwards [(displacement_limit A).eventually_ne (logCoeff_pos A).ne'] with h hn
    exact fun hh => hn (by rw [show displacement A h = 0 from hh,zero_div])

#print axioms logCoeff
#print axioms logCoeff_pos
#print axioms delta_rate
#print axioms displacement_limit
#print axioms displacement_zero

end ADM.Gowdy.VolumeUV

import TorusFluctReadSlope

/-! # Uniform time and elapsed-time calibration from two real entries -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

/-- Error is relative even for pairs of times coalescing with the small parameter. -/
theorem Approx.elapsed_calibration (H : Approx a T R) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s t : ℝ, |s| ≤ T → |t| ≤ T →
      |decode a (readPair R h t) - decode a (readPair R h s) - (t-s)| ≤ ε * |t-s| := by
  filter_upwards [H.decode_deriv_uniform ha ε hε] with h hh s t hs ht
  let f := fun v => decode a (readPair R h v) - v
  have h₀ (v : ℝ) (hv : v ∈ Icc (-T) T) :
      DifferentiableAt ℝ f v ∧ ‖deriv f v‖ ≤ ε := by
    obtain ⟨u,hu,hb⟩ := hh v (abs_le.mpr hv)
    have hd : HasDerivAt f (u-1) v := hu.sub (hasDerivAt_id' _)
    rw [hd.deriv,Real.norm_eq_abs]
    exact ⟨hd.differentiableAt,hb.le⟩
  have hi := (convex_Icc (-T) T).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (h₀ v hv).1) (fun v hv => (h₀ v hv).2) (abs_le.mp hs) (abs_le.mp ht)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hi
  rwa [show decode a (readPair R h t) - decode a (readPair R h s) - (t-s) =
    f t - f s by dsimp [f]; ring]

theorem Approx.decode_increasing (H : Approx a T R) (ha : a ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, StrictMonoOn (fun t => decode a (readPair R h t)) (Icc (-T) T) := by
  filter_upwards [H.elapsed_calibration ha (1/2) (by norm_num)] with h hh s hs t ht hst
  specialize hh s t (abs_le.mpr hs) (abs_le.mpr ht)
  rw [abs_of_pos (sub_pos.mpr hst)] at hh
  linarith only [hst,(abs_le.mp hh).1]

theorem Approx.anchor (H : Approx a T R) (hh : 0 < h) :
    decode a (readPair R h 0) = 0 := by
  simp [readPair,entries,decode,recover,H.initial h hh]

theorem Approx.calibrated (H : Approx a T R) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      |decode a (readPair R h t) - t| ≤ ε * |t| := by
  filter_upwards [H.elapsed_calibration ha ε hε,self_mem_nhdsWithin] with h hd hh t ht
  have h₀ : |(0:ℝ)| ≤ T := by rw [abs_zero]; exact (abs_nonneg _).trans ht
  simpa only [H.anchor hh,sub_zero] using hd 0 t h₀ ht

#print axioms Approx.anchor
#print axioms Approx.calibrated
#print axioms Approx.elapsed_calibration
#print axioms Approx.decode_increasing
#print axioms Approx.vector_separation
#print axioms Approx.decoder
#print axioms Approx.decode_uniform
#print axioms Approx.decode_deriv_uniform

end ADM.Quantum.Osgood.Fluct

import TorusClipProfilesScale

/-! # Radial homogeneity outside the transition annulus -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Filter Set
open LatticeCharge (Site idx)
open TorusModuli (Input)
open LatticeAtlas (envelope envelope_pos)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace ProfileReduction

private theorem factor_scale {q k : ℝ} (hk : 0 < k) (hq : 1/2 ≤ q)
    (h : 1/2 ≤ k^2*q) : factor (k^2*q) * k = factor q := by
  have eq : 4 * (k^2*q) = k^2 * (4*q) := by ring
  rw [factor,factor,outer h,outer hq,eq,Real.sqrt_mul (sq_nonneg k),
    Real.sqrt_sq hk.le,mul_inv, mul_comm k⁻¹, mul_assoc,inv_mul_cancel₀ hk.ne',mul_one]

/-- Along each outer ray choose a fixed contraction into the unit ellipsoid.
In a neighborhood of the point both factors remain on the outer formula. -/
theorem radial {Q : E → ℝ} (hc : Continuous Q)
    (hs : ∀ (k : ℝ) (y : E), Q (k • y) = k^2 * Q y)
    (R : ℝ) (hr : 0 ≤ R) (hb : ∀ y : E, Q y ≤ 1 → ‖y‖ ≤ R) :
    ProfileReduction (fun y : E => factor (Q y) • y) := by
  refine ⟨R,hr,fun x => ?_⟩
  by_cases hx : Q x ≤ 1
  · refine ⟨ContinuousLinearMap.id ℝ E,0,ContinuousLinearMap.norm_id_le,?_,?_⟩
    · simpa only [ContinuousLinearMap.id_apply,add_zero] using hb x hx
    · exact Eventually.of_forall fun y => by simp
  have hu := lt_of_not_ge hx
  let k := (Real.sqrt (Q x))⁻¹
  have hpos : 0 < Q x := zero_lt_one.trans hu
  have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hkle : k ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hu.le)
  have h1 : Q (k • x) = 1 := by
    unfold k
    rw [hs,inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  let L := k • ContinuousLinearMap.id ℝ E
  refine ⟨L,0,?_,?_,?_⟩
  · change ‖k • ContinuousLinearMap.id ℝ E‖ ≤ (1 : ℝ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact (mul_le_of_le_one_right hk.le ContinuousLinearMap.norm_id_le).trans hkle
  · rw [add_zero]
    exact hb _ h1.le
  · have q₁ : ∀ᶠ y in 𝓝 x, 1/2 < Q y :=
      hc.continuousAt.eventually (lt_mem_nhds (by linarith : 1/2 < Q x))
    have q₂ : ∀ᶠ y in 𝓝 x, 1/2 < Q (k • y) :=
      (hc.comp (continuous_const.smul continuous_id)).continuousAt.eventually
        (lt_mem_nhds (by rw [h1]; norm_num : 1/2 < Q (k • x)))
    filter_upwards [q₁,q₂] with y hq hky
    change factor (Q (k • y + 0)) • (k • y + 0) = factor (Q y) • y + 0
    rw [hs] at hky
    rw [add_zero,add_zero,hs,smul_smul,factor_scale hk hq.le hky.le]

#print axioms radial

end ProfileReduction

end ADM.Quantum.TorusAtlas.Clip

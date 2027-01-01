import GowdyVolumeUVReverse

/-! # Positive initial threshold mass in any neighborhood

A momentum modulation preserves support and can move some mass
below any chosen threshold. Perturbing in that direction and
renormalizing yields a nearby packet with positive mass.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set MeasureTheory
open ArealFourier (fourier tensor tensor_norm)
open VolumeUVCdf (cdf cdf_top cdf_shift cdf_joint)
open VolumeFlow (left)
open scoped Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {U : ℝ → ℝ → Product.Op State} {l u A B c v : ℝ}
variable {g : Weyl.H}

private def readout (c : ℝ) : Weyl.H →L[ℂ] State :=
  (left c).comp (fourier.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.id ℂ ℂ).smulRight Ω).compLpL 2 volume))

private theorem readout_pos (c : ℝ) (g : Weyl.H) :
    0 < cdf (tensor g Ω) c ↔ readout c g ≠ 0 := by
  change 0 < ‖readout c g‖^2 ↔ _
  exact ⟨fun h he => by simp [he] at h, fun h => pow_pos (norm_pos_iff.mpr h) 2⟩

private theorem visible (hlu : l < u) (c : ℝ) :
    ∃ p : Weyl.H, (∀ᵐ k : ℝ, k ∉ Icc l u → p k = 0) ∧ readout c p ≠ 0 := by
  obtain ⟨f,hf,hs⟩ := packet_exists hlu
  have ht := cdf_top (tensor f Ω)
  rw [tensor_norm, hf, vacuum_unit, one_mul, one_pow] at ht
  obtain ⟨a,ha⟩ := (ht.eventually_const_lt zero_lt_one).exists
  refine ⟨Weyl.W 0 (c-a) f, ?_, (readout_pos _ _).mp ?_⟩
  · filter_upwards [Weyl.W_ae 0 (c-a) f,hs] with k h h' he
    rw [h,Weyl.action,sub_zero,h' he,mul_zero]
  rw [← ArealFourier.W_tensor, cdf_shift, sub_sub_cancel]
  exact ha

/-- Positivity can be imposed inside any open condition at a unit packet. -/
theorem positive_near (hlu : l < u) (c : ℝ) (hg : ‖g‖ = 1)
    (hs : ∀ᵐ k : ℝ, k ∉ Icc l u → g k = 0) {O : Set Weyl.H} (ho : O ∈ 𝓝 g) :
    ∃ f : Weyl.H, ‖f‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ Icc l u → f k = 0) ∧
      0 < cdf (tensor f Ω) c ∧ f ∈ O := by
  by_cases h : readout c g = 0
  · obtain ⟨p,hp,hv⟩ := visible hlu c
    let F (z : ℂ) := g + z • p
    have ht : Tendsto F (𝓝[≠] (0:ℂ)) (𝓝 g) := by
      have hc : Continuous F := continuous_const.add (continuous_id.smul continuous_const)
      simpa only [F, zero_smul, add_zero] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := {(0:ℂ)}ᶜ) (hc.tendsto 0)
    have hn := ht.norm
    rw [hg] at hn
    let r (z : ℂ) := (‖F z‖:ℂ)⁻¹
    have hr : Tendsto r (𝓝[≠] (0:ℂ)) (𝓝 1) := by
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hn
      simpa only [r, Function.comp_def, Complex.ofReal_one, inv_one] using
        hc.inv₀ (by simp)
    have he : Tendsto (fun z => r z • F z) (𝓝[≠] (0:ℂ)) (𝓝 g) := by
      simpa only [one_smul] using hr.smul ht
    obtain ⟨z,hz,hp',ho'⟩ := (eventually_mem_nhdsWithin.and
      ((hn.eventually_const_lt zero_lt_one).and (he.eventually (eventually_mem_set.mpr ho)))).exists
    have hz' : z ≠ 0 := mem_compl_singleton_iff.mp hz
    refine ⟨r z • F z, ?_, ?_, (readout_pos _ _).mpr ?_, ho'⟩
    · unfold r
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg hp'.le, inv_mul_cancel₀ hp'.ne']
    · filter_upwards [hs,hp,Lp.coeFn_add g (z • p),Lp.coeFn_smul z p,
        Lp.coeFn_smul (r z) (F z)] with k hk hj ha hb hd hmem
      rw [hd, Pi.smul_apply]
      unfold F
      rw [ha, Pi.add_apply, hb, Pi.smul_apply, hk hmem, hj hmem, smul_zero, add_zero, smul_zero]
    · have hr' : r z ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hp'.ne')
      rw [map_smul, show F z = g + z • p from rfl, map_add, map_smul, h, zero_add]
      exact smul_ne_zero hr' (smul_ne_zero hz' hv)
  exact ⟨g,hg,hs,(readout_pos _ _).mpr h, mem_of_mem_nhds ho⟩

#print axioms positive_near

end ADM.Gowdy.VolumeUV

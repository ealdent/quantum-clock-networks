import SliceWeylExchangeBridge

/-! # Recover the central parameter from bounded pulses

There is no domain restriction on the measured state. -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse.Exchange
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000


theorem phase_slope (d : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (Complex.exp (-(t:ℂ) * d) - 1))
      (𝓝[≠] 0) (𝓝 (-d)) := by
  have ho : HasDerivAt (fun t : ℝ => (t : ℂ)) (1:ℂ) (0:ℝ) := Complex.ofRealCLM.hasDerivAt
  have he := hasDerivAt_iff_tendsto_slope.mp (ho.neg.mul_const d).cexp
  have ht : Tendsto (slope (fun t : ℝ => Complex.exp (-(t:ℂ) * d)) 0)
      (𝓝[≠] 0) (𝓝 (-d)) := by simpa using he
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  simp [slope_def_module]

variable {ι : Type*} {l : Filter ι} {r t : ι → ℝ}
  {L R : ℝ → Space →L[ℂ] Space} {d : ℂ}

private theorem scales (hr : Tendsto r l (𝓝[≠] 0)) (ht : Tendsto t l (𝓝[≠] 0)) :
    Tendsto (fun i => r i * t i) l (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [mul_zero] using
      (hr.mono_right nhdsWithin_le_nhds).mul (ht.mono_right nhdsWithin_le_nhds)
  · filter_upwards [hr.eventually self_mem_nhdsWithin,ht.eventually self_mem_nhdsWithin]
      with i hi hj using mul_ne_zero hi hj

theorem norm_slope
    (he : ∀ r t : ℝ, L r * R t = Complex.exp (-(r:ℂ) * (t:ℂ) * d) • (R t * L r))
    (hl : ∀ r x, ‖L r x‖ = ‖x‖) (hu : ∀ t x, ‖R t x‖ = ‖x‖)
    (hr : Tendsto r l (𝓝[≠] 0)) (ht : Tendsto t l (𝓝[≠] 0)) :
    Tendsto (fun i => ‖L (r i) * R (t i) - R (t i) * L (r i)‖ / |r i * t i|)
      l (𝓝 ‖d‖) := by
  have h := ((phase_slope d).comp (scales hr ht)).norm
  rw [norm_neg] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [norm_smul,norm_inv,Real.norm_eq_abs,Complex.ofReal_mul,← neg_mul,
    op_norm (he _ _) (hl _) (hu _),div_eq_mul_inv,mul_comm]

theorem strong_slope
    (he : ∀ r t : ℝ, L r * R t = Complex.exp (-(r:ℂ) * (t:ℂ) * d) • (R t * L r))
    (hu : ∀ t v, ‖R t v‖ = ‖v‖)
    (hr : Tendsto r l (𝓝[≠] 0)) (ht : Tendsto t l (𝓝[≠] 0))
    (x : Space) (hlx : Tendsto (fun i => L (r i) x) l (𝓝 x))
    (hux : Tendsto (fun i => R (t i) x) l (𝓝 x)) :
    Tendsto (fun i => (r i * t i)⁻¹ • ((L (r i) * R (t i) - R (t i) * L (r i)) x))
      l (𝓝 ((-d) • x)) := by
  have hsmall : Tendsto (fun i => R (t i) (L (r i) x - x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hu] using tendsto_iff_norm_sub_tendsto_zero.mp hlx
  have hc : Tendsto (fun i => R (t i) (L (r i) x)) l (𝓝 x) := by
    simpa only [map_sub,sub_add_cancel,zero_add] using hsmall.add hux
  refine (((phase_slope d).comp (scales hr ht)).smul hc).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_mul,← neg_mul,he,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,smul_assoc,sub_smul,one_smul]

#print axioms norm_slope
#print axioms strong_slope
end ADM.Slice.Tidal.Fock.Pulse.Exchange

import GowdyVolumeVelocity

/-! # Positive displacement without any area moment -/
noncomputable section
namespace ADM.Gowdy.VolumeVelocity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)
open VolumeLocal VolumeLocalClosed VolumeMult VolumeBlock
open scoped BoundedContinuousFunction
variable {X Y U V : Data G} {f g : ℝ →ᵇ ℂ}

variable {x : Kin E} {a b : ℝ}

theorem increment_inner (x : Kin E) (a b : ℝ) :
    (⟪x,increment G a b x⟫_ℂ).re = ∫ t in a..b, flux G x t := by
  let L := Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)
  change L (∫ t in a..b, observe G (speed G) t x) = _
  rw [← L.intervalIntegral_comp_comm ((observe_cont G (speed G) x).intervalIntegrable a b)]
  apply intervalIntegral.integral_congr
  intro t _
  change (⟪x,observe G (speed G) t x⟫_ℂ).re = _
  rw [← (frame G t).inner_map_map x,observe,LinearIsometryEquiv.apply_symm_apply]
  exact speed_inner G _

theorem increment_pos (huv : a < b) (hx : x ≠ 0) :
    0 < (⟪x,increment G a b x⟫_ℂ).re := by
  rw [increment_inner]
  obtain ⟨t,ht,hp⟩ := VolumeSaturation.top_ne_zero G huv hx
  refine intervalIntegral.integral_pos huv (flux_cont G x).continuousOn
    (fun r _ => (flux_bounds G x r).1) ⟨t,ht,?_⟩
  unfold flux
  have hn := norm_pos_iff.mpr hp
  positivity

theorem increment_lt (hab : a < b)
    (hp : ∃ t ∈ Icc a b, top G (frame G t x) ≠ frame G t x) :
    (⟪x,increment G a b x⟫_ℂ).re < 4/3*(b-a) * ‖x‖^2 := by
  obtain ⟨t,ht,hp⟩ := hp
  have hn := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hp)))
  rw [top_deficit,LinearIsometryEquiv.norm_map] at hn
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (flux_cont G x).continuousOn continuousOn_const (fun r _ => (flux_bounds G x r).2)
      ⟨t,ht,by unfold flux; linarith⟩
  rw [increment_inner]
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  exact hi.trans_eq (by ring)


theorem phase_difference (r : ℝ) (g : ℝ → ℂ) (hg : Continuous g) :
    HasDerivAt (fun p => Weyl.phase (p*r) * g p - g p)
      ((r:ℂ)*Complex.I*g 0) 0 := by
  have h : HasDerivAt (fun p => Weyl.phase (p*r)) ((r:ℂ)*Complex.I) 0 := by
    have h₀ : HasDerivAt (fun p => p*r) r 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).mul_const r
    simpa only [zero_mul,Weyl.phase_zero,one_mul] using VolumeSubtract.phase_deriv h₀
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  refine (h.mul ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)).congr fun p => ?_
  simp only [slope_def_module,zero_mul,Weyl.phase_zero,one_mul,sub_self,sub_zero,
    ← Complex.coe_smul p⁻¹,smul_eq_mul]
  ring

#print axioms increment_inner
#print axioms increment_pos
#print axioms increment_lt
#print axioms phase_difference

end ADM.Gowdy.VolumeVelocity

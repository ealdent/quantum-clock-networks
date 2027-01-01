import GowdyVolumeVelocityFlow

/-! # A graph-domain primitive for an arbitrary solution

Taking a finite interval integral puts the vector in the full domain of
the log-volume generator even if the original solution lacks a derivative. -/
noncomputable section
namespace ADM.Gowdy.VolumeSaturation
open Filter Set MeasureTheory History
open VolumeProp VolumeFlow VolumeTrace VolumeCurrent VolumeChart VolumeUnitary
open VolumeMult VolumeLocal
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)

theorem frame_cont (x : Kin E) : Continuous (fun t => frame G t x) := by
  have h := (VolumeVelocity.frame_joint G).comp
    ((continuous_id (X := ℝ)).prodMk (continuous_const (y := x)))
  simpa only [Function.comp_def,id_eq] using h

theorem integral_deriv (x : Kin E) (a b : ℝ) :
    HasDerivAt (fun s => ∫ t in a..s, frame G t x) (frame G b x) b :=
  intervalIntegral.integral_hasDerivAt_right ((frame_cont G x).intervalIntegrable a b)
    (frame_cont G x).stronglyMeasurable.stronglyMeasurableAtFilter
    (frame_cont G x).continuousAt

theorem move_integral (x : Kin E) (a b s : ℝ) :
    move G 0 s (∫ t in a..b, frame G t x) = ∫ t in a+s..b+s, frame G t x := by
  let L := (move G 0 s).toContinuousLinearEquiv.toContinuousLinearMap
  change L (∫ t in a..b, frame G t x) = _
  rw [← L.intervalIntegral_comp_comm ((frame_cont G x).intervalIntegrable a b),
    ← intervalIntegral.integral_comp_add_right (fun t => frame G t x) s]
  apply intervalIntegral.integral_congr
  intro t _
  have h := move_stationary G 0 s t (frame G t x)
  rw [zero_add,move_frame,add_comm s t] at h
  exact h.symm

private theorem shifted_deriv (x : Kin E) (a : ℝ) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..a+s, frame G t x) (frame G a x) 0 := by
  have h := (integral_deriv G x 0 (a+0)).scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add a)
  simpa only [one_smul,add_zero,Function.comp_def] using h

theorem integral_local (x : Kin E) (a b : ℝ) :
    Local G (∫ t in a..b, frame G t x) (Complex.I • (frame G b x - frame G a x)) := by
  apply (VolumeLocal.move_iff G 0).mpr
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  have h := (shifted_deriv G x b).sub (shifted_deriv G x a)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Pi.sub_apply]
  rw [move_integral,intervalIntegral.integral_interval_sub_left
    ((frame_cont G x).intervalIntegrable 0 (b+s)) ((frame_cont G x).intervalIntegrable 0 (a+s))]

/-- The transported generator has no nonzero vector of eigenvalue zero. -/
theorem local_zero {X : Data G} (h : Local G X 0) : X = 0 := by
  obtain ⟨x,rfl⟩ := (frame G 0).surjective X
  have ht : TimesK x 0 := (VolumeLocal.frame_iff G 0 x 0).mp (by rwa [map_zero])
  have hn : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hx : x = 0 := by
    apply Lp.ext
    filter_upwards [ht,hn,Lp.coeFn_zero E 2 (volume : Measure ℝ)] with k hk hne hz
    rw [hz,Pi.zero_apply] at hk ⊢
    exact (smul_eq_zero.mp hk).resolve_left (Complex.ofReal_ne_zero.mpr hne)
  rw [hx,map_zero]

#print axioms frame_cont
#print axioms integral_deriv
#print axioms move_integral
#print axioms integral_local
#print axioms local_zero

end ADM.Gowdy.VolumeSaturation

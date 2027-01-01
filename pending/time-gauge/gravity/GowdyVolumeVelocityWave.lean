import GowdyVolumeVelocityCurrent
import GowdyVolumeSubtractPhase

/-! # Recover the unbounded log area operator using bounded probes -/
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

open ArealFree (W W_ae W_joint)

def wave (p : ℝ) : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun t => Weyl.phase (p*t)) (Weyl.phase_cont.comp (continuous_const.mul continuous_id))
  1 (fun _ => (Weyl.phase_norm _).le)

theorem wave_deriv (p t : ℝ) :
    HasDerivAt (wave p) ((((p:ℂ) * Complex.I) • wave p : ℝ →ᵇ ℂ) t) t := by
  have hd : HasDerivAt (fun s => p*s) p t := by
    simpa using (hasDerivAt_id' t).const_mul p
  change HasDerivAt (fun s => Weyl.phase (p*s)) (((p:ℂ)*Complex.I)*Weyl.phase (p*t)) t
  rw [mul_comm]
  exact VolumeSubtract.phase_deriv hd

theorem wave_zero : wave 0 = 1 := by
  ext t
  change Weyl.phase (0*t) = 1
  rw [zero_mul,Weyl.phase_zero]

theorem modulation (p : ℝ) (X : Data G) :
    (weight G (wave p) X).val = W 0 p X.val := by
  apply Lp.ext
  refine (weight_ae G (wave p) X).trans ?_
  simpa only [zero_div,sub_zero] using (W_ae 0 p X.val).symm

theorem wave_joint :
    Continuous (fun z : ℝ × Data G => weight G (wave z.1) z.2) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  have h : Continuous (fun z : ℝ × Data G => ((0:ℝ),z.1,z.2.val)) :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine (W_joint.comp h).congr fun z => ?_
  exact (modulation G z.1 z.2).symm

/-- Multiplication by log area in the physical data at the stated volume. -/
def Area (c : ℝ) (x y : Kin E) : Prop :=
  TimesK (chart G c x) (chart G c y)

theorem wave_observe (p c : ℝ) (x : Kin E) :
    chart G c (observe G (weight G (wave p)) c x) = W 0 p (chart G c x) := by
  rw [← frame_val,observe,LinearIsometryEquiv.apply_symm_apply]
  exact modulation G p _

theorem area_iff (c : ℝ) (x y : Kin E) :
    Area G c x y ↔ HasDerivAt (fun p => observe G (weight G (wave p)) c x) (Complex.I • y) 0 := by
  rw [Area,VolumeOperator.boost_iff,hasDerivAt_iff_tendsto_slope,hasDerivAt_iff_tendsto_slope,
    (chart G c).isEmbedding.isInducing.tendsto_nhds_iff (y := Complex.I • y)]
  simp only [Function.comp_def,slope_def_module, ← Complex.coe_smul,
    map_smul,map_sub,wave_observe]
  conv_lhs =>
    arg 1
    ext p
    rw [slope_def_module,← Complex.coe_smul]

#print axioms wave_deriv
#print axioms wave_zero
#print axioms modulation
#print axioms wave_joint
#print axioms wave_observe
#print axioms area_iff

end ADM.Gowdy.VolumeVelocity

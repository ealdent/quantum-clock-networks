import GowdyVolumeVelocityMean
import GowdyVolumeSaturation

/-! # A strict clock law for every nonzero state of finite second log area moment -/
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

def flux (x : Kin E) (t : ℝ) : ℝ :=
  4/3 * ‖top G (frame G t x)‖^2

theorem flux_cont (x : Kin E) : Continuous (flux G x) := by
  have hp : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
  have hc := (top G).continuous.comp ((frame_joint G).comp hp)
  exact continuous_const.mul (hc.norm.pow 2)

theorem flux_bounds (x : Kin E) (t : ℝ) :
    0 ≤ flux G x t ∧ flux G x t ≤ 4/3 * ‖x‖^2 := by
  unfold flux
  have h := top_le G (frame G t x)
  rw [LinearIsometryEquiv.norm_map] at h
  exact ⟨by positivity,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (by norm_num)⟩

variable {x y : Kin E} {a b : ℝ}

theorem mean_derivative (h : Area G a x y) (t : ℝ) :
    HasDerivAt (mean G x) (flux G x t) t := by
  have hc := observe_cont G (speed G) x
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := (hasDerivAt_const t x).inner ℂ (hi.const_add y)
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hf (r : ℝ) :
      (⟪x, y + increment G a r x⟫_ℂ).re = mean G x r :=
    (mean_eq G ((area_transport G a r x y).mp h)).2.symm
  have hg : (⟪x,observe G (speed G) t x⟫_ℂ).re = flux G x t := by
    rw [← (frame G t).inner_map_map x, observe,LinearIsometryEquiv.apply_symm_apply]
    exact speed_inner G _
  change HasDerivAt (fun r => (⟪x,y + increment G a r x⟫_ℂ).re)
    (⟪x,observe G (speed G) t x⟫_ℂ + ⟪(0 : Kin E),y + increment G a t x⟫_ℂ).re t at he
  simp only [hf,inner_zero_left,add_zero,hg] at he
  exact he

theorem mean_change (h : Area G a x y) (u v : ℝ) :
    mean G x v - mean G x u = ∫ t in u..v, flux G x t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => mean_derivative G h t)
    ((flux_cont G x).intervalIntegrable _ _)).symm

theorem mean_strict (h : Area G a x y) (hx : x ≠ 0) : StrictMono (mean G x) := by
  intro u v huv
  obtain ⟨t,ht,hp⟩ := VolumeSaturation.top_ne_zero G huv hx
  rw [← sub_pos,mean_change G h]
  refine intervalIntegral.integral_pos huv (flux_cont G x).continuousOn
    (fun r _ => (flux_bounds G x r).1) ⟨t,ht,?_⟩
  unfold flux
  have hn := norm_pos_iff.mpr hp
  positivity

theorem mean_strict_upper (hinj : ∀ᵐ t : ℝ, Function.Injective (G.B t))
    (h : Area G a x y) (hx : x ≠ 0) (hab : a < b) :
    mean G x b - mean G x a < 4/3 * ‖x‖^2 * (b-a) := by
  obtain ⟨t,ht,hp⟩ := VolumeSaturation.top_ne_self G hinj hab hx
  have hn := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hp)))
  rw [top_deficit,LinearIsometryEquiv.norm_map] at hn
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (flux_cont G x).continuousOn continuousOn_const (fun r _ => (flux_bounds G x r).2)
      ⟨t,ht,by unfold flux; linarith⟩
  rw [mean_change G h]
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a)] using hi

#print axioms flux_cont
#print axioms flux_bounds
#print axioms mean_derivative
#print axioms mean_change
#print axioms mean_strict
#print axioms mean_strict_upper

end ADM.Gowdy.VolumeVelocity

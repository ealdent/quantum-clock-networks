import TorusSharpForceBase
import TorusOrbitBoundDirection
import TorusOsgoodUnits

/-! # Differentiating the actual clipped nonlinear clock in a raw shear label -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set MeasureTheory
open scoped Topology ContDiff
open TorusAtlas (Atlas Coord weaken weaken_apply shearUnit)
open TorusAtlas.Clip (Window Labels Slots data data_mem data_cont rawQ rawP rawQ_cont rawP_cont
  time time_cont time_mem compactSet compact mem_compactSet single)
open AntiWick.Infinite.Packet.Chart (rawQ_scale rawP_scale)
open Osgood (Detector TimeContinuous axis clockK rawDirection raw_axis rawState
  clipSingle single_clip_smooth shearX shearP)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000

variable {a c s : ℝ} {u : Atlas s c}

namespace Clock

/-- Take the derivative on the weakened, compact chart and return it to strong directions. -/
def linear (u : Atlas s c) (y : TorusAtlas.State) : TorusAtlas.State →L[ℝ] ℝ :=
  (-4/c) • ((fderiv ℝ u.hw y).comp weaken)

theorem linear_cont (w : Window u a) : ContinuousOn (linear u) (compactSet s a) := by
  have hc : ContinuousOn (fderiv ℝ u.hw) (compactSet s a) :=
    fun _ hy => ((w.analytic _ hy).contDiffAt (n:=ω) |>.fderiv_right (m:=1)
      (by simp)).continuousAt.continuousWithinAt
  exact continuousOn_const.smul
    (((ContinuousLinearMap.compL ℝ TorusAtlas.State TorusAtlas.State ℝ).flip weaken).continuous.comp_continuousOn hc)

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

/-- Put the frame unit and the requested detector dilation into the labels before clipping. -/
def point (t : ℝ) (z : Labels) : TorusAtlas.State :=
  data β ρ w.pos 1 (time s a (s+t)) z

theorem point_mem (t : ℝ) (z : Labels) : weaken (point β ρ w t z) ∈ compactSet s a :=
  mem_compactSet (data_mem β ρ w.pos (time_mem w.pos s (s+t)) 1 z)

theorem point_cont (t : ℝ) : Continuous (fun z => weaken (point β ρ w t z)) := by
  have hcv : Continuous (fun z : Labels => ((1 : ℝ),z)) := continuous_const.prodMk continuous_id
  have hh := (data_cont β ρ w.pos (time s a (s+t))).comp hcv
  simpa only [Function.comp_def,point] using hh

theorem point_dist (r t : ℝ) (z : Labels) :
    dist (weaken (point β ρ w r z)) (weaken (point β ρ w t z)) =
      dist (time s a (s+r)) (time s a (s+t)) := by
  simp only [point,data,weaken_apply,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]

theorem point_axis (t : ℝ) (z : Labels) (i : Fin 5) (v : ℂ) :
    HasDerivAt (fun r : ℝ => point β ρ w t (z + r • axis (mode i) v))
      (rawDirection β ρ a z (mode i) v) 0 := by
  simpa only [rawState,point,add_sub_cancel] using
    raw_axis β ρ w (time s a (s+t) - s) z (mode i) v

theorem direction_cont (a : ℝ) (i : Fin 5) (v : ℂ) :
    Continuous (fun z => rawDirection β ρ a z (mode i) v) := by
  have hs : Continuous (fun x : Slots => clipSingle a x i) := by
    have hc : Continuous (deriv (single a)) :=
      (single_clip_smooth a).continuous_deriv (by norm_num)
    exact (hc.comp ((continuous_apply i).comp continuous_fst)).smul continuous_const
  have hq : Continuous (rawQ β ρ 1) :=
    (rawQ_cont β ρ).comp (continuous_const.prodMk continuous_id)
  have hp : Continuous (rawP β ρ 1) :=
    (rawP_cont β ρ).comp (continuous_const.prodMk continuous_id)
  exact continuous_const.prodMk ((continuous_const.smul (hs.comp hq)).prodMk
    (continuous_const.smul (hs.comp hp)))

def response (i : Fin 5) (v : ℂ) (t : ℝ) (z : Labels) : ℝ :=
  linear u (weaken (point β ρ w t z)) (rawDirection β ρ a z (mode i) v)

theorem response_cont (i : Fin 5) (v : ℂ) (t : ℝ) : Continuous (response β ρ w i v t) :=
  ((linear_cont w).comp_continuous (point_cont β ρ w t)
    (point_mem β ρ w t)).clm_apply (direction_cont β ρ a i v)

theorem response_deriv (i : Fin 5) (v : ℂ) (t : ℝ) (z : Labels) :
    HasDerivAt (fun r : ℝ => (-4/c) * u.H (point β ρ w t (z + r • axis (mode i) v)))
      (response β ρ w i v t z) 0 := by
  have hd := (w.analytic _ (point_mem β ρ w t z)).differentiableAt.hasFDerivAt
  have hw := weaken.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (point_axis β ρ w t z i v)
  exact (hd.comp_hasDerivAt_of_eq (0 : ℝ) hw (by simp)).const_mul (-4/c)

theorem clock_value (m t : ℝ) (z : Labels) :
    ((clockK β ρ w t).dilate m).value z =
      (-4/c) * u.H (point β ρ w t ((β.unit*m) • z)) := by
  change (-4/c) * u.H (data β ρ w.pos β.unit (time s a (s+t)) (m • z)) = _
  rw [point, data,data,← smul_smul,rawQ_scale,rawP_scale]

private theorem smul_axis (b r : ℝ) (i : Fin 5) (v : ℂ) :
    b • r • axis (mode i) v = r • axis (mode i) (b • v) := by
  rw [smul_comm b r,axis,axis]
  congr 1
  funext k
  by_cases he : k = mode i
  · subst k; simp
  · simp [he]

theorem clock_deriv (m : ℝ) (i : Fin 5) (v : ℂ) (t : ℝ) (z : Labels) :
    HasDerivAt (fun r : ℝ =>
      ((clockK β ρ w t).dilate m).value (z + r • axis (mode i) v))
      (response β ρ w i ((β.unit*m) • v) t ((β.unit*m) • z)) 0 := by
  simp only [clock_value,smul_add,smul_axis]
  exact response_deriv β ρ w _ _ _ _

#print axioms response_cont
#print axioms clock_deriv

end Clock
end ADM.Quantum.Sharp.Free

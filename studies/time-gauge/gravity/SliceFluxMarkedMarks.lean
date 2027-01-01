import SliceFluxMarkedJet
import DiffJetSmall

/-! # Mark velocity and the derivative of the actual spatial Jacobian -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

abbrev mark (d : Vec R) := DiffJet.Three.lift d

/-- Periodic displacement of the marks with a prescribed first time jet. -/
structure MarkMotion (V : Vec R) (D : ℝ → Vec R) : Prop where
  start : D 0 = 0
  jet : ∀ i, JetVariation (fun s => D s i) (V i)

variable {V Y : Vec R} {D : ℝ → Vec R}

theorem mark_zero (x : Point) : mark 0 x = x := by
  funext i
  change x i + eval x 0 = x i
  rw [map_zero,add_zero]

theorem MarkMotion.tracks (q : MarkMotion V D) :
    Tracks V (fun s => mark (D s)) := by
  refine ⟨fun x => by rw [q.start,mark_zero],fun x => ?_⟩
  apply hasDerivAt_pi.mpr
  intro i
  exact ((q.jet i).base.pointwise x).const_add (x i)

theorem mark_jacobian (d Y : Vec R) (x : Point) (i : I) :
    fderiv ℝ (mark d) x (valueAt Y x) i = eval x (Y i + adv Y (d i)) := by
  have hv := ((DiffJet.Three.vector_smooth d).differentiable (by simp) x).hasFDerivAt
  have hd := (hasFDerivAt_id x).add hv
  have he : fderiv ℝ (mark d) x = ContinuousLinearMap.id ℝ Point +
      fderiv ℝ (DiffJet.Three.vector d) x := hd.fderiv
  rw [he,map_add,← adv_eval]
  rw [show (fun y => eval y (d i)) = (fun y => DiffJet.Three.vector d y i) from rfl,
    (hasFDerivAt_pi'.mp hv i).fderiv]
  rfl

theorem adv_jet (Y : Vec R) {F : ℝ → R} {f : R} (h : JetVariation F f) :
    JetVariation (fun s => adv Y (F s)) (adv Y f) := by
  have hp (i : I) := (JetVariation.const (Y i)).mul (h.d i)
  simpa only [adv,Fin.sum_univ_three,zero_mul,zero_add] using
    ((hp 0).add (hp 1)).add (hp 2)

theorem MarkMotion.jacobian (q : MarkMotion V D) (Y : Vec R) (x : Point) (i : I) :
    HasDerivAt (fun s => fderiv ℝ (mark (D s)) x (valueAt Y x) i)
      (eval x (adv Y (V i))) 0 := by
  simp_rw [mark_jacobian,map_add]
  exact ((adv_jet Y (q.jet i)).base.pointwise x).const_add _

theorem line_motion (V : Vec R) : MarkMotion V (fun s => s • V) := by
  refine ⟨_root_.zero_smul _ _,fun i => ?_⟩
  simpa only [zero_add,Pi.smul_apply] using JetVariation.line 0 (V i)

#print axioms MarkMotion.tracks
#print axioms mark_jacobian
#print axioms MarkMotion.jacobian
#print axioms line_motion
end ADM.Slice.GraphFlux.ProperNormal

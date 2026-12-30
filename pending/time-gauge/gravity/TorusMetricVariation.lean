import TorusMetricJet
import TorusMetricMotion
import TorusHamiltonDelta

/-! # Varying momentum along the continuum chart in the full generator -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c : ℝ} {d : State} {u : Atlas s c} (b : Gauge u)

open LatticeShear (generator)
open TorusModuli.Hamilton (delta_generator)
open EinsteinKinetic (MatJet)
set_option maxRecDepth 3000

/-- Changing the momentum along a chart line has the same first
variation in the full generator as pairing it with the initial ADM
metric velocity. The smearings are arbitrary smooth periodic fields. -/
theorem change_momentum (hd : Ball s u.t d) (v : State) :
    HasDerivAt (fun t : ℝ =>
      let y := d + t • v
      generator c (b.N d) (b.shift d) (u.P y) (u.sym y) (u.z y) -
      generator c (b.N d) (b.shift d) (u.P d) (u.sym d) (u.z y) -
      avg (pair (u.P y) (b.metric d))) 0 0 := by
  let y := fun t : ℝ => d + t • v
  obtain ⟨p,hp⟩ := tensor_jet (f := u.P) (u.analytic_P hd) v
  obtain ⟨q,hq⟩ := tensor_jet (f := u.q) (u.analytic_q hd) v
  obtain ⟨W,hW⟩ := tensor_jet (f := fun k => (u.W k).P) (u.analytic_W hd) v
  obtain ⟨w,hw⟩ := inverse_jet u hd v
  change MatJet (fun t => (g (u.z (y t))).q) q at hq
  change MatJet (fun t => (initial (u.z (y t)) c (u.P (y t)) (u.sym (y t))).P) W at hW
  have h := delta_generator c (fun t => u.z (y t)) (fun t => u.P (y t))
    (fun t => u.sym (y t)) (p:=p) (q:=q) (W:=W) (w:=w) (b.N d) (b.shift d) hq hw hp hW
  have hv : motion (u.z d) (b.N d) (b.shift d) (initial (u.z d) c (u.P d) (u.sym d)).P =
      b.metric d :=
    b.metric_eq d
  have h0 : y 0 = d := by simp [y]
  have ha := (pair_jet hp (MatJet.const (b.metric d))).base.average
  simp only [h0,hv] at h
  simp only [pair_zero,add_zero] at ha
  simpa only [sub_self,y] using h.sub ha

#print axioms change_momentum

end ADM.Quantum.TorusAtlas

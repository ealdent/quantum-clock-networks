import TorusHamiltonDelta
import TorusHamiltonRegular

/-! # An exact relation between the fixed and moving momentum variations -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

set_option maxRecDepth 2800
open Response (metricRate)

/-- Changing the momentum along a chart line has the same first
variation in the full generator as pairing it with the initial ADM
metric velocity. The smearings are arbitrary smooth periodic fields. -/
theorem change_momentum (hd : Inside s u.t d) (v : Input S) (N : R) (X : Vec R) :
    HasDerivAt (fun t : ℝ =>
      let y := d + t • v
      generator c N X (u.P y) (u.sym y) (u.z y) -
      generator c N X (u.P d) (u.sym d) (u.z y) -
      avg (pair (u.P y) (metricRate u d N X))) 0 0 := by
  let y := fun t : ℝ => d + t • v
  obtain ⟨p,hp⟩ := tensor_jet (f := u.P) (u.analytic_P hd) v
  obtain ⟨q,hq⟩ := tensor_jet (f := u.q) (u.analytic_q hd) v
  obtain ⟨W,hW⟩ := tensor_jet (f := fun k => (u.W k).P) (u.analytic_W hd) v
  obtain ⟨w,hw⟩ := inverse_jet u hd v
  change MatJet (fun t => (g (u.z (y t))).q) q at hq
  change MatJet (fun t => (initial (u.z (y t)) c (u.P (y t)) (u.sym (y t))).P) W at hW
  have h := delta_generator c (fun t => u.z (y t)) (fun t => u.P (y t))
    (fun t => u.sym (y t)) (p:=p) (q:=q) (W:=W) (w:=w) N X hq hw hp hW
  have hv : motion (u.z d) N X (initial (u.z d) c (u.P d) (u.sym d)).P =
      metricRate u d N X :=
    motion_eq _ _ _ (u.W d) (3*c^2/16)
  have h0 : y 0 = d := by simp [y]
  have ha := (pair_jet hp (MatJet.const (metricRate u d N X))).base.average
  simp only [h0,hv] at h
  simp only [pair_zero,add_zero] at ha
  simpa only [sub_self,y] using h.sub ha

#print axioms change_momentum

end ADM.Quantum.TorusModuli.Hamilton

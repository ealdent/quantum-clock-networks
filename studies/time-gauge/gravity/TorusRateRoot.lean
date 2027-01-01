import TorusRateRing

/-! # The reciprocal volume is analytic with a differentiated weight -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Local
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli.Hamilton.Force (density)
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

variable {a : State} {z : State → Q} {u v : State → R} {f g : State → L}

theorem adj_root (q : Q) (h : L) (w : R) (hh : ∀ y x, 0 < eval x (region.read y h)) :
    adj q (region.invRoot h hh) w =
      adj q h (w * ((-1/2:ℝ) • region.read q (region.invRoot h hh)^3)) := by
  apply adj_ext
  intro Y
  rw [adj_pair,adj_pair,Region.velocity_root _ _ _ _ hh,mul_assoc]

theorem root (h : L) (hh : ∀ y x, 0 < eval x (region.read y h))
    (hf : Regular a z (fun _ => h))
    (hr : JointAt a (fun s => region.read (z s) (region.invRoot h hh))) :
    Regular a z (fun _ => region.invRoot h hh) := by
  refine ⟨hr,?_⟩
  intro w hw j
  simp only [adj_root]
  exact hf.adjoint (hw.mul ((hr.pow 3).scale (-1/2))) j

theorem volume (hd : Regular a z (fun _ => det metric.q))
    (hw : JointAt a (fun s => (Quantum.g (z s)).w)) :
    Regular a z (fun _ => metric.w) ∧ Regular a z (fun _ => metric.v) := by
  have he : ∀ y x, 0 < eval x (region.read y (det metric.q)) := by
    intro y x
    rw [read_det]
    exact (admissible y).2.2.2 x
  have hr : JointAt a (fun s => region.read (z s) metric.w) := by
    simpa only [read_w] using hw
  have hm : Regular a z (fun _ => metric.w) := root (det metric.q) he hd hr
  exact ⟨hm,hd.mul hm⟩

#print axioms adj_root
#print axioms volume

end ADM.Quantum.TorusAtlas.Local

import TorusRatePair
import TorusRateConnection

/-! # Curvature keeps the weighted variational derivative analytic -/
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

theorem ricci_regular
    (hg : ∀ i j k, Regular a z (fun _ => metric.G i j k)) :
    TensorRegular a z (fun _ => ricci region.space metric.G) := by
  intro i j
  simp only [ricci,Pi.sub_apply,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply Regular.sub _ ((trace_regular hg j).d i)
  apply Regular.sum
  intro k
  apply Regular.sub (((hg k i j).d k).add ((trace_regular hg k).mul (hg k i j)))
  unfold act
  apply Regular.sum
  intro l
  exact (hg k i l).mul (hg l k j)

#print axioms ricci_regular

end ADM.Quantum.TorusAtlas.Local

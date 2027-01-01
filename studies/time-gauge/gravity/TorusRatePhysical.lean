import TorusRatePair
import TorusRateInverse

/-! # The volume momentum is an ordinary local function of the metric -/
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

open TorusModuli.Hamilton.Force (physical drag)

theorem volume_gradient (i j : I) :
    region.momenta metric.v (some (i,j)) = half L * metric.v * metric.b i j := by
  apply region.extForm
  intro y
  rw [map_mul,map_mul,read_v,read_b]
  change region.mom y metric.v (some (i,j)) = _
  rw [congrFun (metric_volume_mom y) (some (i,j))]
  simp only [pack,volumeCovector,one_mul,Pi.smul_apply,smul_eq_mul,half,AlgHom.commutes]

theorem physical_regular (c : ℝ) {P : State → Tensor R}
    (hp : ∀ i j, JointAt a (fun s => P s i j))
    (hv : Regular a z (fun _ => metric.v))
    (hb : TensorRegular a z (fun _ => metric.b)) :
    TensorRegular a z (fun s => physical c (P s)) := by
  intro i j
  simp only [physical,volume_gradient]
  exact ((((Regular.real (1/2)).mul hv).mul (hb i j)).smul c).add
    (Regular.constant (hp i j))

theorem drag_regular {X : State → Vec R}
    (hx : ∀ i, JointAt a (fun s => X s i))
    (hq : TensorRegular a z (fun _ => metric.q)) :
    TensorRegular a z (fun s => drag (X s)) := by
  intro i j
  unfold drag lie
  apply Regular.sum
  intro k
  have h := Regular.constant (z:=z) (hx k)
  exact ((h.mul ((hq i j).d k)).add ((hq k j).mul (h.d i))).add ((hq i k).mul (h.d j))

#print axioms volume_gradient
#print axioms physical_regular
#print axioms drag_regular

end ADM.Quantum.TorusAtlas.Local

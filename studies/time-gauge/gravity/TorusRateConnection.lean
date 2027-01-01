import TorusRateInverse

/-! # Regularity of the connection and its spatial derivatives -/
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

theorem connection
    (hq : ∀ i j, Regular a z (fun _ => metric.q i j))
    (hb : ∀ i j, Regular a z (fun _ => metric.b i j)) (i j k : I) :
    Regular a z (fun _ => metric.G i j k) := by
  change Regular _ _ (fun _ => levi region.space metric.q metric.b i j k)
  unfold levi
  apply Regular.sum
  intro l
  exact (hb i l).mul ((Regular.real (1/2)).mul
    ((((hq l k).d j).add ((hq l j).d k)).sub ((hq j k).d l)))

theorem trace_regular
    (hg : ∀ i j k, Regular a z (fun _ => metric.G i j k)) (k : I) :
    Regular a z (fun _ => trace metric.G k) := by
  unfold trace diag
  apply Regular.sum
  intro i
  exact hg i k i

#print axioms connection
#print axioms trace_regular

end ADM.Quantum.TorusAtlas.Local

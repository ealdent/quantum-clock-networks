import TorusRateCoordinate
import TorusRateRoot

/-! # Analytic Euler derivatives of inverse metric entries -/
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

variable (hq : ∀ i j, Regular a z (fun _ => metric.q i j))
include hq

theorem det_regular : Regular a z (fun _ => det metric.q) :=
  ((hq 0 0 |>.mul (((hq 1 1).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 1)))).sub
    ((hq 0 1).mul (((hq 1 0).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 0))))).add
    ((hq 0 2).mul (((hq 1 0).mul (hq 2 1)).sub ((hq 1 1).mul (hq 2 0))))

theorem cof_regular (i j : I) : Regular a z (fun _ => cof metric.q i j) := by
  fin_cases i <;> fin_cases j <;> simp [cof] <;>
    exact ((hq _ _).mul (hq _ _)).sub ((hq _ _).mul (hq _ _))

theorem inverse_regular (hw : Regular a z (fun _ => metric.w)) (i j : I) :
    Regular a z (fun _ => metric.b i j) :=
  (hw.mul hw).mul (cof_regular hq i j)

#print axioms det_regular
#print axioms inverse_regular

end ADM.Quantum.TorusAtlas.Local

import TorusRateRules

/-! # Analytic adjoints of coordinate measurements -/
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

theorem adj_coordinate (q : Q) (j : J) (w : R) :
    adj q (region.coordinateField j) w = Wheeler.project region.flip (Pi.single j w) := by
  apply adj_ext
  intro Y
  rw [adj_pair,Region.velocity_coord,pairing_project,pairing_def,Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem JointAt.single (hu : JointAt a u) (i j : J) :
    JointAt a (fun s => (Pi.single i (u s) : J → R) j) := by
  by_cases h : j = i
  · subst j
    simpa using hu
  · simp only [Pi.single_eq_of_ne h]
    exact JointAt.zero

theorem coordinate (i j : I)
    (hq : JointAt a (fun s => (Quantum.g (z s)).q i j)) :
    Regular a z (fun _ => metric.q i j) := by
  refine ⟨by simpa only [read_q] using hq,?_⟩
  intro w hw k
  change JointAt a (fun s => adj (z s) (region.coordinateField (some (i,j))) (w s) k)
  simp only [adj_coordinate]
  exact ((hw.single _ k).add (hw.single _ (region.flip k))).scale _

#print axioms adj_coordinate
#print axioms coordinate

end ADM.Quantum.TorusAtlas.Local

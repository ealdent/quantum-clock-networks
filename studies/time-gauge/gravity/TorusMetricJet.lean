import TorusMetricAnalytic
import PeriodicJetSpatial

/-! # Families on the infinite atlas have smooth periodic first variations -/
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

variable {s c : ℝ} {d : State} (u : Atlas s c)

open EinsteinKinetic (MatJet)
/-- Any analytic family of periodic tensor entries supplies a single
smooth periodic first derivative, simultaneously for every spatial jet. -/
theorem tensor_jet {f : State → Tensor R}
    (h : ∀ x : Point, ∀ i j, AnalyticAt ℝ
      (fun y : State × Point => eval y.2 (f y.1 i j)) (d,x)) (v : State) :
    ∃ a, MatJet (fun t : ℝ => f (d + t • v)) a := by
  have e (i j : I) : ∃ a : R, JetVariation (fun t : ℝ => f (d + t • v) i j) a := by
    refine exists_jetVariation_of_contDiffAt _ fun x => ?_
    let l : ℝ × Point → State × Point := fun y => (d + y.1 • v,y.2)
    have he : l (0,x) = (d,x) := by simp [l]
    have ha : ContDiffAt ℝ ∞ (fun y : State × Point => eval y.2 (f y.1 i j)) (l (0,x)) := by
      rw [he]
      exact (h x i j).contDiffAt
    exact ha.comp _ (show ContDiffAt ℝ ∞ l (0,x) by unfold l; fun_prop)
  choose a ha using e
  exact ⟨a,ha⟩


theorem inverse_jet (hd : Ball s u.t d) (v : State) :
    ∃ f, JetVariation (fun t : ℝ => (g (u.z (d + t • v))).w) f := by
  refine exists_jetVariation_of_contDiffAt _ fun x => ?_
  let l : ℝ × Point → State × Point := fun y => (d + y.1 • v,y.2)
  have ha : ContDiffAt ℝ ∞ (fun y : State × Point => eval y.2 (g (u.z y.1)).w)
      (l (0,x)) := by
    rw [show l (0,x) = (d,x) by simp [l]]
    exact (u.analytic_w hd x).contDiffAt
  exact ha.comp _ (show ContDiffAt ℝ ∞ l (0,x) by unfold l; fun_prop)


#print axioms tensor_jet
#print axioms inverse_jet

end ADM.Quantum.TorusAtlas

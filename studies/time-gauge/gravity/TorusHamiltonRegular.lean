import TorusResponse
import PeriodicJetSpatial

/-! # Full spatial jets of the nonlinear data on every line of the chart -/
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

/-- Any analytic family of periodic tensor entries supplies a single
smooth periodic first derivative, simultaneously for every spatial jet. -/
theorem tensor_jet {f : Input S → Tensor R}
    (h : ∀ x : Point, ∀ i j, AnalyticAt ℝ
      (fun y : Input S × Point => eval y.2 (f y.1 i j)) (d,x)) (v : Input S) :
    ∃ a, MatJet (fun t : ℝ => f (d + t • v)) a := by
  have e (i j : I) : ∃ a : R, JetVariation (fun t : ℝ => f (d + t • v) i j) a := by
    refine exists_jetVariation_of_contDiffAt _ fun x => ?_
    let l : ℝ × Point → Input S × Point := fun y => (d + y.1 • v,y.2)
    have he : l (0,x) = (d,x) := by simp [l]
    have ha : ContDiffAt ℝ ∞ (fun y : Input S × Point => eval y.2 (f y.1 i j)) (l (0,x)) := by
      rw [he]
      exact (h x i j).contDiffAt
    exact ha.comp _ (show ContDiffAt ℝ ∞ l (0,x) by unfold l; fun_prop)
  choose a ha using e
  exact ⟨a,ha⟩

private theorem record {F : Input S → R} {M : ℝ}
    (h : LatticeChart.Cost F M) (hd : Inside s u.t d) (x : Point) :
    ContDiffAt ℝ ω (fun y : Input S × Point => eval y.2 (F (bind s u.t y.1))) (d,x) := by
  have hr : ContDiffAt ℝ ω (fun y : Input S × Point => (bind s u.t y.1,y.2)) (d,x) :=
    (hd.analytic.comp (d,x) contDiffAt_fst).prodMk contDiffAt_snd
  exact h.analytic.contDiffAt.comp (d,x) hr

private theorem eval_rescale (z : Q) (r : ℝ) (x : Point) :
    eval x (g (HJ.rescale (2*r) z)).w = Real.exp (-(3*r)) * eval x (g z).w := by
  rw [scaled_w,EinsteinKinetic.size,map_mul]
  exact congrArg (· * _) ((eval x).commutes _)

theorem inverse_analytic (hd : Inside s u.t d) (x : Point) :
    AnalyticAt ℝ (fun y : Input S × Point => eval y.2 (g (u.z y.1)).w) (d,x) := by
  have hi : ContDiffAt ℝ ω (fun y : Input S × Point => eval y.2 (g (u.core y.1)).w) (d,x) :=
    record u u.bounds.inv hd x
  have he : ContDiffAt ℝ ω (fun y : Input S × Point => Real.exp (-(3*y.1.1))) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).neg.exp
  apply (he.mul hi).analyticAt.congr
  exact Eventually.of_forall fun y => (eval_rescale (u.core y.1) y.1.1 y.2).symm

theorem inverse_jet (hd : Inside s u.t d) (v : Input S) :
    ∃ f, JetVariation (fun t : ℝ => (g (u.z (d + t • v))).w) f := by
  refine exists_jetVariation_of_contDiffAt _ fun x => ?_
  let l : ℝ × Point → Input S × Point := fun y => (d + y.1 • v,y.2)
  have ha : ContDiffAt ℝ ∞ (fun y : Input S × Point => eval y.2 (g (u.z y.1)).w)
      (l (0,x)) := by
    rw [show l (0,x) = (d,x) by simp [l]]
    exact (inverse_analytic u hd x).contDiffAt
  exact ha.comp _ (show ContDiffAt ℝ ∞ l (0,x) by unfold l; fun_prop)

#print axioms tensor_jet
#print axioms inverse_analytic
#print axioms inverse_jet

end ADM.Quantum.TorusModuli.Hamilton

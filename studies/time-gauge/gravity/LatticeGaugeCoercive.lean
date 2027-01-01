import LatticeGaugeOrthogonal

/-! # A lapse bound independent of the spatial gauge velocity -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


theorem cross_strain (X : Vec R) (f : R) :
    pair (f • delta) (strain X) = f * (2 * chart.div X) := by
  rw [pair_comm,pair_mul,pair_comm,trace_strain]

theorem isotropic (f : R) : pair (f • delta) (f • delta) = 3*f^2 := by
  rw [pair_mul,pair_comm,pair_mul,delta_trace]
  ring

theorem complete (X : Vec R) (f : R) :
    avg (pair (f • delta - strain X) (f • delta - strain X)) =
    avg (f^2) + 2 * avg ((f - chart.div X)^2) + 2 * avg (pair (jac X) (jac X)) := by
  have e : (3*f^2 - 2*(f * (2*chart.div X))) =
      f^2 + ((f - chart.div X)^2 + (f - chart.div X)^2) -
        ((chart.div X)^2 + (chart.div X)^2) := by ring
  rw [expand,isotropic,cross_strain,add_sub_right_comm,e]
  simp only [map_add,map_sub,energy]
  ring

theorem coercive {T : Tensor R} (hT : Transverse T) (X : Vec R) (f : R) :
    avg (f^2) ≤ avg (pair (f • delta - strain X - T) (f • delta - strain X - T)) := by
  refine le_trans ?_ (discard hT X f)
  rw [complete]
  linarith [square (f-chart.div X),normSq (jac X)]

theorem coercive_add {T : Tensor R} (hT : Transverse T) (X : Vec R) (f : R) :
    avg (f^2) ≤ avg (pair (f • delta - strain X + T) (f • delta - strain X + T)) := by
  have hn : Transverse (-T) := by
    have hn : (-1:ℝ) • T = -T := by
      funext i j
      apply eval_ext
      intro x
      simp
    exact hn ▸ hT.scale (-1)
  simpa only [sub_neg_eq_add] using coercive hn X f

#print axioms complete
#print axioms coercive_add

end ADM.Quantum.LatticeGauge

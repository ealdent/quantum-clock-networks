import TorusMotionIdentityConst
import TorusMotionIdentityEquations

/-! # Exact averaged scalar and kinetic equations along the nonzero modes -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 640000

open LatticeReduced (reducedEnergy)
open LatticeLift (kin_add_left kin_add_right)

/-- The terms left after removing all first variations. The trace constraint
still determines their coefficient in the Hamiltonian. -/
def waveTerms (u : Atlas s c) (d : TorusAtlas.State) : ℝ :=
  let z := u.core d
  let z₀ := u.core (low d)
  let P := u.P (low d)
  let B := waveP u d
  avg (kappa z₀ B B) - EinsteinVertex.action z + avg (diffK z z₀ B B)
    + 2 * avg (diffK z z₀ P B) + avg (restK z z₀ (waveQ d) P)

def reducedDiff (u : Atlas s c) (d : TorusAtlas.State) : ℝ :=
  reducedEnergy (u.core d) (u.P d) - reducedEnergy (u.core (low d)) (u.P (low d))

theorem excess_rescaled (hd : Ball s u.t d) :
    excess u d = exp d.1 * reducedDiff u d := by
  rw [excess,Osgood.Static.rescaled hd,Osgood.Static.rescaled (low_ball hd),
    reducedDiff,mul_sub]
  rfl

theorem scalar_avg (hd : Ball s u.t d) :
    avg (pair (g (u.core d)).q (u.P d)) =
      alpha c d.1 * reducedEnergy (u.core d) (u.P d) := by
  rw [scalar_reading hd,map_smul,smul_eq_mul,map_sub]
  rfl

theorem averaged_trace (hd : Ball s u.t d) :
    3 * meanP u d + avg (pair (waveQ d) (waveP u d)) =
      alpha c d.1 * reducedDiff u d := by
  rw [reducedDiff,mul_sub,← scalar_avg hd]
  have h := scalar_avg (low_ball hd)
  rw [show (low d).1 = d.1 from rfl] at h
  rw [← h,split_metric hd,split_momentum u d,add_pair,pair_add,pair_add,map_add,map_add,map_add,
    avg_trace_waveP hd,avg_waveQ_lowP hd]
  ring

theorem kappa_sum (z : Q) (P B : Tensor R) :
    kappa z (P+B) (P+B) = kappa z P P + 2 * kappa z P B + kappa z B B := by
  unfold kappa
  rw [kin_add_left,kin_add_right,kin_add_right,TorusStaticKin.kin_swap z B P]
  ring

theorem averaged_kinetic (hd : Ball s u.t d) :
    reducedDiff u d = waveTerms u d +
      2 * meanP u d * avg (kappa (u.core (low d)) (u.P (low d)) delta) := by
  have h : reducedDiff u d =
      (avg (kappa (u.core d) (u.P d) (u.P d)) - EinsteinVertex.action (u.core d)) -
      (avg (kappa (u.core (low d)) (u.P (low d)) (u.P (low d))) -
        EinsteinVertex.action (u.core (low d))) := rfl
  rw [h,low_action hd,split_momentum u d,kappa_sum,two_mul]
  simp only [waveTerms,avg_restK hd,diffK,map_add,map_sub,avg_mixed hd]
  ring

/-- The mean trace itself can also be recovered before dividing. -/
theorem trace_balance (hd : Ball s u.t d) :
    denom u d * meanP u d =
      alpha c d.1 * waveTerms u d - avg (pair (waveQ d) (waveP u d)) := by
  have h := averaged_trace hd
  rw [averaged_kinetic hd] at h
  unfold denom
  linear_combination h

/-- This version of the energy identity needs no nonvanishing condition. -/
theorem reduced_balance (hd : Ball s u.t d) :
    denom u d * reducedDiff u d = 3 * waveTerms u d -
      2 * avg (kappa (u.core (low d)) (u.P (low d)) delta) *
        avg (pair (waveQ d) (waveP u d)) := by
  unfold denom
  linear_combination 3 * averaged_kinetic hd +
    2 * avg (kappa (u.core (low d)) (u.P (low d)) delta) * averaged_trace hd

#print axioms excess_rescaled
#print axioms scalar_avg
#print axioms averaged_trace
#print axioms kappa_sum
#print axioms averaged_kinetic
#print axioms trace_balance
#print axioms reduced_balance
end ADM.Quantum.Motion

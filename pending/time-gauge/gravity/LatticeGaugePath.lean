import LatticeGaugeUniform
import LatticeChartFields

/-! # Metric tangency for actual differentiable paths through the chart -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


open LatticeShear
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)
variable {γ : ℝ → Input S} {v : Input S} {r : ℝ}

theorem metric_derivative (hg : HasDerivAt γ v r)
    (h : Inside 0 u.t (γ r)) (i j : I) (x : Point) :
    HasDerivAt (fun t => eval x (u.q (γ t) i j)) (eval x (u.tangent (γ r) v i j)) r := by
  let f := fun d : Input S => eval x (u.q d i j)
  have e : DifferentiableAt ℝ (fun d : Input S => (d,x)) (γ r) :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  have hf : DifferentiableAt ℝ f (γ r) := by
    have a := (u.analytic_q h x i j).differentiableAt.comp (γ r) e
    exact a
  have line : HasDerivAt (fun t : ℝ => γ r + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (γ r)
  have a : HasDerivAt (fun t : ℝ => f (γ r + t • v)) (fderiv ℝ f (γ r) v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  rw [← a.unique (u.has_tangent h v i j x)]
  exact hf.hasFDerivAt.comp_hasDerivAt r hg

theorem match_of_path {p : Coord S} {N : R} {X : Vec R}
    (hg : HasDerivAt γ v r) (hr : v.1 = 1) (he : γ r = (0,0,p))
    (h : Inside 0 u.t ((0,0,p) : Input S))
    (hm : ∀ i j x, HasDerivAt (fun t => eval x (u.q (γ t) i j))
      (eval x (qdot u (γ r) N X i j)) r) : Matches u p N X := by
  refine ⟨v,hr,?_⟩
  rw [← he]
  funext i j
  apply eval_ext
  exact fun x => (hm i j x).unique (metric_derivative u hg (he.symm ▸ h) i j x)

#print axioms metric_derivative
#print axioms match_of_path

end ADM.Quantum.LatticeGauge

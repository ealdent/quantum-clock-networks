import LatticeGaugeEstimate
import LatticeShearFlat

/-! # Full ADM metric velocity in the nonlinear wave chart -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)

def qdot (d : Input S) (N : R) (X : Vec R) :=
  let g₀ := g (u.z d)
  both g₀.q (N • g₀.velocity (u.W d) (minimal (3*c^2/16))) + lie chart X g₀.q

/-- The full ADM metric velocity agrees with a tangent of unit log scale speed. -/
def Matches (p : Coord S) (N : R) (X : Vec R) :=
  ∃ v : Input S, v.1 = 1 ∧ qdot u (0,0,p) N X = u.tangent (0,0,p) v

theorem velocity (c : ℝ) (P : Tensor R) (hp : Sym P) :
    (g (flat 0)).velocity (initial (flat 0) c P hp) (minimal (3*c^2/16)) =
    residual P - (c/2 : ℝ) • delta := by
  have hw : (g (flat 0)).w = 1 := by simpa [HJ.origin_volume] using (g (flat 0)).volume
  have mom : (initial (flat 0) c P hp).P = (c • half R) • delta + P := by
    simp only [initial,volumeCovector,HJ.origin_volume,HJ.origin_inverse,one_mul,mul_one,smul_assoc]
  rw [Metric.velocity,Metric.tau,mom,hw,HJ.origin_inverse,flat_q,pair_add,pair_mul,delta_trace,
    pair_delta]
  funext i j
  apply eval_ext
  intro x
  simp only [residual,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,map_add,map_sub,
    map_smul,map_mul,map_one,map_ofNat,minimal,
    show eval x (half R) = 1/2 from rfl,show eval x (constR R (1/2)) = 1/2 from rfl]
  ring

variable {p : Coord S} {N : R} {X : Vec R}

theorem flat_rate (h : Inside 0 u.t ((0,0,p) : Input S)) :
    qdot u (0,0,p) N X =
      N • (residual (u.P (0,0,p)) - (c/2 : ℝ) • delta) + strain X := by
  simp only [qdot,LatticeChart.Chart.W,LatticeShear.flat_z u h,flat_q,delta_both,
    velocity,strain]

theorem rearrange (h : Inside 0 u.t ((0,0,p) : Input S)) (hm : Matches u p N X) :
    ∃ T : Tensor R, Transverse T ∧
      ((c/2 : ℝ) • (N - (-4/c : ℝ) • (1:R))) • delta - strain X + T =
      N • residual (u.P (0,0,p)) := by
  obtain ⟨v,hv,he⟩ := hm
  refine ⟨field v.2.1,field_trig _,?_⟩
  rw [flat_rate u h,LatticeChart.Chart.tangent,hv,u.physical_metric h,field_zero,add_zero] at he
  funext i j
  apply eval_ext
  intro x
  have e := congrArg (fun A : Tensor R => eval x (A i j)) he
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,map_add,map_sub,
    map_smul,map_mul,map_one,mul_zero,Real.exp_zero,mul_one,one_mul] at e ⊢
  have hc := u.branch
  field_simp
  linear_combination -2 * e

#print axioms velocity
#print axioms flat_rate
#print axioms rearrange

end ADM.Quantum.LatticeGauge

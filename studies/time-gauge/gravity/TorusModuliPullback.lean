import TorusModuliConstraints

/-! # Pullback of the ADM one-form, including the exact volume term -/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter LatticeLift
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeReduced (dVol dVol_eq)
open HJ.Flow (hubble)
variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

def Chart.tangent (d v : Input S) :=
  Real.exp (2*d.1) • field v.2.1 + (2*v.1) • u.q d

private def fieldEntry (S : Finset Site) (i j : I) (x : Point) : Coord S →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => eval x (field y i j)
    map_add' := fun y z => by rw [field_add,Pi.add_apply,Pi.add_apply,map_add]
    map_smul' := fun r y => by rw [field_scale,Pi.smul_apply,Pi.smul_apply,map_smul]; rfl }

/-- The tangent is the derivative of the reconstructed metric on every
differentiable input path, with scale, moduli and waves allowed to vary jointly. -/
theorem Chart.metric_derivative {γ : ℝ → Input S} {v : Input S} {r : ℝ}
    (hg : HasDerivAt γ v r) (h : Inside s u.t (γ r)) (i j : I) (x : Point) :
    HasDerivAt (fun t => eval x (u.q (γ t) i j)) (eval x (u.tangent (γ r) v i j)) r := by
  have a : HasDerivAt (fun t => (γ t).1) v.1 r :=
    (lengthAngle S).hasFDerivAt.comp_hasDerivAt r hg
  have b : HasDerivAt (fun t => eval x (field (γ t).2.1 i j)) (eval x (field v.2.1 i j)) r :=
    ((fieldEntry S i j x).comp (xAngle S)).hasFDerivAt.comp_hasDerivAt r hg
  have e : HasDerivAt (fun t => Real.exp (2*(γ t).1) *
      (eval x (delta i j) + eval x (field (γ t).2.1 i j))) (eval x (u.tangent (γ r) v i j)) r := by
    convert (a.const_mul 2).exp.mul (b.const_add (eval x (delta i j))) using 1
    rw [Chart.tangent,u.physical_metric h]
    simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
    ring
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.eventually h.nhds] with t ht
  rw [u.physical_metric ht]
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]

theorem Chart.has_tangent (hd : Inside s u.t d) (v : Input S) (i j : I) (x : Point) :
    HasDerivAt (fun r : ℝ => eval x (u.q (d+r • v) i j))
      (eval x (u.tangent d v i j)) 0 := by
  have line : HasDerivAt (fun r : ℝ => d + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add d
  simpa only [zero_smul,add_zero] using u.metric_derivative line (by simpa using hd) i j x

def Chart.liouville (d v : Input S) := avg (pair (u.W d).P (u.tangent d v))
def Chart.scaleMomentum (d : Input S) := 2 * avg (pair (u.P d) (u.q d))

theorem Chart.test_P (d : Input S) (x : Coord S) :
    Real.exp (2*d.1) * avg (pair (u.P d) (field x)) = coordPair d.2.2 x := by
  rw [Chart.P,add_pair,rate_pair,map_add,map_smul,field_pair,pair_comm (u.Z d),
    u.cut d (field_trig x),add_zero,smul_eq_mul,← mul_assoc,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,one_mul]

theorem Chart.pullback (d v : Input S) :
    u.liouville d v = c * dVol (u.z d) (u.tangent d v) +
      coordPair d.2.2 v.2.1 + v.1 * u.scaleMomentum d := by
  have hP : (u.W d).P = c • (volumeCovector (u.z d) 1).1 + u.P d := rfl
  rw [Chart.liouville,hP,add_pair,rate_pair,map_add,map_smul,smul_eq_mul,dVol_eq,add_assoc]
  congr 1
  rw [Chart.tangent,pair_add,pair_rate,pair_rate,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,u.test_P,Chart.scaleMomentum]
  ring

theorem Chart.coefficient (hd : Inside s u.t d) :
    u.H d = -hubble c * u.scaleMomentum d := by
  have e : avg (pair (u.P d) delta) = avg (diag (u.Z d)) := by
    rw [pair_comm,Chart.P,pair_add,pair_rate,(field_trig _).trace,smul_zero,zero_add,pair_delta]
  rw [Chart.H,Chart.scaleMomentum,u.physical_metric hd,pair_rate,pair_add,map_smul,map_add,
    smul_eq_mul,mul_add (Real.exp (2*d.1)),e,u.test_P,hubble]
  ring

/-- The five extra canonical pairs carry unit weight in the same convention as
the two real quadratures at each wave site. -/
theorem Chart.canonical (hd : Inside s u.t d) (v : Input S) :
    u.liouville d v = c * dVol (u.z d) (u.tangent d v) +
      (∑ i, d.2.2.1 i * v.2.1.1 i) +
      (∑ i : ↥S, (d.2.2.2 i 0 * v.2.1.2 i 0 + d.2.2.2 i 1 * v.2.1.2 i 1)) -
      (v.1/hubble c) * u.H d := by
  have k : hubble c ≠ 0 := div_ne_zero (neg_ne_zero.mpr u.branch) (by norm_num)
  rw [u.pullback,coordPair,LatticeChart.coordinate_sum,u.coefficient hd]
  field_simp
  ring

#print axioms Chart.metric_derivative
#print axioms Chart.has_tangent
#print axioms Chart.coefficient
#print axioms Chart.canonical
end ADM.Quantum.TorusModuli

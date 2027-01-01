import TorusStaticCurvBase

/-! # Exact normalization at the flat background

The square difference cancels by permutation of two indices. The mixed
term vanishes only after taking the average, by integration by parts and
the divergence constraint on each column. -/
noncomputable section
namespace ADM.Quantum.TorusStaticCurv
open TorusSpace Filter Finset
open scoped Topology
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
open TorusLapse (Cap)
open LatticeAtlas (Free)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 900000

variable {X : Tensor R}

theorem trace_zero (hx : Free X) (k : I) : trace (connectionLinear X) k = 0 := by
  have ht : ∑ l, X l l = 0 := by
    change diag X = 0
    rw [← pair_delta,hx.trace]
  have h (l : I) : connectionLinear X l k l = half R * chart.d k (X l l) := by
    simp only [connectionLinear,EinsteinVertex.first,gradient,dT,hx.sym l k,add_sub_cancel_right]
  change ∑ l, connectionLinear X l k l = 0
  simp only [h,← mul_sum,← map_sum,ht,map_zero,mul_zero]

private theorem product_eq (hs : Sym X) (k i l : I) :
    connectionLinear X k i l * connectionLinear X l k i =
      (1/4 : ℝ) • ((chart.d i (X k l))^2 - (chart.d l (X k i))^2 -
        (chart.d k (X i l))^2 + (2:ℝ) • (chart.d l (X k i) * chart.d k (X l i))) := by
  apply eval_ext
  intro x
  simp only [connectionLinear,EinsteinVertex.first,gradient,dT,hs l k,hs l i,
    map_mul,map_add,map_sub,map_pow,map_smul,smul_eq_mul,show eval x (half R) = 1/2 from rfl]
  ring

private theorem column_cross (hx : Free X) (i : I) :
    avg (∑ k, ∑ l, chart.d l (X k i) * chart.d k (X l i)) = 0 := by
  let Y : Vec R := fun k => X k i
  have h : chart.div Y = 0 := congrFun hx.div i
  rw [sum_comm]
  change avg (pair (LatticeGauge.jac Y) (transpose (LatticeGauge.jac Y))) = 0
  rw [LatticeGauge.cross,h]
  simp

private theorem mixed_zero (hx : Free X) :
    avg (∑ k, ∑ i, ∑ l, chart.d l (X k i) * chart.d k (X l i)) = 0 := by
  rw [sum_comm,map_sum]
  exact sum_eq_zero fun i _ => column_cross hx i

/-- The averaged Einstein quadratic form on every smooth flat TT
tensor, including homogeneous components and arbitrary Fourier support. -/
theorem quadratic_eq (hx : Free X) :
    EinsteinVertex.quadratic X = -(1/4 * energy X) := by
  have swap : (∑ k, ∑ i, ∑ l, chart.d i (X k l) ^ 2) =
      ∑ k, ∑ i, ∑ l, chart.d l (X k i) ^ 2 :=
    sum_congr rfl fun k _ => sum_comm
  have grad : (∑ k, ∑ i, ∑ l, chart.d k (X i l) ^ 2) = gradSq X := by
    simp only [gradSq,pair,dT,sq]
  change avg (EinsteinVertex.contract delta (connectionLinear X) (connectionLinear X)) = _
  simp only [EinsteinVertex.contract,trace_zero hx,zero_smul,sub_zero,pair_delta,diag,act,slice,
    product_eq hx.sym,← smul_sum,sum_add_distrib,sum_sub_distrib]
  rw [swap,sub_self,zero_sub,grad,map_smul,map_add,map_neg,map_smul,mixed_zero hx,
    smul_zero,add_zero,smul_eq_mul,mul_neg,energy]

theorem coeff_flat (hx : Free X) (f : R) : coeff (flat f) X = -(1/4 * energy X) := by
  rw [coeff_congr (q := flat 0) (p := flat f) rfl,coeff,HJ.origin_inverse,
    EinsteinVertex.raised_delta,EinsteinVertex.flat_density]
  exact quadratic_eq hx

#print axioms trace_zero
#print axioms quadratic_eq
#print axioms coeff_flat
end ADM.Quantum.TorusStaticCurv

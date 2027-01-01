import TorusMovingRhoBase

/-! # The principal part of scalar curvature

Differentiate the raised first-kind symbols by the product rule. Keep
the derivatives of the inverse metric and the two connection products
in a separate term. The contraction of the remaining second derivatives
uses only commutation of partials and symmetry of the inverse metric. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Finset
open scoped Topology
open TorusAtlas (Atlas Ball frame)
open TorusAtlas.Local (JointAt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Rho

open LatticeReduced (connectionLinear)

private theorem swap_pairs (f : I → I → I → I → R) :
    (∑ i, ∑ j, ∑ k, ∑ l, f k l i j) = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  conv_lhs =>
    enter [2,k,2,i]
    rw [sum_comm]
  conv_lhs =>
    enter [2,k]
    rw [sum_comm]

private theorem rotate (f : I → I → I → I → R) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i l j k) = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    enter [2,j]
    rw [sum_comm]
  rw [sum_comm]

private theorem swap_last (f : I → I → I → I → R) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j l k) = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- The part of Ricci in which the outer derivative hits the first-kind symbol. -/
def second (A Y : Tensor R) : Tensor R := fun i j =>
  (∑ k, ∑ l, A k l * chart.d k (connectionLinear Y l i j)) -
    ∑ k, ∑ l, A k l * chart.d i (connectionLinear Y l j k)

theorem second_pair {A : Tensor R} (ha : Sym A) (Y : Tensor R) :
    pair A (second A Y) = LinearRic A Y := by
  let D := fun i j k l => A i k * A j l * chart.d i (chart.d j (Y k l))
  let B := fun i j k l => A i j * A k l * chart.d i (chart.d j (Y k l))
  let F := fun i j k l => D i l j k
  have e (i j k l : I) :
      A i j * (A k l * chart.d k (connectionLinear Y l i j)) -
        A i j * (A k l * chart.d i (connectionLinear Y l j k)) =
        half R * ((F k l i j + F i j k l) - (B k l i j + B i j l k)) := by
    simp only [F,D,B,connectionLinear,EinsteinVertex.first,EinsteinVertex.gradient,dT,
      Derivation.leibniz,smul_eq_mul,d_half,mul_zero,add_zero,map_add,map_sub]
    rw [chart.commute k i (Y l j),ha j i,ha l k]
    ring
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l,
        half R * ((F k l i j + F i j k l) - (B k l i j + B i j l k)) := by
      simp only [pair,second,mul_sub,mul_sum,← sum_sub_distrib,e]
    _ = half R * (((∑ i, ∑ j, ∑ k, ∑ l, F k l i j) + (∑ i, ∑ j, ∑ k, ∑ l, F i j k l)) -
        ((∑ i, ∑ j, ∑ k, ∑ l, B k l i j) + (∑ i, ∑ j, ∑ k, ∑ l, B i j l k))) := by
      simp only [← mul_sum,sum_sub_distrib,sum_add_distrib]
    _ = (∑ i, ∑ j, ∑ k, ∑ l, D i j k l) - (∑ i, ∑ j, ∑ k, ∑ l, B i j k l) := by
      rw [swap_pairs F,swap_pairs B,swap_last B,← two_mul,← two_mul,← mul_sub,
        ← mul_assoc,mul_comm (half R),two_half,one_mul]
      exact congrArg (· - (∑ i, ∑ j, ∑ k, ∑ l, B i j k l)) (rotate D)
    _ = _ := by simp only [LinearRic,sub_mul,sum_sub_distrib,D,B]

theorem connection_eq (z : Q) :
    (g z).G = EinsteinVertex.raised (g z).b (connectionLinear (g z).q) := rfl

/-- Only first derivatives of the metric and inverse metric occur here. -/
def firstTerms (z : Q) : Tensor R := fun i j =>
  (∑ k, ((∑ l, connectionLinear (g z).q l i j * chart.d k ((g z).b k l)) +
      (∑ l, (g z).G l k l) * (g z).G k i j -
      ∑ l, (g z).G k i l * (g z).G l k j)) -
    ∑ k, ∑ l, connectionLinear (g z).q l j k * chart.d i ((g z).b k l)

theorem d_connection (z : Q) (a k i j : I) :
    chart.d a ((g z).G k i j) =
      (∑ l, (g z).b k l * chart.d a (connectionLinear (g z).q l i j)) +
      ∑ l, connectionLinear (g z).q l i j * chart.d a ((g z).b k l) := by
  rw [connection_eq]
  simp only [EinsteinVertex.raised,map_sum,Derivation.leibniz,smul_eq_mul,sum_add_distrib]

theorem ricci_split (z : Q) :
    ricci chart (g z).G = second (g z).b (g z).q + firstTerms z := by
  funext i j
  simp only [ricci,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,dT,
    trace,diag,act,slice,jac,map_sum,smul_eq_mul,d_connection,firstTerms,second,
    sum_add_distrib,sum_sub_distrib]
  abel

def lower (z : Q) := (g z).v * pair (g z).b (firstTerms z)

theorem rho_split (z : Q) :
    rho z = (g z).v * LinearRic (g z).b (g z).q + lower z := by
  rw [rho,Metric.ric,ricci_split,pair_add,second_pair (g z).sb,mul_add,lower]

#print axioms second_pair
#print axioms connection_eq
#print axioms d_connection
#print axioms ricci_split
#print axioms rho_split
end Rho
end ADM.Quantum.Motion.Moving

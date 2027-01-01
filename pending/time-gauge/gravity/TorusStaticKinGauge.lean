import LatticeGaugeOrthogonal
import LatticeLiftQuadratic

/-! # The longitudinal kernel of the integrated kinetic form

For a constant inverse metric J, the tensor (J : Hess f) J − J (Hess f) J
is divergence free. Its kinetic pairing against a divergence-free tensor
integrates to zero. -/
noncomputable section
namespace ADM.Quantum.TorusStaticKin
open TorusSpace Wheeler Finset
open LatticeLift (kin kin_add_left kin_add_right kin_scale_left kin_scale_right pair_rate)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 850000

theorem inverse_constant (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0) :
    ∀ i j k, chart.d k ((g z).b i j) = 0 := by
  intro i j k
  have h : dT chart k (g z).q = 0 := funext fun a => funext fun b => hq a b k
  have e := congrArg (dT chart k) (g z).inverse
  rw [dT_act,h,act_zero,add_zero,dT_delta] at e
  have r := congrArg (fun T => act T (g z).b) e
  simp only [act_assoc,(g z).reverse,act_delta,zero_act] at r
  exact congrFun (congrFun r i) j

def hess (f : R) : Tensor R := jac chart (grad chart f)

def lap (J : Tensor R) (f : R) : R := pair J (hess f)

def correction (J : Tensor R) (f : R) : Tensor R :=
  lap J f • J - both J (hess f)

theorem correction_sym {J : Tensor R} (hs : Sym J) (f : R) : Sym (correction J f) := by
  have hh : Sym (hess f) := fun i j => chart.commute i j f
  intro i j
  simp only [correction,Pi.sub_apply,Pi.smul_apply,hs i j,both_sym J hh i j]

theorem correction_div {J : Tensor R} (hs : Sym J)
    (hc : ∀ i j k, chart.d k (J i j) = 0) (f : R) :
    divT chart (correction J f) = 0 := by
  funext j
  simp only [divT,correction,lap,pair,both,hess,jac,grad,Pi.sub_apply,Pi.smul_apply,
    Pi.zero_apply,map_sub,map_sum,Derivation.leibniz,smul_eq_mul,hc,mul_zero,
    zero_add,add_zero,sum_sub_distrib,mul_sum]
  apply sub_eq_zero.mpr
  calc
    _ = ∑ l, ∑ i, ∑ k, J i k * (J j l * chart.d i (chart.d k (chart.d l f))) := by
      refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      rw [hs l j,chart.commute l i,chart.commute l k,mul_left_comm]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem correction_trace (z : Q) (f : R) :
    pair (g z).q (correction (g z).b f) = 2 * lap (g z).b f := by
  have h : both (g z).b (g z).q = (g z).b := by
    rw [both_act,sym_transpose (g z).sb,(g z).reverse,act_delta]
  rw [correction,pair_sub,pair_mul,(g z).trace_dim,pair_both _ _ _ (g z).sb,h,pair_comm]
  unfold lap
  ring

theorem correction_pair (z : Q) (B : Tensor R) (f : R) :
    kin (g z).q B (correction (g z).b f) = -pair B (hess f) := by
  rw [kin,correction_trace,correction,both_sub,both_mul,(g z).lower_inverse,
    both_cancel _ _ (g z).reverse,pair_sub,pair_mul,pair_comm B (g z).q]
  apply eval_ext
  intro x
  simp only [map_sub,map_mul,map_neg,map_ofNat,show eval x (half R) = 1/2 from rfl]
  ring

theorem hess_orthogonal {B : Tensor R} (hd : divT chart B = 0) (f : R) :
    avg (pair B (hess f)) = 0 := by
  simp only [pair,hess,jac,map_sum,LatticeGauge.parts]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have he : ∑ i, chart.d i (B i j) = 0 := congrFun hd j
  rw [sum_neg_distrib,← map_sum,← sum_mul,he,zero_mul,map_zero,neg_zero]

theorem correction_null (z : Q) {B : Tensor R} (hd : divT chart B = 0) (f : R) :
    avg (kin (g z).q B (correction (g z).b f)) = 0 := by
  rw [correction_pair,map_neg,hess_orthogonal hd,neg_zero]

theorem kin_swap (z : Q) (A B : Tensor R) :
    kin (g z).q A B = kin (g z).q B A := by
  rw [kin,kin,pair_both _ _ _ (g z).sq,mul_comm (pair (g z).q A)]

def reduce (J B : Tensor R) (f : R) : Tensor R :=
  B + (-1/2:ℝ) • correction J f

theorem reduce_sym (z : Q) {B : Tensor R} (hs : Sym B) (f : R) :
    Sym (reduce (g z).b B f) :=
  LatticeLift.sym_plus hs (LatticeLift.sym_scale (correction_sym (g z).sb f) _)

theorem reduce_div (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    {B : Tensor R} (hd : divT chart B = 0) (f : R) :
    divT chart (reduce (g z).b B f) = 0 := by
  rw [reduce,LatticeLift.div_add,LatticeLift.div_scale,hd,
    correction_div (g z).sb (inverse_constant z hq),smul_zero,zero_add]

theorem reduce_trace (z : Q) (B : Tensor R) (f : R) :
    pair (g z).q (reduce (g z).b B f) = pair (g z).q B - lap (g z).b f := by
  rw [reduce,pair_add,pair_rate,correction_trace]
  apply eval_ext
  intro x
  simp only [map_add,map_smul,map_mul,map_ofNat,map_sub,smul_eq_mul]
  ring

theorem reduce_kin (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    {B : Tensor R} (hd : divT chart B = 0) (f : R) :
    avg (kin (g z).q (reduce (g z).b B f) (reduce (g z).b B f)) =
      avg (kin (g z).q B B) := by
  have hc := correction_div (g z).sb (inverse_constant z hq) f
  simp only [reduce,kin_add_left,kin_add_right,kin_scale_left,kin_scale_right,
    kin_swap z (correction (g z).b f) B,map_add,map_smul,correction_null z hd,
    correction_null z hc,smul_zero,add_zero]

#print axioms inverse_constant
#print axioms correction_div
#print axioms correction_null
#print axioms reduce_sym
#print axioms reduce_div
#print axioms reduce_trace
#print axioms reduce_kin
end ADM.Quantum.TorusStaticKin

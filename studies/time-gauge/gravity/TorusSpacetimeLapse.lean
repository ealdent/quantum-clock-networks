import TorusSpacetimeBase

/-! # Acceleration and shift-gradient identities for a nonconstant lapse -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

theorem inverse_derivative (i : I) : chart.d i f.U = -(f.U * f.a i) := by
  have he := congrArg (chart.d i) f.unit
  rw [Derivation.leibniz,Derivation.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at he
  have h := congrArg (f.U * ·) he
  simp only [mul_add,f.cancel',mul_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem lapse_hessian (i j : I) :
    chart.d i (f.a j) + f.a i * f.a j - ∑ k, f.m.G k i j * f.a k =
      f.U * f.Hess i j := by
  have h : chart.d i (f.a j) + f.a i * f.a j = f.U * chart.d i (chart.d j f.N) := by
    change chart.d i (f.U * chart.d j f.N) + f.a i * (f.U * chart.d j f.N) = _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,f.inverse_derivative]
    ring
  rw [h,Hess,Pi.sub_apply,Pi.sub_apply,mul_sub,lowerConn,mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun k _ => mul_left_comm _ _ _)

theorem shift_commute (i k j : I) :
    chart.d i (f.J k j) + f.a i * f.J k j = chart.d k (f.J i j) + f.a k * f.J i j := by
  have he (r s : I) :
      chart.d r (f.J s j) + f.a r * f.J s j = f.U * chart.d r (chart.d s (f.X j)) := by
    change chart.d r (f.U * chart.d s (f.X j)) + f.a r * (f.U * chart.d s (f.X j)) = _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,f.inverse_derivative]
    ring
  rw [he,he,chart.commute]

theorem shift_div (i : I) :
    (∑ k, (chart.d k (f.J i k) + f.a k * f.J i k)) =
      chart.d i (diag f.J) + f.a i * diag f.J := by
  simp only [diag,map_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun k _ => f.shift_commute k i k

theorem acc_contract (i : I) :
    (∑ k, f.K i k * f.raised k) = ∑ k, f.a k * f.A k i := by
  have he : act f.K f.m.b = transpose f.A := by
    rw [← f.A_sym,act_assoc,f.m.reverse,act_delta]
  change applyVec f.K (applyVec f.m.b f.a) i = _
  have h : applyVec f.K (applyVec f.m.b f.a) i = applyVec (act f.K f.m.b) f.a i := by
    simp only [applyVec,act,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [h,he]
  exact sum_congr rfl fun k _ => mul_comm _ _

private theorem div_lower :
    dot (divT chart f.m.b) f.a + dot (trace f.m.G) f.raised =
      -pair f.m.b (lowerConn f.m.G f.a) := by
  have hv : f.m.divCov f.m.b = 0 := by ext i; simp [Metric.divCov,Metric.cov_inverse]
  have h (i : I) : divT chart f.m.b i + applyVec f.m.b (trace f.m.G) i =
      -top f.m.G f.m.b i := by
    have e := f.m.divergence f.m.b i
    rw [hv,Pi.zero_apply,Metric.divP,Pi.add_apply] at e
    have he : applyVec f.m.b (trace f.m.G) i = ∑ k, trace f.m.G k * f.m.b k i :=
      sum_congr rfl fun k _ => by rw [f.m.sb i k,mul_comm]
    rw [he]
    apply eq_neg_of_add_eq_zero_left
    rw [add_right_comm]
    exact e.symm
  rw [raised,dot_sym f.m.sb,contract_conn,dot_comm (divT chart f.m.b),← dot_add]
  have he : divT chart f.m.b + applyVec f.m.b (trace f.m.G) = -top f.m.G f.m.b :=
    funext h
  rw [he]
  simp only [dot,Pi.neg_apply]
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem acceleration :
    (∑ i, (chart.d i (f.raised i) + trace f.m.G i * f.raised i + f.a i * f.raised i)) =
      f.d + f.m.ric := by
  have he : jac chart f.a + outer f.a f.a - lowerConn f.m.G f.a = f.U • f.Hess :=
    funext fun i => funext fun j => f.lapse_hessian i j
  rw [sum_add_distrib,sum_add_distrib]
  change chart.div (applyVec f.m.b f.a) + dot (trace f.m.G) f.raised +
    dot f.a (applyVec f.m.b f.a) = _
  rw [d,D,pair_sub,Metric.ric,sub_add_cancel,← he,pair_sub,pair_add,pair_outer,div_apply]
  have h := f.div_lower
  change dot (divT _ _) _ + _ + dot _ f.raised + dot _ f.raised = _ + dot _ f.raised - _
  rw [add_right_comm (dot (divT _ _) _),h]
  abel

end Leaf

#print axioms Leaf.lapse_hessian
#print axioms Leaf.acceleration
#print axioms Leaf.shift_div

end ADM.Quantum.TorusAtlas.Spacetime

import NormalTilt

/-! # The trace probe erases every component of the cofactor tensor at once -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

/-- The trace in the fixed torus chart. -/
def metricTrace : L := diag metric.q

theorem trace_mom (z : Q) :
    region.mom z metricTrace = pack (delta,0) := by
  apply mom_of_symmetric _ _ _ delta_sym
  intro u hu
  simp only [metricTrace,diag,velocity_sum,velocity_q,project_pack _ hu,unpack_pack,
    Symbol.test,Symbol.contract,pair_delta,zero_mul,add_zero]
  rfl

/- No diagonal ansatz. The same identities hold on every off-diagonal entry. -/
variable (z : Q)
def traceDir := Symbol.A (g z) 1 (delta,0)

theorem stepT : step metricTrace z = pack (traceDir z) := by
  rw [step,trace_mom,kernel_A,unpack_pack]
  rfl

theorem trace_sym : ADM.Sym (traceDir z).1 :=
  Symbol.A_sym _ _ _ delta_sym

theorem trace_scalar : region.velocity z scalar (step metricTrace z) = 0 := by
  rw [velocity_scalar,stepT,project_pack _ (trace_sym z),unpack_pack,traceDir,Symbol.A_eq]
  exact mul_zero _

theorem trace_v :
    region.velocity z metric.v (step metricTrace z) = -((half R)^2 * pair (g z).q delta) := by
  rw [velocity_v,stepT,project_pack _ (trace_sym z),unpack_pack,Metric.dv,
    pair_both _ _ _ (g z).sb,both_act,sym_transpose (g z).sb,← act_assoc,
    (g z).inverse,delta_act,pair_comm _ (g z).b,traceDir,Symbol.A_eq]
  simp only [Symbol.K,one_mul,pair_mul,pair_sub,pair_comm (g z).b (g z).q,(g z).trace_dim]
  rw [pair_both _ _ _ (g z).sq,(g z).lower_inverse,pair_comm delta (g z).q]
  apply eval_ext
  intro x
  have e := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at e
  simp only [map_mul,map_ofNat,map_sub,map_pow,map_neg]
  rw [show eval x (half R) = 1/2 from rfl]
  linear_combination -(eval x (pair (g z).q delta) / 4) * e

theorem trace_b (i j : I) :
    region.velocity z (metric.b i j) (step metricTrace z) =
      -((g z).w * (delta i j - half R * pair (g z).q delta * (g z).b i j)) := by
  rw [Forced.inverse_velocity,stepT,project_pack _ (trace_sym z),unpack_pack,
    traceDir,Symbol.A_eq]
  simp only [Symbol.K,one_mul,both_mul,both_sub,both_cancel _ _ (g z).inverse]
  rw [both_act,sym_transpose (g z).sb,← act_assoc,(g z).inverse,delta_act]
  rfl

theorem trace_cofactor (i j : I) :
    region.velocity z (squareDensity * metric.b i j) (step metricTrace z) =
      -((g z).v * delta i j) := by
  rw [Region.velocity_mul,trace_b,read_b,squareDensity,Region.velocity_mul,trace_v,read_v,
    map_mul (region.read z),read_v]
  apply eval_ext
  intro x
  have e := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at e
  simp only [map_mul,map_add,map_sub,map_pow,map_neg]
  rw [show eval x (half R) = 1/2 from rfl]
  linear_combination (eval x (g z).v *
    (eval x (pair (g z).q delta) * eval x ((g z).b i j)/2 - eval x (delta i j))) * e

#print axioms trace_mom
#print axioms stepT
#print axioms trace_sym
#print axioms trace_scalar
#print axioms trace_v
#print axioms trace_b
#print axioms trace_cofactor
end ADM.Quantum.NormalField

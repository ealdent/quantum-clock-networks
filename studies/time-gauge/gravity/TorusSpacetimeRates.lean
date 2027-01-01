import TorusSpacetimeEvolution

/-! # Conversion of normal rates to coordinate rates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

theorem coordinate_metric :
    f.N • f.qRate + flow chart f.X f.m.q =
      f.N • ((2:R) • f.K) + lie chart f.X f.m.q := by
  have h₁ : f.N • f.J = jac chart f.X := by rw [J,smul_smul,f.unit,one_smul]
  rw [qRate,smul_add,smul_add,← scale_act,← act_scale,← transpose_scale,h₁,lie_eq]
  abel

theorem coordinate_momentum (Λ : R) :
    f.N • f.pRate Λ + flow chart f.X f.w.P =
      f.N • f.force Λ + ADM.momentumRate chart f.X f.w.P := by
  have h₁ : f.N • f.J = jac chart f.X := by rw [J,smul_smul,f.unit,one_smul]
  rw [pRate,smul_sub,smul_add,smul_add,← scale_act,← act_scale,← transpose_scale,h₁,
    smul_smul,f.diag_J,ADM.momentumRate,up]
  abel

theorem trace_K : pair f.m.q (ADM.both f.m.b f.K) = f.S := by
  rw [pair_both _ _ _ f.m.sb,Response.Fourth.inverse_lower,pair_comm,
    ← diag_pair _ f.K_sym,f.up_K]
  rfl

theorem volume_derivative :
    f.m.dv (ADM.both f.m.b (f.N • ((2:R) • f.K) + lie chart f.X f.m.q)) =
      f.N * ((f.S + diag f.J) * f.m.v) + chart.dir f.X f.m.v := by
  have e := f.m.vol_rate f.X
  rw [Metric.dv,Metric.shiftT,densityRate] at e
  rw [Metric.dv,both_add,both_mul,both_mul,pair_add,pair_mul,pair_mul,f.trace_K]
  apply eval_ext
  intro x
  have he := congrArg (eval x) e
  have hj := congrArg (eval x) f.diag_J
  simp only [map_mul,map_add,map_ofNat,show eval x (half R) = 1/2 from rfl] at he hj ⊢
  linear_combination he - eval x f.m.v * hj

theorem reciprocal_derivative :
    f.m.dw (ADM.both f.m.b (f.N • ((2:R) • f.K) + lie chart f.X f.m.q)) =
      f.N * (-(f.S + diag f.J) * f.m.w) + chart.dir f.X f.m.w := by
  have e := f.m.invvol_rate f.X
  rw [Metric.dw,Metric.shiftT] at e
  rw [Metric.dw,both_add,both_mul,both_mul,pair_add,pair_mul,pair_mul,f.trace_K]
  apply eval_ext
  intro x
  have he := congrArg (eval x) e
  have hj := congrArg (eval x) f.diag_J
  simp only [map_mul,map_add,map_neg,map_sub,map_ofNat,show eval x (half R) = 1/2 from rfl]
    at he hj ⊢
  linear_combination he + eval x f.m.w * hj

end Leaf

#print axioms Leaf.coordinate_metric
#print axioms Leaf.coordinate_momentum
#print axioms Leaf.reciprocal_derivative

end ADM.Quantum.TorusAtlas.Spacetime

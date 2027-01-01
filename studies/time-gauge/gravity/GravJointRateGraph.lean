import GravJointRateCore

/-! # Exact strong differentiation on the closed graph -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open GravStationary (Test lift lift_induction physical conjugate conjugate_at physical_lift
  real_ext at_monomial universal universal_eval)
open HalfFock.Dilation (physicalCore physicalGraph physical_generator physical_selfadjoint)
open Stationary (Critical)
open ProfileScale (coefficient)
variable (u : Interaction) (r : Critical u)

theorem trajectory {x y : Space} (h : HasDerivAt (fun s => evolve s x) y 0) (t : ℝ) :
    HasDerivAt (fun s => evolve s x) (evolve t y) t := by
  have k := h.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [one_smul] at k
  have e := ((evolve t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t k
  apply e.congr_of_eventuallyEq
  refine Eventually.of_forall fun s => ?_
  change evolve s x = evolve t (evolve (s-t) x)
  rw [evolve_add,add_sub_cancel]

theorem graph_integral {x y : Space} (h : (x,y) ∈ graph u r) (t : ℝ) :
    (∫ s in (0:ℝ)..t, evolve s (Complex.I • y)) = evolve t x - x := by
  have hc : Continuous (fun y : Space => ∫ s in (0:ℝ)..t, evolve s y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun y : Space => fun s : ℝ => evolve s y) joint_continuous _ _
  refine graph_induction u r h
    (C:=fun v => (∫ s in (0:ℝ)..t, evolve s (Complex.I • v.2)) = evolve t v.1 - v.1)
    (isClosed_eq (hc.comp (continuous_const.smul continuous_snd))
      (((evolve t).continuous.comp continuous_fst).sub continuous_fst)) ?_
  intro p
  simpa only [evolve_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => trajectory (packet_derivative u r p) s)
    ((evolve_continuous (Complex.I • packet u r (conjugate u r p))).intervalIntegrable 0 t)

theorem graph_derivative {x y : Space} (h : (x,y) ∈ graph u r) :
    HasDerivAt (fun s => evolve s x) (Complex.I • y) 0 := by
  have hd := evolve_continuous (Complex.I • y)
  have he := intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 0)
    hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  simpa only [graph_integral u r h,sub_add_cancel,evolve_zero] using he.add_const x

theorem graph_unique {x y z : Space} (h : (x,y) ∈ graph u r) (k : (x,z) ∈ graph u r) :
    y = z :=
  smul_right_injective _ Complex.I_ne_zero
    ((graph_derivative u r h).unique (graph_derivative u r k))

theorem derivative_symmetry {x y a b : Space}
    (h : HasDerivAt (fun s => evolve s x) (Complex.I • y) 0)
    (k : HasDerivAt (fun s => evolve s a) (Complex.I • b) 0) :
    ⟪x,b⟫_ℂ = ⟪y,a⟫_ℂ := by
  have e := h.inner ℂ k
  simp only [LinearIsometryEquiv.inner_map_map,evolve_zero] at e
  have d := e.unique (hasDerivAt_const (0:ℝ) ⟪x,a⟫_ℂ)
  rw [inner_smul_left,inner_smul_right,Complex.conj_I,neg_mul,← sub_eq_add_neg,
    ← mul_sub] at d
  exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left Complex.I_ne_zero)

theorem graph_symmetric {x y a b : Space} (h : (x,y) ∈ graph u r) (k : (a,b) ∈ graph u r) :
    ⟪x,b⟫_ℂ = ⟪y,a⟫_ℂ :=
  derivative_symmetry (graph_derivative u r h) (graph_derivative u r k)

#print axioms graph_integral
#print axioms graph_derivative
#print axioms graph_unique
#print axioms graph_symmetric
end ADM.Quantum.GravJoint.Rate

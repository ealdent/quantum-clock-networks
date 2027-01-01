import GravJointRateRange

/-! # Self-adjointness and exact equality with the infinitesimal generator -/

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

theorem selfadjoint (x y : Space) :
    (x,y) ∈ graph u r ↔ ∀ v w, (v,w) ∈ graph u r → ⟪v,y⟫_ℂ = ⟪w,x⟫_ℂ := by
  refine ⟨fun h _ _ k => graph_symmetric u r k h,fun h => ?_⟩
  obtain ⟨⟨⟨b,c⟩,hbc⟩,hb⟩ := shifted_surjective u r Complex.conj_I Complex.I_mul_I
    (x + Complex.I • y)
  change b + Complex.I • c = x + Complex.I • y at hb
  have hx : x - b = -Complex.I • (y-c) := by
    rw [neg_smul,smul_sub,neg_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ b]; exact hb.symm)
  have hy : y - c = 0 := by
    apply shifted_total u r (a:=-Complex.I) (by rw [map_neg,Complex.conj_I])
      (by rw [neg_mul_neg,Complex.I_mul_I])
    intro v w k
    have e : ⟪v,y-c⟫_ℂ = ⟪w,x-b⟫_ℂ := by
      rw [inner_sub_right,inner_sub_right,h _ _ k,graph_symmetric u r k hbc]
    rw [inner_add_left,inner_smul_left,e,hx,inner_smul_right,map_neg,Complex.conj_I,
      neg_neg,neg_mul,neg_add_cancel]
  rw [hy,smul_zero] at hx
  rw [sub_eq_zero.mp hx,sub_eq_zero.mp hy]
  exact hbc

theorem generator_iff (x y : Space) :
    (x,y) ∈ graph u r ↔
      HasDerivAt (fun s => evolve s x) (Complex.I • y) 0 := by
  refine ⟨graph_derivative u r,fun h => ?_⟩
  exact (selfadjoint u r x y).mpr fun _ _ k => derivative_symmetry (graph_derivative u r k) h

/-- The infinitesimal graph is independent of the choice of a critical
background for the identification of the two labels. -/
theorem graph_independent (u' : Interaction) (r' : Critical u') : graph u r = graph u' r' := by
  ext ⟨x,y⟩
  rw [generator_iff,generator_iff]

theorem invariant_graph (s : ℝ) {x y : Space} (h : (x,y) ∈ graph u r) :
    (evolve s x,evolve s y) ∈ graph u r := by
  apply (generator_iff u r _ _).mpr
  have k := ((evolve s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 (graph_derivative u r h)
  change HasDerivAt (fun t => evolve s (evolve t x)) (evolve s (Complex.I • y)) 0 at k
  rw [map_smul] at k
  apply k.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  change evolve t (evolve s x) = evolve s (evolve t x)
  rw [evolve_add,evolve_add,add_comm]

#print axioms selfadjoint
#print axioms generator_iff
#print axioms graph_independent
#print axioms invariant_graph
end ADM.Quantum.GravJoint.Rate

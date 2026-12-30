import GravRigGenerator
import GravRigDensity

/-! # The averaged form solves the added constraint on the original tests -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

open GravStationary (Test)
variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

theorem eta_constraint (p : Test u) : eta u r k (constraint u r k p) = 0 := by
  let q := constraint u r k p
  have h (a : ℝ) : HasDerivAt (fun b => ⟪packet u r q,action k b (packet u r p)⟫_ℂ)
      (factor * ⟪packet u r q,action k a (packet u r q)⟫_ℂ) a := by
    have d := (hasDerivAt_const a (packet u r q)).inner ℂ (action_derivative u r k p a)
    simpa only [inner_zero_left,add_zero,inner_smul_right] using d
  have e := integral_eq_zero_of_hasDerivAt_of_integrable h
    ((overlap_integrable u r k q q).const_mul factor) (overlap_integrable u r k q p)
  rw [integral_const_mul,group_average] at e
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_left factor_ne)

/-- A unitary conjugate of the closed corrected rate. This gives a
self-adjoint realization of the added constraint without assuming an
essential self-adjointness result on a sum of unbounded operators. -/
def generator (v w : Space) : Prop :=
  ((twist k).symm v,(twist k).symm w) ∈ Rate.graph u r

theorem flow_twist (s : ℝ) (x : Space) :
    flow k s (twist k x) = twist k (Rate.evolve s x) := by
  rw [flow,action_twist,Rate.evolve,neg_mul,neg_neg]

theorem generator_iff (v w : Space) :
    generator u r k v w ↔ HasDerivAt (fun s => flow k s v) (Complex.I • w) 0 := by
  rw [generator,Rate.generator_iff]
  constructor
  · intro h
    have e := ((twist k).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun s => twist k (Rate.evolve s ((twist k).symm v)))
      (twist k (Complex.I • (twist k).symm w)) 0 at e
    simpa only [← flow_twist,map_smul,LinearIsometryEquiv.apply_symm_apply] using e
  · intro h
    have e := ((twist k).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun s => (twist k).symm (flow k s v))
      ((twist k).symm (Complex.I • w)) 0 at e
    have he (s : ℝ) : (twist k).symm (flow k s v) = Rate.evolve s ((twist k).symm v) := by
      apply (twist k).injective
      rw [LinearIsometryEquiv.apply_symm_apply,← flow_twist,LinearIsometryEquiv.apply_symm_apply]
    simpa only [he,map_smul] using e

theorem generator_packet (p : Test u) :
    generator u r k (packet u r p) (packet u r (constraint u r k p)) :=
  (generator_iff u r k _ _).mpr (packet_derivative u r k p)

theorem generator_selfadjoint (v w : Space) :
    generator u r k v w ↔
      ∀ x y, generator u r k x y → ⟪x,w⟫_ℂ = ⟪y,v⟫_ℂ := by
  constructor
  · intro h x y g
    rw [← (twist k).symm.inner_map_map x w,← (twist k).symm.inner_map_map y v]
    exact Rate.graph_symmetric u r g h
  · intro h
    apply (Rate.selfadjoint u r _ _).mpr
    intro x y g
    have e : generator u r k (twist k x) (twist k y) := by
      rw [generator,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
      exact g
    have hh := h _ _ e
    rw [← (twist k).symm.inner_map_map (twist k x) w,
      ← (twist k).symm.inner_map_map (twist k y) v,LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply] at hh
    exact hh

theorem generator_no_eigen (v : Space) (a : ℂ) (h : generator u r k v (a • v)) : v = 0 := by
  rw [generator,map_smul] at h
  apply (twist k).symm.injective
  rw [map_zero]
  exact Rate.no_eigenvector _ _ _ _ h

#print axioms eta_constraint
#print axioms generator_iff
#print axioms generator_packet
#print axioms generator_selfadjoint
#print axioms generator_no_eigen
end ADM.Quantum.GravJoint.Rig

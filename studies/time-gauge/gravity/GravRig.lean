import GravRigClock
import GravRigCompare

/-! # A further clock constraint on the stationary ADM test quotient

Group averaging on the actual test representatives gives a positive
form with the exact algebraic radical and dense image in the physical
Hilbert space. The real coupling is an additional choice.
-/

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

open GravStationary (Test constraints)
variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

theorem reduced_inner (p q : Test u) :
    ⟪reduced k u r p,reduced k u r q⟫_ℂ =
      ∫ a : ℝ, ⟪packet u r p,action k a (packet u r q)⟫_ℂ := by
  rw [group_average,← (dynamics k).identify.inner_map_map,reduced_identify,reduced_identify]

theorem reduced_kernel :
    LinearMap.ker (reduced k u r) = constraints u r ⊔ LinearMap.range (constraint u r k) := by
  rw [← eta_kernel]
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← reduced_identify]
  exact ((dynamics k).identify.map_eq_zero_iff).symm

theorem reduced_constraint (p : Test u) : reduced k u r (constraint u r k p) = 0 := by
  apply (dynamics k).identify.injective
  rw [map_zero,reduced_identify,eta_constraint]

theorem packet_prediction (p : Test u) (τ b : ℝ) :
    ‖detector k τ b (reduced k u r p)‖^2 =
      ‖⟪ray b,rotate (k*τ) (eta u r k p)⟫_ℂ‖^2 := by
  rw [← (read k τ).norm_map,detector_read,read_apply,reduced_identify,reference_apply,
    norm_smul,ray_norm,mul_one]

#print axioms reduced_inner
#print axioms reduced_kernel
#print axioms reduced_constraint
#print axioms reduced_dense
#print axioms packet_prediction
#print axioms generator_packet
#print axioms generator_selfadjoint
#print axioms graph_dense
#print axioms overlap_integrable
#print axioms eta_joint
#print axioms eta_kernel
#print axioms different_kernel
#print axioms polynomialQuotient
#print axioms amplitude_rate
#print axioms variance_obstruction
#print axioms signed_readout
#print axioms rephase_action
#print axioms calibrated_rate
end ADM.Quantum.GravJoint.Rig

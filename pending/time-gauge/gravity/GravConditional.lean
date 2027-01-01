import GravConditionalCalibration
import GravConditionalEntangled
import GravConditionalResidual
import GravConditionalWeak

/-! # Conditional evolution in the normalizable joint Hilbert space

The clock and the Chern coordinate are independent for every slope when
measured diagonally. Coherent reference projections detect the prepared
phase correlation. A separate stationary sum equation has no nonzero
normalizable solutions, even after graph closure.
-/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

theorem domain_and_defect (u : Interaction) (r : Stationary.Critical u) (k : ℝ) :
    ‖state k‖ = 1 ∧
    (state k,momentumState k) ∈ Rate.graph u r ∧
    Rate.thetaGraph (state k) (thetaState k) ∧
    Rate.varianceGraph (state k) (varianceState k) ∧
    momentumState k + (k:ℂ) • thetaState k +
      (Complex.I * (3/4:ℂ)) • (state k - varianceState k) = 0 ∧
    ‖momentumState k + (k:ℂ) • thetaState k‖ = 3/4 :=
  ⟨state_normalized k,momentum_graph u r k,theta_graph k,variance_graph k,
    balance k,residual_norm k⟩

#print axioms domain_and_defect
#print axioms test_approximation
#print axioms conditional
#print axioms independent
#print axioms calibrated
#print axioms finite_separation
#print axioms product_iff
#print axioms distinct_states
#print axioms no_normalizable_eigenvector
#print axioms weak_zero
end ADM.Quantum.GravJoint.Conditional

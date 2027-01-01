import SliceFluxSecond

/-! # The mixed Hessian cancels including the inverse of the moving flux -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
theorem grad_add (i : I) (F G : Data) :
    grad i (F+G) = grad i F + grad i G := by
  apply Prod.ext <;> funext j k <;> simp [grad,dT]

theorem curl_add (F G : Data) :
    curlOp (F+G) = curlOp F + curlOp G := by
  simp only [curlOp,map_add,grad_add,Finset.sum_add_distrib]

theorem inverse_add (h : Spacelike T) (F G : Data) :
    inverseAt T (F+G) = inverseAt T F + inverseAt T G := by
  apply gate_injective h
  simp only [inverseAt_eq h,map_add,gate_solve]

theorem inverse_sub (h : Spacelike T) (F G : Data) :
    inverseAt T (F-G) = inverseAt T F - inverseAt T G := by
  apply gate_injective h
  simp only [inverseAt_eq h,map_sub,gate_solve]

theorem inverse_tangent (h : Spacelike T) (N : R) (F D : Data) :
    inverseAt T (tangentDensity T N F D) =
      invRate T N F D + N • inverseAt T (curlOp (inverseAt T F)) := by
  unfold tangentDensity invRate
  rw [curl_mul,← add_assoc,inverse_add h]
  simp only [inverseAt_eq h,solve_mul]

theorem swap_test (h : Spacelike T) (M N B : R) (F D E J K : Data) :
    secondTest T M N B F D E J - secondTest T N M B F E D K = J - K := by
  unfold secondTest
  conv_lhs => lhs; rw [tangentDensity,inverse_tangent h,smul_add M,smul_smul M N,mul_comm M N]
  conv_lhs => rhs; rw [tangentDensity,inverse_tangent h,smul_add N,smul_smul N M]
  simp only [curl_add]
  abel
#print axioms grad_add
#print axioms curl_add
#print axioms inverse_add
#print axioms inverse_sub
#print axioms inverse_tangent
#print axioms swap_test

end ADM.Slice.GraphFlux

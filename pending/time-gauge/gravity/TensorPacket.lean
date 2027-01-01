import TensorPacketSource

/-! # All proper-lapse residual coefficients of the gravitational packet

The residual operator is L + x T + x² J + x³ K. These equalities
hold in the actual polynomial domain, coefficient by coefficient.
No assertion of summability at nonzero x enters the proof. -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Retarded
open Finset
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


variable (c : ℝ) (N : R)

theorem packet_residual_zero : lin c N (packet c 0) = 0 := by
  rw [packet_zero,lin,LinearMap.smul_apply,gravK_mul,smul_zero]

theorem packet_residual_one (hc : c ≠ 0) :
    lin c N (packet c 1) + pairOp c N (packet c 0) = 0 := by
  rw [packet_linear,Finset.Nat.antidiagonal_zero,sum_singleton,pairOp,
    ← LinearMap.add_apply,← map_add,linear_zero c N hc,map_zero,LinearMap.zero_apply]

private theorem strip_first (hc : c ≠ 0) (n : ℕ) :
    lin c N (packet c (n+2)) + pairOp c N (packet c (n+1)) =
      ∑ i ∈ antidiagonal n, M (linearSource c N (i.1+1)) (packet c i.2) := by
  rw [packet_linear,Finset.Nat.sum_antidiagonal_succ,add_right_comm,pairOp,
    ← LinearMap.add_apply,← map_add,linear_zero c N hc,map_zero,LinearMap.zero_apply,zero_add]

private theorem cross_seed : crossOp c N (packet c 0) = 0 := by
  rw [packet_zero,crossOp,LinearMap.smul_apply]
  change Complex.I • br (gravK N) (mult (rep (correction c 0))) seed = 0
  rw [gravK_mul,smul_zero]

theorem packet_residual_two (hc : c ≠ 0) :
    lin c N (packet c 2) + pairOp c N (packet c 1) + crossOp c N (packet c 0) = 0 := by
  rw [strip_first c N hc 0,Finset.Nat.antidiagonal_zero,sum_singleton,
    linear_one,map_zero,LinearMap.zero_apply,cross_seed,zero_add]

theorem packet_residual (hc : c ≠ 0) (n : ℕ) :
    lin c N (packet c (n+3)) + pairOp c N (packet c (n+2)) +
      crossOp c N (packet c (n+1)) + gravK N (packet c n) = 0 := by
  rw [strip_first c N hc (n+1),Finset.Nat.sum_antidiagonal_succ,linear_one,
    map_zero,LinearMap.zero_apply,zero_add,packet_cross,packet_kinetic,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [←LinearMap.add_apply,←LinearMap.add_apply,←map_add,←map_add,source_zero c N hc,
    map_zero,LinearMap.zero_apply]

#print axioms packet_residual_zero
#print axioms packet_residual_one
#print axioms packet_residual_two
#print axioms packet_residual
end ADM.Quantum.Response.Order.TensorSeries

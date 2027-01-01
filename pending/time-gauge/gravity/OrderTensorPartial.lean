import OrderTensorRaise

/-! # Exact boundary terms for a finite metric wave -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

open Family
variable {B : Theory} {n k l : ℤ} {p q : Wave}

variable (c : ℝ)

def partialWave (j : ℕ) := ∑ k ∈ Finset.range (j+1), packet c k

theorem partial_zero : partialWave c 0 = packet c 0 := by simp [partialWave]

theorem partial_next (j : ℕ) : partialWave c (j+1) = partialWave c j + packet c (j+1) := by
  unfold partialWave
  rw [Finset.sum_range_succ]

def edge (j : ℕ) :=
  pairOp c 1 (packet c j) + crossOp c 1 (packet c j) + gravK 1 (packet c j)
def penultimate (j : ℕ) := crossOp c 1 (packet c j) + gravK 1 (packet c j)

theorem compare_at (j : ℕ) :
    compareOp c 1 (packet c j) = lin c 1 (packet c j) + edge c j := by
  rw [compareOp,edge,LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply]
  abel

theorem tail_zero : compareOp c 1 (partialWave c 0) = edge c 0 := by
  rw [partial_zero,compare_at,packet_residual_zero,zero_add]

variable (hc : c ≠ 0)
include hc

theorem tail_one : compareOp c 1 (partialWave c 1) = edge c 1 + penultimate c 0 := by
  have e := eq_neg_of_add_eq_zero_left (packet_residual_one c 1 hc)
  rw [partial_next c 0,map_add,tail_zero,compare_at,e,edge,edge,penultimate]
  abel

theorem truncation (j : ℕ) :
    compareOp c 1 (partialWave c (j+2)) =
      edge c (j+2) + penultimate c (j+1) + gravK 1 (packet c j) := by
  induction j with
  | zero =>
    have e : lin c 1 (packet c 2) = -(pairOp c 1 (packet c 1) + crossOp c 1 (packet c 0)) :=
      eq_neg_of_add_eq_zero_left (by rw [←add_assoc]; exact packet_residual_two c 1 hc)
    rw [partial_next c 1,map_add,tail_one c hc,compare_at,e]
    unfold edge penultimate
    abel
  | succ j ih =>
    have e : lin c 1 (packet c (j+3)) = -(pairOp c 1 (packet c (j+2)) +
        crossOp c 1 (packet c (j+1)) + gravK 1 (packet c j)) :=
      eq_neg_of_add_eq_zero_left (by rw [←add_assoc,←add_assoc]; exact packet_residual c 1 hc j)
    rw [partial_next c (j+2),map_add,ih,compare_at,e]
    unfold edge penultimate
    abel

#print axioms partial_next
#print axioms truncation

end TensorSeries
end Order

end ADM.Quantum.Response

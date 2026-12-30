import OrderTensorPartial
import OrderTensorProjection

/-! # Prefix sums solve the metric recursion to the required order -/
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

theorem late_edge (j : ℕ) : Later (2*(j:ℤ)+2) (edge c j) := by
  have h := packet_degree c j
  exact ((Later.term (le_refl _) (a_pair c 1 h)).add
    (Later.term (by omega) (a_cross c 1 h))).add (Later.term (by omega) (a_K 1 h))

theorem late_penultimate (j : ℕ) : Later (2*(j:ℤ)+4) (penultimate c j) := by
  have h := packet_degree c j
  exact (Later.term (le_refl _) (a_cross c 1 h)).add (Later.term (by omega) (a_K 1 h))

theorem partial_later (hc : c ≠ 0) (j : ℕ) :
    Later (2*(j:ℤ)+2) (compareOp c 1 (partialWave c j)) := by
  match j with
  | 0 => rw [tail_zero]; exact late_edge _ _
  | 1 =>
    rw [tail_one c hc]
    exact (late_edge c 1).add ((late_penultimate c 0).lower (by omega))
  | j+2 =>
    rw [truncation c hc]
    exact ((late_edge c (j+2)).add ((late_penultimate c (j+1)).lower (by omega))).add
      (Later.term (by omega) (a_K 1 (packet_degree c j)))

def front (i : ℕ) := partialWave c ((i+1)/2)

theorem front_later (hc : c ≠ 0) (i : ℕ) :
    Later (degree i) (compareOp c 1 (front c i)) :=
  (partial_later c hc _).lower (by unfold degree; omega)

theorem front_step (i : ℕ) : Weight (degree i) (front c i - front c (i+1)) := by
  unfold front
  by_cases h : (i+1+1)/2 = (i+1)/2
  · rw [h,sub_self]; exact zero_weight _
  · rw [show (i+1+1)/2 = (i+1)/2+1 by omega,partial_next,
      show ∀ a b : Wave, a - (a+b) = 0 - b by intros; abel]
    refine weight_sub (zero_weight _) ?_
    rw [show degree i = 2*((((i+1)/2+1:ℕ)):ℤ) by unfold degree; omega]
    exact packet_degree _ _

#print axioms partial_later
#print axioms front_later
#print axioms front_step

end TensorSeries
end Order

end ADM.Quantum.Response

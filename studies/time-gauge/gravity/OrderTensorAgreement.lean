import OrderTensorPrefix
import OrderFamilyRecover

/-! # The scalar-zero part of every interacting ground prefix is fixed -/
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

variable {f : ℕ → Family.E}

theorem agree_aux (h : Family.Series (restricted B) (constantWave seed) f) (i : ℕ) :
    f i 0 - front B.c i ∈ away := by
  induction i with
  | zero =>
    rw [h.origin,show front B.c 0 = seed from (partial_zero _).trans (packet_zero _)]
    change seed - seed ∈ away
    rw [sub_self]
    exact away.zero_mem
  | succ i ih =>
    have v : Visible (degree i)
        ((f i 0 - front B.c i) - (f (i+1) 0 - front B.c (i+1))) := by
      rw [sub_sub_sub_comm]
      exact (block_visible (h.step i).toBlock).sub (.of_weight (front_step B.c i))
    have e : Later (degree i+1) (compareOp B.c 1 (f (i+1) 0 - front B.c (i+1))) := by
      rw [← deg_succ,map_sub]
      exact (residual_later (h.solves (i+1))).sub (front_later B.c (Lifted.branch_ne B) (i+1))
    have a := v.kernel (B := B) (deg_pos i) (by
      rw [map_sub]
      exact (Later.discard (away_compare B 1 ih)).sub e)
    simpa only [sub_sub_cancel] using away.sub_mem ih a

theorem agree (P : Lifted B) (i : ℕ) : P.f i 0 - front B.c i ∈ away := by
  obtain ⟨g,h⟩ := (restricted_holds B).series
  have e := P.base.unique (loosen_series h) (by rw [sub_self]; exact (ground B).null.zero_mem) i
  rw [ground_null_iff,Pi.sub_apply,sub_eq_zero] at e
  rw [e]
  exact agree_aux h i

theorem agree_zero (P : Lifted B) (i : ℕ) (z : Q) (hz : phi z = 0) :
    (P.f i 0).val z = (front B.c i).val z := by
  have h : Retarded.fixed z 0 = z := by
    simpa only [rescalar,hz,smul_zero] using rescalar_zero z
  have e := away_zero (agree P i) z
  rw [h] at e
  exact sub_eq_zero.mp e

#print axioms agree_aux
#print axioms agree
#print axioms agree_zero

end TensorSeries
end Order

end ADM.Quantum.Response

import OrderTensorRaise
import OrderTensorSector

/-! # Projecting the interacting series into metric grades -/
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

variable {v : Family.E}

theorem pure_visible (h : Family.Pure (restricted B) n l v) : Visible n (v 0) := by
  have e : Eigen pre (-1/3) n (v 0) := by
    have e := (h.atIndex 0).1
    rw [show (restricted B).base 0 = 0 from Family.ground_base B 0,zero_add] at e
    exact e
  have f := (h.atIndex 0).2
  by_cases hl : l = 0
  · apply Visible.of_weight
    intro t
    rw [geo,Module.End.mul_apply,e t,map_smul,f t,hl,char_const,one_smul]
  · apply Visible.of_away
    have a := safe_spin_sub 1 (h.mem 0)
    rw [f 1,show ∀ a : ℂ, a • (v 0) - v 0 = (a-1) • v 0 by intro; module] at a
    have k : character 1 l 1 - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      simpa only [char_const] using (char_distinct (by norm_num : (1:ℝ) ≠ 0) hl)
    simpa only [inv_smul_smul₀ k] using away.smul_mem (character 1 l 1 - 1)⁻¹ a

theorem block_visible (h : Block (restricted B) n v) : Visible n (v 0) := by
  refine h.split (M := fun w => Visible n (w 0)) (Visible.of_weight (zero_weight _))
    (fun a b => a.add b) (fun _ _ e => pure_visible e)

theorem small_later (h : Family.Small (restricted B) n v) : Later n (v 0) := by
  induction h with
  | discard e =>
    rw [(ground_null_iff B _).mp (loosen_null e)]
    exact Later.discard away.zero_mem
  | term d e => exact (block_visible e).later d
  | add _ _ a b => exact a.add b

theorem residual_later (h : Holds (restricted B) n v) :
    Later n (compareOp B.c 1 (v 0)) := by
  have e := small_later (h.error 1)
  rw [act_at] at e
  have a := (metric_normal B 1).diff (h.terms.small.mem 0)
  simpa only [sub_sub_cancel] using e.sub (Later.discard a)

#print axioms pure_visible
#print axioms block_visible
#print axioms small_later
#print axioms residual_later

end TensorSeries
end Order

end ADM.Quantum.Response

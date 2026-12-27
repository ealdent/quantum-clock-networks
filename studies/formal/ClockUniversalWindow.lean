import Formal.ClockUniversalRead

/-!
The initial cell always has the same last flag and
pointer. Any effect confined to that window has identical
initial matrix elements for every dial pair.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (A B : Family (ZMod d) X) (p : Choice d)
theorem start_window (q : Choice d) (a b : Bool) (z : X × X) :
    Flag.part (cell A B p start) q a b z =
      if q=p ∧ a=false ∧ b=false then (offsets A B).vec 0 z • Flag.idle d else 0 := by
  funext j
  rcases j with ⟨c,k⟩
  cases a <;> cases b <;> cases c <;> by_cases h : q=p <;>
    simp [h,Flag.part,cell,Offset.start,answer,signal,Offset.attach,lag,valid,Offset.record,
      Flag.idle,Flag.packet]

theorem window_value (M : Operator (Flag.Window d)) :
    dot (cell A B p start) (Flag.lift M X (cell A B p start)) =
      dot (Flag.idle d) (M (Flag.idle d)) := by
  rw [Flag.inner_partition,sum_eq_single p]
  · have e : ∑ z, Complex.normSq ((offsets A B).vec 0 z) = 1 := by
      apply Complex.ofReal_injective
      exact (dot_self _).symm.trans (((offsets A B).orth 0 0).trans (by simp))
    have a : ∀ u : Flag.Window d → ℂ, dot 0 u = 0 := by simp [dot]
    simp only [Fintype.sum_bool,Flag.local_action,start_window,eq_self,true_and,
      Bool.true_eq_false,false_and,if_false,if_true,a,sum_const_zero,zero_add,
      map_smul,dot_scale_l,dot_scale_r,← mul_assoc,Complex.mul_conj,
      ← sum_mul,← Complex.ofReal_sum,e,Complex.ofReal_one,one_mul]
  · intro q _ h
    simp [start_window,h,dot]
  simp

end ClockNetwork.Universal

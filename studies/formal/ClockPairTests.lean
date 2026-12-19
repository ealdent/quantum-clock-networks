import Formal.ClockOrderResult

/-!
Regard the two products of lab measurements separately as reflections.
This gives a continuity bound for each score component, including inputs
outside the legal subspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (S : Split n)
omit [NeZero q] in
theorem reverse_twice : Function.Involutive (OrderBell.reverse (q:=q) S) := by
  intro z
  unfold OrderBell.reverse
  rw [OrderBell.commute S z,(flip_twice S false) (OrderBell.flip S true z),(flip_twice S true) z]

def Z : Bell.Block (Point n q) where
  a := parity S
  b _ := 0
  perm := id
  twice _ := rfl
  unit z := by simp [parity,mul_pow,sign_unit]
  fixed _ := rfl
  cancel _ := zero_mul _

def X : Bell.Block (Point n q) where
  a _ := 0
  b _ := 1
  perm := OrderBell.reverse S
  twice := reverse_twice S
  unit _ := by norm_num
  fixed _ := rfl
  cancel _ := by norm_num

open Readout
open scoped ComplexConjugate
variable (u v : Vector n q)

theorem observe_Z : Bell.avg (Bell.test (Z S)) u = signs S u := by
  rw [Bell.avg,dot,Complex.re_sum,signs]
  refine sum_congr rfl fun x _ => ?_
  change (conj (u x) * (Z S).op u x).re = _
  rw [Bell.Block.value]
  simp only [Z,Complex.ofReal_zero,zero_mul,add_zero,mul_left_comm (conj (u x)),
    mul_comm (conj (u x)) (u x),Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

theorem observe_X : Bell.avg (Bell.test (X S)) u = overlap S u := by
  rw [Bell.avg,dot,Complex.re_sum,OrderBell.overlap]
  refine sum_congr rfl fun x _ => ?_
  change (conj (u x) * (X S).op u x).re = _
  simp [Bell.Block.value,X]

theorem change (p : weight u = 1) (r : weight v = 1) (c : ℂ) :
    (signs S u - signs S v)^2 ≤ 4 * weight (u - c • v) ∧
    (overlap S u - overlap S v)^2 ≤ 4 * weight (u - c • v) := by
  rw [← observe_Z,← observe_Z,← observe_X,← observe_X]
  exact ⟨Bell.stable _ _ _ p r c,Bell.stable _ _ _ p r c⟩

end ClockNetwork.Layer

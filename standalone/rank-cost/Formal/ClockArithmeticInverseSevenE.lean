import Formal.ClockArithmeticSevenE

/-!
Recover the powers 1 through x^3 from the orbit differences
for f4 at p = 7, using k = 1.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 7]

set_option maxHeartbeats 720000 in
theorem inverseSevenE :
    ∃ W : Matrix (Fin 4) (Fin 4) R, ∀ x : R, poly x 4 = 0 →
    ∀ j : Fin 4, ∑ a, W j a * rowAt 7 1 a.val x = x ^ j.val := by
  refine ⟨!![1, 0, 0, 0;
            1, 1, 3, -2;
            -1, 2, 1, -1;
            -2, 1, -3, 0], ?_⟩
  intro x e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  have q0 : rowAt 7 1 0 x = 1 := rfl
  have q1 : rowAt 7 1 1 x = -x^3 - x^2 - 3*x := by
    change power 7 x 1 - power 7 x 0 = _
    rw [power7_4_1 x e,initial 7 x]
    ring
  have q2 : rowAt 7 1 2 x = 4*x^3 + 2*x^2 - x - 3 := by
    change power 7 x 2 - power 7 x 1 = _
    rw [power7_4_2 x e,power7_4_1 x e]
    ring
  have q3 : rowAt 7 1 3 x = -5*x^3 - x^2 + 3 := by
    change power 7 x 3 - power 7 x 2 = _
    rw [power7_4_3 x e,power7_4_2 x e]
    ring
  intro j
  fin_cases j <;> simp [Fin.sum_univ_succ,q0,q1,q2,q3]
  · linear_combination (3*x^3 + x^2 - x - 2) * z
  · linear_combination (x^3 - x - 1) * z
  · linear_combination (-2*x^3 - x^2 + 1) * z

end ClockNetwork.Arithmetic

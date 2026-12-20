import Formal.ClockArithmeticElevenD

/-!
Recover the powers 1 through x^4 from the orbit differences
for f3 at p = 11, using k = 6.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 11]

set_option maxHeartbeats 720000 in
theorem inverseElevenD :
    ∃ W : Matrix (Fin 5) (Fin 5) R, ∀ x : R, poly x 3 = 0 →
    ∀ j : Fin 5, ∑ a, W j a * rowAt 11 6 a.val x = x ^ j.val := by
  refine ⟨!![1, 0, 0, 0, 0;
            -4, -3, -5, 4, 2;
            1, 4, -2, 5, -3;
            -4, 0, -1, 4, -3;
            1, 4, 4, 1, 2], ?_⟩
  intro x e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  have p6 : power 11 x 6 = -x^4 + 3*x^3 + x^2 - 3*x - 4 :=
    (again (repeat_power (power11_3_5 x e) 1) 1).trans (power11_3_1 x e)
  have p7 : power 11 x 7 = -5*x^4 + 4*x^3 + 2*x^2 + 4*x - 2 :=
    (again (repeat_power (power11_3_5 x e) 1) 2).trans (power11_3_2 x e)
  have p8 : power 11 x 8 = -5*x^4 + 3*x^3 + 5*x :=
    (again (repeat_power (power11_3_5 x e) 1) 3).trans (power11_3_3 x e)
  have p9 : power 11 x 9 = x^3 - 3*x^2 + 4*x - 3 :=
    (again (repeat_power (power11_3_5 x e) 1) 4).trans (power11_3_4 x e)
  have q0 : rowAt 11 6 0 x = 1 := rfl
  have q1 : rowAt 11 6 1 x = -x^4 + 3*x^3 + x^2 - 4*x - 4 := by
    change power 11 x 6 - power 11 x 0 = _
    rw [p6,initial 11 x]
    ring
  have q2 : rowAt 11 6 2 x = -4*x^4 + x^3 + x^2 + 7*x + 2 := by
    change power 11 x 7 - power 11 x 1 = _
    rw [p7,power11_3_1 x e]
    ring
  have q3 : rowAt 11 6 3 x = -x^3 - 2*x^2 + x + 2 := by
    change power 11 x 8 - power 11 x 2 = _
    rw [p8,power11_3_2 x e]
    ring
  have q4 : rowAt 11 6 4 x = 5*x^4 - 2*x^3 - 3*x^2 - x - 3 := by
    change power 11 x 9 - power 11 x 3 = _
    rw [p9,power11_3_3 x e]
    ring
  intro j
  fin_cases j <;> simp [Fin.sum_univ_succ,q0,q1,q2,q3,q4]
  · linear_combination (3*x^4 - 2*x^3 - 2*x^2 - 2*x) * z
  · linear_combination (-x^4 + x^3 - 2*x) * z
  · linear_combination (1 - x^4) * z
  · linear_combination (-x^4 + x^3 + x - 1) * z

end ClockNetwork.Arithmetic

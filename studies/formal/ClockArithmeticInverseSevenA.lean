import Formal.ClockArithmeticSevenA

/-!
Recover the powers 1 through x^2 from the orbit differences
for f0 at p = 7, using k = 4.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 7]

set_option maxHeartbeats 720000 in
theorem inverseSevenA :
    ∃ W : Matrix (Fin 3) (Fin 3) R, ∀ x : R, poly x 0 = 0 →
    ∀ j : Fin 3, ∑ a, W j a * rowAt 7 4 a.val x = x ^ j.val := by
  refine ⟨!![1, 0, 0;
            -2, -3, 2;
            0, 3, -3], ?_⟩
  intro x e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  have p4 : power 7 x 4 = -3*x^2 - 2 :=
    (again (repeat_power (power7_0_3 x e) 1) 1).trans (power7_0_1 x e)
  have p5 : power 7 x 5 = 3*x^2 - x + 3 :=
    (again (repeat_power (power7_0_3 x e) 1) 2).trans (power7_0_2 x e)
  have q0 : rowAt 7 4 0 x = 1 := rfl
  have q1 : rowAt 7 4 1 x = -3*x^2 - x - 2 := by
    change power 7 x 4 - power 7 x 0 = _
    rw [p4,initial 7 x]
    ring
  have q2 : rowAt 7 4 2 x = 6*x^2 - x + 5 := by
    change power 7 x 5 - power 7 x 1 = _
    rw [p5,power7_0_1 x e]
    ring
  intro j
  fin_cases j <;> simp [Fin.sum_univ_succ,q0,q1,q2]
  · linear_combination (3*x^2 + 2) * z
  · linear_combination (-4*x^2 - 3) * z

end ClockNetwork.Arithmetic

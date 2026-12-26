import Formal.ClockArithmeticNineteenB

/-!
Recover the powers 1 through x^2 from the orbit differences
for f1 at p = 19, using k = 10.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 19]

set_option maxHeartbeats 720000 in
theorem inverseNineteenB :
    ∃ W : Matrix (Fin 3) (Fin 3) R, ∀ x : R, poly x 1 = 0 →
    ∀ j : Fin 3, ∑ a, W j a * rowAt 19 10 a.val x = x ^ j.val := by
  refine ⟨!![1, 0, 0;
            9, -7, 6;
            -2, -7, -2], ?_⟩
  intro x e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  have p10 : power 19 x 10 = 6*x^2 + 3*x - 6 :=
    (again (repeat_power (power19_1_3 x e) 3) 1).trans (power19_1_1 x e)
  have p11 : power 19 x 11 = -6*x^2 - 4*x - 5 :=
    (again (repeat_power (power19_1_3 x e) 3) 2).trans (power19_1_2 x e)
  have q0 : rowAt 19 10 0 x = 1 := rfl
  have q1 : rowAt 19 10 1 x = 6*x^2 + 2*x - 6 := by
    change power 19 x 10 - power 19 x 0 = _
    rw [p10,initial 19 x]
    ring
  have q2 : rowAt 19 10 2 x = -12*x^2 - 7*x + 1 := by
    change power 19 x 11 - power 19 x 1 = _
    rw [p11,power19_1_1 x e]
    ring
  intro j
  fin_cases j <;> simp [Fin.sum_univ_succ,q0,q1,q2]
  · linear_combination (-6*x^2 - 3*x + 3) * z
  · linear_combination (2 - x^2) * z

end ClockNetwork.Arithmetic

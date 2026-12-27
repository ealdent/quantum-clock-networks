import Formal.ClockArithmeticNineteenC

/-!
Recover the powers 1 through x^4 from the orbit differences
for f2 at p = 19, using k = 2.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 19]

set_option maxHeartbeats 720000 in
theorem inverseNineteenC :
    ∃ W : Matrix (Fin 5) (Fin 5) R, ∀ x : R, poly x 2 = 0 →
    ∀ j : Fin 5, ∑ a, W j a * rowAt 19 2 a.val x = x ^ j.val := by
  refine ⟨!![1, 0, 0, 0, 0;
            -9, -8, 4, -4, 8;
            -3, 8, 5, -5, 6;
            7, -8, 2, -6, -3;
            0, 5, 2, 3, 6], ?_⟩
  intro x e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  have q0 : rowAt 19 2 0 x = 1 := rfl
  have q1 : rowAt 19 2 1 x = -4*x^4 - 5*x^3 + 2*x^2 + 2*x + 2 := by
    change power 19 x 2 - power 19 x 0 = _
    rw [power19_2_2 x e,initial 19 x]
    ring
  have q2 : rowAt 19 2 2 x = -3*x^4 - 4*x^3 - 13*x^2 + x - 2 := by
    change power 19 x 3 - power 19 x 1 = _
    rw [power19_2_3 x e,power19_2_1 x e]
    ring
  have q3 : rowAt 19 2 3 x = 7*x^4 - x^3 - 9*x^2 - 6*x + 2 := by
    change power 19 x 4 - power 19 x 2 = _
    rw [power19_2_4 x e,power19_2_2 x e]
    ring
  have q4 : rowAt 19 2 4 x = x^4 + 6*x^3 + 4*x^2 + x - 2 := by
    change power 19 x 5 - power 19 x 3 = _
    rw [power19_2_5 x e,power19_2_3 x e]
    ring
  intro j
  fin_cases j <;> simp [Fin.sum_univ_succ,q0,q1,q2,q3,q4]
  · linear_combination (4*x^3 + x - 3) * z
  · linear_combination (-4*x^4 - x^3 + x^2 + 3*x - 1) * z
  · linear_combination (-x^4 + x^3 + x - 1) * z
  · linear_combination (-x^2) * z

end ClockNetwork.Arithmetic

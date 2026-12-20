import Formal.ClockArithmeticElevenF

/-!
Recover the powers 1 through x^2 from the orbit differences
for f5 at p = 11, using k = 2.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 11]

set_option maxHeartbeats 720000 in
theorem inverseElevenF :
    ∃ W : Matrix (Fin 3) (Fin 3) R, ∀ x : R, poly x 5 = 0 →
    ∀ j : Fin 3, ∑ a, W j a * rowAt 11 2 a.val x = x ^ j.val := by
  refine ⟨!![1, 0, 0;
            -1, -4, 4;
            -2, 4, 3], ?_⟩
  intro x e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  have q0 : rowAt 11 2 0 x = 1 := rfl
  have q1 : rowAt 11 2 1 x = -3*x^2 - 6*x - 1 := by
    change power 11 x 2 - power 11 x 0 = _
    rw [power11_5_2 x e,initial 11 x]
    ring
  have q2 : rowAt 11 2 2 x = -3*x^2 - 3*x + 2 := by
    change power 11 x 3 - power 11 x 1 = _
    rw [power11_5_3 x e,power11_5_1 x e]
    ring
  intro j
  fin_cases j <;> simp [Fin.sum_univ_succ,q0,q1,q2]
  · linear_combination (x + 1) * z
  · linear_combination (-2*x^2 - 3*x) * z

end ClockNetwork.Arithmetic

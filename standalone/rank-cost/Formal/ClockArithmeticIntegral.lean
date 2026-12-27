import Formal.ClockArithmeticTest

/-!
Every nonlinear eigenvalue is an algebraic integer. The same
calculation works for any image where the polynomial vanishes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

set_option maxHeartbeats 1100000 in
theorem monic (i : Fin 6) : Monic (poly (X : ℤ[X]) i) := by
  fin_cases i <;> norm_num [poly] <;> monicity <;> decide

theorem integral {R : Type} [CommRing R] {x : R} {i : Fin 6}
    (r : poly x i = 0) : IsIntegral ℤ x := by
  refine ⟨poly X i,monic i,?_⟩
  rw [← aeval_def]
  change (aeval x).toRingHom (poly X i) = 0
  rw [natural]
  exact (by simpa using r : poly ((aeval x : ℤ[X] →ₐ[ℤ] R).toRingHom X) i = 0)

end ClockNetwork.Arithmetic

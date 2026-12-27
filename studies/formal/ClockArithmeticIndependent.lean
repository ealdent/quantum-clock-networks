import Formal.ClockArithmeticCoefficients

/-!
All 18 transition energies are independent over the integers.
No numerical threshold or assumption about algebraic degree remains.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open Storage

set_option maxHeartbeats 1200000 in
theorem independent : Independent gaps := by
  intro z e
  obtain ⟨a,b,c,d,f,g,q⟩ := (all_relations _ _ _ _ _ _ _).mp (expand z e)
  have t : (∀ j, coeff0 z j = coeff0 z 0) ∧
      (∀ j, coeff1 z j = coeff1 z 0) ∧
      (∀ j, coeff2 z j = coeff2 z 0) ∧
      (∀ j, coeff3 z j = coeff3 z 0) ∧
      (∀ j, coeff4 z j = coeff4 z 0) ∧
      (∀ j, coeff5 z j = coeff5 z 0) :=
    ⟨fun j => a j 0,fun j => b j 0,fun j => c j 0,fun j => d j 0,fun j => f j 0,fun j => g j 0⟩
  simp [traceSum,coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,Fin.forall_fin_succ] at t q ⊢
  omega

end ClockNetwork.Arithmetic

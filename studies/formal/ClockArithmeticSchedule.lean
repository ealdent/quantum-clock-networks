import Formal.ClockArithmeticTest
import Formal.ClockArithmeticInverseSevenA
import Formal.ClockArithmeticSevenB
import Formal.ClockArithmeticSevenC
import Formal.ClockArithmeticSevenD
import Formal.ClockArithmeticInverseSevenE
import Formal.ClockArithmeticSevenF
import Formal.ClockArithmeticElevenB
import Formal.ClockArithmeticElevenC
import Formal.ClockArithmeticInverseElevenD
import Formal.ClockArithmeticElevenE
import Formal.ClockArithmeticInverseElevenF
import Formal.ClockArithmeticInverseNineteenB
import Formal.ClockArithmeticInverseNineteenC
import Formal.ClockArithmeticNineteenE

/-!
The order of elimination is A, D, F, B, C, E. Each test uses
just one prime and is independent of the choices at earlier steps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

theorem test0 : Test 0 3 7 4 [3,5,1,2,4] where
  good := by unfold Good;decide
  rank := fun _ _ _ => inverseSevenA
  rest := by
    intro R _ _ j hj x e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · exact loop 7 (power7_3_4 x e) (by decide)
    · exact loop 7 (power7_5_2 x e) (by decide)
    · exact loop 7 (power7_1_2 x e) (by decide)
    · exact loop 7 (power7_2_4 x e) (by decide)
    · exact loop 7 (power7_4_4 x e) (by decide)

theorem test3 : Test 3 5 11 6 [5,1,2,4] where
  good := by unfold Good;decide
  rank := fun _ _ _ => inverseElevenD
  rest := by
    intro R _ _ j hj x e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact loop 11 (power11_5_3 x e) (by decide)
    · exact loop 11 (power11_1_2 x e) (by decide)
    · exact loop 11 (power11_2_2 x e) (by decide)
    · exact loop 11 (power11_4_2 x e) (by decide)

theorem test5 : Test 5 3 11 2 [1,2,4] where
  good := by unfold Good;decide
  rank := fun _ _ _ => inverseElevenF
  rest := by
    intro R _ _ j hj x e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact loop 11 (power11_1_2 x e) (by decide)
    · exact loop 11 (power11_2_2 x e) (by decide)
    · exact loop 11 (power11_4_2 x e) (by decide)

theorem test1 : Test 1 3 19 10 [2,4] where
  good := by unfold Good;decide
  rank := fun _ _ _ => inverseNineteenB
  rest := by
    intro R _ _ j hj x e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact loop 19 (power19_2_5 x e) (by decide)
    · exact loop 19 (power19_4_2 x e) (by decide)

theorem test2 : Test 2 5 19 2 [4] where
  good := by unfold Good;decide
  rank := fun _ _ _ => inverseNineteenC
  rest := by
    intro R _ _ j hj x e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl
    · exact loop 19 (power19_4_2 x e) (by decide)

theorem test4 : Test 4 4 7 1 [] where
  good := by unfold Good;decide
  rank := fun _ _ _ => inverseSevenE
  rest := by
    intro R _ _ j hj x e
    simp only [List.not_mem_nil] at hj

end ClockNetwork.Arithmetic

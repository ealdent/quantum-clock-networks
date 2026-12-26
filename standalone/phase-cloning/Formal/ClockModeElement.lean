import Formal.ClockFiniteRate

/-!
Matrix elements of a density operator between selected modes.
These formulas use every physical coordinate in both sums.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

def element (a b : X → ℂ) (D : Twin X) :=
  ∑ y, (∑ x, conj (a x)*D x y)*b y

variable (a b : X → ℂ)

theorem row_sum (D : Twin X) : element a b D =
    ∑ x, conj (a x) * (∑ y, D x y * b y) := by
  simp only [element,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem pair_element (c d : ℂ) (D E : Twin X) :
    element a b (fun x y => c*D x y + d*E x y) =
    c * element a b D + d * element a b E := by
  simp only [element,sum_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pure_element (g h : X → ℂ) :
    element a b (projector g h) = dot a g * dot h b := by
  simp only [element,projector,dot,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem qubit_element (g h : X → ℂ) (z : ℂ) :
    element a b (state g h z) =
    (dot a g*dot g b + dot a h*dot h b + z*(dot a g*dot h b) +
     conj z*(dot a h*dot g b))/2 := by
  simp only [← pure_element,element,mul_sum,← sum_add_distrib,sum_div,sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold state
  ring

theorem read_coherence (M : Modes X) (z : ℂ) :
    element M.g M.h (state M.g M.h z) = z/2 := by
  rw [qubit_element,dot_self,dot_self,M.low,M.high,M.distinct,Complex.ofReal_one]
  ring

theorem no_coherence (M : Modes X) (z : ℂ) (h : dot M.g b = 0) (k : dot M.h b = 0) :
    element M.g b (state M.g M.h z) = 0 := by
  rw [qubit_element,h,k]
  ring

end ClockNetwork.Resonance

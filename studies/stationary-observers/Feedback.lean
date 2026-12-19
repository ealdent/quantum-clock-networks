import Std
/-!
A finite certificate for a binary root A and a lab B recording A.
In a difference of two divided eigenvector rows, the dependence on the
root amplitude ratio t is k + t*a + b/t. Independent local diagonal
controllers force this difference to separate in t and the B policy.
This file checks the linear eliminations after that reduction.
-/
open Lean.Grind Std
namespace Feedback
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem three_ratios (k a b p q r c : F)
    (h1 : k+a+b = p+c)
    (h2 : 2*k+4*a+b = 2*q+2*c)
    (h3 : 2*k+a+4*b = 2*r+2*c) :
    3*a = 4*q + 2*r - 6*p := by grind

theorem same_coefficient (k a b m d e p q r c f : F)
    (h1 : k+a+b = p+c) (h2 : 2*k+4*a+b = 2*q+2*c) (h3 : 2*k+a+4*b = 2*r+2*c)
    (g1 : m+d+e = p+f) (g2 : 2*m+4*d+e = 2*q+2*f) (g3 : 2*m+d+4*e = 2*r+2*f) :
    a = d := by
  have u := three_ratios _ _ _ _ _ _ _ h1 h2 h3
  have v := three_ratios _ _ _ _ _ _ _ g1 g2 g3
  grind

/-- The three positive unit vectors are (3,4)/5, (4,3)/5 and (5,12)/13. -/
theorem no_crossing (h g d : F) (e1 : 3*h+4*g = 5*d)
    (e2 : 4*h+3*g = 5*d) (e3 : 5*h+12*g = 13*d) : h=0 ∧ g=0 := by grind

/-- Combined 3 by 3 certificate. Multiply divided rows by the fixed,
positive amplitude of the B option at A=0. -/
theorem nine_tests (h g p q r : F) (k a b c : Fin 3 → F)
    (h1 : ∀ i, k i+a i+b i = p+c i)
    (h2 : ∀ i, 2*k i+4*a i+b i = 2*q+2*c i)
    (h3 : ∀ i, 2*k i+a i+4*b i = 2*r+2*c i)
    (e1 : 3*h+4*g = 5*a 0) (e2 : 4*h+3*g = 5*a 1)
    (e3 : 5*h+12*g = 13*a 2) : h=0 ∧ g=0 := by
  have eq (i : Fin 3) : a i = a 0 :=
    same_coefficient _ _ _ _ _ _ _ _ _ _ _ (h1 i) (h2 i) (h3 i) (h1 0) (h2 0) (h3 0)
  rw [eq 1] at e2
  rw [eq 2] at e3
  exact no_crossing _ _ _ e1 e2 e3

#print axioms three_ratios
#print axioms same_coefficient
#print axioms no_crossing
#print axioms nine_tests
end Feedback

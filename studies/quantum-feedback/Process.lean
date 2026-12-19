import Std
open Lean.Grind Std
namespace GroundProcess
/-- Noncommuting process terms: in any operator ring. -/
theorem pauli_square {R : Type} [Ring R] (a b : R) (aa : a*a=1) (bb : b*b=1)
    (anti : a*b= -(b*a)) : (a+b)*(a+b)=1+1 := by
  calc
    _ = a*a+b*b+(a*b+b*a) := by grind
    _ = _ := by rw [aa,bb,anti]; grind

theorem scaled_projection {R : Type} [Ring R] (x : R) (eq : x*x=1) :
    (1+x)*(1+x) = (1+x)+(1+x) := by
  calc
    _ = 1+x+x+x*x := by grind
    _ = _ := by rw [eq]; grind

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem first_lab_bound (a b : F) (ha : a ≤ 1) (hb : 2*b ≤ 1) :
    4*((a+b)/2) ≤ 3 := by
  have e : 4*((a+b)/2) = 2*a+2*b := by grind
  rw [e]; grind

theorem advantage (r : F) (r0 : 0 < r) (rsq : r*r=2) :
    3 < 4*((2+r)/4) := by
  have h : 1 < r := by
    apply Classical.byContradiction
    intro e
    have k := OrderedRing.mul_nonneg (show 0 ≤ 1-r by grind) (show 0 ≤ 1+r by grind)
    grind
  have e : 4*((2+r)/4) = 2+r := by grind
  rw [e]; grind

theorem clash (r : F) (rsq : r*r=2) :
    2*(1+(1/r)*(1/r))=3 ∧ 2*(1-(1/r)*(1/r))=1 := by
  have ne : r ≠ 0 := by grind
  grind

theorem bell (r : F) (h : 0 ≤ r) (eq : r*r=17) :
    (3/8)*(2*r/3)+2*(1-3/8) > 2 := by
  have h3 : 3 < r := by
    apply Classical.byContradiction
    intro e
    have k := OrderedRing.mul_nonneg (show 0 ≤ 3-r by grind) (show 0 ≤ 3+r by grind)
    grind
  have e : (3/8)*(2*r/3)+2*(1-3/8) = (5+r)/4 := by grind
  have f : 4*((5+r)/4) = 5+r := by grind
  rw [e]; grind

#print axioms pauli_square
#print axioms scaled_projection
#print axioms first_lab_bound
#print axioms advantage
#print axioms clash
#print axioms bell
end GroundProcess

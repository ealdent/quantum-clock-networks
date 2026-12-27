import Std
/-!
Noncommutative elimination and scalar energy estimates in Appendix E.
Finite spectral/trace results and the physical encoding are written proofs.
-/
open Lean.Grind Std
namespace PairSimulator
section Algebra
variable {R : Type} [Ring R]

theorem reflection_inverse (U : R) (h : U * U = 1) :
    (2-U)*(2+U) = 3 ∧ (2+U)*(2-U) = 3 := by
  have id : (2-U)*(2+U) = 4-U*U := by grind
  have rev : (2+U)*(2-U) = 4-U*U := by grind
  have eq : (4:R)-1=3 := by
    have test : 4-U*U=3+(1-U*U) := by grind
    rw [h] at test
    exact test.trans (by simp [AddCommGroup.sub_self,AddCommMonoid.add_zero])
  rw [id,rev,h]
  exact ⟨eq,eq⟩

/-- New diagonal and hopping corrections with common scale w/2 removed. -/
theorem paired_edge (U V : R) (h₁ : 3*V=2+U) (W : R) (h₂ : 3*W=2-U) :
    4-3*(V+W)=0 ∧ 0-3*(V-W) = -(2*U) := by
  have add : 3*(V+W) = 3*V+3*W := by grind
  have sub : 3*(V-W) = 3*V-3*W := by grind
  rw [add,sub,h₁,h₂]
  grind

/-- At an interior node, the Schur equation eliminates the new unknown. -/
theorem schur (A B C D E x y : R) (inv : E*D=1) (lower : C*x+D*y=0) :
    A*x+B*y = (A-B*E*C)*x := by
  have zero : E*(C*x+D*y) = 0 := by rw [lower,Semiring.mul_zero]
  have aux : E*(C*x+D*y)=E*C*x+E*D*y := by rw [Semiring.left_distrib,Semiring.mul_assoc E C,Semiring.mul_assoc E D]
  rw [aux,inv,Semiring.one_mul] at zero
  have hy : y = -(E*C*x) := by grind
  rw [hy]
  grind

/-- z = y + T*x. U represents T-adjoint. -/
theorem complete_square (x y z b c d t u : R)
    (hc : c = b + u*d*t)
    (hz : z = y + t*x) :
    c*x+u*d*y = b*x+u*d*z ∧ d*y+d*t*x = d*z := by
  rw [hc,hz]
  grind

/-- Path inverse recursion on the identity diagonal. -/
theorem unit_variance (P A B C : R) (id : P = 1) (innovation : C=1-A*B) :
    A*P*B+C=1 := by rw [id, innovation]; grind

#print axioms reflection_inverse
#print axioms paired_edge
#print axioms schur
#print axioms complete_square
#print axioms unit_variance
end Algebra

section Bounds
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

theorem ratio_bound {r t p : F} (diag : 2*r ≤ 3*p) (corner : p ≤ 2*t) :
    r ≤ 3*t := by grind

/-- x and z denote squared norms. -/
theorem codimension {x z s d f : F}
    (nn : 0 ≤ z) (nd : 0 ≤ d) (ds : d ≤ s)
    (norm : 1 ≤ 2*(x+z)) (energy : d*x+s*z ≤ f) : d ≤ 2*f := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left ds nn
  have b := OrderedRing.mul_le_mul_of_nonneg_left norm nd
  grind

theorem retained_gap {first second d : F} (trial : 4*first ≤ d)
    (bound : d ≤ 2*second) : d ≤ 4*(second-first) := by grind

/-- Inputs are the projected eigenvector estimate and a bound on leakage.
    q is the squared coupling size tau^2. -/
theorem reduced_error {q v d leakage factor err : F} (nd : 0 ≤ d)
    (leak : leakage ≤ 4*q) (res : d*factor ≤ 4*v*q)
    (trace : err ≤ factor+leakage) : d*err ≤ 4*q*(d+v) := by
  have l := OrderedRing.mul_le_mul_of_nonneg_left leak nd
  have t := OrderedRing.mul_le_mul_of_nonneg_left trace nd
  grind

theorem second_reduction {d e first second : F}
    (nonneg : 0 ≤ d) (ceiling : e ≤ d) (trial : 4*first ≤ 4*e+d)
    (secondBound : 4*(e+d) ≤ 5*second ∨ 2*d ≤ second) :
    7*d ≤ 20*(second-first) := by
  rcases secondBound with h|h <;> grind

#print axioms ratio_bound
#print axioms codimension
#print axioms retained_gap
#print axioms reduced_error
#print axioms second_reduction
end Bounds
end PairSimulator

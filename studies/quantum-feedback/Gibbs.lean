import Std
/-!
Finite Gibbs obstruction, algebraic part. The analytic inputs are the
thermal row bounds in F2, the norm estimates in F3 and positivity of the
least eigenvalue on the selected block. This file checks the exact
operator identities, independence cancellation, use of the other three
corners, and vanishing from the resulting family of inequalities.
-/
open Lean.Grind Std
namespace GibbsCorner

section Operators
variable {A : Type} [Ring A]

/-- P and S are word projections. X is the normalized added log weight.
The operators xr and xs here are scalar multiples of the identity. -/
theorem commutator (P S K X R xr xs : A)
    (eqn : (K+X)*R = R*(K+X)) (left : P*X = xr*P)
    (right : X*S = S*xs) (central : P*R*S*xs = xs*(P*R*S)) :
    P*(K*R-R*K)*S = (xs-xr)*(P*R*S) := by
  calc
    P*(K*R-R*K)*S = P*((K+X)*R-R*(K+X))*S + P*R*(X*S)-P*X*R*S := by grind
    _ = P*R*(S*xs) - xr*P*R*S := by rw [eqn,left,right]; grind
    _ = P*R*S*xs-xr*(P*R*S) := by grind
    _ = _ := by rw [central]; grind

theorem isolate (P S K R : A) :
    P*K*S*R*S = P*(K*R-R*K)*S + P*R*K*S - P*K*(1-S)*R*S := by grind
end Operators

section Numbers
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- d is a normalized energy difference between two words. The arbitrary
normalization at each corner cancels, then settings independence cancels
the mixed difference. -/
theorem mixed_zero {Y : Type} [CommRing Y] (a b c e : Bool → Y) (z d : Bool → Bool → Y)
    (law : ∀ i j, d i j = (a i + b j - z i j) - (c i + e j - z i j)) :
    d true true = d true false + d false true - d false false := by
  rw [law, law, law, law]
  grind

/-- w is the attenuating factor at the target corner, u is a square
root probability at a reference corner, and t bounds w / u. -/
theorem scaled (x w u B t : F) (wb : 0 ≤ w) (tb : 0 ≤ t)
    (bb : 0 ≤ B) (cmp : w ≤ t*u)
    (row : -B ≤ x*u ∧ x*u ≤ B) : -(B*t) ≤ x*w ∧ x*w ≤ B*t := by
  have t₁ := OrderedRing.mul_le_mul_of_nonneg_left row.1 tb
  have t₂ := OrderedRing.mul_le_mul_of_nonneg_left row.2 tb
  have bt := OrderedRing.mul_nonneg bb tb
  by_cases h : 0 ≤ x
  · have hi := OrderedRing.mul_le_mul_of_nonneg_left cmp h
    have lo := OrderedRing.mul_nonneg h wb
    grind
  · have nx : 0 ≤ -x := by grind
    have hi := OrderedRing.mul_le_mul_of_nonneg_left cmp nx
    have lo := OrderedRing.mul_nonneg nx wb
    grind

/-- Three reference corners bound the target potential difference even
when either energy diverges. x and y denote scalar log weights, u and v
the corresponding square root probabilities. -/
theorem four_settings (x y u v : Fin 3 → F) (D w B t : F)
    (wb : 0 ≤ w) (tb : 0 ≤ t) (bb : 0 ≤ B)
    (cmp : ∀ i, w ≤ t*u i ∧ w ≤ t*v i)
    (row : ∀ i, -B ≤ x i*u i ∧ x i*u i ≤ B)
    (col : ∀ i, -B ≤ y i*v i ∧ y i*v i ≤ B)
    (d : D = (x 0-y 0) + (x 1-y 1) - (x 2-y 2)) :
    -(6*B*t) ≤ D*w ∧ D*w ≤ 6*B*t := by
  have l (i : Fin 3) := scaled _ _ _ _ _ wb tb bb (cmp i).1 (row i)
  have r (i : Fin 3) := scaled _ _ _ _ _ wb tb bb (cmp i).2 (col i)
  have h₁ := l 0
  have h₂ := l 1
  have h₃ := l 2
  have h₄ := r 0
  have h₅ := r 1
  have h₆ := r 2
  rw [d]
  grind

/-- U is a bound on the two remainder terms combined.
The two alternatives allow either sign of the potential difference. -/
theorem block_estimate (s K D w B t U : F) (scaledD : -(6*B*t) ≤ D*w ∧ D*w ≤ 6*B*t)
    (bound : s*K ≤ D*w + U ∨ s*K ≤ -(D*w) + U) :
    s*K ≤ 6*B*t + U := by grind

theorem all_scales (K A : F) (k : 0 ≤ K) (a : 0 ≤ A)
    (h : ∀ t, 0 < t → K ≤ A*t) : K = 0 := by
  apply Classical.byContradiction
  intro ne
  have pos : 0 < K := by grind
  have den : 0 < A+1 := by grind
  have eq : (A+1)*(K/(A+1)) = K := by grind
  have z : 0 < K/(A+1) := by
    apply Classical.byContradiction
    intro neg
    have np := OrderedRing.mul_nonneg (show 0 ≤ A+1 by grind) (show 0 ≤ -(K/(A+1)) by grind)
    grind
  have step := h (K/(A+1)) z
  grind
end Numbers

#print axioms commutator
#print axioms isolate
#print axioms mixed_zero
#print axioms scaled
#print axioms four_settings
#print axioms block_estimate
#print axioms all_scales
end GibbsCorner

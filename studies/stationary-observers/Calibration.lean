import Std
/-!
The algebraic weight form of the internal probe test.
Here the two positive numbers per context can be multiplicities or exp(g) for its two options.
No logarithm, exponential or equilibrium postulate is formalized.
-/
open Lean.Grind Std
namespace Calibration
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem two_powers (a b c d : R) (h : a+b=c+d) (h2 : a*a+b*b=c*c+d*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have prod : (a-c)*(a-d)=0 := by
    have e : b = c+d-a := by grind
    rw [e] at h2
    grind
  grind

theorem single_insufficient : (1:Rat)+3=3/2+5/2 ∧
    (1:Rat)*1+3*3 ≠ 3/2*(3/2)+5/2*(5/2) := by decide +kernel

/-- A full-support baseline cancels out of the test on the untouched labels.
    z u is the sum of option weights divided by the number of options.
    norm is the overall normalizer. -/
theorem preserve_iff {U : Type} (p z : U → R) (norm : R)
    (supp : ∀ u, p u ≠ 0) (nz : norm ≠ 0) :
    (∀ u, p u * z u / norm = p u) ↔ (∀ u, z u = norm) := by
  constructor
  · intro e u
    have eqn := e u
    have np := supp u
    have step : p u * (z u - norm) = 0 := by grind
    rcases Field.of_mul_eq_zero step with h | h
    · contradiction
    · grind
  · intro eqn u
    rw [eqn u]
    grind

/-- A fixed score alignment is unique if every row separates its options. -/
theorem alignment_unique {M X Y : Type} (score : M → X → Y)
    (sep : ∀ m x y, score m x = score m y → x = y)
    (anchor : X → Y) (f g : M → X → X)
    (hf : ∀ m x, score m (f m x) = anchor x)
    (hg : ∀ m x, score m (g m x) = anchor x) : f = g := by
  funext m x
  exact sep m _ _ ((hf m x).trans (hg m x).symm)

#print axioms preserve_iff
#print axioms alignment_unique
#print axioms two_powers
#print axioms single_insufficient
end Calibration

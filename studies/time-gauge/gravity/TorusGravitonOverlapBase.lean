import TorusGravitonODEExact

/-! # Finite overlap with a squeezed pair -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open scoped ComplexConjugate

/-- Contract a square of matrix entries against the conjugate of the disk solution. -/
def overlap (L : ℕ) (z : ℂ) (X : ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range L, ∑ m ∈ Finset.range L,
    (((1 - ‖z‖^2 : ℝ) : ℂ) * z^n * conj z^m) * X n m

#print axioms overlap

end ADM.Quantum.Osgood.Pair

import TorusUnitaryGraph

/-! # Uniform convergence of exact unitary evolution in operator C¹ on compact intervals -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Set Filter
open scoped Topology InnerProductSpace NNReal ComplexConjugate
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

namespace Path
attribute [local instance] realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Arbitrary directed cutoffs, both endpoints in the interval.
The derivative is with respect to the final time, in operator norm. -/
theorem uniform_graph (A : Path E) (κ : ℝ) {α : Type} {l : Filter α} {a b : ℝ}
    (F : α → Path E) (h : ∀ ε > 0, ∀ᶠ i in l, ∀ r ∈ Icc a b, ‖(F i).H r - A.H r‖ < ε) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖(F i).U κ s t - A.U κ s t‖ +
        ‖deriv ((F i).U κ s) t - deriv (A.U κ s) t‖ < ε := by
  intro ε he
  filter_upwards [A.uniform κ F h (ε/2) (half_pos he),
    A.uniform_derivative κ F h (ε/2) (half_pos he)] with i hu hd
  intro s hs t ht
  exact (add_lt_add (hu s hs t ht) (hd s hs t ht)).trans_eq (add_halves ε)

#print axioms evolve
#print axioms solves_iff
#print axioms duhamel
#print axioms uniform_graph

end Path
end ADM.Quantum.TorusUnitary

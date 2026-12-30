import ParityCayleyDetermination

/-!
# Exact unitary evolution by convergent rational products

The original symmetric generator admits a parity-reversing time evolution.
It determines a unique unitary group exactly when the original Cayley input
is dense. Otherwise both opposite-sign extensions produce distinct groups
with the prescribed test-domain derivative and the same time reversal.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

namespace Data
variable [CompleteSpace E] (h : Data A P)

theorem flip_evolve_parity (t : ℝ) (x : E) :
    h.flip.evolve t (P x) = P (h.flip.evolve (-t) x) := by
  have he := h.flip.evolve_parity t x
  change h.flip.evolve t (-P x) = -P (h.flip.evolve (-t) x) at he
  rwa [map_neg, neg_inj] at he

theorem evolve_distinct (hd : ¬DenseRange (input A 1)) : h.evolve ≠ h.flip.evolve := by
  intro he
  apply h.distinct hd
  apply graph_maximal h.selfAdjoint h.flip.selfAdjoint
  rintro ⟨x,y⟩ hxy
  apply (h.flip.evolve_derivative_iff 0).mp
  rw [← he]
  exact h.evolve_derivative_of_graph 0 hxy

include h in
theorem evolve_unique_iff :
    (∃! V : ℝ → E ≃ₗᵢ[ℂ] E, Generates A V) ↔ DenseRange (input A 1) := by
  refine ⟨fun hu => ?_, fun hd => ⟨h.evolve, h.generates, fun _ g => h.evolve_unique hd g⟩⟩
  by_contra hd
  exact h.evolve_distinct hd (hu.unique h.generates h.flip.generates)

end Data

#print axioms Data.evolve_unique_iff
#print axioms Data.evolve_parity
#print axioms Data.flip_evolve_parity
#print axioms Data.evolve_continuous
#print axioms Data.evolve_derivative_iff
#print axioms Data.evolve_differentiable_iff
#print axioms Data.evolve_uniform
end ParityCayley

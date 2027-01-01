import ParityCayleyReflection

/-!
Inverse Cayley graph and self-adjointness in the sense of the Hilbert adjoint
of `LinearPMap`. Density excludes vertical vectors in the inverse graph.
Surjectivity of the unitary excludes any larger adjoint graph.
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

/-- The inverse Cayley transform of the scale-one reflection extension. -/
def op : LinearPMap ℂ E E := (inverseGraph (h.unitary 1)).toLinearPMap

theorem op_graph : h.op.graph = inverseGraph (h.unitary 1) := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x, y⟩ (hx : Matches (h.unitary 1) 1 x y) (hz : x = 0)
  subst x
  apply h.dense.eq_of_inner_left
  intro v
  rw [hx.symmetry (h.on_graph 1 v) one_ne_zero, inner_zero_left, inner_zero_left]

theorem graph_iff {x y : E} :
    (x, y) ∈ h.op.graph ↔ h.unitary 1 (x - Complex.I • y) = x + Complex.I • y := by
  rw [h.op_graph]
  change Matches _ 1 x y ↔ _
  rw [Matches, z_one]

theorem graph_matches {x y : E} :
    (x, y) ∈ h.op.graph ↔ Matches (h.unitary 1) 1 x y := by
  rw [h.op_graph]
  rfl

theorem extends_operator : A ≤ h.op := by
  apply LinearPMap.le_of_le_graph
  rintro ⟨x, y⟩ hp
  obtain ⟨v, hv, ha⟩ := A.mem_graph_iff.mp hp
  change v.val = x at hv
  change A v = y at ha
  subst x y
  exact h.graph_matches.mpr (h.on_graph 1 v)

theorem op_dense : Dense (h.op.domain : Set E) :=
  h.dense.mono h.extends_operator.1

theorem graph_apply (x : h.op.domain) : (x.val, h.op x) ∈ h.op.graph :=
  h.op.mem_graph_iff.mpr ⟨x, rfl, rfl⟩

theorem op_formal : h.op.IsFormalAdjoint h.op := fun x y =>
  (h.graph_matches.mp (h.graph_apply x)).symmetry
    (h.graph_matches.mp (h.graph_apply y)) one_ne_zero

theorem parity (x : h.op.domain) : (P x.val, -(P (h.op x))) ∈ h.op.graph :=
  h.graph_matches.mpr (h.matches_odd 1 (h.graph_matches.mp (h.graph_apply x)))

theorem selfAdjoint : IsSelfAdjoint h.op := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) (h.op_formal.le_adjoint h.op_dense)
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint h.op_dense]
  rintro ⟨x, y⟩ hxy
  apply h.graph_matches.mpr
  unfold Matches
  apply ext_inner_left ℂ
  intro w
  obtain ⟨v, rfl⟩ := (h.unitary 1).surjective w
  obtain ⟨a, b, hm, h₁, h₂⟩ := decompose (h.unitary 1) one_ne_zero v
  have hc : ⟪b, x⟫_ℂ = ⟪a, y⟫_ℂ := sub_eq_zero.mp
    ((Submodule.mem_adjoint_iff _ _).mp hxy a b (h.graph_matches.mpr hm))
  rw [(h.unitary 1).inner_map_map, ← h₂, ← h₁]
  exact inner_eq 1 hc

/-- The extension itself is valid input for the same construction. -/
def promoted : Data h.op P :=
  ⟨h.op_dense, h.op_formal, h.invol, h.parity⟩

end Data

#print axioms Data.extends_operator
#print axioms Data.parity
#print axioms Data.selfAdjoint
end ParityCayley

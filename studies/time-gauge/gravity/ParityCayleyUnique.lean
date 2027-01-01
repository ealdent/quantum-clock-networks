import ParityCayleyChoice

/-!
A sharp uniqueness test. Dense range of the original Cayley input puts the
constructed graph inside every closed extension and identifies it with the
closure of the original graph. The opposite sign gives a second extension
whenever that test fails.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

def pairAtOne (U : E ≃ₗᵢ[ℂ] E) (w : E) : E × E :=
  ((1/2 : ℂ) • (w + U w), (2*Complex.I)⁻¹ • (U w - w))

theorem pairAtOne_continuous (U : E ≃ₗᵢ[ℂ] E) : Continuous (pairAtOne U) :=
  ((continuous_id'.add U.continuous).const_smul (1/2:ℂ)).prodMk
    ((U.continuous.sub continuous_id').const_smul (2*Complex.I)⁻¹)

theorem pairAtOne_eq {U : E ≃ₗᵢ[ℂ] E} {x y : E} (hm : Matches U 1 x y) :
    pairAtOne U (x - z 1 • y) = (x, y) := by
  unfold Matches at hm
  rw [pairAtOne, hm, z_one]
  apply Prod.ext
  · change (1/2 : ℂ) • (x - Complex.I • y + (x + Complex.I • y)) = x
    module
  · change (2*Complex.I)⁻¹ • (x + Complex.I • y - (x - Complex.I • y)) = y
    rw [show x + Complex.I • y - (x - Complex.I • y) = (2 * Complex.I) • y by module,
      inv_smul_smul₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

variable [CompleteSpace E]

theorem graph_maximal {S T : LinearPMap ℂ E E} (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (he : S.graph ≤ T.graph) : S = T := by
  have es : S.graph.adjoint = S.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hs.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hs]
  have et : T.graph.adjoint = T.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint ht.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp ht]
  refine le_antisymm (LinearPMap.le_of_le_graph he) (LinearPMap.le_of_le_graph ?_)
  rw [← es, ← et]
  intro p hp
  rw [Submodule.mem_adjoint_iff] at hp ⊢
  exact fun x y hxy => hp x y (he hxy)

namespace Data
variable (h : Data A P)

theorem graph_closure (hd : DenseRange (input A 1)) :
    h.op.graph = A.graph.topologicalClosure := by
  apply le_antisymm
  · rintro ⟨x, y⟩ hxy
    have ht : ∀ w : E, pairAtOne (h.unitary 1) w ∈ closure (A.graph : Set (E × E)) := by
      intro w
      refine hd.induction_on w (isClosed_closure.preimage (pairAtOne_continuous _)) ?_
      intro a
      rw [input_apply, pairAtOne_eq (h.on_graph 1 a)]
      exact subset_closure (A.mem_graph_iff.mpr ⟨a, rfl, rfl⟩)
    rw [← pairAtOne_eq (h.graph_matches.mp hxy)]
    exact ht _
  · exact closure_minimal (LinearPMap.le_graph_of_le h.extends_operator) h.selfAdjoint.isClosed

theorem unique (hd : DenseRange (input A 1)) {T : LinearPMap ℂ E E} (he : A ≤ T)
    (ht : IsSelfAdjoint T) : h.op = T := by
  apply graph_maximal h.selfAdjoint ht
  rw [h.graph_closure hd]
  exact closure_minimal (LinearPMap.le_graph_of_le he) ht.isClosed

theorem unique_iff :
    (∀ T : LinearPMap ℂ E E, A ≤ T → IsSelfAdjoint T → h.op = T) ↔
      DenseRange (input A 1) := by
  refine ⟨fun hu => ?_, fun hd _ he ht => h.unique hd he ht⟩
  by_contra hd
  exact h.distinct hd (hu _ h.flip.extends_operator h.flip.selfAdjoint)

theorem closure_iff : h.op.graph = A.graph.topologicalClosure ↔ DenseRange (input A 1) := by
  refine ⟨fun hg => ?_, h.graph_closure⟩
  apply h.unique_iff.mp
  intro T he ht
  apply graph_maximal h.selfAdjoint ht
  rw [hg]
  exact closure_minimal (LinearPMap.le_graph_of_le he) ht.isClosed

theorem flip_eq_iff : h.op = h.flip.op ↔ DenseRange (input A 1) := by
  refine ⟨fun he => ?_, fun hd => h.unique hd h.flip.extends_operator h.flip.selfAdjoint⟩
  by_contra hd
  exact h.distinct hd he

end Data
#print axioms Data.unique_iff
#print axioms Data.closure_iff
#print axioms Data.flip_eq_iff
end ParityCayley

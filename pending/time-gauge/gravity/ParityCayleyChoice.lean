import ParityCayleyExtension

/-!
The two parity conventions lead to opposite prescriptions on the missing
Cayley directions. They agree exactly in the essentially self-adjoint case.
All comparison statements concern the original dense domain.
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

/-- Replacing the implementing involution by its negative preserves the
same grading of operators. -/
def flip (h : Data A P) : Data A (P.trans (LinearIsometryEquiv.neg ℂ)) where
  dense := h.dense
  symm := h.symm
  invol := by
    intro x
    change -P (-P x) = x
    rw [map_neg, neg_neg, h.invol]
  odd := by
    intro x
    exact A.graph.neg_mem (h.odd x)

variable [CompleteSpace E] (h : Data A P)

theorem unitary_defect {w : E} (hw : w ∈ (LinearMap.range (input A 1))ᗮ) :
    h.unitary 1 w = -P w := by
  let K := LinearMap.range (input A 1 + twisted A P 1)
  have hk : K ≤ LinearMap.range (input A 1) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, -⟩ := h.swap 1 x
    exact ⟨x+y, by rw [map_add, hy, LinearMap.add_apply]⟩
  have hk' : w ∈ Kᗮᗮᗮ := Kᗮ.le_orthogonal_orthogonal (Submodule.orthogonal_le hk hw)
  change P (Kᗮᗮ.reflection w) = _
  rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hk', map_neg]

theorem flip_parity (v : h.flip.op.domain) :
    (P v.val, -(P (h.flip.op v))) ∈ h.flip.op.graph := by
  have ht := h.flip.op.graph.neg_mem (h.flip.parity v)
  change (- -P v.val, - - -P (h.flip.op v)) ∈ h.flip.op.graph at ht
  simpa only [neg_neg] using ht

theorem defect_of_not_dense (hd : ¬DenseRange (input A 1)) :
    ∃ w ∈ (LinearMap.range (input A 1))ᗮ, w ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro he
  have ht : (LinearMap.range (input A 1)).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, he]
    simp
  apply hd
  intro x
  change x ∈ (LinearMap.range (input A 1)).topologicalClosure
  rw [ht]
  exact Submodule.mem_top

theorem distinct (hd : ¬DenseRange (input A 1)) : h.op ≠ h.flip.op := by
  obtain ⟨w, hw, hn⟩ := defect_of_not_dense hd
  intro he
  obtain ⟨x, y, hm, hx, hy⟩ := decompose (h.unitary 1) one_ne_zero w
  have hg := h.graph_matches.mpr hm
  rw [he] at hg
  have hu := h.flip.graph_matches.mp hg
  rw [Matches, hx, hy, h.flip.unitary_defect hw, h.unitary_defect hw] at hu
  change - - P w = -P w at hu
  rw [neg_neg] at hu
  apply hn
  apply P.map_eq_zero_iff.mp
  apply smul_right_injective E (two_ne_zero : (2:ℂ) ≠ 0)
  change (2:ℂ) • P w = (2:ℂ) • (0:E)
  rw [two_smul, smul_zero, ← eq_neg_iff_add_eq_zero]
  exact hu

end Data
#print axioms Data.distinct
#print axioms Data.flip_parity
end ParityCayley

import SliceSpectrum

/-! # A densely defined self-adjoint energy in weak graph form -/
noncomputable section
namespace ADM.Slice
open scoped InnerProductSpace

/-- The last field says that the adjoint graph lies in the given graph.
Symmetry supplies the reverse inclusion. -/
structure Hamiltonian (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  D : Submodule ℂ E
  H : ↥D →ₗ[ℂ] E
  dense : Dense (D : Set E)
  symm : ∀ x y : ↥D, ⟪H x, y.val⟫_ℂ = ⟪x.val, H y⟫_ℂ
  maximal : ∀ x y : E, (∀ u : ↥D, ⟪H u,x⟫_ℂ = ⟪u.val,y⟫_ℂ) →
    ∃ v : ↥D, v.val = x ∧ H v = y

#print axioms Hamiltonian.maximal

end ADM.Slice

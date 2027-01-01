import Mathlib.Analysis.InnerProductSpace.PiL2

/- One stationary vector read on a dial is a list of conditional vectors,
   one per reading. A change of description that keeps the dial may rotate
   the system separately at every reading. The theorem says that the
   weights of the readings are the only thing such changes cannot alter. -/
namespace DialFreedom
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The unitary group moves any unit vector to any other. -/
theorem unit_sphere (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ g : E ≃ₗᵢ[ℂ] E, g x = y := by
  have pos : 0 < finrank ℂ E := by
    apply finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨x, fun h => by simp [h] at hx⟩
  have card : finrank ℂ E = Fintype.card (Fin (finrank ℂ E)) := by simp
  let i0 : Fin (finrank ℂ E) := ⟨0, pos⟩
  have single (z : E) (hz : ‖z‖ = 1) :
      Orthonormal ℂ (({i0} : Set (Fin (finrank ℂ E))).restrict (fun _ => z)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have a : i = i0 := hi
    have b : j = i0 := hj
    subst a; subst b
    simp [inner_self_eq_norm_sq_to_K, hz]
  obtain ⟨bx, ex⟩ := (single x hx).exists_orthonormalBasis_extension_of_card_eq card
  obtain ⟨by', ey⟩ := (single y hy).exists_orthonormalBasis_extension_of_card_eq card
  refine ⟨bx.equiv by' (Equiv.refl _), ?_⟩
  have h1 : bx i0 = x := ex i0 rfl
  have h2 : by' i0 = y := ey i0 rfl
  rw [← h1, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, h2]

/-- Vectors of equal length are related by a unitary. -/
theorem equal_length (x y : E) (h : ‖x‖ = ‖y‖) : ∃ g : E ≃ₗᵢ[ℂ] E, g x = y := by
  by_cases z : x = 0
  · refine ⟨LinearIsometryEquiv.refl ℂ E, ?_⟩
    have : y = 0 := by rw [← norm_eq_zero, ← h, z, norm_zero]
    simp [z, this]
  have nx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr z
  have ny : ‖y‖ ≠ 0 := h ▸ nx
  obtain ⟨g, e⟩ := unit_sphere (((‖x‖ : ℂ)⁻¹) • x) (((‖y‖ : ℂ)⁻¹) • y)
    (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ nx])
    (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ny])
  refine ⟨g, ?_⟩
  have cx : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast nx
  rw [map_smul, ← h] at e
  exact smul_right_injective E (inv_ne_zero cx) e

/-- Two readings of one stationary vector on the same dial are related
    by a change of description that keeps every dial reading, as soon as
    they give each reading the same weight. No relation between the
    conditional vectors at different readings survives. -/
theorem histories {κ : Type*} (x y : κ → E) (h : ∀ k, ‖x k‖ = ‖y k‖) :
    ∃ g : κ → (E ≃ₗᵢ[ℂ] E), ∀ k, g k (x k) = y k := by
  choose g hg using fun k => equal_length (x k) (y k) (h k)
  exact ⟨g, hg⟩

/-- In particular a history of constant weight is equivalent to the
    history in which the conditional vector never changes. -/
theorem still {κ : Type*} (x : κ → E) (k0 : κ) (h : ∀ k, ‖x k‖ = ‖x k0‖) :
    ∃ g : κ → (E ≃ₗᵢ[ℂ] E), ∀ k, g k (x k) = x k0 :=
  histories x (fun _ => x k0) h

omit [FiniteDimensional ℂ E] in
/-- Conversely the weights cannot be changed. -/
theorem weights {κ : Type*} (x : κ → E) (g : κ → (E ≃ₗᵢ[ℂ] E)) (k : κ) :
    ‖g k (x k)‖ = ‖x k‖ := (g k).norm_map (x k)

#print axioms unit_sphere
#print axioms equal_length
#print axioms histories
#print axioms still
#print axioms weights
end DialFreedom

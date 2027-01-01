import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Complex.Basic

/- A change of description keeps the readings of the clock. Which facts say so? The chances of the readings are enough. -/
namespace Chances
open scoped InnerProductSpace ComplexConjugate

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- **Chances are enough.** Let the change of description `W` keep lengths and angles, and let the question `E` be answered with yes as often after the change as before, in every state. Then `W` keeps the
    question itself. -/
theorem keeps {E : J →ₗ[ℂ] J} (sym : E.IsSymmetric) (twice : ∀ Ψ, E (E Ψ) = E Ψ) (W : J ≃ₗᵢ[ℂ] J) (chance : ∀ Ψ, ‖E (W Ψ)‖ = ‖E Ψ‖) (Ψ : J) : W (E Ψ) = E (W Ψ) := by
  have q : ∀ Ψ, ⟪E Ψ, Ψ⟫_ℂ = (‖E Ψ‖ : ℂ) ^ 2 := fun Ψ => by
    have a := sym (E Ψ) Ψ
    rw [twice] at a
    rw [a]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E Ψ)
  let T : J →ₗ[ℂ] J := W.symm.toLinearEquiv.toLinearMap ∘ₗ E ∘ₗ W.toLinearEquiv.toLinearMap - E
  have T0 : T = 0 := by
    rw [← inner_map_self_eq_zero]
    intro Φ
    have a : ⟪W.symm (E (W Φ)), Φ⟫_ℂ = ⟪E (W Φ), W Φ⟫_ℂ := by rw [← W.inner_map_map (W.symm (E (W Φ))) Φ, W.apply_symm_apply]
    change ⟪W.symm (E (W Φ)) - E Φ, Φ⟫_ℂ = 0
    rw [inner_sub_left, a, q, q, chance, sub_self]
  have := LinearMap.congr_fun T0 Ψ
  have k : W.symm (E (W Ψ)) = E Ψ := sub_eq_zero.mp this
  rw [← k, W.apply_symm_apply]

/-- **No mirror.** The only other maps that keep all chances turn every number into its conjugate, by Wigner's theorem. If one loop of the clock gives back a number that is not real, no such map keeps the readings. -/
theorem no_mirror {A B C : J →ₗ[ℂ] J} {z : ℂ} (loop : ∀ Ψ, A (B (C (A Ψ))) = z • A Ψ) (some : ∃ Ψ, A Ψ ≠ 0) (im : z.im ≠ 0) (W : J →ₛₗ[starRingEnd ℂ] J) (inj : Function.Injective W)
    (a : ∀ Ψ, W (A Ψ) = A (W Ψ)) (b : ∀ Ψ, W (B Ψ) = B (W Ψ)) (c : ∀ Ψ, W (C Ψ) = C (W Ψ)) : False := by
  obtain ⟨Ψ, h⟩ := some
  have k := congrArg W (loop Ψ)
  rw [a, b, c, a, loop, map_smulₛₗ, a] at k
  have ne : A (W Ψ) ≠ 0 := by rw [← a]; exact fun e => h (inj (by rw [e, map_zero]))
  exact im (Complex.conj_eq_iff_im.mp (smul_left_injective ℂ ne k).symm)

#print axioms keeps
#print axioms no_mirror
end Chances

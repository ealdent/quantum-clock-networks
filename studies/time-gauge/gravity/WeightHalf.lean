import WeightHalfRestricted
import ADMPositiveWave

/-! # On the full ADM polynomial domain a single lapse suffices

Only nonnegative real values on squares of real tests are assumed.
The eigenvalue can be complex and no shift equation is imposed.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 950000

namespace Weight

private theorem all_mem (p : Wave) : p ∈ domain (fun _ => True) := by
  have ht (F : Poly L) : Poly.Uses (fun _ => True) F := by
    induction F <;> simp_all [Poly.Uses]
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  exact wave_mem (ht a) (ht b)

private theorem wave_square (a b : Poly L) :
    waveMul (waveConj (Domain.wave region.calculus.value a b))
      (Domain.wave region.calculus.value a b) =
      region.realWave (.mul a a) + region.realWave (.mul b b) := by
  apply Subtype.ext
  funext z
  rw [waveMul_apply, waveConj_apply, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_apply, Submodule.coe_add, Pi.add_apply, realWave_val, realWave_val]
  simp [Domain.wave, Domain.amp]

end Weight

theorem PositiveSquares.restrict {ℓ : Wave →ₗ[ℂ] ℂ} (hs : PositiveSquares ℓ)
    (G : L → Prop) : SquarePositive (ℓ.comp (domain G).subtype) := by
  intro p
  change OrderTest.Nonneg (ℓ (waveMul (waveConj p.val) p.val))
  obtain ⟨a,b,he⟩ := Domain.cases _ p.val
  rw [he, Weight.wave_square, map_add]
  obtain ⟨x,hx,ex⟩ := hs a
  obtain ⟨y,hy,ey⟩ := hs b
  exact ⟨x+y, add_nonneg hx hy, by rw [ex,ey,Complex.ofReal_add]⟩

/-- Any complex-linear eigenfunctional of one nonzero smeared normal
operator vanishes if it is positive on the squares of real polynomials. -/
theorem positive_eigen_zero (u : Interaction) (Λ : ℝ) {N : R} (hN : N ≠ 0)
    (c : ℂ) {ℓ : Wave →ₗ[ℂ] ℂ} (hs : PositiveSquares ℓ)
    (he : ∀ p : Wave, ℓ (H u Λ N p) = c * ℓ p) : ℓ = 0 := by
  let G : L → Prop := fun _ => True
  have h : Solves (ℓ.comp (domain G).subtype) u Λ N c :=
    fun p => ⟨Weight.all_mem _, he p.val⟩
  have hz := h.zero_of_half (hs.restrict G) hN trivial trivial
  exact LinearMap.ext fun p => LinearMap.congr_fun hz ⟨p,Weight.all_mem p⟩

theorem positive_normal_zero (u : Interaction) (Λ : ℝ) {N : R} (hN : N ≠ 0)
    {ℓ : Wave →ₗ[ℂ] ℂ} (hs : PositiveSquares ℓ)
    (he : ∀ p : Wave, ℓ (H u Λ N p) = 0) : ℓ = 0 :=
  positive_eigen_zero u Λ hN 0 hs (fun p => (he p).trans (zero_mul _).symm)

#print axioms PositiveSquares.restrict
#print axioms positive_eigen_zero
#print axioms positive_normal_zero
end ADM.Quantum

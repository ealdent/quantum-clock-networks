import OneTime

/- **Clocks that exchange energy can be forced to have a time.** Let every clock pass its quantum of energy to every other clock with the strength `J / N`. This is how atoms exchange light. Then the energy of this exchange is a direct measure of the agreement. So every state in which the exchange has lowered the energy enough has a time, and not only specially chosen ones. -/
namespace Forced
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} [Fintype ι]

/-- The energy of the exchange. In each term clock `j` gives a quantum and clock `i` takes it. -/
noncomputable def exchange (a : ι → V →L[ℂ] V) (J : ℝ) : V →L[ℂ] V := ((-(J / Fintype.card ι) : ℝ) : ℂ) • ∑ i, ∑ j, adjoint (a i) * a j

/-- **The energy of the exchange is the agreement of the pairs.** -/
theorem price (a : ι → V →L[ℂ] V) (J : ℝ) (Ψ : V) : (⟪Ψ, exchange a J Ψ⟫_ℂ).re = -(J * Fintype.card ι * accord a Ψ) := by
  have e : ⟪Ψ, exchange a J Ψ⟫_ℂ = ((-(J / Fintype.card ι) : ℝ) : ℂ) * ∑ i, ∑ j, ⟪a i Ψ, a j Ψ⟫_ℂ := by
    simp only [exchange, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, inner_smul_right, inner_sum, ContinuousLinearMap.mul_apply, adjoint_inner_right]
  rw [e, Complex.re_ofReal_mul, accord]
  simp only [Complex.re_sum]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · have p : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp

/-- **A low energy forces the clocks to agree.** The rest of the energy, `H`, is at least `e₀` in this state. If the total energy is not more than `e₀ - J N c`, then the pairs agree with at least `c`. -/
theorem agrees (a : ι → V →L[ℂ] V) {J : ℝ} (hJ : 0 < J) (hι : 0 < Fintype.card ι) {H : V →L[ℂ] V} {Ψ : V} {e₀ c : ℝ} (low : e₀ ≤ (⟪Ψ, H Ψ⟫_ℂ).re)
    (total : (⟪Ψ, (H + exchange a J) Ψ⟫_ℂ).re ≤ e₀ - J * Fintype.card ι * c) : c ≤ accord a Ψ := by
  rw [ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re, price] at total
  have p : 0 < J * Fintype.card ι := mul_pos hJ (by exact_mod_cast hι)
  exact le_of_mul_le_mul_left (by linarith) p

/-- **Then there is a time.** Every such state without change is an equal sum of `K` moments, and the clocks point at the moment. -/
theorem time {go : ℝ → V →ₗᵢ[ℂ] V} {a : ι → V →L[ℂ] V} {ω : ℝ} {Ψ : V} (h : Timeless go a ω Ψ) {J : ℝ} (hJ : 0 < J) (hι : 0 < Fintype.card ι) {H : V →L[ℂ] V} {e₀ c : ℝ}
    (low : e₀ ≤ (⟪Ψ, H Ψ⟫_ℂ).re) (total : (⟪Ψ, (H + exchange a J) Ψ⟫_ℂ).re ≤ e₀ - J * Fintype.card ι * c) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < c) :
    Orthonormal ℂ (fun k : Fin K => moment a Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧ Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment a Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      ∃ s : ℝ, (1 - 1 / K) * √(c - (K - 1) / Fintype.card ι) ≤ s ∧ ∀ θ, ⟪moment a Ψ K θ, mean a (moment a Ψ K θ)⟫_ℂ = s * turn θ := by
  have g := agrees a hJ hι low total
  obtain ⟨h1, h2, -, s, h3, h4⟩ := h.emerges hK (hc.trans_le g)
  refine ⟨h1, h2, s, le_trans ?_ h3, h4⟩
  have : (0 : ℝ) ≤ 1 - 1 / K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this
  gcongr

#print axioms price
#print axioms agrees
#print axioms time
end Forced

#print axioms Forced.price
#print axioms Forced.agrees
#print axioms Forced.time

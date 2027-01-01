import Unasked
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/- **How many different things the parts can show.** Choices of hands that show orthogonal things are different times, or times at different rates. If every part has a list of `D` operators, the number of such choices with a strength of at least `ε` is at most a fixed number over `ε`, however many parts there are. -/
namespace Rivals
open scoped InnerProductSpace ComplexConjugate
open Accord Unasked

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] {α : Type*} [Fintype α] {κ : Type*} [Fintype κ]

/-- **Only a few choices of hands can show different things.** Each part has a list of operators that do not make the state longer. Take several choices of hands from the lists, each with coefficients of squared length at most `d` in every part. If what they show is orthogonal for any two of them, and the pairs of each choice agree with at least `ε`, then there are at most `d D / ε` choices, where `D` is the length of a list. -/
theorem few (b : ι → α → V →L[ℂ] V) {Ψ : V} (hb : ∀ i k, ‖b i k Ψ‖ ≤ 1) {d : ℝ} (hd : 0 ≤ d) (z : κ → ι → α → ℂ) (hz : ∀ c i, ∑ k, ‖z c i k‖ ^ 2 ≤ d)
    (orth : ∀ c c', c ≠ c' → ⟪mean (mix b (z c)) Ψ, mean (mix b (z c')) Ψ⟫_ℂ = 0) {ε : ℝ} (hε : 0 < ε) (strong : ∀ c, ε ≤ accord (mix b (z c)) Ψ) :
    Fintype.card κ * ε ≤ d * Fintype.card α := by
  classical
  rcases isEmpty_or_nonempty κ with e | e
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨c0⟩ := e
  rcases isEmpty_or_nonempty ι with e | e
  · exfalso
    have := strong c0
    simp [accord] at this
    linarith
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have msq : ∀ c, ε ≤ ‖mean (mix b (z c)) Ψ‖ ^ 2 := fun c => by rw [mean_sq]; exact strong c
  have mpos : ∀ c, 0 < ‖mean (mix b (z c)) Ψ‖ := fun c => by
    by_contra h
    have : ‖mean (mix b (z c)) Ψ‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    have := msq c
    rw [‹‖mean (mix b (z c)) Ψ‖ = 0›] at this
    norm_num at this
    linarith
  obtain ⟨u, hud⟩ : ∃ u : κ → V, u = fun c => ((‖mean (mix b (z c)) Ψ‖⁻¹ : ℝ) : ℂ) • mean (mix b (z c)) Ψ := ⟨_, rfl⟩
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro c c'
    rw [hud]
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    split_ifs with h
    · subst h
      rw [inner_self_eq_norm_sq_to_K]
      have : ((‖mean (mix b (z c)) Ψ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mpos c).ne'
      push_cast
      field_simp
      rfl
    · rw [orth c c' h]
      simp
  have key : ∀ c, ε * Fintype.card ι ≤ d * ∑ q : ι × α, ‖⟪u c, b q.1 q.2 Ψ⟫_ℂ‖ ^ 2 := fun c => by
    have e : ⟪u c, mean (mix b (z c)) Ψ⟫_ℂ = ((‖mean (mix b (z c)) Ψ‖ : ℝ) : ℂ) := by
      rw [hud]
      simp only [inner_smul_left, Complex.conj_ofReal]
      rw [inner_self_eq_norm_sq_to_K]
      have : ((‖mean (mix b (z c)) Ψ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mpos c).ne'
      push_cast
      field_simp
      rfl
    have A : Fintype.card ι * ‖mean (mix b (z c)) Ψ‖ ≤ ∑ q : ι × α, ‖z c q.1 q.2‖ * ‖⟪u c, b q.1 q.2 Ψ⟫_ℂ‖ := by
      have s : ((Fintype.card ι : ℝ) : ℂ) * ((‖mean (mix b (z c)) Ψ‖ : ℝ) : ℂ) = ∑ q : ι × α, z c q.1 q.2 * ⟪u c, b q.1 q.2 Ψ⟫_ℂ := by
        rw [← e, ← shown_eq, shown, Fintype.sum_prod_type]
        have n : ((Fintype.card ι : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
        simp only [mix, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right]
        push_cast
        field_simp
      have := congrArg norm s
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg p.le, norm_norm] at this
      rw [this]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul]
    have B := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q : ι × α => ‖z c q.1 q.2‖) (fun q : ι × α => ‖⟪u c, b q.1 q.2 Ψ⟫_ℂ‖)
    have C : ∑ q : ι × α, ‖z c q.1 q.2‖ ^ 2 ≤ Fintype.card ι * d := by
      rw [Fintype.sum_prod_type]
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hz c i
      simpa using this
    have S0 : 0 ≤ ∑ q : ι × α, ‖⟪u c, b q.1 q.2 Ψ⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun q _ => by positivity
    have D : (Fintype.card ι * ‖mean (mix b (z c)) Ψ‖) ^ 2 ≤ Fintype.card ι * d * ∑ q : ι × α, ‖⟪u c, b q.1 q.2 Ψ⟫_ℂ‖ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) A 2).trans (B.trans (mul_le_mul_of_nonneg_right C S0))
    have E : (Fintype.card ι : ℝ) * (ε * Fintype.card ι) ≤ Fintype.card ι * (d * ∑ q : ι × α, ‖⟪u c, b q.1 q.2 Ψ⟫_ℂ‖ ^ 2) := by
      nlinarith [msq c, mul_pos p p]
    exact le_of_mul_le_mul_left E p
  have bes : ∀ q : ι × α, ∑ c, ‖⟪u c, b q.1 q.2 Ψ⟫_ℂ‖ ^ 2 ≤ 1 := fun q =>
    (hu.sum_inner_products_le (s := Finset.univ) (b q.1 q.2 Ψ)).trans (pow_le_one₀ (norm_nonneg _) (hb _ _))
  have tot : (Fintype.card κ : ℝ) * (ε * Fintype.card ι) ≤ d * (Fintype.card ι * Fintype.card α) := by
    calc (Fintype.card κ : ℝ) * (ε * Fintype.card ι) = ∑ _c : κ, ε * Fintype.card ι := by simp
      _ ≤ ∑ c : κ, d * ∑ q : ι × α, ‖⟪u c, b q.1 q.2 Ψ⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun c _ => key c
      _ = d * ∑ q : ι × α, ∑ c : κ, ‖⟪u c, b q.1 q.2 Ψ⟫_ℂ‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ d * ∑ _q : ι × α, (1 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => bes q) hd
      _ = _ := by simp [Fintype.card_prod]
  have : (Fintype.card ι : ℝ) * (Fintype.card κ * ε) ≤ Fintype.card ι * (d * Fintype.card α) := by linarith
  exact le_of_mul_le_mul_left this p

#print axioms few
end Rivals

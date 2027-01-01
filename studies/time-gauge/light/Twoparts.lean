import Nothingtuned

/- **The matter has nothing to do with the wave of the size.** In the universes of `Nothingtuned` the size is tied to the wave `k`, and the matter to other waves. This file proves that the matter is not tied to the wave `k` at all. So whoever asks only this wave for its position sees nothing change in the matter. -/
namespace Twoparts
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap Stored Waveclocks Truecounts Nothingtuned

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Nothing is tied to a wave that is empty. -/
theorem no_tie (k : κ) {m : ℕ} (m1 : 1 ≤ m) (B : W →L[ℂ] W) {Ψ : Field κ W} (empty : ∀ n, Ψ n ≠ 0 → n k = 0) : tie k m B Ψ = 0 := by
  rw [tie, Inquanta.inner_sum]
  have z : ∀ n, ⟪Ψ n, adjoint (take (W := W) (Finsupp.single k m)) (beside B Ψ) n⟫_ℂ = 0 := fun n => by
    by_cases h : Ψ n = 0
    · rw [h, inner_zero_left]
    · have nk := empty n h
      have no : ¬ (Finsupp.single k m : κ →₀ ℕ) ≤ n := fun le => by
        have := le k
        rw [Finsupp.single_eq_same, nk] at this
        omega
      rw [put_none _ _ no, inner_zero_right]
  simp [z]

/-- **The same in the state of the universe.** The mean of any quantity `B` of the matter, together with `m` quanta that are put into the wave `k` of the size, is zero for every `m` from one on. -/
theorem no_tie_world {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (k : κ) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) (B : Q →L[ℂ] Q) {m : ℕ} (m1 : 1 ≤ m) {Ψ : Field κ Q} (empty : ∀ n, Ψ n ≠ 0 → n k = 0) :
    ⟪Anymatter.world Anymatter.floor k M K Ψ, adjoint (take (W := Field Unit Q) (Finsupp.single k m)) (beside (beside B) (Anymatter.world Anymatter.floor k M K Ψ))⟫_ℂ = 0 := by
  rw [Anymatter.world_shows P k k M K0 B m Ψ]
  have h := no_tie k m1 B empty
  rw [tie] at h
  exact norm_eq_zero.mp h

#print axioms no_tie
#print axioms no_tie_world
end Twoparts

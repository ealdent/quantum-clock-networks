import Overlap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/- What it costs to take time away. A change of description may keep the readings only nearly. Then it can treat two readings differently, but only a little, and the more they overlap the less. -/
namespace Price
open Overlap Finset

variable {R J S : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J] [NormedAddCommGroup S] [NormedSpace ℂ S] {D : Dial ℂ R J S} {W : J →ₗ[ℂ] J} {ε : ℝ}

/-- The readings are states of length one. -/
structure Unit (D : Dial ℂ R J S) : Prop where
  one : ∀ r, D.ov r r = 1
  put : ∀ r u, ‖D.put r u‖ = ‖u‖
  get : ∀ r Ψ, ‖D.get r Ψ‖ ≤ ‖Ψ‖

/-- The change of description keeps each reading up to the error `ε`. -/
def Nearly (D : Dial ℂ R J S) (W : J →ₗ[ℂ] J) (ε : ℝ) : Prop := ∀ r Ψ, ‖W (D.reads r Ψ) - D.reads r (W Ψ)‖ ≤ ε * ‖Ψ‖

/-- **The price of a difference.** If a change of description acts differently at two readings, it must disturb the readings, by at least half of the difference times the overlap. -/
theorem price (n : Unit D) (h : Nearly D W ε) (r r' : R) (u : S) : ‖D.ov r r'‖ * ‖D.at W r u - D.at W r' u‖ ≤ 2 * ε * ‖u‖ := by
  have at' : ∀ r u, D.at W r u = D.get r (W (D.put r u)) := fun r u => by simp [Dial.at, n.one]
  have a := (n.get r _).trans (h r' (D.put r' u))
  have b := (n.get r _).trans (h r (D.put r' u))
  simp only [Dial.reads, LinearMap.comp_apply, D.meet, map_sub, map_smul, n.one, one_smul, n.put] at a b
  rw [← norm_smul, at', at', smul_sub]
  calc _ = ‖(D.ov r r' • D.get r (W (D.put r u)) - D.get r (W (D.put r' u))) + (D.get r (W (D.put r' u)) - D.ov r r' • D.get r' (W (D.put r' u)))‖ := by congr 1; abel
    _ ≤ ε * ‖u‖ + ε * ‖u‖ := (norm_add_le _ _).trans (add_le_add b a)
    _ = _ := by ring

/-- Along a chain of `n` steps the differences add up. -/
theorem chain (n : Unit D) (h : Nearly D W ε) (c : ℕ → R) {o : ℝ} (o0 : 0 < o) (N : ℕ) (big : ∀ k < N, o ≤ ‖D.ov (c k) (c (k + 1))‖) (u : S) : ‖D.at W (c 0) u - D.at W (c N) u‖ ≤ N * (2 * ε / o * ‖u‖) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have a := ih fun k hk => big k (by omega)
    have b := price n h (c N) (c (N + 1)) u
    have b' : ‖D.at W (c N) u - D.at W (c (N + 1)) u‖ ≤ 2 * ε / o * ‖u‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ o0, mul_comm]
      exact (mul_le_mul_of_nonneg_right (big N (by omega)) (norm_nonneg _)).trans b
    calc _ = ‖(D.at W (c 0) u - D.at W (c N) u) + (D.at W (c N) u - D.at W (c (N + 1)) u)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add a b')
      _ = _ := by push_cast; ring

/-- **To stop time costs something.** Let the rest move by `T` from the reading `r` to the reading `r'`, for every state of the rest, and let the new description show a rest that does not move: what the map
    does at `r'` undoes `T`. Then the new description disturbs the readings by at least half of the overlap times the change that it hides. -/
theorem stop (n : Unit D) (h : Nearly D W ε) (r r' : R) (T : S →ₗ[ℂ] S) (iso : ∀ u, ‖D.at W r' u‖ = ‖u‖) (undo : ∀ u, D.at W r' (T u) = D.at W r u) (u : S) :
    ‖D.ov r r'‖ * ‖T u - u‖ ≤ 2 * ε * ‖u‖ := by
  have := price n h r r' u
  rwa [← undo, ← map_sub, iso] at this

/-- The other direction. If a map acts nearly as `g r` at each reading, seen from both sides, it disturbs the reading by no more than twice that error. -/
theorem enough (n : Unit D) (g : S →ₗ[ℂ] S) (r : R) (a : ∀ u, ‖W (D.put r u) - D.put r (g u)‖ ≤ ε * ‖u‖) (b : ∀ Ψ, ‖D.get r (W Ψ) - g (D.get r Ψ)‖ ≤ ε * ‖Ψ‖) (e0 : 0 ≤ ε) (Ψ : J) :
    ‖W (D.reads r Ψ) - D.reads r (W Ψ)‖ ≤ 2 * ε * ‖Ψ‖ := by
  simp only [Dial.reads, LinearMap.comp_apply]
  calc _ = ‖(W (D.put r (D.get r Ψ)) - D.put r (g (D.get r Ψ))) - D.put r (D.get r (W Ψ) - g (D.get r Ψ))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ε * ‖D.get r Ψ‖ + ε * ‖Ψ‖ := (norm_sub_le _ _).trans (add_le_add (a _) (by rw [n.put]; exact b Ψ))
    _ ≤ ε * ‖Ψ‖ + ε * ‖Ψ‖ := by have := n.get r Ψ; gcongr
    _ = _ := by ring

#print axioms price
#print axioms chain
#print axioms stop
#print axioms enough
end Price

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Questions that are only nearly those of a clock. Asking `r` after `s` gives nearly a number, but also learns or changes a little of the rest. No exact division into a clock and a rest exists then.
   Is the history still fixed? -/
namespace Rough

variable {R J S : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J] [NormedAddCommGroup S] [NormedSpace ℂ S]

/-- `put r` makes a state of the rest into a state of the universe with the reading `r`, and `get r` finds it again. The overlap of two readings is the number `ov r s` up to the error `ε`. -/
structure Nearly (put : R → S →ₗ[ℂ] J) (get : R → J →ₗ[ℂ] S) (ov : R → R → ℂ) (ε : ℝ) : Prop where
  back : ∀ r u, get r (put r u) = u
  long : ∀ r u, ‖put r u‖ = ‖u‖
  short : ∀ r Ψ, ‖get r Ψ‖ ≤ ‖Ψ‖
  meet : ∀ r s u, ‖get r (put s u) - ov r s • u‖ ≤ ε * ‖u‖

variable {put : R → S →ₗ[ℂ] J} {get : R → J →ₗ[ℂ] S} {ov : R → R → ℂ} {ε : ℝ} {W : J →ₗ[ℂ] J}

/-- What a change of description does to the rest at the reading `r`. -/
def at' (put : R → S →ₗ[ℂ] J) (get : R → J →ₗ[ℂ] S) (W : J →ₗ[ℂ] J) (r : R) : S →ₗ[ℂ] S := get r ∘ₗ W ∘ₗ put r

theorem on_put (n : Nearly put get ov ε) (k : ∀ r Ψ, W (put r (get r Ψ)) = put r (get r (W Ψ))) (r : R) (u : S) : W (put r u) = put r (at' put get W r u) := by
  have := k r (put r u); rwa [n.back] at this

theorem on_get (n : Nearly put get ov ε) (k : ∀ r Ψ, W (put r (get r Ψ)) = put r (get r (W Ψ))) (r : R) (Ψ : J) : get r (W Ψ) = at' put get W r (get r Ψ) := by
  have := congrArg (get r) (k r Ψ); rw [n.back] at this; exact this.symm

/-- **A rough clock fixes the history nearly.** A change of description that keeps the questions and keeps lengths does the same at two readings, up to twice the error divided by their overlap. -/
theorem nearly (n : Nearly put get ov ε) (k : ∀ r Ψ, W (put r (get r Ψ)) = put r (get r (W Ψ))) (iso : ∀ Ψ, ‖W Ψ‖ = ‖Ψ‖) (r s : R) (u : S) : ‖ov r s‖ * ‖at' put get W r u - at' put get W s u‖ ≤ 2 * ε * ‖u‖ := by
  have len : ∀ r u, ‖at' put get W r u‖ ≤ ‖u‖ := fun r u => (n.short r _).trans (by rw [LinearMap.comp_apply, iso, n.long])
  have e : at' put get W r (get r (put s u)) = get r (put s (at' put get W s u)) := by rw [← on_get n k, on_put n k]
  have ε0 : 0 ≤ ε * ‖u‖ := (norm_nonneg _).trans (n.meet r s u)
  have a : ‖at' put get W r (get r (put s u) - ov r s • u)‖ ≤ ε * ‖u‖ := (len r _).trans (n.meet r s u)
  have b : ‖get r (put s (at' put get W s u)) - ov r s • at' put get W s u‖ ≤ ε * ‖u‖ := by
    refine (n.meet r s _).trans ?_
    by_cases h : 0 ≤ ε
    · exact mul_le_mul_of_nonneg_left (len s u) h
    · have u0 : ‖u‖ = 0 := le_antisymm (by push_neg at h; nlinarith [norm_nonneg u]) (norm_nonneg u)
      have := le_antisymm ((len s u).trans u0.le) (norm_nonneg _)
      rw [this, u0]
  rw [← norm_smul, smul_sub]
  calc _ = ‖(get r (put s (at' put get W s u)) - ov r s • at' put get W s u) - at' put get W r (get r (put s u) - ov r s • u)‖ := by rw [map_sub, map_smul, e]; congr 1; abel
    _ ≤ ε * ‖u‖ + ε * ‖u‖ := (norm_sub_le _ _).trans (add_le_add b a)
    _ = _ := by ring

/-- So change stays a fact as far as it is larger than the error. If the rest changes by `T` from `r` to `s`, a description that keeps lengths at `s` and shows no change exists only if the change is small. -/
theorem change (n : Nearly put get ov ε) (k : ∀ r Ψ, W (put r (get r Ψ)) = put r (get r (W Ψ))) (iso : ∀ Ψ, ‖W Ψ‖ = ‖Ψ‖) (r s : R) (iso' : ∀ u, ‖at' put get W s u‖ = ‖u‖) {T : S →ₗ[ℂ] S}
    (hides : ∀ u, at' put get W s (T u) = at' put get W r u) (u : S) : ‖ov r s‖ * ‖T u - u‖ ≤ 2 * ε * ‖u‖ := by
  have := nearly n k iso r s u
  rwa [← hides, ← map_sub, iso'] at this

#print axioms nearly
#print axioms change
end Rough
